import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16644595832) (lf 90119) (lf 90119)) (lf 63225610002451) (lf 12765570287405265141786) (lf 3457327)) (node (lf 86321931657363) (lf 33539064487963) (lf 56631493189671) (lf 3457383)) (node (lf 120409073868947) (lf 6912860231) (lf 1657395039200706664) (lf 131951596797976)) (node (lf 1384489) (lf 6107603027) (lf 1121530463204868280) (lf 16241680498))) (node (node (node (lf 4765048839) (lf 126458467762266) (lf 4765048839) (lf 4765048839)) (lf 7852171315) (lf 68725718605901) (lf 3522875)) (node (lf 3691175943) (lf 102816283967642) (lf 13282196222757368004648) (lf 3342701)) (node (lf 1288081172555055126) (lf 50033081294923) (lf 16443662547) (lf 15369207836)) (node (lf 32438747488267) (lf 1744981) (lf 139104597278908) (lf 131953073193006))) (node (node (node (lf 11476787339) (lf 15704342629) (lf 11476787339) (lf 11476787339)) (lf 30239992635415) (lf 1135028616360984732) (lf 3162439)) (node (lf 972865490711134356) (lf 103916399599773) (lf 1630362445917274154) (lf 3375481)) (node (lf 1368227) (lf 129207314768011) (lf 139104664576213) (lf 10603986974)) (node (lf 8633913990596238000266) (lf 5973368903) (lf 3187075) (lf 136351656640566))) (node (node (node (lf 927828394254614662) (lf 133056611369066) (lf 927828394254614662) (lf 927828394254614662)) (lf 3825655833) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 50031738707979) (lf 811075) (lf 110016382146554406048989228) (lf 3539327)) (node (lf 56628003282983) (lf 1504253957890457670) (lf 2039929) (lf 1335363)) (node (lf 97318524510375) (lf 6510288921) (lf 3408159) (lf 13826023502)))) (node (node (node (node (lf 1204359) (lf 13825212494) (lf 1204359) (lf 1204359)) (lf 100617462112403) (lf 120410684874907) (lf 3309875)) (node (lf 954862087519248530) (lf 1414163272303001626) (lf 1612345298024710182) (lf 3211625)) (node (lf 8043618172539877081226) (lf 12027736546106338197510) (lf 132506990739632) (lf 86871887822876)) (node (lf 7046897705) (lf 6107586579) (lf 68727329235005) (lf 16912769148))) (node (node (node (lf 11208417415) (lf 136354072559706) (lf 11208417415) (lf 11208417415)) (lf 12416622771) (lf 68725987057741) (lf 3408193)) (node (lf 87421443301511) (lf 4094124061) (lf 132506789404841) (lf 3457393)) (node (lf 87971601793166) (lf 50033081278475) (lf 16309313715) (lf 133051376877596)) (node (lf 90067113590792198824411146) (lf 7852466261) (lf 1056863) (lf 102266795671606))) (node (node (node (lf 13624500363) (lf 16241279077) (lf 13624500363) (lf 13624500363)) (lf 1396146124410372118) (lf 6510338079) (lf 3457359)) (node (lf 972878685320454292) (lf 139100905906333) (lf 130307900137643) (lf 3187075)) (node (lf 10773348927599370633250) (lf 1679437) (lf 139104664330421) (lf 128653464518686)) (node (lf 7315365933) (lf 6376022087) (lf 3326211) (lf 113262180548666))) (node (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 8120639529) (lf 8929260084949279064226) (lf 3375457)) (node (lf 102815008792731) (lf 1859779) (lf 132507057873101) (lf 10939990040)) (node (lf 56628003266567) (lf 13893189774) (lf 66527500640313) (lf 14630469667)) (node (lf 96768768688294) (lf 66526963769369) (lf 3522847) (lf 1597536)))) (node (node (node (node (lf 1335435) (lf 128656685744206) (lf 1335435) (lf 1335435)) (lf 133603213631667) (lf 990912328639266970) (lf 3424567)) (node (lf 30238650343447) (lf 103916399648923) (lf 15504007367) (lf 3391851)) (node (lf 121508719763613) (lf 127007486173319) (lf 1990771) (lf 100066027552796)) (node (lf 12416589993) (lf 120410819158163) (lf 14020102025498824769596) (lf 13087653934))) (node (node (node (lf 145138219417606) (lf 15435874400) (lf 145138219417606) (lf 145138219417606)) (lf 12685090997) (lf 139103053766869) (lf 3522881)) (node (lf 100615985488007) (lf 4094074909) (lf 9150666052579048063176) (lf 3424627)) (node (lf 10805821596) (lf 99740291179273090748661770) (lf 68727597867123) (lf 10940039198)) (node (lf 129205167038635) (lf 16443416787) (lf 8658067553) (lf 119858981978166))) (node (node (node (lf 96217938911371) (lf 16912449637) (lf 96217938911371) (lf 96217938911371)) (lf 100617327796375) (lf 778319) (lf 3424599)) (node (lf 32437539397643) (lf 175930450870328) (lf 129207784521898) (lf 3416479)) (node (lf 1417385) (lf 761933) (lf 9298276040562678857908) (lf 138549069316126)) (node (lf 12685025453) (lf 1540282755513466950) (lf 3482023) (lf 15369453626))) (node (node (node (lf 14161191059) (lf 138555109113976) (lf 14161191059) (lf 14161191059)) (lf 101717107875993) (lf 893029) (lf 3514795)) (node (lf 102814874558603) (lf 1745091) (lf 139104396091597) (lf 10201096216)) (node (lf 127005338443943) (lf 647245) (lf 13872528070709319761976) (lf 1335397)) (node (lf 132503030849709) (lf 119311240331416) (lf 3260709) (lf 15436636262)))) (node (node (node (node (lf 873787397950750854) (lf 138552290541646) (lf 873787397950750854) (lf 873787397950750854)) (lf 8929043885775664726162) (lf 53332555817037) (lf 3359035)) (node (lf 3691175955) (lf 103366643826858) (lf 1908841) (lf 3539307)) (node (lf 157232243359766) (lf 15638012103) (lf 1666395641519816754) (lf 113260167282716)) (node (lf 1400875) (lf 981901281160872082) (lf 139104664395965) (lf 11677769774))) (node (node (node (lf 5033517067) (lf 16643981408) (lf 5033517067) (lf 5033517067)) (lf 16443220149) (lf 139103053766813) (lf 3227973)) (node (lf 1253401) (lf 8389107741) (lf 59930565173291) (lf 3277173)) (node (lf 319523) (lf 129207314784459) (lf 112434528969722038816768052) (lf 10603749406)) (node (lf 129205167022219) (lf 14832803989) (lf 1056889) (lf 126456051843126))) (node (node (node (lf 113810124955783) (lf 133056342933606) (lf 113810124955783) (lf 113810124955783)) (lf 828762948696850582) (lf 8657838169) (lf 3359067)) (node (lf 32437673615371) (lf 1597507) (lf 68726792478797) (lf 3408255)) (node (lf 1876141) (lf 15906480331) (lf 1990887) (lf 12215148598)) (node (lf 166029410254886) (lf 1777753) (lf 3326217) (lf 133053390143546))) (node (node (lf 12013756563) (lf 1116994424628740248) (lf 1941733) (lf 3342691)) (node (lf 120407194820755) (lf 1876173) (lf 9298226494919463764140) (lf 10201333784)) (node (lf 127005338427527) (lf 7584096333) (lf 16712016089) (lf 15704809578)) (node (lf 1466419) (lf 50033349713947) (lf 3309867) (lf 16107724912))))) (node (node (node (node (node (lf 548875) (lf 16912449603) (lf 548875) (lf 548875)) (lf 63225878437907) (lf 121510733439179) (lf 3522863)) (node (lf 99516071190675) (lf 33539064422427) (lf 1612345848116297798) (lf 3506535)) (node (lf 120409073868939) (lf 5302181895) (lf 132507057856689) (lf 133051108442136)) (node (lf 3825541159) (lf 7718215763) (lf 2072701) (lf 16643981347))) (node (node (node (lf 10134610055) (lf 128657491050586) (lf 10134610055) (lf 10134610055)) (lf 4094107701) (lf 68725718605853) (lf 3277117)) (node (lf 84022336846697872777953286) (lf 1548349) (lf 13282196226605860028456) (lf 3285391)) (node (lf 88521357615247) (lf 58829174317131) (lf 16443662515) (lf 126454307012636)) (node (lf 58827831894059) (lf 5973385299) (lf 139104060407996) (lf 133052584837166))) (node (node (node (lf 13624270987) (lf 15705350250) (lf 13624270987) (lf 13624270987)) (lf 1396146674501828646) (lf 6510338139) (lf 3342663)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 1630361895557480490) (lf 3408249)) (node (lf 1400995) (lf 8043708269824413548682) (lf 139104933028053) (lf 10604027934)) (node (lf 1417261) (lf 5973368855) (lf 3227907) (lf 138550679928886))) (node (node (node (lf 1204243) (lf 136355146301546) (lf 1204243) (lf 1204243)) (lf 8120639543) (lf 106994141370980030466244642) (lf 3539291)) (node (lf 85232590957988797898440714) (lf 1630403) (lf 110016824868412175078228012) (lf 85772107743256)) (node (lf 56628540153895) (lf 113813078204559) (lf 66528306077785) (lf 1597603)) (node (lf 97318524510351) (lf 8120901657) (lf 3440927) (lf 14630469699)))) (node (node (node (node (lf 1335431) (lf 13825253454) (lf 1335431) (lf 1335431)) (lf 102816485367955) (lf 120960977617098) (lf 3326259)) (node (lf 1237015) (lf 1414163272302936090) (lf 15638257891) (lf 3260777)) (node (lf 1286173) (lf 127007486189767) (lf 16175169712) (lf 10469269532)) (node (lf 11879653543) (lf 7718199315) (lf 68726792364093) (lf 100067235512366))) (node (node (node (lf 13355901063) (lf 138553095848026) (lf 13355901063) (lf 13355901063)) (lf 12685058227) (lf 53332555702301) (lf 3440961)) (node (lf 100615985504407) (lf 8389107771) (lf 136905372803273) (lf 3482023)) (node (lf 87971601760398) (lf 58829174300683) (lf 16309182643) (lf 136349911810076)) (node (lf 102816082665643) (lf 7852499029) (lf 25636634718) (lf 12214362166))) (node (node (node (lf 7453250302387237781643) (lf 16242221170) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416639155) (lf 778331) (lf 3490127)) (node (lf 1269787) (lf 851282596235411612) (lf 129758144512202) (lf 3219847)) (node (lf 1384611) (lf 630859) (lf 9298276040563618513076) (lf 131951999451166)) (node (lf 11879686315) (lf 6376022039) (lf 3350935) (lf 119859250413626))) (node (node (node (lf 5570453523) (lf 138554572243056) (lf 5570453523) (lf 5570453523)) (lf 8120639513) (lf 8929278099347788546210) (lf 3408225)) (node (lf 120407194837147) (lf 1459221260487196738) (lf 132507057873069) (lf 95667712540696)) (node (lf 56628540137479) (lf 13893157006) (lf 13872528070710125199448) (lf 14631067738)) (node (lf 96768768688270) (lf 136903762026649) (lf 3178789) (lf 1597541)))) (node (node (node (node (lf 1597579) (lf 131955220676686) (lf 1597579) (lf 1597579)) (lf 133603213598867) (lf 120410617757850) (lf 3473719)) (node (lf 2080579607) (lf 103916399583387) (lf 15504007335) (lf 3441003)) (node (lf 6936696433977169445004) (lf 1035937878814244998) (lf 64329148424243) (lf 102265050841116)) (node (lf 15637815465) (lf 133604958691475) (lf 14020102025498287898684) (lf 113261375242286))) (node (node (node (lf 1138699) (lf 15704342624) (lf 1138699) (lf 1138699)) (lf 12416622741) (lf 121510733455517) (lf 3547567)) (node (lf 711652314142883974) (lf 8389107765) (lf 9150666052579048063144) (lf 3506547)) (node (lf 10805821592) (lf 99740291233316286277107722) (lf 66528306159701) (lf 95668115193886)) (node (lf 102816082649227) (lf 14832836821) (lf 1056893) (lf 12214599734))) (node (node (node (lf 113810124955787) (lf 16913309820) (lf 113810124955787) (lf 113810124955787)) (lf 12282388647) (lf 778271) (lf 3473751)) (node (lf 50031738724379) (lf 21475885116) (lf 1941613) (lf 3539325)) (node (lf 1482921) (lf 893005) (lf 2040051) (lf 11677319203)) (node (lf 15906250925) (lf 1540282755513466902) (lf 3514795) (lf 126456320278586))) (node (node (lf 10403111059) (lf 136901614280857) (lf 958565) (lf 3539297)) (node (lf 120407060603019) (lf 1679561) (lf 139104396091565) (lf 13087473688)) (node (lf 100616656707719) (lf 7584096335) (lf 16712114409) (lf 15435874339)) (node (lf 132503030849705) (lf 1794139) (lf 3309861) (lf 15704342595)))) (node (node (node (node (lf 1105927) (lf 14630518874) (lf 1105927) (lf 1105927)) (lf 8929061900174174208146) (lf 68725987057755) (lf 3391803)) (node (lf 30238650327047) (lf 103366643826842) (lf 66528037642343) (lf 3178861)) (node (lf 1288081172555055126) (lf 15638143177) (lf 1666395641519685682) (lf 119857237147676)) (node (lf 32438747504683) (lf 1089987672217763986) (lf 139104127525053) (lf 15369355310))) (node (node (node (lf 11476770955) (lf 16912449632) (lf 11476770955) (lf 11476770955)) (lf 9002857885867424759956) (lf 139103053717661) (lf 3260741)) (node (lf 48932092846103) (lf 95509714816837451367415836) (lf 58830516477995) (lf 3309941)) (node (lf 352291) (lf 129207314800843) (lf 112434676543674628493180980) (lf 13087522846)) (node (lf 6862972516324592599178) (lf 16443416725) (lf 1056881) (lf 128655075131446))) (node (node (node (lf 113811198697607) (lf 136354877866086) (lf 113811198697607) (lf 113811198697607)) (lf 1515577) (lf 12987084341976450695256) (lf 3391835)) (node (lf 50029859659787) (lf 581699) (lf 68726792478765) (lf 3441023)) (node (lf 1876149) (lf 13758980237) (lf 1990839) (lf 12482723875)) (node (lf 20267261994) (lf 6510288981) (lf 3162391) (lf 136351925076026))) (node (node (lf 14161240211) (lf 1116994424628641944) (lf 2007269) (lf 3359079)) (node (lf 102815008776331) (lf 1876181) (lf 9298240007367613317292) (lf 10201374744)) (node (lf 6715398561535624495238) (lf 794701) (lf 16712016057) (lf 16107044899)) (node (lf 63225610018867) (lf 12765570287955625001034) (lf 3359023) (lf 16241279043))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16913031292) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 92484965266054652776169490) (lf 121510733439131) (lf 3162419)) (node (lf 99516339658901) (lf 32439015923739) (lf 1612345848116297766) (lf 3539303)) (node (lf 6862900449933387776138) (lf 56630151012359) (lf 16175169768) (lf 136349643374616)) (node (lf 7046766631) (lf 63228026200147) (lf 68727329366109) (lf 16644333688))) (node (node (node (lf 11208351879) (lf 131956025983066) (lf 11208351879) (lf 11208351879)) (lf 7852204085) (lf 68725987057749) (lf 3350935)) (node (lf 87421443301523) (lf 4094124085) (lf 136905372803303) (lf 3375473)) (node (lf 720663361889681550) (lf 58829979623499) (lf 134706483716275) (lf 128653330300956)) (node (lf 58827026554891) (lf 6241820755) (lf 1139544861982818492) (lf 136351119769646))) (node (node (node (lf 11476885643) (lf 16107044965) (lf 11476885643) (lf 11476885643)) (lf 1396146674501828630) (lf 794719) (lf 3162443)) (node (lf 972878684850667668) (lf 139100906021021) (lf 130307900334283) (lf 3424633)) (node (lf 1466531) (lf 8634004080183119200394) (lf 139104933028021) (lf 15369224222)) (node (lf 4094009387) (lf 6376071191) (lf 3260675) (lf 12482797626))) (node (node (node (lf 1812127763) (lf 138554169589866) (lf 1812127763) (lf 1812127763)) (lf 3825639449) (lf 133606435250403) (lf 3244381)) (node (lf 87421711769747) (lf 1663171) (lf 110016824881924623227781164) (lf 86871619387416)) (node (lf 30239724199943) (lf 13893189830) (lf 66528306077753) (lf 13825064995)) (node (lf 97318524477583) (lf 66526963769429) (lf 3473695) (lf 14631329882)))) (node (node (node (node (lf 1597575) (lf 15369617486) (lf 1597575) (lf 1597575)) (lf 133603213615283) (lf 120960977617050) (lf 3359031)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 15638257863) (lf 3309929)) (node (lf 103914654638235) (lf 113812943986823) (lf 16175136944) (lf 10940022812)) (node (lf 12416524455) (lf 63228026183699) (lf 14020102025498824900700) (lf 102266258800686))) (node (node (node (lf 13356032135) (lf 827488) (lf 13356032135) (lf 13356032135)) (lf 12148170901) (lf 68725987057693) (lf 3473729)) (node (lf 100615582834823) (lf 68723570860077) (lf 136905372803241) (lf 3359091)) (node (lf 87421510402190) (lf 58829979607051) (lf 1099011914909499570) (lf 138548935098396)) (node (lf 129204361732267) (lf 14564368595) (lf 8658067577) (lf 13087719478))) (node (node (node (lf 112161729912970) (lf 16643981413) (lf 112161729912970) (lf 112161729912970)) (lf 12416639143) (lf 6376087631) (lf 3359063)) (node (lf 32437673631771) (lf 1135011022027194524) (lf 129758144512170) (lf 3375485)) (node (lf 1417379) (lf 6241755211) (lf 9150688575524852891828) (lf 133051511095326)) (node (lf 12684992683) (lf 5570617367) (lf 3416479) (lf 12483035194))) (node (node (node (lf 10134659219) (lf 136355683172466) (lf 10134659219) (lf 10134659219)) (lf 94300641405253634983526424) (lf 827491) (lf 3440993)) (node (lf 102814874558611) (lf 1646787) (lf 139104127639757) (lf 100065759117336)) (node (lf 100617059377319) (lf 113813011087502) (lf 13872528070710125199416) (lf 786467)) (node (lf 96768768655502) (lf 136903761928345) (lf 3195173) (lf 1876163)))) (node (node (node (node (lf 1335443) (lf 133054732320846) (lf 1335443) (lf 1335443)) (lf 6863008549520194945170) (lf 1810525) (lf 3522871)) (node (lf 3691192343) (lf 102816351084699) (lf 15503777959) (lf 3457387)) (node (lf 8117414155484147122316) (lf 1035941177349128326) (lf 63228563054643) (lf 10469531676)) (node (lf 15637881001) (lf 133605361344659) (lf 139104664527069) (lf 119858445107246))) (node (node (node (lf 2885902347) (lf 16107044960) (lf 2885902347) (lf 2885902347)) (lf 16443187381) (lf 139103053766861) (lf 3178821)) (node (lf 819738705199775878) (lf 4094009373) (lf 9150634525732254580904) (lf 3539315)) (node (lf 10805805208) (lf 120410416455883) (lf 66528306159669) (lf 100066161770526)) (node (lf 129205167055019) (lf 16443449557) (lf 8658034801) (lf 12214640694))) (node (node (node (lf 113811198697611) (lf 128658296356966) (lf 113811198697611) (lf 113811198697611)) (lf 12282388631) (lf 6375989279) (lf 3490135)) (node (lf 32437673615379) (lf 21475885112) (lf 68727060930667) (lf 3359103)) (node (lf 1876137) (lf 7315628109) (lf 2040039) (lf 11678277678)) (node (lf 15906349229) (lf 1540282755513368598) (lf 3547567) (lf 128655343566906))) (node (node (lf 12013723795) (lf 136901614182553) (lf 1876195) (lf 3162467)) (node (lf 120409073885339) (lf 1745097) (lf 9298240007368016167116) (lf 113259898847256)) (node (lf 100617059360903) (lf 794703) (lf 16712114393) (lf 15436374118)) (node (lf 97318457409704) (lf 51133398278171) (lf 3326245) (lf 15705071722)))) (node (node (node (node (lf 2617434119) (lf 14630559834) (lf 2617434119) (lf 2617434119)) (lf 1482805) (lf 53332555816989) (lf 3473723)) (node (lf 2080563207) (lf 103366643761306) (lf 66527500754985) (lf 3244397)) (node (lf 157236471259162) (lf 127557845983430) (lf 1666395090623021106) (lf 10469769244)) (node (lf 58827026571307) (lf 8929206032956583854226) (lf 139104597410012) (lf 126455514972206))) (node (node (node (lf 13624254603) (lf 15435874405) (lf 13624254603) (lf 13624254603)) (lf 1499191) (lf 139103053652125) (lf 3293509)) (node (lf 101715631349911) (lf 103916399665309) (lf 1630362445917470794) (lf 3342709)) (node (lf 417827) (lf 120410416439435) (lf 112434676557187076642734132) (lf 113260301500446)) (node (lf 8633913991695816810658) (lf 9003002018649834406036) (lf 1056865) (lf 131953610063926))) (node (node (node (lf 113811198828687) (lf 138553901154406) (lf 113811198828687) (lf 113811198828687)) (lf 3825655861) (lf 1859683) (lf 3440987)) (node (lf 50031738740763) (lf 614467) (lf 68727060930637) (lf 3473791)) (node (lf 1026919682631073954) (lf 15906611405) (lf 1892535) (lf 12483584058)) (node (lf 20267261990) (lf 8120901717) (lf 3244315) (lf 138550948364346))) (node (node (lf 14161436819) (lf 1531963) (lf 1892455) (lf 3408231)) (node (lf 120407194820747) (lf 1026937276964864194) (lf 1974385) (lf 126454038577176)) (node (lf 8486285992611741450374) (lf 925793) (lf 136905641238745) (lf 16107462768)) (node (lf 32439284424723) (lf 12765570287955625000986) (lf 3408175) (lf 16241942642))))) (node (node (node (node (node (lf 1138823) (lf 119860592590926) (lf 1138823) (lf 1138823)) (lf 102816619602099) (lf 121510733373595) (lf 3277107)) (node (lf 117108525703317) (lf 1414163272303001642) (lf 1612345848116068390) (lf 3178857)) (node (lf 8043618171440365453450) (lf 6912794631) (lf 132506990739632) (lf 138548666662936)) (node (lf 466985) (lf 7718264915) (lf 68727329366077) (lf 16912449571))) (node (node (node (lf 13355835527) (lf 133055537627226) (lf 13355835527) (lf 13355835527)) (lf 7852236853) (lf 53332555767837) (lf 3375425)) (node (lf 100615582834835) (lf 4094124077) (lf 132506789404873) (lf 3441009)) (node (lf 87971601793174) (lf 58829979639883) (lf 16309313747) (lf 131951865233436)) (node (lf 58827831861259) (lf 7852433491) (lf 1139544861982818492) (lf 138550143057966))) (node (node (node (lf 13624369291) (lf 16108003440) (lf 13624369291) (lf 13624369291)) (lf 1396146674501730326) (lf 6510338127) (lf 3244363)) (node (lf 972878685320454294) (lf 139100905971869) (lf 130307900334251) (lf 3449251)) (node (lf 1859747) (lf 8634058123378647646346) (lf 136905641074869) (lf 126454441230366)) (node (lf 7315234859) (lf 5973270551) (lf 3293443) (lf 13087752250))) (node (node (node (lf 3422740499) (lf 133057014022256) (lf 3422740499) (lf 3422740499)) (lf 8120639541) (lf 8634112179769926238370) (lf 3318163)) (node (lf 87421711769739) (lf 1728707) (lf 139104396091627) (lf 10200834072)) (node (lf 56628540203047) (lf 113813011087502) (lf 66528305946681) (lf 13825761358)) (node (lf 96218744414351) (lf 53332287332377) (lf 3490079) (lf 786499)))) (node (node (node (node (lf 1204363) (lf 126457662455886) (lf 1204363) (lf 1204363)) (lf 102816619585683) (lf 120960977551514) (lf 3408183)) (node (lf 17044108140551) (lf 103916399648939) (lf 15638257831) (lf 3342697)) (node (lf 121506840682651) (lf 127007083520135) (lf 132506990739632) (lf 95667980976156)) (node (lf 15637749927) (lf 133605361361107) (lf 14020102025498824900668) (lf 11677491246))) (node (node (node (lf 891803995751956615) (lf 1876064) (lf 891803995751956615) (lf 891803995751956615)) (lf 16443154611) (lf 105181121517887267174711324) (lf 3506497)) (node (lf 100615985488019) (lf 68723570860061) (lf 132506789159081) (lf 3391859)) (node (lf 88521357631641) (lf 99739700883462732043010058) (lf 2007157) (lf 10603487262)) (node (lf 102815948431499) (lf 14832804051) (lf 8658067569) (lf 113261912113206))) (node (node (node (lf 112161730035853) (lf 16644874360) (lf 112161730035853) (lf 112161730035853)) (lf 12416639127) (lf 6376087583) (lf 3408215)) (node (lf 50029859676187) (lf 175930450870328) (lf 129758144315562) (lf 3391869)) (node (lf 1482915) (lf 7315497035) (lf 9298262528114529304756) (lf 136350046027806)) (node (lf 15906218155) (lf 6375923735) (lf 3449251) (lf 12483076154))) (node (node (node (lf 12013707411) (lf 138554706460786) (lf 12013707411) (lf 12013707411)) (lf 101717107974297) (lf 860261) (lf 3490145)) (node (lf 120407060603027) (lf 1679555) (lf 139104127639725) (lf 102264782405656)) (node (lf 96218610196615) (lf 6510207053) (lf 13872528070710125068344) (lf 1335392)) (node (lf 96218677297294) (lf 136354006204616) (lf 3227941) (lf 15435874371)))) (node (node (node (node (lf 1597587) (lf 136353267253326) (lf 1597587) (lf 1597587)) (lf 8929061901273753084066) (lf 53332555817045) (lf 3211577)) (node (lf 2080563219) (lf 846779546229620890) (lf 1044962122311188646) (lf 3506539)) (node (lf 1302559) (lf 14564270279) (lf 1666395641519816786) (lf 13087506460)) (node (lf 1044936280432255142) (lf 1089990970819895490) (lf 139104664527037) (lf 11677728814))) (node (node (node (lf 5033385995) (lf 16241279072) (lf 5033385995) (lf 5033385995)) (lf 12685058197) (lf 121510733389981) (lf 3195205)) (node (lf 819742003734659206) (lf 8389107757) (lf 1925227) (lf 3195253)) (node (lf 1335331) (lf 129206509478091) (lf 68727329415221) (lf 102265185058846)) (node (lf 129204361715851) (lf 16443482325) (lf 8658034785) (lf 15369420854))) (node (node (node (lf 96217938911367) (lf 131956831289446) (lf 96217938911367) (lf 96217938911367)) (lf 12282290327) (lf 6510321753) (lf 3539287)) (node (lf 50029859659795) (lf 175930450870328) (lf 62129722712141) (lf 3383707)) (node (lf 1482925) (lf 14832738507) (lf 2039991) (lf 12214255651)) (node (lf 1433647) (lf 1540282755110715414) (lf 3383707) (lf 131953878499386))) (node (node (lf 14161207443) (lf 1116994424628740264) (lf 1908965) (lf 3309923)) (node (lf 102815008776339) (lf 1745101) (lf 8855504637150434525356) (lf 119856968712216)) (node (lf 127005875364007) (lf 925775) (lf 16712114361) (lf 15704342563)) (node (lf 131953275011240) (lf 51133398212635) (lf 3162411) (lf 16107044931)))) (node (node (node (node (lf 4764917767) (lf 15369715802) (lf 4764917767) (lf 4764917767)) (lf 3825639475) (lf 68725718605909) (lf 3506491)) (node (lf 3691241495) (lf 846779546229620890) (lf 13282160193960349040680) (lf 3309933)) (node (lf 157236471259158) (lf 1663051) (lf 16443662563) (lf 10469810204)) (node (lf 58827831877675) (lf 1089990970752647314) (lf 139104597409980) (lf 128654538260526))) (node (node (node (lf 10403045515) (lf 15436914790) (lf 10403045515) (lf 10403045515)) (lf 31339772796967) (lf 995415378645057692) (lf 3342661)) (node (lf 828750302635278484) (lf 139100906021045) (lf 1630362445917470762) (lf 3252619)) (node (lf 811043) (lf 129206509461643) (lf 139104933028083) (lf 119857371365406)) (node (lf 8633859947400709554314) (lf 6376071251) (lf 3162371) (lf 133053121708086))) (node (node (node (lf 783713206178758790) (lf 131957099724906) (lf 783713206178758790) (lf 783713206178758790)) (lf 3825655849) (lf 63229100089443) (lf 3473755)) (node (lf 50031738707987) (lf 680003) (lf 68727060930605) (lf 3506559)) (node (lf 1368103) (lf 1695823) (lf 136355684073654) (lf 1597475)) (node (lf 166029410254886) (lf 8120967257) (lf 3359007) (lf 13825065027))) (node (node (lf 7748434236364146507923) (lf 33539064487979) (lf 57731273482279) (lf 3424615)) (node (lf 120409073901723) (lf 1630279) (lf 7584194665) (lf 128653061865496)) (node (lf 8486322021408760414342) (lf 1728595) (lf 136905641238713) (lf 16241279011)) (node (lf 63225878470707) (lf 12765570287955624935450) (lf 3440943) (lf 16643981379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205a439c47109c5 0x21a441c887586e6 0xb6c170848290ef 0x4e409f848490f3) (w 0x21f636b867a90f7 0x189c2efc6d70bbd 0x220636385fe90ff 0x20e2441c04106d1)) (q (w 0x189a442c8310936 0xfa438048878dae 0x46a444c869106a 0x1d3c3ed844301ba) (w 0x1754318488b9052 0xb542e9862e8c63 0x1b1c362488d8bce 0x1a9a448c62b111f))) (q (q (w 0x1f32353c6c50d8e 0x177c360489381ba 0x1b1c3364895823e 0x15aa44cc6c5112f) (w 0x177c334489b8936 0x175c36a85aa913b 0x228636b86c0913f 0x19a4451c6d70da9)) (q (w 0x1b5c30c48a58b56 0x22a61be874a914f 0x1b142e7862b05a9 0x1a02456c56f1157) (w 0x22c624488af8ba2 0x16ac451c8a30d81 0x17ea45ac89b1167 0x228430648b7910e)))) (q (q (q (w 0x22e619d840a9143 0x22ee17282e90995 0xda245ec2ff06c9 0xcf420788bf807e) (w 0x230e2ea85e89183 0x138c2f786bf0d39 0x17be0da81ee89c7 0xa7234ec16703b1)) (q (w 0xdf441c48c58332 0xdf441248c790d2 0x232e012836a9193 0x1c9a466c2110531) (w 0x16aa467c825083a 0x175437048d18dbe 0x17922f4c5e90b56 0xdb2469c6010d56))) (q (q (w 0xaa439348d585fe 0x236617f836a91af 0x1f3446dc37d0fad 0x237e0b381dc91bb) (w 0x206a470c0a90255 0x472471c4450896 0x68c0ed48e581ba 0x23a6399873711cf)) (q (w 0x23ae0a282130031 0x90a302c6c90c09 0xaac16748ed84c6 0x15c4353850091df) (w 0x1a9e2d684d50936 0x167a478c2290429 0x189a479c1cd039e 0x139c28248f5914e))))) (q (q (q (q (w 0x1c6419d872491ef 0x139c26548f98e36 0xb4c43f811e91f7 0x1b3c368866a91fb) (w 0x2406162829a91ff 0x1eba481c05d0251 0x62482c78b00ba 0x1e2440287a700a2)) (q (w 0x19be338866e920f 0x1aac32449098c5e 0x24362de87409217 0x192a487c5bd0df1) (w 0x173c308464b8ce2 0x1b3c36886289223 0x1b5c32c491385a6 0x187a48bc669122b))) (q (q (w 0x1b4430d49198ba6 0x198248ec5e11237 0x16f43e649199232 0x16f42d9883a923f) (w 0x248e2de881a9243 0x1dae3f2876b0031 0x62492c9150d99 0x62493c789100a)) (q (w 0x62494c76f0fd2 0x39c3aec7c70eba 0x172c31f492b81ca 0x16aa496c5f505d6) (w 0xcd420746db8db6 0x1744300492f886a 0x18b4499c1dd1263 0x24a402988088c5b)))) (q (q (q (w 0x24de2288445126b 0x24e6404805d0f2d 0x3f400c493b888a 0x102a49fc0f9127b) (w 0x18324a0c2e505ce 0x228412349438dae 0x251641c87b30ade 0x189a4a3c8910add)) (q (w 0x252e12389499286 0x253623684710979 0x253e23c847b0b39 0x178c4a8c6c70ca1) (w 0x19324aac3d512a7 0x24442f149578dae 0x1eb43ac801892b3 0x180435586dc8eb3))) (q (q (w 0x256e0ee86018b56 0x774301c5d50c05 0x257e21a82fc92bb 0x1ecc4b0c3df0f81) (w 0x259636886ce92c7 0x20e22e9c5d30bcd 0x25a63d9896784c6 0x52430b86cb0bd9)) (q (w 0x25b602e812c92d7 0xbaa4b7c0530251 0x11ec2cf49718c6a 0x1e240ae497388f2) (w 0x172c2fa478990a6 0x1dc20645cb8292 0x214e02881288beb 0x1d024bac0a5024d)))))) (q (q (q (q (q (w 0xa624bbc453088a 0x24241694979808a 0x25f607f812c92f7 0x24a24bfc4450f99) (w 0x1daa4c0c7970366 0x260e07f80fb01ee 0x4b24c2c1b503d1 0x262607d898780a2)) (q (w 0x262e07d80f70031 0xb5a4c6c1b5099d 0x252e3d982d79296 0x1332271c4e30291) (w 0x1b4432d498f88ca 0x4624c9c64f1323 0x242c2f2411992b2 0x16f42dc8838932b))) (q (q (w 0x266602a836a932f 0xc4a440c8810c21 0x5dc0f7499b85c6 0x267e1c38820933b) (w 0xaa439649a190b2 0x221c36a49a38556 0xae44d2c5ab05a6 0x1f4c1548722934f)) (q (w 0x1ca415487d89353 0x1c3c15c87a69357 0x2236446811e935b 0x21344b5c96b04d9) (w 0x1d543c88018935f 0x1f843b380189363 0x26ce22f87488ecf 0x117c41949b58e9a)))) (q (q (q (w 0x1c74067881a936f 0x1540d981ea9373 0x774469811e9377 0x5f60a0817c91a7) (w 0x1f4c3a380cd0e45 0x1b7e33886de937b 0x17a408f45e78bce 0x270618d850c937f)) (q (w 0x1e92354c5d10d51 0x108c40d49c387be 0xdaa4e2c71d1076 0x1a942808885092a) (w 0x1ecc123860d0bae 0x96c2d4815f049a 0x271e22884451012 0x4a405480a51279))) (q (q (w 0x72c0fb493d8256 0x271c0f681ef0322 0x1114404805d078a 0x271e27e897708a2) (w 0x20c44e4c31106d5 0x3e407e86a71252 0x96c49e80bd025a 0x272e3b787e911c6)) (q (w 0x12540f6819104f5 0x1a9c41849cd8aba 0x272c1b589cd04b6 0x17441c84d5138e) (w 0x25dc22884451012 0x7bc0f881c08d4f 0x3fc05a802903da 0x24f4127807301fa))))) (q (q (q (q (w 0x4b24e3c12b0252 0x9ec09a824f01d6 0x126428649cb8322 0x18342eb86c10ae2) (w 0x9343d98095048e 0xf8c4e581ed02be 0x20e412d85a90df2 0x20cc3538835138e)) (q (w 0x1144404805d1076 0x238c22287e90ede 0x102429649cb92ee 0xdb4233855f046a) (w 0x934016817902ba 0x7ac0f7819103e2 0xa2c144819903f2 0xb4431385d70c32))) (q (q (w 0x3fc15c89290f9a 0x1c7406580f901fa 0x272c05e812f025a 0x1743538835138e) (w 0x238c4bb825b0b52 0x1dbc22888090fd2 0x1114419883b105e 0x175c30c828a849b)) (q (w 0xb543e686270346 0x1c7406580ff0572 0x16a405e812f025a 0xa2a05ec8e304b6) (w 0x1f3438e82af0346 0x1a9e06580ff01d6 0x1f3414d823104f1 0x20c42ac883703fe)))) (q (q (q (w 0x91c122816703f2 0x4b4045824f0f66 0x96c30686190d4e 0x9ec0a98278938f) (w 0x15bc29888370ab6 0xf8c4e385d70d82 0x96c2d480bd0df2 0x20ec41c88e312ee)) (q (w 0x111412687971066 0x11742968836817b 0x15bc261852f0a62 0x1b0434a831f0812) (w 0x68c2eb85d106da 0x186430e83e30056 0x1be405a87cd11e2 0x93c03980ff0d4e))) (q (q (w 0x2f40958129127a 0x238c4bb825b0b52 0x114440488390fd2 0x1e5c419883b0ede) (w 0x251205ec445049a 0x119c0b3852d0a5e 0x1fa42d485591062 0x9e63d9882f0ede)) (q (w 0x7fc151829b0f99 0x183436782450b22 0x1b0436185d70b9a 0x9e441b85310ade) (w 0x1be420683e3082a 0x29403b80750f66 0x96c2d4808b049e 0x238c07c84451072))))))) (q (q (q (q (q (q (w 0x16a4455424f92ee 0x12e42c7427984b6 0x1ab436781db0a2e 0x18a42eb85cd0bf6) (w 0x1c7415c82d50c4e 0xf8c1df86f9025e 0x16a429882790ade 0x111441c897704b6)) (q (w 0x16a431682d484f3 0x1564418827b82ce 0x96c3d98279106e 0x93c09384451066) (w 0x93e4bb88e301f2 0x1b1428b83bf0add 0x18ac2eb85cf0d5a 0x14c422f82d50c4e))) (q (q (w 0x156c2ae88371062 0x2f402c8937049e 0x20ec419824d0f2e 0x25dc22288391012) (w 0x2f612d85a908a2 0x175c126c62705a9 0x9e636386b0849f 0x134c26a85071069)) (q (w 0x18b62d482d48973 0x189c361c6d70d59 0x23c6269850a9157 0x49a0cac1950a19) (w 0x6440fa493d825e 0xb8c1728364928b 0x1ec40b38820938f 0x1abc368860e9397)))) (q (q (q (w 0x104c0758440939b 0xb9c17782f11282 0x11e427c49cf85ca 0x142c17984f893a3) (w 0x274e2868477096a 0xac1b54195832a 0x8a4118829a93ab 0x59c0f6879693af)) (q (w 0xc7c46a49d982be 0x1a0425e848911ab 0x184c2e685d10d22 0x12e44ec82470c1e) (w 0x7bc0e5815c8973 0x1f343cb80ff13ae 0x91c0ff815f02ce 0x20bc3b7825b048a))) (q (q (w 0x90424449db8322 0x276c1e583cf0a3a 0x175c306867b0d5a 0x111412d862d0c4e) (w 0xaac31382d093b7 0x3fc33d87cd0bae 0x22c1e7812d0912 0x117c4ed89d90972)) (q (w 0x1ecc41888371012 0x16a4222883b1066 0x154c2aa855704b6 0x25dc47184510af6) (w 0x23d414444b9817a 0x77c440824293b7 0x1222440c1ff0346 0x1abc340851d0792))))) (q (q (q (q (w 0x183c30985cd0ba2 0x6fa340c2430c27 0xa6c15089dd839a 0x1f3434081f913bf) (w 0x16449480f91102 0x202422f816700a6 0x20cc3d98831106e 0x24ec0eb84450ede)) (q (w 0x114447189770972 0x2f42ab85550aa6 0x14c4ef40bd84b6 0x25dc471880901fe) (w 0x277a25cc76f08a2 0x1a0602980591316 0xa6c150804113b9 0x2024226881a9317))) (q (q (w 0x262c3f4868101fe 0x1b242df498b8ede 0x52400285eb13bb 0x278e0ce81a513c3) (w 0x27962b783c5048d 0x262c10980591269 0x1d3a49ac4511012 0x1b44357498b8a62)) (q (w 0x24e6228893893cf 0x25dc49c84471275 0xf14122427b84f6 0x1734360860f0ade) (w 0x16a435686af0bae 0x914450856e888f 0x111c28d83cb077e 0x12e43e643bf8b52)))) (q (q (q (w 0xefc223c1f903fe 0x20e4404853100ba 0x155441b845112ee 0x9ec41d88310ab2) (w 0x16a4126427b888a 0x9640af8488849b 0x146428b81f90792 0x93c1e4c67b0d5a)) (q (w 0x14c02c8929015e 0x25dc298845f1012 0x20e441b883108a2 0x1ecc2ab855b0aba) (w 0x9ec222883b1066 0x1c7213dc0bd0b52 0xb4c37c82b9025e 0x1a02307c5a904d6))) (q (q (w 0x134c282467b841e 0x175c313860e8d03 0x157c05781270792 0x3e4419851108be) (w 0x202402980591252 0x11f4471897708a2 0x156c4b4460f8ac2 0x183e2b0860f106e)) (q (w 0x1ab628c89cd0491 0x114449d81d7088d 0x20dc2ab87b312ee 0x19f424444478aa6) (w 0x1ab435783cf0b9a 0x59c22f84470a32 0x155c2a987b3106e 0x24ec419860f1072)))))) (q (q (q (q (q (w 0x19f2307c97708a2 0x122433ec6af0da2 0xf2e1e583cf0a3a 0xf2e1e586130491) (w 0x155c22387b302ce 0x20cc22f85311072 0xf3e4bb84511276 0x184e2ad855312d1)) (q (w 0x184c41b83cf0c1d 0x15742aa8968879f 0x77a1e7c3cf1062 0xf3c41d460f8bfa) (w 0x218a13dc27b017a 0x262c3a843cf84c6 0x1ab615c82d28c27 0x22860ed88b705a5))) (q (q (w 0x9ea49cc1f904b1 0x16fc002427b888a 0xcf41b445bf8b82 0x2c405780188b83) (w 0x186c2e6860e9317 0x2736016836a8c1f 0x17d607c85f50259 0x9324f4c5310a35)) (q (w 0x984123860d0bae 0x238c07f812d0116 0x1704494424d92ee 0x1be44f5c0a50152) (w 0x238c07f812d049a 0x936228880912ee 0x1a9c4f6c8f505a5 0x154c41b49ef8b52)))) (q (q (q (w 0xb44261896908be 0x175c2e886270d2a 0xa2c18f86190c3a 0x7ac016819906da) (w 0x24a44f7879703da 0x4b406580fd01f2 0x25dc47185a913d6 0x1f3415584511012)) (q (w 0x27be3d989d9049a 0x1be4130809505ad 0x9343e682ab13de 0x9363d985a913b2) (w 0x279216bc1cb0381 0x14b441c89690a5e 0x7e40ff88370aa6 0x183430c86c50512))) (q (q (w 0x189c31585d70b9e 0xb41b6840905a6 0x32c3d985a902be 0x186607e80f91252) (w 0x186c4ecc6d10bf9 0x68c30786a693cb 0x18640f7879702ce 0x20cc3b780fd05ae)) (q (w 0x183e155827d0f66 0x57c0b381ef0f2d 0x170413082d71296 0x4b404589eb0df2) (w 0x16a413e82ab0c1e 0x20243b7897711c6 0x1102307c7b308a2 0xbcc17a85f50222))))) (q (q (q (q (w 0xdac015899b1252 0x183412281f90536 0x98431686270bae 0x22c4f586f90b82) (w 0x1f3407f812d0252 0x11f4233824d0c1e 0x25dc47189cf04f6 0x20cc41d882f0ede)) (q (w 0x9363d984511012 0x135424c85051069 0x1b142c7856d09a6 0x18ac2e685cf0d9e) (w 0xa6c15182d10c52 0x7e40ff87cd01fe 0x20e44b48531077e 0x20c42ac8555106e))) (q (q (w 0x238c2d487b3049a 0x936419883b12ee 0xb4a307c5c11315 0x18b631386198556) (w 0xf2407f85d70f9a 0x14c422f860f025a 0x157441c88371062 0x202412685570ab6)) (q (w 0x16a43b7883b1066 0x273c228827b017a 0x164205ec97711c6 0x27340f7424d9226) (w 0x7bc16b81ec84f7 0x914127860c8793 0x2f622280bc849f 0x183e0a0814303dd)))) (q (q (q (w 0x98c38243c98792 0x23d414546a784c2 0x1f6c0d187a48d8b 0x252e131878a91eb) (w 0x23124c5c0ff0819 0x175431048c58546 0x188629885908bab 0xda24e7c263102d)) (q (w 0x16449b49eb80ba 0xcec209839506d2 0x11d423449ef817a 0x16409549f1828e) (w 0x11402384d093e7 0xcec228880893eb 0x27e619d836c93ef 0x20244fdc33b06d1))) (q (q (w 0x111447180bd08a2 0x24a4228880900b2 0x238c22280f901fa 0xddc41a49fd92ee) (w 0x10402184d093ff 0x7fc29883be9403 0x15543d9883912ce 0xa8423487cd0aba)) (q (w 0x20bc3b787e909a2 0xe5441b807d1076 0x27f405e833b0826 0x11444048059126e) (w 0x280e22288e312ee 0x132c248c49106c9 0xa6c088844106ba 0x14c41df81ff0f9a)))))))) (q (q (q (q (q (q (q (w 0x15543d9883912ce 0x1f4207883b0aba 0x49c1ca88370722 0x2f419d841300ee) (w 0x202402c893711c6 0x25dc4fe844508a2 0x1104088829a940b 0x132c0e7835d0376)) (q (w 0x49c5018a0513e2 0xe5403b807d0722 0x14c49b8413081e 0x202402e80590676) (w 0x1fa405e845112ee 0x27f447184450ede 0xe6c4f788089407 0x1fa4096807708a2))) (q (q (w 0x103c1d78a03088a 0x25dc47189fd0826 0x2f422288e313ee 0x27be2228808817b) (w 0x27de22888e30676 0x204a4fec26305a9 0x139c2664a0386fa 0x281e297859c940b)) (q (w 0x167c2d183b7087d 0x14bc15185a09413 0x2836273859c9417 0x283e3d985571071) (w 0x98c4004a11888a 0x15542a984689427 0x156c2ae8468942b 0x124624889f088d3)))) (q (q (q (w 0x27dc20982e709a2 0xb9c2484a1791c6 0x124647189f70826 0x13bc2cd829b0375) (w 0x1f450b84910996 0x103c49b8015072a 0x14c02c805d0826 0x238c4fb80bd0246)) (q (w 0x1246218895e8247 0x48c1b4495f8816 0x280c404412393ee 0x27be22889ee942f) (w 0x24a2091c9770246 0x27ba50cc02b088a 0x3f407c8a1906da 0x27dc4bb81290256))) (q (q (w 0x49a50dc12311c6 0x3e42098a1d80ee 0x27dc4f78059126e 0x25dc50d812311c6) (w 0x55c2a688f28247 0x27de1da854c926f 0x220208cc1190489 0x8bc2d04a1b82ce)) (q (w 0x145c2698a06943f 0x24de49b81be940f 0x28863cb84490e65 0x24da511c1010819) (w 0x24de206829d0862 0x1874512c6ab0d29 0x168c11c859c944f 0x7340e881ea9453))))) (q (q (q (q (w 0x28b60c581ea9457 0x7bc0c5802902fd 0x1140f74a2f83d6 0x7fc1444a318792) (w 0x1304513828a9467 0x28d63688690944f 0x28de218838f0815 0xa2a51cc36913dd)) (q (w 0x1a542e8861d0552 0x28e418f845f0986 0x3ac38e80cb1062 0x20cc51887970346) (w 0x4b407f897f0246 0x8522e8c8e312ee 0x18762d0852d0456 0x174441b855b0a82))) (q (q (w 0x119c17e80ff0812 0xb4188830d025a 0xcd409180bd1432 0x25dc2fa8019105e) (w 0x238c4f7833d0ede 0x18722e8ca3905ca 0xec41cd461d8ab6 0x27bc2e8836a8d2b)) (q (w 0x119c29645d1888a 0x29409a4a318ab2 0x27bc19e836b1432 0x4b409480bd0872) (w 0x238c51c85d1080e 0x117c26145d192ee 0x28e615182d29433 0x12f435886c70d25)))) (q (q (q (w 0x129c28246b18a2e 0x28f609a81269477 0x1a4251fc16513c5 0x130c0ed89d993b2) (w 0x290e07f82a09483 0x219a522c4d30979 0xedc2d14a4786fa 0xb9417384129493)) (q (w 0x28c4297856e9497 0x90c12381f9078a 0x175c2e786c10c22 0x68c34e85fb0bfe) (w 0x259c49a839512fe 0x20bc2d4855f1072 0x640eb81231066 0x11143f480590ede))) (q (q (w 0x11f447189ef00a6 0x174449d8167047a 0xf2a49ac97708a2 0x154c223883708be) (w 0x174449d8167126a 0x1114419897708a2 0x126424143cb8246 0x104c18f8a40888f)) (q (w 0x117c47180f906fe 0x25fc0d1855b106e 0x75c1e587b30cf6 0x27bc02980590032) (w 0x111441987e90ede 0x11442e8893b0246 0x17f40ed493592ee 0x239c4bf4a318b9a)))))) (q (q (q (q (q (w 0x75c1e587b30cf6 0x27bc02980590032 0x111441987e90ede 0x11442e8893b0246) (w 0x1b243224a4192ee 0xbac19786350c8b 0x1c7414580d1149b 0x103c2cf84390546)) (q (w 0x134c1a7852f0a66 0x130c25f8517063e 0x173430d86910d5e 0x68c49a8a410bfa) (w 0x19ec41b897f08be 0xf2c50887b30ab6 0x20b43f3844b017a 0x24ec0eb81231066))) (q (q (w 0x1dbc00c80f908a2 0x14c22287e900b2 0x25dc47185d113de 0x24dc15182d081a3) (w 0x2f42d484b900fa 0x24ec0eb882f0246 0x15544b3855908a2 0x1643b7801901f2)) (q (w 0x17444f780530fd2 0x20c42ae87b311c6 0xd3e222897701a2 0x124424c830b092d) (w 0xa8c1e285a10ae2 0xa1c122815f0a5e 0x25fc0ff8881077e 0x189c3608611069e)))) (q (q (q (w 0x17ec2ff85d70b9e 0x114449d80bd0b52 0x156423588371066 0x259c41c882f0246) (w 0x27bc3f4876f0aaa 0x15743d988e30ba2 0x11144bb80d11062 0x1744228893b03b6)) (q (w 0x28fa1e2c61b12ee 0x14d430688ed0302 0xb0c1df85d702ba 0xa740fc820b0c4e) (w 0x68c4bf84b9069e 0x1f9c3b680bd0332 0x48c419882f105a 0x18c228893b03ae))) (q (q (w 0x259c41c8559106e 0x1dbc00c80f90aaa 0x27bc02987e900b2 0x15743d988e30ba2) (w 0x11144bb80d11062 0x2f451883c4817b 0x25dc2e884511276 0x16402e89b0817b)) (q (w 0x48e19d841281a3 0x277a1a7c05911c1 0x65a1dfc2a10286 0x102409643c58632) (w 0x12e6363867e8797 0x7da2d4c3b305f9 0x64c25a45cd82ae 0xbf22e7c5050a16))))) (q (q (q (q (w 0xd5c20645d1862e 0x17f61f1856e8bf7 0x13022ffca070979 0x1741b6460d944a) (w 0x1bcc37480188c23 0x175c36685928c37 0x144ee86348baf 0x8e42a8463585d6)) (q (w 0x52c00c45518b32 0x19ee10882a08297 0x168a33fc92d0291 0xed42ce46918546) (w 0x1ba622887928d5f 0xc4a379c44b0f29 0x11d423343c5878a 0x1dbe4bd845a88cf))) (q (q (w 0xd92440c9db05a5 0x16843d348e18676 0x46c44e845a91c7 0x104a496c415113b) (w 0x24c08d45fb8bf6 0x1b442f0493588a6 0x16ac451856e926f 0x116a49dc5311147)) (q (w 0x264436c4967914a 0x25ee2d583fb12ef 0x25fe22185b10836 0xc8619083290c69) (w 0x103420580470689 0x9144ac811e8653 0x16cc15c82d092b3 0x16e44a382d093b7)))) (q (q (q (w 0x13e61ae84f8928f 0x16aa4eec0ff0535 0xa1428e49df8b76 0x175c32c49ef8986) (w 0x14bc2b545d787f6 0x135425e4a078932 0x28c6252850c9423 0x18d232dc9370cb5)) (q (w 0xb521c0c3890702 0x33c1ff438984d6 0x74c27c4937864e 0x140251fc50d0a0a) (w 0x8e414c4a418d4a 0x106c1ff4a4f845e 0x28b651681ee94a3 0x116a529c047117d))) (q (q (w 0x29561fe8917922e 0x179e2d585e70239 0x13b619b84ed0995 0x1e9a52bc3750f2d) (w 0x106c3d34a5989ce 0x16b452c87a094b7 0x225c22d4a598b6a 0xdcc3d048978ca2)) (q (w 0x46a52ec7a709ce 0x255408d4a5f8bd2 0x18fe31f82ea92ab 0x29764b3841b14b9) (w 0x19a42738a5b08b5 0x19341b986d70f42 0x296e20a89668c9b 0x1952530c18b02f9))))))) (q (q (q (q (q (q (w 0xf5436fc5ab0dbe 0x1b44335845a94c7 0x106c2c68a658d9e 0x29a636c85aa94cf) (w 0x1c3a535c42d12cd 0x106c20e87a7058a 0x238e20d88e314db 0x14bc2a08a670f4d)) (q (w 0x29be20d896694cf 0x1b62471c41511c5 0x16ac367c6cf0da2 0x4b236cc58d0da3) (w 0x14c1b64a7180a6 0x1e44189836494e7 0x29de1be87a094eb 0x298a53cc6710ca9))) (q (q (w 0x1b3c2c94a63813e 0x113452e46cf8b56 0x17543704a5d9386 0x29f62d5828d14f7) (w 0x29762a98a5d0f2d 0x29d63ca8a750f26 0x1e2c4e1809f1259 0x1e5c510855b0aa6)) (q (w 0x24fc20580cb0e66 0x1e443aa8a750826 0x28862698a66925b 0x1b74355864906c1) (w 0x1e5451087968c93 0x270c3cb46ab8de6 0x1aae2a986ab1443 0x1c3c339863113b5)))) (q (q (q (w 0x49c097845b1296 0x299e1b9879293b7 0x290436b86d513bd 0x1e9c27387a10936) (w 0x1e943ce84d314de 0x1bcc3ca87970aa6 0x185631986148dab 0x18ce2d582450dc2)) (q (w 0x1b562a98a210da9 0x1d5449f8a630e65 0xabc36746d78f22 0x1c3c29688eb0f1a) (w 0x1e4420a8433076e 0x103451086d6927f 0x14b236bc6e9127e 0x10c42a0840d00f2))) (q (q (w 0x6418086d70f4e 0x1b5419d83410f26 0x13142ad85530f16 0x134c3c88755125a) (w 0x9c1b246d58f3a 0x1e8453386d786d2 0x295c3c9492d8f2e 0xedc355840b0676)) (q (w 0x24fe05489da8d57 0x1b5c3c98a5d0f29 0x18743d349db8daa 0x1d5420a841b11c6) (w 0x270c4ed84c512ce 0x1aac2a980090f2e 0x131637987950daa 0x14a426882950375))))) (q (q (q (q (w 0x238e14c878c8c3b 0x131c36782a3055e 0x24b4275861d0a5a 0x10cc3d3870f017a) (w 0x104c2058a37082a 0x1aac00384d30eaa 0x16aa263c4c50daa 0x1ba4180861d8c92)) (q (w 0x131c18f833b0f26 0x13162ac879d098a 0x131452c85530f49 0xd9436b8312898b) (w 0x1e4c1b98796898f 0x13a43d08359098e 0x1e6c3c884c505fa 0xaac47144c58ab2))) (q (q (w 0xdf43cb46498546 0x19341e846ab8f42 0x46a326c7930602 0x199c35d46cf813e) (w 0x1b56175853b0c7a 0xf4a374c49b0905 0xbaa336c66d12a2 0x245c1fd46398c72)) (q (w 0x1344020836c91c7 0xc4e1898019067e 0x19741fd831f098d 0x2952328c6510d8e) (w 0x1bac399893f0196 0x19441e98095013e 0x1e2c3c887550626 0x1e744e1864d0836)))) (q (q (q (w 0x1bcc3cb87a514b2 0xbf41c9838f0f2a 0x1aac27384e90f4e 0x15642ad85530a4e) (w 0x1e443cd84c506fe 0xe4e29f859c8627 0x131a262c883099d 0x3741ff464d866e)) (q (w 0x18f631e82ea8ca3 0x128a363c6dd0b55 0x1b762418489030a 0x1982379c1cb0a15) (w 0x40c20946618ce2 0x245e53d85aa8eab 0x1962379c6f3099d 0x1a0c2234659910e))) (q (q (w 0x111e32a86710a0a 0xa2232ac09f0489 0xcfc2624671922e 0x1a0e04f878a898b) (w 0x221e2d5897707f9 0x1aaa48bc4990a0d 0x154c189879b0b9e 0xa3c0e681ba8627)) (q (w 0x24fe2528504925b 0x251a189c5590625 0xba44f8497784d6 0x119e0a3846693b7) (w 0x5ea10dc1450435 0xb9c1cc417b8282 0x153623d854c8733 0x11aa2a7c47b0a9d)))))) (q (q (q (q (q (w 0xb8c18a446b828e 0x8660a28218862b 0x6ea1cec2e70739 0x50c0de41bb8286) (w 0x7060a181c0837b 0xd0a0dfc143037d 0xb9c1cb434385ca 0xe6e173839a872f)) (q (w 0x5fa1cfc2e7073d 0x11ec2a5417f8282 0x85e0a282168a97 0xd1a10ac1450429) (w 0x11e427b434785ca 0xd16172834489ef 0x12c2259c4770965 0x11e427d44b188ee))) (q (q (w 0x13d623c84f489f7 0x34225ac4770969 0xb9c34a40d180a6 0x277e23d89f68d2b) (w 0xb5a4f8c1471429 0x51c23442d78286 0x15461db855088d3 0x226a496c1451259)) (q (w 0x11bc24f489b8b6a 0x14ee239853a893f 0xcc2199c2dd0665 0xb74197433185ba) (w 0x128623784a0865f 0x14f2251c46f0945 0x11cc29c453d88e6 0x81609e82048a73)))) (q (q (q (w 0x1382272c47109c9 0x4ec0d444e188e2 0xc2616d83088353 0x118a230c13f08c1) (w 0x110c5284463827e 0x183e3078a2e93ef 0x239250ac0530b81 0x1e0c4d74a218892)) (q (w 0xf1617183c4935f 0xc824f1c13b13c5 0x16f43b7432185ba 0x28be2218a6e8edf) (w 0x29521c0c2df0701 0x16cc4d34a378886 0x171e2e38004934f 0x122e4c5c90009))) (q (q (w 0x171400245c38b86 0x17162f58148800b 0x5222f5c5ed0291 0x17cc0a445ed8be2) (w 0x17c631b82ea8293 0x16aa175c63b05d5 0x1b2433a45ab8dc2 0x18de36486408be7)) (q (w 0x17da2edc6c90bb5 0x1b2c35b45f78d92 0x17ae36585ea8c77 0x170a2f8c6cb0be1) (w 0x1afc31c45c38d7e 0x1906351868a8c73 0x17b2002c6a30009 0x1a8c17545ed8d46))))) (q (q (q (q (w 0x171e33385c685d7 0x176231ec6670c79 0x189430545d98c4a 0x172631285c88c17) (w 0x620a0c1410031 0x51c00c414f829e 0x4de09b8018828f 0x620a1c1430031)) (q (w 0x53400c4145828a 0x18963b08018829b 0x62333c7710031 0x1dd400c46758e62) (w 0x1a8e3c080188d17 0x6235bc77d0031 0x1e1400c46bf8e1a 0x663bc80188d93))) (q (q (w 0x572005c00b02b9 0x540ae40118022 0x5763b1815c802b 0x118a230c2e108c1) (w 0x11b4230446385c2 0x118e236846288c3 0x11aa365c2e908cd 0xba44f8446b88ea)) (q (w 0x11a617484688dc3 0x51a2a8c47b0aa1 0x1d7c09b414785d2 0x189616c8624826f) (w 0x572333c7eb0ccd 0x1cec33a415d8fda 0x1a2e3f8868a8ceb 0x1ada351c7fd0d45)))) (q (q (q (w 0x1c5c35f46b78ff2 0x1b2640086c88d7f 0x23ba00cc7f50031 0x114c367470d8b66) (w 0x1c5e2d88a2e8d9f 0x1432398c3dd0c79 0x27440e98151096a 0x4400581448ebf)) (q (w 0x1d8e15482d08ec3 0x25ea3b8c99114d1 0xd742854775864e 0x1df604889588ef3) (w 0x6fa3c0c49d0cfd 0x1ec1df4785808a 0x227c31347ed801e 0x27c619a84c692f7))) (q (q (w 0x2562517c4f10b9d 0x265408e4959813e 0x474399499586c2 0xd9402183469483) (w 0x74c4e84a5186d6 0x1b1a52ac5050a1a 0x1e7c3d08a11144a 0x16840ea84f694b3)) (q (w 0x298e074829a94bb 0x299e04e80970b91 0xadc2e54a6f823e 0x29ee02081be94eb) (w 0x23aa53fc97b05a9 0x15c2540c29d14a6 0x1264541c2d51122 0x2c4d84a858a0a))))))))) (q (q (q (q (q (q (q (q (w 0x41a543c011002a 0x129451f4a898012 0x2a2e1ac85a2947f 0x1032197c039065d) (w 0x18c41684a8d86fe 0x249649283fc951f 0x16424bdc97b05a1 0x249615780d3124a)) (q (w 0x10c003899b06d5 0x131c549c3471523 0x2a5e1d885a0952b 0x14c421182b90499) (w 0x2a660e784fa849b 0xf4a54dc4cb09a2 0x940a04a9d812a 0x2a862978516953f))) (q (q (w 0x194a551c0cf0bcd 0x117c1e884bd144a 0x2a961c383270602 0x102452986d71361) (w 0x18b644f862c954f 0x19fa492c4231249 0x26c226ec4df09ba 0x251a26fc0fd01f2)) (q (w 0x190c1844aa98556 0x29742ce4aab8b92 0x1672556c54314bb 0xc7c2054aaf8a86) (w 0xcec54d4ab186fe 0x2ace11c85a29537 0xa6a55ac2390a99 0x168a55bc0cb03f2)))) (q (q (q (w 0x132a55ac59d156a 0x71c2724ab986ae 0x1e6c5434abb897a 0x105453685a2950f) (w 0x127e0c4849e94db 0x2af621d843d05f9 0x142c55fc1d10b45 0x2b0e2e586a09583)) (q (w 0x2ad4357c3b30d5d 0x2b1e4f78400958b 0x1382564c4d50b19 0x13862c685910392) (w 0x1412340c4990d01 0x89429d4acb8632 0x15ba29dc56b0ae2 0x1a2424fc56b093e))) (q (q (w 0x2b3e3608acd8be2 0x10be31c8665085d 0x18e627483390995 0xd361aa834d0979) (w 0x116a1aac5cb0d1d 0x1382332c2d11212 0x2b22270c63d0d3e 0x8bc2a6469f8a62)) (q (w 0xa8416181be9213 0x2b4604f811e9593 0x1332336c66d08b5 0xaa43b7451f8a3e) (w 0x1c3c216845a95a7 0x8ac10c4ad581ea 0x23da56bc2a1053a 0x3c414e4ad98636))))) (q (q (q (q (w 0xe6a56ec1b915b7 0xf5a56fc40f00f6 0x156c3c54ae1813a 0x2b9618083d095c7) (w 0x1fb2573c5670b21 0x2bae1cd8ae980fa 0x134426581b109f5 0x2bbe1358a7e95db)) (q (w 0x102a578c6310711 0x2bce1ac8adf95be 0x103a57ac4f11569 0x3c03d8af7868a) (w 0x22257cc3290736 0x1b606380c900da 0x3264518a0b05a1 0xbf257dc25b05a1))) (q (q (w 0x2a62219c4370866 0x2a6626584d106ba 0x12f257ec4ab11ed 0xdfc18f85170b0a) (w 0x1c3c075840d081e 0x13c42ce4aff885a 0xdfc18f85fe9603 0xf5a2ffc40d081e)) (q (w 0xd82581c38b012e 0xfac17e4b058602 0x96c16a43eb87da 0x2c2604f89be960f) (w 0x1682585c0ef0819 0x862586c545057e 0x2c3e14c829d00f2 0x17de2e285f70351)))) (q (q (q (w 0x2c4636d82790a2d 0x2a1c589c1910a19 0x153a58ac50509d6 0xb242d142398472) (w 0x126447b4b1789de 0x2c6e18f84009633 0x2c7616382c9150d 0x2b1c0d3838d0b91)) (q (w 0x105c536863f0f1a 0x1d4c3c787990832 0x2b1e25e84d30986 0x1c3a58fc2ab0edd) (w 0x2c8620a841d162e 0x2b92591c2a70b89 0x2c9636f8ae5870e 0x1682593c2790db5))) (q (q (w 0xd642054b2983aa 0x84414d4b2b86ba 0x2cbe07f829c965b 0x167a598c2b305a1) (w 0x13c41c94b3389e6 0x2cd61c7849105fa 0xf441fd831f1179 0x2b7a45ec957122a)) (q (w 0x2cde54d8a9905ee 0x2ce61ec89670f2d 0x131a01cc0391499 0x22e2526c365062e) (w 0x3445204b3b875a 0x2cfe19a8ade967b 0x7c01b80651555 0xf4c1e883fb07fa)))))) (q (q (q (q (q (w 0x32c26f8a409557 0xbfc1e8837f0826 0x6ea5a0c3650dae 0x19141984b43839e) (w 0x2d161a5833192e2 0x145c28e82210a79 0xf6c01b8b44968f 0x245445e83fb07fa)) (q (w 0x2a761f08a9c917b 0x2cfa556caad05f9 0x2abc17e4b3f85ee 0x2c243994aaf8922) (w 0xf1e1e389be9613 0x29fa5a2c3e112cd 0xde41984b4984b6 0x1cca5a5c3fd006e))) (q (q (w 0xf0c209811f09be 0xcec59b4b4d86fe 0xf6c5a583fa966f 0x1e8453489671322) (w 0xe1c52b878f0f32 0x96c29785809697 0x189c36682d50b1a 0x132c25584d3117a)) (q (w 0x1e3c3cc8791098e 0x22f625b8a570f26 0xd4c270858705a5 0xac0624b4f89fa) (w 0x32c59e4b519336 0x192414e8a870416 0x1e3415184c909d6 0x6c40fa46498556)))) (q (q (q (w 0xdac32484cd0a16 0x12b417e808716a2 0x15543c8857b0956 0x1e3419b879b0dc2) (w 0x9cc58a40878556 0x26b4043852f0b02 0xf6c5a785d70b1a 0x1b3454e845b0dd6)) (q (w 0x18c446189510cd6 0x198c32e8991122a 0x1e6445e831f07f6 0x1b8452b87930f1e) (w 0xe1c2ab878b0f36 0x1e9c2aa84b71696 0x6ec15f8a86810f 0x12b419f88f30b3e))) (q (q (w 0x23dc26584cd0ae6 0x1e4c5a5808709ce 0x12dc3cd86e114ae 0xc1c05083d6810f) (w 0xc9419689710b7e 0xf6c28e83fb0402 0x259c4a882791322 0x1e7c22f86db14d2)) (q (w 0x1e3c3cc8387010e 0x1e2c2aa879d0ea6 0x153c2c040878aae 0x2a6c22082bd162a) (w 0x104c03e829b0b36 0x26c456f81bb0202 0xbcc17a83190082 0x131c1b283690dae))))) (q (q (q (q (w 0x134426581cf0f22 0x10cc20742018676 0x295c1008792864b 0x1e543cd86e10aaa) (w 0x1e5c3d18b39010e 0x2d3455085808403 0x9e44a88b411692 0x1b5c2d588c30db6)) (q (w 0xd9418c8a570f26 0x295c3c98791098e 0x1ae45a344338f46 0xf6c24182eb0782) (w 0x12f426b845b09fe 0x1e64219831f14b2 0x12e422f85610f1e 0x29a451a86db04f2))) (q (q (w 0x1e7c3ce889f0cd2 0x1602219c7a10f46 0x2b7c52a8595160e 0xbcc17a84ab1596) (w 0x11063c884c706ca 0x52429b81fb0a31 0xe843d384d90c7a 0x121417e8aaf02c6)) (q (w 0x71c28284990956 0xcd425e84c309a6 0x1e442198441063e 0x1d4c3c787990f36) (w 0x12e422f8a570f26 0x29a451a86db04f2 0x1e7c3ce85ab0c62 0x21c3ca82010f46)))) (q (q (q (w 0x2ce42aa85570f16 0xc22043c7a30f2e 0x7ee1e983d1003e 0x1382100c3871555) (w 0x1342219c58d06a6 0x138619f84419106 0x139c56c86af07dd 0x153e1d98b3a8a6f)) (q (w 0x103c324c07b154d 0x116a335c33b1172 0x270c4b348999132 0x23ce17a843e917b) (w 0x26b624e81630909 0x912543c0cb0239 0x21c45e4a9b8a26 0x122c47b40878f2e))) (q (q (w 0x18f435d85388917 0x16a61ab85a88a73 0xea611383a90a71 0x163229cc33f06d1) (w 0x104a1d4c5930752 0x1412550c3950202 0x12ac52a4aa786b2 0xbcc3264aab85fa)) (q (w 0x2b6435782fc8c9b 0xbdc1f74b0789ce 0xc6c1f74b1585e6 0x1d7e1ac875e87df) (w 0x295210ac22b0429 0x1d7c2e74aa7954e 0x2ce610982a08ebf 0x1e5c04385531179))))))) (q (q (q (q (q (q (w 0x255c48a8200810f 0x812100c45b0cd2 0x7e428e48bd8c0e 0x28d401c84be9677) (w 0x1e6422f8a6914b2 0x1e8426a8a570f1e 0x36408e40398f3e 0x18fc53389be94b3)) (q (w 0x2952533c429084a 0xbfc19a84830932 0x2b325a4c36b06d2 0x13f43c78799112a) (w 0x2b3620a866a912b 0x1e5c043841b0f2a 0x2a325a5ca570f26 0xc243c683d115aa))) (q (q (w 0x25c40008a590c6e 0x1d4c3c7879914ce 0x1e542148425082a 0x295c3cb80870836) (w 0x29e42e9889f0cd2 0x19ac01c845711a2 0x109420a8a570f26 0x21c20d87950852)) (q (w 0x63d387a30f2e 0x295c3c98acd010d 0x19ae1c8840c8073 0x14c42ae86831129) (w 0x109423e85550f4a 0x1e9c3cb80870852 0x1032341c7a30002 0x161428b837f150e)))) (q (q (q (w 0x279c5a0831f097a 0x29a42e98a79146a 0x1a0c3ce845f11a2 0x21c20d8795082a) (w 0x1e7c52b87930f2e 0x1a0e3d187a71696 0x1b6c25c83c70db9 0x1a342aa879d08be)) (q (w 0x1a0c1ef89c30c7a 0x427e8b4b0f3e 0x10a4212878f0f32 0x1e9c3d18797010e) (w 0x69e0d384c28003 0x1fb41358aa90f19 0x4b409780d10dd6 0x146c04581f9024e))) (q (q (w 0x2b3c4ab86c307a6 0x11f42aa87a50a62 0x29dc27e878f0f32 0x103c19d840d06fe) (w 0x1e4c3ca841501d6 0x1e8c000873314ae 0x1094214842d0e1e 0x1e5c3d380870836)) (q (w 0x28d44f38afe878f 0xcec3cf845f14d2 0x10b438780eb081e 0x21c20d8795082a) (w 0x1a0e52b87930f2e 0x1a0c3ce8457078d 0x1e9c3d180010e66 0x1b5a000c797010e))))) (q (q (q (q (w 0xe5458543c7863e 0x1ccc04f8ae28d07 0xf4417f836b01a2 0x3ac52046c387a6) (w 0x1b0c1bf840d0196 0x1a0c46885d314f2 0x1c3c52b87930002 0x1e9c20d8795085a)) (q (w 0x115c04384150f2e 0x6ea000c0870f2e 0x29b426584cd067e 0x1e5a341c4e71642) (w 0x7ea361c08708ae 0x28e2375c9710c6e 0x14bc28b86b50c62 0x139c506845d0b46))) (q (q (w 0x21c20a86ab0d06 0x1e543d183870f2e 0x1a0e0008a570f26 0x1e644688a790dd5) (w 0x2bd2375ca570f1e 0x11f4375478d85ee 0xe1c0438419082e 0x1bae3cb87a30f2a)) (q (w 0x18fc563832d0b91 0xf4428e801f00ce 0x198451a89e707a6 0x117c4688a6914f2) (w 0x1a0c3cf86eb0f3a 0x43a9878f0f32 0x1e5c04384170832 0x115c3ca87a3070e)))) (q (q (q (w 0xe4033c0870f2e 0x47407c873288af 0x137a341c0cb167a 0x1b3c34187331392) (w 0x32c2ae878b0bd2 0x21c20a837f081a 0x137e0338a570f26 0x14340bdc18b02f5)) (q (w 0xe4417e84a7092e 0x2b4439980d100b2 0x1e6c3c88683081a 0x1e2c1b2833506d6) (w 0x1e5c2ae8a770bd2 0x1e4c0338087082a 0x115c3c8846b14ae 0xbfc36f83d08dd7))) (q (q (w 0x270a26fc4df0dd6 0x137e3cb84df0aaa 0x126427f85050f41 0xdac26982ff0906) (w 0x28d425c8683097a 0x234453486db0ba6 0x22e418f879f08be 0x21c20a840b081a)) (q (w 0x1e740338a570f26 0x17fa27fc7a309be 0x29a451a89e70c92 0x13fc22b879f08be) (w 0x19c0008087082a 0x137c3ce8a570f26 0x12bc47b40678f46 0x139c2d18b1d0626)))))) (q (q (q (q (q (w 0x1aac20e870f082a 0x21c00080670f2a 0xe4c2e743138f2e 0xd1a1c9c2fd09e2) (w 0x131c1c98a9105ee 0x28424e80308727 0x1aec1ea853b012a 0x18fc31e82ff0bb2)) (q (w 0x1e841c982f314a2 0x1b6c53c888f06fa 0x1e2c3ce87a511a2 0xc4c2ad85590aa6) (w 0x1e3c3cc879b0f22 0x160c20a8a570f26 0x106403385110002 0x1e5c0438795082e))) (q (q (w 0xbdc27b40318d86 0x24bc324840a8627 0x15640334393866a 0x1e4148821488af) (w 0x2c2210ac40d0a5a 0x26c4186836b01a2 0x192417e840f067a 0x1e2c10a838f072a)) (q (w 0xe4c3cd87910ab6 0x10542d08a570f26 0xe43c88467010e 0x115c018800100ce) (w 0x156c4a588a28063 0xc429f87a50a5e 0xdaa000c00100ce 0x154c4e14031861a)))) (q (q (q (w 0x63cb80670002 0xf4201cc38707a5 0x23ac14d4067870e 0x3460578126810f) (w 0x8561fd899307ad 0x26921c7c9190515 0x2b6452843938546 0x18fa22bc2f3062e)) (q (w 0x88426fc2050c16 0x14ee459857089ff 0xa2a2b8c5450b41 0xd7428245d98baa) (w 0x16f4000460b85fa 0xeb419440018f2e 0x1f41cd464985fa 0x16742be85048d07))) (q (q (w 0x74c2cf46ab89e2 0x118e23184828d87 0x132375c199097d 0x34c1fe435b86b6) (w 0x1d4e1ba87ae8e1f 0xdf43d947918f66 0x1f0c16287108f27 0x1ef23cac41b083a)) (q (w 0x106c58f479786fa 0x1e6e0d9829c8f33 0x1dba3cec0e50eb1 0x1ef23cfc2b9085a) (w 0xdd448247a18f26 0x1fb613587c08f4f 0xb4a44ac1b50541 0x39c3ce48a38552))))) (q (q (q (q (w 0x22ce0dc82a08f3b 0x241605283e10dd9 0x19961f4826b0cc9 0x246606a80d90b91) (w 0x16424a5c2671661 0x26c615982d1044a 0x270e15586c50c31 0xb4251cc35309c9)) (q (w 0x104a132c2a504ca 0x8ac1504a4181fe 0x443ac4a57853a 0x5ea52cc7b7002a) (w 0x29620bdc02503ca 0xb1414e4a598016 0x29b60da829c94cf 0x7aa53bc131017d))) (q (q (w 0x2940964a8783e2 0x5fc0f74a8d81f2 0xb40f74aa9945a 0x103c03d840a958f) (w 0x2b3e2d187c2959b 0x2b561d983ad0819 0x157a56cc05d06d5 0xf42233c4670a5a)) (q (w 0x2b624c9c4011326 0x3dc3ac4ae3805a 0xd641a14af581f6 0x7ba57fc4d1099a) (w 0x2c2602e8aa915c6 0xa6a52cc7b714b1 0xd5c2e84b0b8426 0x258a2e8c36906d6)))) (q (q (q (w 0x16f44684b1d8aaa 0x123418c84c6963f 0x2cc624d8a829643 0x5fa59ec49502fd) (w 0x5c40f44b41831e 0xa7403c82989697 0x2d3e0e8850a969b 0x4725a9c60303b5)) (q (w 0xbf25aac0cf089e 0x1d025abc92f0616 0x10325acc74b06fa 0x19f428b4b5b8922) (w 0x2d7e117821896bb 0x2d8603a80230289 0x20ea5b1c1f10a15 0x25743424a119422))) (q (q (w 0xb32342c1670912 0x1d40a2495d8456 0x2d9e26d858e96cb 0x27825b4c3771011) (w 0x6cc56b4b6b838a 0x2dbe0ba83c896db 0x2dc60a1814103dd 0x2dce17182e50c21)) (q (w 0x2d0e2688b430995 0x12225bac9d90981 0x5844f04b7785fe 0x7fc28d49e182d2) (w 0x2dee4f3851a96f3 0x7625bec1ff0485 0x166411c48b7916e 0x16660ea84fa8473)))))))) (q (q (q (q (q (q (q (w 0x4b25bfc9e70a39 0x103a5c0c0f900ee 0xa6a5c1c0eb0872 0xebc2074ac99592) (w 0x2d25c2c7550736 0xe6a5c3c007001e 0x59c4184b89875e 0x27b64f682869717)) (q (w 0x2e3652a831906d5 0xbd42188a9716b5 0x2a43b54a979496 0x1644e44b8f814a) (w 0x68c22f84be9723 0x2e56298882a9727 0x266a5cbc45f1045 0xc5c4cd4b998632))) (q (q (w 0x2e7607381289737 0x14125cfc45f0a31 0xd642684ba18956 0xddc3e44ba3899a) (w 0x2e9e1ba8834974b 0x256a300c60103b1 0x2e2c3d9495b82ce 0x2ea604f83d29717)) (q (w 0x215a5d5c2b90e39 0x33438c4bad86e6 0x1c9a5d7c7c90e7a 0x2ec63eb874b019a) (w 0x1cf25d9c4eb0999 0xa725dac74b06e6 0x16665d184cd0b32 0x6a60d485c70bf1)))) (q (q (q (w 0x212c008800b0d45 0x44005875c8bf3 0x5040f44bb78fa2 0x574008800b0286) (w 0x2eee02b812a9773 0x3e44ba4bbd8152 0x7a401f8a9e977f 0xe1c51b4a9f83d6)) (q (w 0x2f0e1ba87c89783 0x2b3a5dbc015176d 0xa72567c4150846 0x2d3454f4bc581f6) (w 0x2ee600a8bb8978f 0x6ac5e3cbc70539 0x2f2e1bb873c9793 0xe7620283af0739))) (q (q (w 0x1d1400580110ce9 0x1532202c745002a 0x2f362d1859f076e 0x4b25e5cbcb0e95) (w 0x53a5e7c0a501ee 0x15ba5e8c05100ae 0x1f420948999132 0x2f56118829897a7)) (q (w 0x2f5e0c8818d03d1 0x2c3a125c24b0531 0x29242a64bd98586 0x2ca6594859c9493) (w 0xf225edcbc30f99 0x211a5eec1ef035a 0xdd440c4bdf86fa 0x2f8e1ba881497c3))))) (q (q (q (q (w 0x13325f2c4f316c5 0x4b25f3c1ad09de 0x28ac14e4be980ae 0x8a45ea4beb8356) (w 0x152e524854a97ab 0x1cb2501c3751405 0x24a2396c41b083a 0x29263e680fb01ee)) (q (w 0x2fb640383731049 0x2fbe39583e90dc5 0x2fc641483e90ded 0x1c4a5d2cba50fad) (w 0x141a5f9c7cd083a 0x17ec1a24bf589ce 0x2f8c41b4bf78826 0x2fee5f0883a97f3))) (q (q (w 0x27fa5fec3750fd1 0x28da4ffca171406 0xdd44034a178836 0x2ffe1ba8816946f) (w 0x1cb438d842d1055 0x30061be88688e5b 0x3ec09480410539 0x301610c82a09807)) (q (w 0x2d860948b610535 0x1eba603c53f0b3d 0x225c01c4c098602 0x302e22f87b8912f) (w 0x13da5b0cc0316c1 0xdd437a4c0386ba 0x303e15f8298981b 0x134257fc1b515fd)))) (q (q (q (w 0x15642334c11836a 0x304e1ba87e088cf 0x28760078a1d17ed 0x20424e2c72d1389) (w 0x300c2d04c1586ea 0x305e11a8c038b3e 0x3066011802903d9 0x306e0f981f10809)) (q (w 0x14020d6c1ad1765 0x6442834c1d8b5e 0x308618086dc983f 0x2f5c0f680410381) (w 0x6360c8818d02a2 0x1712611c49b0a01 0x2acc5064c258c6e 0x12ac2874ab389ce))) (q (q (w 0x151415f859e8a1f 0x1b6c13c851c984f 0x8ec1c381f90b7a 0x154c2bd874d136a) (w 0xee42aa87470a1a 0x42c05e83f3087e 0x2af439f87090e82 0x1cec28684ab0922)) (q (w 0xd7415f85450e8a 0x8ee61384e7161a 0x9cc37285bd1689 0x16f44b34b45817a) (w 0xf64615c0bd1853 0x15145a28581185b 0x140c5a2c741082a 0x8ee5868c270476)))))) (q (q (q (q (q (w 0x14342ca81910b01 0x1cf2617c4ad0a0a 0x10546164c3186ea 0x1b72617cc2f0e82) (w 0x12b42864c338782 0xc744578b76986b 0x26d427882fd0d8e 0x1d1439d88f70a0a)) (q (w 0x150c05e87410b7a 0x644399858102ce 0x154c2568c351836 0x15543a385570e6a) (w 0x9842de897a8e67 0xfac37280bd0e82 0x16742d084f10546 0x155c39a87330aea))) (q (q (w 0x1cce61787450e76 0x14625bbc26114fd 0x1432593c9b5164e 0x1ccc2024c3583e6) (w 0x1d3211dc23b0e67 0x306c0dd4b27964e 0x13342658bf50092 0x1d1c0ff8b2709ce)) (q (w 0x155c37085550e6a 0x14bc25681530e8a 0x8ec39b853f0e9a 0x18ca593c0bd0b7a) (w 0x1b940ff85bd012a 0x154c12d82750e9a 0x1cd439b8b270b02 0x2f411d84ad0aae)))) (q (q (q (w 0x2d142d04b278e82 0x2fd62a285810462 0x26d460dc4e70b3d 0x9e4144851d0546) (w 0x1c3c331865d0baa 0x1cfc384838701a6 0x1cec20a8491157a 0x2dfa331c74d0e8a)) (q (w 0x16f41de8a6906fe 0x26d411b84f105fa 0x198c50685a10b3a 0x1d343a2873b088a) (w 0x1cd43a681ff0e82 0x2fd425585570aa6 0x10142a285550e8e 0x198e11d8737164e))) (q (q (w 0x30bc202470f8af2 0x1672387c70f168a 0x9843194b278a8a 0x1cd43a6809503fe) (w 0x2f42ab85530b7a 0x13c41f586e50e82 0x198c3878733164e 0x1d1439d823b0e6e)) (q (w 0x116c57886728477 0x198e193873e8c67 0x18ca387c32707fd 0x3d4206463387d2) (w 0x1cee5ae84828e67 0x12fa3a2c0bd0f31 0x106c39f47998346 0x2c9e023810895e3))))) (q (q (q (q (w 0x1b1a5a2c5bd16ed 0x852458c45f1162 0xf8c3764b5d870e 0x7542854b778f82) (w 0x2c40ba802e96ff 0xf8c37c4bf580ae 0xf8441c4c2f87be 0x1b9261bcc2f0e0a)) (q (w 0x19f428e4c3987d2 0x3f40a0467d8906 0xf8437a4c3b81f2 0x20cc1f086fe987b) (w 0x310602081e8987f 0x310e2ab83df0e9d 0x7b2620cc4103d9 0x2e320c7c193031e))) (q (q (w 0xd1c1b44b8d85e6 0xa82623c2f3188b 0x2bc107812d03ce 0x5045b987669893) (w 0xa740d98b649897 0x6d45274c4d8536 0x15262a482fc989f 0x314605280a90eb1)) (q (w 0x1b82235c2e908d5 0x11d423446e188ea 0x8e61db823888d3 0xd6a1cec07b0739) (w 0x11e427c403d807a 0x13e60168b3c86b7 0x16a258ec55d1639 0x2ac62845a985ca)))) (q (q (q (w 0x18662d98618967b 0x2412328c44f0ca1 0x543b04905815e 0x18862d686208ec3) (w 0xe25d4c4531751 0x113449b40398896 0x314622a811c926f 0x2b92472c44f11c9)) (q (w 0x114c5814ae5889a 0x252e2d6894a9607 0x2c7a568c45315a1 0xb8c5904b1f8892) (w 0x308e2da8c229643 0xca2629c5bd05a1 0xb7419843299282 0x2cd61738b348663))) (q (q (w 0x1742592c44d1649 0x4ec0d445d18766 0x2d5e1718b568353 0x287254bc2fb152d) (w 0x16d445a4a1d81f2 0x24ee2d6893a916b 0x9324f8c2f313e1 0x11c426e424d8b5a)) (q (w 0x19962db866489bb 0x8524c9c44b1325 0x16cc4d842158896 0x278609c89e09363) (w 0x29ba3c0c46f0f01 0x250457c4a6f88a6 0x315622a861c95f3 0xe22542c5b91509))))))) (q (q (q (q (q (q (w 0x110c1004c578b72 0x133402483428403 0x5743b04c598996 0x2a762228a9c8ec3) (w 0x1a7a033c44b00cd 0x16cc4e1469f8b6a 0x2db60078b6c9387 0x18b23bac44d0ee9)) (q (w 0x112c5ae462d8b66 0x2a962288aa48897 0x2692598c5bb1661 0x73c27b4b5d8552) (w 0x2426291890898b7 0x31760238407068d 0x4123e8c7d1176d 0x1032082c0070012))) (q (q (w 0x117c2424bb7882a 0x2a260038a8898bf 0x121a630c3750e31 0x11e428344878602) (w 0xc0442e4c6388ee 0x15740be4c659032 0x3940684c6782a6 0x31ae623899a98d3)) (q (w 0x1241b44c6d95b2 0x31c60228a9e98df 0x6ea639c0ab024d 0x31d626684cb0092) (w 0xc21aac3550941 0xc1c1c044a180b2 0x2bc0588b708703 0xcec5b7867498ef)))) (q (q (q (w 0x19d25b7c369067a 0x275263cc05b00aa 0x2e8c27d4c7b80b6 0x28745e844fb899a) (w 0x31f600a8b70943b 0x31fe0ba80b104b1 0x2c00880150d91 0xe440d4c81909e)) (q (w 0x130a642c8371907 0xcec36b4c87864e 0x322e279850a9913 0xa6a590cb2106c9) (w 0x1e1414d4c8d80e6 0x30c661887408f0b 0x168a647c4e70a15 0xe1c28b4c9189e6))) (q (q (w 0x12be257850c9927 0x3256279854b1665 0x51a64bc1b50999 0x11d40058011002a) (w 0x3266103876088eb 0x219a64dc0150281 0x209a64ec86b0a62 0x17da64fc7290846)) (q (w 0x17b43114ca1838a 0x328e29887c08c47 0x293652682e306c9 0xa6a652c1e306d1) (w 0x2bb25e9c10117a6 0x2bb617482e505de 0x103a653c05b04f5 0xd043aa4ca981ea))))) (q (q (q (q (w 0xa741608c988eab 0x55c60b4cab8542 0x32b61f18038982f 0x300c5e683130a99) (w 0x32be10782988627 0x2f32658c9e70a31 0x1332659c31303a6 0x104a65ac4fb03a6)) (q (w 0xdfc5db4cb7863e 0x16b43688620976f 0x116c47f86208da3 0x32e60808a9e91ff) (w 0x259a65dc3010e79 0x7fc1224cbd87be 0x32fe15f829a848b 0x330605780b10c35))) (q (q (w 0x54008800b0031 0x6ac5a64cc39086 0x540058142998b 0x440058766998f) (w 0x1eba664c80d002a 0x239a665c80f02ce 0x33438d4ccd8c06 0x68c5ba88e6999f)) (q (w 0x12f44ec81dc96eb 0x1ea43e9845f02ce 0x14124eccb750fb2 0x289a668c47708f2) (w 0xc9c40d4a278346 0x3746674cd39012 0x15fe2bf859e999f 0x33563d481a30f75)))) (q (q (q (w 0x1f3437785b70c65 0x10743b54633817a 0x24a266bc6bf1252 0x336600880150016) (w 0x336e04f80930dd9 0x17e266cc82f19b1 0x59c46945f9802a 0x1bbc3e987370122)) (q (w 0x134c18f84c099bb 0x33860b3860099bf 0x338e3e0816710b5 0x265618084551329) (w 0x5220fec1fd0491 0x8962398183044a 0x33964908545132d 0x21525bcc38716f1))) (q (q (w 0x77447387bb02ce 0x16ec2dc886899cf 0x33ae1318a7e99d3 0x7b21c7c38f07fd) (w 0x18c430c4ced82de 0x230c47246d38da6 0x33c6212863c99df 0x29d2679c26b18a5)) (q (w 0x2d840934a758566 0x33d60cc84c096c3 0x33de21484250c7d 0x33c267cc34109a1) (w 0x66c2e54cf18852 0x3944ba4cfb83b6 0x33fe1bf851699fb 0x7aa680ca25097d)))))) (q (q (q (q (q (w 0xcec5664d0380aa 0x16c0ba81ec9a0b 0x342648c811c9a0f 0x27b206cc0d90b7d) (w 0x16aa4f6c2ab0b66 0x11244bd45d98bb2 0x13a419b84ce8893 0x13a419c84ce9a17)) (q (w 0x244e489858e8673 0x34364fb831f13d5 0x482687c05d13f5 0x142a090c28b123a) (w 0x16e46754d118b36 0x2d762de8b5c99d7 0x14f25a0c0251681 0x12b42c043a7874e))) (q (q (w 0x8ac50f4d1384ea 0x3456255850c943f 0x314268bc1ff0ce1 0x11045a145e98bd2) (w 0x128c24244418676 0x35606a80d88947 0xe9c28e40d98b8a 0x1af423083a78a32)) (q (w 0x17ce2e285cb0be6 0x76268cc4910b41 0x15042d04d1b8336 0x34760d1869c8a83) (w 0x133a224c5bd0891 0xa1a68fc1cb03a6 0x8c42cf4d218346 0x117c28e4d23846a)))) (q (q (q (w 0x9fc51c84be9a4b 0x349e0c988f69473 0xd9a272cac309c9 0x13cc49f4367863e) (w 0x29a451a84c29587 0x1a3c2514d2988be 0x16cc4504d2b8b96 0x98c3884d2d8556)) (q (w 0x34c61ef8bfe9a5f 0x20a24f4c38713d1 0x76a699c8710836 0x230c56848c5918a) (w 0x2b6e0d98ada9a6b 0x21aa69bc0370661 0x34c422d4d3986fa 0x23c647888689a63))) (q (q (w 0x38e2e185dd01c5 0x177616d82df07ad 0x34ee1ed837b0c7d 0x31269ec25f05a9) (w 0x27c08c4d3f87b2 0xaee31182ba9a83 0x1642311c0551459 0xae438c45918836)) (q (w 0xa744ae82a09a87 0x81c166495d836a 0x351e02d81ee9a8b 0x2f8269acd350ce5) (w 0x34c46a4cc61085a 0x1ee425287bc9a97 0x2276067889c9a9b 0x28da6a7ca751a75))))) (q (q (q (q (w 0x1bb26a8c45b0836 0x1b923f6c6a70fda 0x2eca6a9ccdb012a 0x4466341b18362) (w 0xf0c1fe4cc782ba 0x13c42d14d558cc2 0x5226abcabd05fa 0xb4c1348267056a)) (q (w 0x2a8c3924d5985aa 0x357617f80669ab7 0x259c4688d5514bd 0x227620e889c9aab) (w 0x2b425aac5d316a9 0x1e1414c4d5f92a6 0x17e642585f88f0b 0x31826b0c4ad0a09))) (q (q (w 0x133a698cd31083a 0x2bc43a84d638682 0x3596551882495e3 0x18fa6b3c7270e96) (w 0x172a6b4c42b084e 0x17246b442b18562 0x355606e8d549ad7 0x18fa58fc5d3163d)) (q (w 0x185c1364d6d87b6 0x185e1648c9084db 0x3246239846f0ad5 0x99c13482a70291) (w 0x105c16a89a50c7a 0x98c4bd4d6f86a2 0x1ec24bdc74f0e6a 0x35c31a4d71813e)))) (q (q (q (w 0x34ee2e58d3a9ae7 0x29a44c8834b07fd 0x29d467b4d758832 0x35e611787609aef) (w 0x2fa6bdc0dd0f51 0x23d44314085810a 0x34de1a58d3691eb 0x2392254c4a90a19)) (q (w 0x3b44944b1f963e 0x16ec4d24d7d81e2 0x121e0b384869aff 0x1caa6c0c3010911) (w 0x273c3d74d2f9a5e 0x29641318c80939f 0x2c00a86be9b07 0xb1c3e84d858022))) (q (q (w 0x10e42d14d878592 0x362e0d18c869b13 0x4400580150d6d 0x33ee67d863e9b1b) (w 0x363e20c84170c7d 0x1d226c8cb5d0e11 0x106c41148e991d2 0x7446454d9390ca)) (q (w 0x37c07085c69917 0x10461bf84108b8f 0x5a431ac3830c69 0x22c41e8832b0646) (w 0xc041ef8b051606 0x1b6c4a886c71216 0x2c0e11585a28647 0x100249bc41d126d)))))))))) (q (q (q (q (q (w 0x365606d832d865a 0x64c6cbc1cb198d 0x204457288549b33 0x367656887369b37) (w 0x367e3ed81a310c5 0x36865f08a6b18c1 0x368e3eb81a310bd 0x36963ee88e50ea1)) (q (w 0x369e17283410295 0x1daa5c9cb930e45 0x36a600a80110016 0x215a6c6c8471b19) (w 0xfa440b4dab8602 0x36a26d6c3750dea 0xfa43ed4da9903e 0x36b66d6845a9b5f))) (q (q (w 0xfa638383e910e1 0x1bba6d8c9c512cd 0x2ebc49a4daf9b5e 0x106c5f04db38dea) (w 0x106c1f44db588b6 0xf843834db79b5a 0x36de6db8db49b73 0x1bf26ddc11d0e7d)) (q (w 0xcec5a14dbd87c2 0x2eb65d6880e9b7f 0x1a0a63ac4e718e9 0x10e4399829b152e) (w 0x2fc46a8468381ea 0x20aa5f8cdb71056 0x3744154d519b4a 0x24ec4334da58fba)))) (q (q (q (w 0x68c4324db790d6 0x21d44344dc18fba 0x37166db88689b87 0x326a6e3c1b909a1) (w 0x326e008815d0016 0x37262e782f51569 0x86a361c6c31805 0x2fcc3e54dcb845e)) (q (w 0x373653c803897e7 0x2e7a6e7c02d02f9 0x3746433885f193a 0x20425d8cbb10239) (w 0x117c2ff4dd386e6 0x33439487251bab 0x1c9a6ebc0cb137a 0x10b434f4d659aca))) (q (q (w 0x37660a184d08d3f 0x2fba390c7211b09 0x25ba1f4c3e9085a 0xf843714bef81ce) (w 0x36160298a028dc7 0x31726edc0f901a1 0x17463c4c5d86ae 0x33060558cc098f3)) (q (w 0x354a112c1390449 0xb146c34d53847a 0x305e1188c169b0f 0x27c2227c44f1b29) (w 0xbbc32649f185de 0x1d603a8c8c85df 0xd52228c4511609 0x55c64a435588de))))) (q (q (q (q (w 0x17de09d85f68c9b 0x3122582c13b1941 0x114c4ac4c4981ee 0x139623884e488a7) (w 0x2272192ca4b0649 0x11544df489d8886 0x225e221889688ab 0x1872341c2c50d05)) (q (w 0x11146a5461d889a 0x256663c8b6e888b 0x2d225b7c5bb1ab1 0x110c5514b4993f6) (w 0x16462d885908887 0x27f2226c44d0e1d 0x10c5c2470f8b72 0x2c405781429547))) (q (q (w 0x21a46e88856991b 0xebc17b8af6992b 0x1fea57bcbf70736 0x2092650c2db00ce) (w 0x2f043514d4b9846 0x3ec065898319ae 0x10fc17985ce9783 0x56c2d1859f076e)) (q (w 0x1ca45c987249ab3 0x296e52d85a09727 0x12442d0878d0a91 0x57c12c4d9582b6) (w 0x377647388629ba3 0x2a8a6efc4d51065 0x24c44734aa3801e 0x32ee65d87469bc3)))) (q (q (q (w 0x96228ac5150985 0x2342633c22b18ce 0x27143684dcd9b9a 0x378e41c88371076) (w 0xf5401c83011041 0x379e26a8c229bcb 0x20826f4c1d509f5 0x5126f5c72301a6)) (q (w 0xf7c3e64ded841e 0x6d45768bc69bdf 0x22f600288bc95db 0x219442e8c651161) (w 0x15429c4df190de 0x1f3453587129be7 0xf7c41d4a6b8fba 0x11fe23f86009beb))) (w 0x30726fbcca5099d 0x3341444c1d89ba 0x20846a588289bf3 0x1a97)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(24,113812943519879),(28,1540294300586934294),(30,13624508557),(51,1540294300586934342),(54,65289816507438526505386137),(58,103366643605651),(66,6789217058629136621718),(67,73449401725068866288173190),(94,95),(100,792358097817877920942008238136),(104,824246703410593939),(106,117570471193471488694116358),(108,16616688732437931716369072554770653190),(113,1825580289944514897476308764278790),(130,837756402579759239),(140,2066283061724846440470),(144,28411970635968100591419414),(145,1058466323049865370),(155,80273610948643),(160,873790146729820294),(161,873792345753075846),(162,873796743799586950),(163,124804368777350),(164,14905419600110310195234),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(174,107214464712872),(189,100067437764751),(190,1035923583082487942),(191,1035927981128999046),(198,1053944579802652841),(199,128104850071694),(202,623996742093032377855052742828),(211,13355924648406880313355),(212,163425616307353245215308726278),(214,1085496717980590253),(216,1085496717980688557),(221,837765199746654346),(222,1053944579064430763),(223,1053937981860438154),(224,1053944578930204810),(253,103375185313605698009579598),(254,11437247068317056942099),(256,21269980662232161768513683247686238242),(258,11289668611578937106450),(266,3394610782213591580694),(267,1089973376620331187),(268,1089971177462849682),(269,1089973376486105234),(274,1819518574713471015),(284,134706416558269),(285,9335174030106943537182),(290,11437499272096421175318),(293,846779546699489450),(294,563016481593057309),(295,576491542320398358),(306,1441222253462593561),(310,118479157797546218477649944),(316,3449203),(317,932341341542793351),(344,123616354679154344234074141),(349,2515266397298923014271456770277404),(363,1053944579265749130),(373,1805998431794724930),(375,129208052998349),(388,1468229558850871302),(393,626472622208523650349258932396),(394,126457663250566),(400,247615514018881117781284241414),(401,11693362450279403745740664519536766303982389051423),(402,8412701696994047139994),(404,8634067138824709456076),(406,104576031423285595711160331),(407,12175256455500821782571),(408,32040223946947669793529866),(409,12175328519691929477130),(412,1085496717511073962),(417,981897982156300426),(418,1053955576194228362),(419,1053962173263995018),(422,1630361895557636173),(423,932333094467477639),(426,36271648864090106494255138),(429,1135037413930541228),(435,113812742193227),(448,255045874595959964329004253194),(452,175930451370009),(455,232760536037143348928926007322),(457,12684623966),(459,133055538430163),(460,119860996235410),(461,133055135768722),(462,133055739748507),(463,133055538421906),(467,921139219441970303187357696050),(468,517250467903357363642553964616033355006018),(479,8633918497494601515146),(482,69520577260741613749321862),(483,13892640843),(484,8633913992245169733770),(485,8080624275417260540046),(487,1117021357562339383),(500,76171476923427309207920729),(501,9187505488733100589209),(503,136355079987412),(514,810742502202261534),(520,990912328102002771),(535,307039356319764441765379588124),(537,63140926257732844179407102635525439554),(544,8670987648569691291822),(545,576514084724531229),(546,106394770402106484743733345),(547,12655551931824233791558),(548,53330340937759),(549,4243165518151660650518),(550,12765628834750780792858),(551,12765628834200420605963),(552,183625354698826),(553,30790016974879),(554,70374046031894),(555,9335137988668561154249),(560,194620672491619),(561,108211921663782136115421254),(563,614092012926716686327011000498),(564,1859767),(565,16242262243),(570,124806650757288),(575,38689500507848806349791274),(579,13208337187767436369967),(581,1139543212648358115),(584,9335079443522806939842),(591,931039717589282765553613455448),(592,113812943659143),(593,891425031574052344718489354278),(596,132506654736553),(599,132504641470633),(600,1117024664621465800),(601,1117024664621465768),(602,1117020816129196200),(604,3449191),(610,129758144356491),(611,1035941727306318018),(622,309519165997517728723721584674),(623,2028448957263792790415060853219346),(624,129207784562827),(625,2515288693821595256373964144181282),(626,307042983687456028022492430370),(630,1139539913509298381),(634,1135039063399416012),(635,1080994218401956012),(636,109413622153383),(637,9298240006267967209642),(639,2373289537025348929932689613938706),(647,1121528814205739184),(650,109412029908191688335450154),(655,1103515515208163498),(667,1139547061341741273),(668,129206508961931),(669,4722911475605470642232),(670,13724936103172250435636),(672,1139544311153205436),(676,76473598022154291630325941),(677,9150688575525389566132),(678,1117027414004367540),(679,1058466323519676623),(680,136355885326525),(696,1139547609687883957),(703,9335174027362258354361),(712,14020088509750865256508),(716,76171182131347188388020378),(724,1026942225639629000),(725,28992077918),(735,14351864145614343323654),(736,120410415939723),(737,14647012050793696149510),(738,14315123789751604543522),(739,122407096840672632358789126),(740,15089733908562725388294),(741,15089887040847405711394),(742,131953543487656),(743,9150670557827942875336),(744,8412710712440109154446),(745,3514655),(746,3547451),(747,2596457946921700691196017059119164),(748,4722789854223926640666),(749,3186967),(750,188022797131798),(751,3383583),(755,70375052664858),(756,576512434651783194),(757,14499591230488700059682),(758,14794739135668052885538),(759,1058448728514674830),(760,1769969634775760962),(761,4125806661722910743014263376384913609589063714),(762,990912325216264334),(763,247605539200129040543652315146),(764,1089970077414260850),(765,120410617782426),(766,13872528070710124806169),(767,7505387898412236316570225952514146),(768,576512432504389670),(769,3547439),(770,3186995),(773,72846340947973834312057026),(774,1914089222441615402),(775,8486322025257252348046),(776,932356186829086879),(777,9298275992726473170974),(778,3547447),(779,1139543211641249949),(780,21475860539),(781,684627416971264024),(782,576510785384693830),(784,14020088512500852293692),(785,932341341543014539),(786,80273610948675),(790,8389378107),(792,3547457),(793,837753101695549498),(794,2332724717515814134167941261901830),(795,3187015),(796,1085496717980950733),(797,3219829),(798,1824012830304206914),(799,1837523629186318402),(800,3285353),(802,3187019),(804,4746648414411405742712282722926786),(805,3514703),(806,9335169527061702738093),(808,12765561280205473407007),(810,1396146674501828639),(812,2842945),(813,2842911),(816,3514715),(817,8043492043707663343646),(818,4464548966684787441689),(819,80273610948709),(821,990912328840200339),(822,38689205319407381657567254),(823,3514721),(824,4722789854223926706202),(826,711649014735487006),(829,1094477526070542490),(830,34760454700612563551961138),(831,247613398103490327562007412770),(832,16174129257),(833,1139543761330069661),(834,463924642386993199),(837,1035908187906162790),(840,139104060407869),(842,134706416476306),(846,1360143716006092842),(847,940872213253382008009491488797),(849,1089951383434608754),(851,136349642858551),(852,3481969),(853,9335174030110165246157),(854,175930451402781),(855,139104060383445),(856,35063092006408789468790858),(859,1080944184179867760),(863,702641815480746012),(865,9335151511563211866289),(866,1445688469694529562),(867,28455207006),(868,1116972981198831736),(869,15705358563),(871,157233854013466),(872,4612231017210527318076),(873,25569501243),(874,307044495029306091031446962228),(875,13893189767),(876,4722929496601989464156),(877,28186771550),(878,891425031574052344718624047174),(879,23019389022),(880,2040035),(881,702645111263797276),(884,13208413754460270772294),(885,1630397080600928354),(889,1085497268340605101),(902,175930249535544),(903,21475827767),(907,68725987041368),(912,810742502202245148),(918,1135026963334570077),(920,14942407690241203339330),(921,990912328639144093),(925,35063091988392191936053318),(930,563003285842886715),(937,113261912268854),(938,1058466323049701515),(940,819735405792378934),(942,837749804301860922),(943,623996742093032377857938645192),(944,1026919683100868776),(945,1441222253462618141),(947,927821796849270862),(949,981864992377716826),(951,436900847076180028),(952,23287824478),(954,4722848418613416312911),(956,132505983885488),(958,3468240117676453912601),(960,2454431560583041301546289728946210),(962,8633923006042299809964),(964,1135006073687965820),(966,9335169527061703000269),(968,13825916982),(969,12214738998),(970,57128644878783260614418486),(971,131953609941046),(972,13355929156955920621615),(973,846779546028163211),(974,6715331001493094449206),(975,563003286044213277),(976,16107618358),(979,6715330993792620085294),(1000,837768498281513018),(1014,136351656902713),(1065,788217906391629963),(1081,13429788191944845393964),(1082,1117005965339533409),(1083,136355549659256),(1084,196819561537603),(1085,196819561537571),(1086,3383655),(1087,2629919),(1088,576493741612089370),(1089,113813010866315),(1090,1117019159009239136),(1091,4722789871818260496410),(1092,1117024659184681049),(1093,708176663915671796788658708502),(1094,576512433108279318),(1095,3449209),(1096,3088705),(1097,837722313356206107),(1098,1058448728716075162),(1099,38689869415704834284912662),(1100,316949224343182218854402818104),(1101,13872496542763753201752),(1102,38689205305894379926560790),(1103,27717009502),(1104,70372771094570),(1105,175930450862109),(1106,23690477662),(1107,3383611),(1108,131951999328286),(1109,3039553),(1110,576527280542253112),(1111,3481959),(1112,38689869460746878073749542),(1113,1058448728715903115),(1114,4464634545523806421080),(1115,176474770718758),(1116,1058466873409683663),(1117,15839617219),(1118,1338782651207984607975840436797446),(1119,113813010735243),(1120,120960977592459),(1121,3547423),(1122,1360189902138351663),(1123,16644964472),(1124,131956025860186),(1125,113812742398087),(1126,1094478076094898346),(1127,8855419025868775497821),(1128,28723642462),(1129,423364206046470166),(1130,113808983547975),(1131,1080949679992578107),(1132,13892698183),(1133,131953878376506),(1134,16107651130),(1135,166033168457775),(1136,129207314800838),(1137,316941969976585272188461531210),(1138,157236270161951),(1139,166033436925999),(1140,11142887365099633491998),(1141,8965991420966902775942),(1142,1396182408629731366),(1143,1441222257891827768),(1144,1116989472665108589),(1145,995415378108162204),(1146,9150639005139001606187),(1147,139104396075240),(1148,7490080713748104462364),(1149,1139543212648317130),(1150,576512433376714774),(1151,2596457950851484390714305753579580),(1152,1139513522008596634),(1153,932341340871843994),(1154,5866744739803985289270),(1155,76168193357941247314985006),(1156,136355885252787),(1157,3481935),(1158,10604257310),(1159,10201604120),(1160,3449143),(1161,576529479565672508),(1162,3383643),(1163,132506990280809),(1164,123615100291544634567647238),(1165,3416379),(1166,2580767),(1167,12483305530),(1168,2064513),(1169,14630789210),(1170,316950433268988321034756644893),(1171,1134987379708313724),(1172,80273610948704),(1173,6862904954082770862138),(1174,851278747542053002),(1175,1139531116141191322),(1176,3481903),(1177,28521652262),(1178,157232243359769),(1179,104576031436796394391986205),(1180,828762947891413043),(1181,4612231017210527285304),(1182,716158662750707862),(1183,136905372827879),(1184,14765744323),(1185,3383607),(1186,101716705263788),(1187,544999332492312632),(1188,2629943),(1189,175930250043445),(1190,199018786103370),(1191,16980418780),(1192,3449175),(1193,2810143),(1194,3468384241109591867414),(1195,3383639),(1196,542280305981174667835241283614),(1197,576517383460937775),(1198,76170997447705630625464474),(1199,76472970792326687528386754),(1200,1116992769656299574),(1201,136351656386614),(1202,3416445),(1203,576514084926357592),(1204,136351656443961),(1205,2434136757675242939008448914014232),(1206,932341340804694166),(1207,932333094467485835),(1208,1747451636638908482),(1209,16980418748),(1210,720663361889706131),(1211,544999332492312601),(1212,846779546229497995),(1213,74960116142588955286011934),(1214,986391133402873998),(1215,563003285842837578),(1216,6899852479376994861102),(1217,842260551895662682),(1218,1058448728581857446),(1219,788217356300238987),(1220,842269348257251467),(1221,990912328639144095),(1222,1062978718233223343),(1223,1094504467595583658),(1224,3416411),(1225,3357703783267290365978),(1226,463914197294768154),(1227,2031745),(1228,113812742463627),(1229,126457260597382),(1230,1040432130981970062),(1231,1035947768780996691),(1232,1089997568291422291),(1233,138548934582331),(1234,8590704700),(1235,8389378077),(1236,1035930179346415677),(1237,1089973374874959933),(1238,13208413748962376736809),(1239,614054529363309102598229131288),(1240,1711543788650594357),(1241,8633787858466026315806),(1242,8929278060856559296542),(1243,1053905541636317280),(1244,981870487116439579),(1245,932347939015483531),(1246,8486340030308973068315),(1247,70375052664854),(1248,132505715417264),(1249,68723436503066),(1250,138553096110173),(1251,1695939),(1252,127007485706375),(1253,8486484158686758821927),(1254,113810661818503),(1255,1117005969499996217),(1256,1135037413930401964),(1257,623996742093032377854448730280),(1258,113809588076679),(1259,102816753819802),(1260,599232499111760404161665515567),(1261,16242229475),(1262,986391685037965471),(1263,1117027414004408500),(1264,2089335797133173826439968242941962),(1265,2170465435547780508135207559380998),(1266,2580783),(1267,3416435),(1268,13651153631026661253170),(1269,113813010899103),(1270,68723436568618),(1271,7505387856700126030729720984199195),(1272,126458535731405),(1273,932333094467453063),(1274,129207784136843),(1275,12765709902292852490266),(1276,1058466322848465038),(1277,129207314800782),(1278,175930451370039),(1279,1966286),(1280,129207784038539),(1281,16107815009),(1282,1139543212648317098),(1283,13873055053439984148568),(1284,9335115470669551730844),(1285,139102985822269),(1286,1139544862318485724),(1287,8053850166),(1288,109417084343102678267330634),(1289,136352528539703),(1290,120410416078987),(1291,38690238350585758518755354),(1292,13355960682153647882282),(1293,34760565381055563587575855),(1294,4746626127258535737865814980944015),(1295,139102986346675),(1296,1288082825849298975),(1297,990912328639144083),(1298,3481963),(1299,32644945066126123295170586),(1300,139104060407989),(1301,103915594293390),(1302,96218677321870),(1303,76473708761179824573751496),(1304,136905372786864),(1305,11585073225236054728730),(1306,3416427),(1307,119860592648282),(1308,60487216347533177735584826015986638892),(1309,132506990731465),(1310,716158112994885782),(1311,76171514199766513923948765),(1312,986403780672577695),(1313,986391134678106271),(1314,1630433364417462346),(1315,133057014022241),(1316,716157561896435770),(1317,14698438810),(1318,126458401513674),(1319,134702725243050),(1320,1053962173465329862),(1321,13892804747),(1322,1135039612953886924),(1323,102816485294234),(1324,819754099772031030),(1325,76473560948480370761515096),(1326,9335151511563212128460),(1327,576512431430516758),(1328,1035925232752582790),(1329,846779546229530781),(1330,14056995498251604688984),(1331,1139513521471725722),(1332,27918336094),(1333,76169189527148974882619450),(1334,1058449279075868826),(1335,15090724718074006855690),(1336,932332544376094859),(1337,932356186828955787),(1338,15089999657227509891106),(1339,6789113473638415384724),(1340,3514711),(1341,1053937981860438159),(1342,4722789853673566847002),(1343,8590704696),(1344,601701428162043350806368174214),(1345,576527279736946744),(1346,1085497260689260600),(1347,1085463729074946190),(1348,981886983818403975),(1349,1139531665762771132),(1350,986375739837407374),(1351,238052857839672),(1352,1035941727373426827),(1353,70730646931628245026169032),(1354,70730646931628245026144450),(1355,1139531116543705242),(1356,9298240006267967611082),(1357,93696068076206599713513494),(1358,1540284404378034201),(1359,7158129430352400441490),(1360,1094495119531794579),(1361,8929210522808490254475),(1362,34760602292582301121052751),(1363,1135039612953886923),(1364,8486322025257252274310),(1365,623997044324487280414646960322),(1366,5132066196407620016681475903127746),(1367,626472924218563573681246240962),(1368,120960976576587),(1369,1139543212648267957),(1370,9335169527061367455956),(1371,103366642786331),(1372,1062978719844114637),(1373,7383693401798483610300883088785451),(1374,9335079443521531822237),(1375,1139540462862213293),(1376,1139543212715376813),(1377,1139547611097522349),(1378,9335169527061367455961),(1379,896312544523829383),(1380,76473192009122789901680778),(1381,132506990485703),(1382,120960977551507),(1383,71333560152741101678542877),(1384,19193585695),(1385,3579091739248066781213),(1386,120411087610010),(1387,8929066404872709161106),(1388,113812742463647),(1389,846779546028187787),(1390,1058449279075721355),(1391,1089992070801293514),(1392,12617996329866980745223),(1393,932341341341606023),(1394,12618090917005437370447),(1395,940873120095347681622732800057),(1396,1053958323832209555),(1397,8929278090550621724846),(1398,76171182131326297667141807),(1399,70376865120281),(1400,9298140884736309698590),(1401,8929291605748087423181),(1402,6899902026121131114550),(1403,73148646149313139567640714),(1404,73148646153823889913397452),(1405,175934276632636),(1406,1139547611097555145),(1407,71032730812578761746538634),(1408,1139544862318362829),(1409,1139540462862246067),(1410,247606446115881703097323814922),(1411,76473450479740094625972418),(1412,8486434619096563007647),(1413,1094478076094660755),(1414,1139547609687875765),(1415,8929070911221921120426),(1416,4722888963654916227154),(1417,132506721919145),(1418,16644776141),(1419,1139539913106366621),(1420,139104396075113),(1421,12766061181414520012826),(1422,15502876726),(1423,53332421337119),(1424,15638061258),(1425,117269494126185788209430562),(1426,4722884453457749278799),(1427,8043694749126906568850),(1428,139104597278893),(1429,130306826453197),(1430,1094478076094898330),(1431,986391685037899935),(1432,544997684231733304),(1433,1139544862318100653),(1434,626472924476876542457144828104),(1435,76171255940846431783051471),(1436,1094477525197996179),(1437,1666430276136091730),(1438,716156463526002742),(1439,1089992070801252557),(1440,1049465169229701263),(1441,8670987639222433071242),(1442,53332622630937),(1443,921139219441970303187357958226),(1444,886441239347285044121161228386),(1445,1040428282691272873),(1446,103366643761299),(1447,132506990387373),(1448,69521204522110359302250644),(1449,29058523178),(1450,235851351318557),(1451,626467483757186866425871523994),(1452,16107421726),(1453,76472970792326687394119834),(1454,53332622663709),(1455,1103514961828012178),(1456,7158183480144327598234),(1457,132506990272685),(1458,873796744135131270),(1459,114852675792886373519163437),(1460,13825351776),(1461,16616688737389691836617105506075492358),(1462,8929066404873044705419),(1463,122113314242282404788322333),(1464,7158124910807975280774),(1465,113812541137055),(1466,486447588594638895),(1467,1116992773347287094),(1468,13651113095329869160503),(1469,1878064824006098994),(1470,11437499272096421175334),(1471,132503836164269),(1472,986404327542382734),(1473,1139531115805270173),(1474,73148092670419289255329931),(1475,100065759912075),(1476,133055739748498),(1477,1035927976296177703),(1478,9298244509316563935374),(1479,8043496572600890507354),(1480,127007485845639),(1481,7342831510231565469872588713222172),(1482,9298140864396686942298),(1483,8634058074443668545626),(1484,128108541304966),(1485,126458401448070),(1486,720663362090942603),(1487,13651113095330943262770),(1488,136905372827849),(1489,129207784546474),(1490,131955221282874),(1491,16107044943),(1492,1540279456575709215),(1493,85770296361021),(1494,1080990368231374945),(1495,7600896314770914394139),(1496,708174244883314844923283095583),(1497,1085496717980573866),(1498,1080977170870575134),(1499,120406858768467),(1500,8412526042313250930856),(1501,788217906391597191),(1502,788217906391621767),(1503,986376289995923603),(1504,329429556435557879559264482174507420491864),(1505,113262180704314),(1506,846779545692659851),(1507,7158183480145401471146),(1508,7158183480145401471149),(1509,131955221053470),(1510,9335169527061367193780),(1511,842260551761551502),(1512,7158151948349799022735),(1513,986399381686542483),(1514,102816753819818),(1515,101716571013289),(1516,76473487157030168680571050),(1517,13825949754),(1518,6862977020473640075402),(1519,16108003425),(1520,138552290541665),(1521,133054732320865),(1522,139104395583661),(1523,1139539913509036205),(1524,788217356300238983),(1525,842269349196808334),(1526,1080983771161567322),(1527,932333094467510411),(1528,7140032177226632345236222520336478),(1529,981886983817895994),(1530,891813343278653575),(1531,8634062630277010899082),(1532,16242032754),(1533,16913121404),(1534,1597519),(1535,136353267253345),(1536,136355548954721),(1537,9335151511563211866284),(1538,73146911988722732079726738),(1539,1139547611231781052),(1540,927841585709244470),(1541,8486321992267675230262),(1542,113259899002904),(1543,1139513522210095274),(1544,1058470170803527855),(1545,13826023521),(1546,128656685744225),(1547,1139542662825058485),(1548,96768768532615),(1549,1139544862318485692),(1550,7464236253309627766300575099322402),(1551,1085497268139139241),(1552,891425031574052344718624047183),(1553,1657391190910009447),(1554,12064621012759039246370),(1555,1139547610761617589),(1556,53332622934104),(1557,6510313560),(1558,14563418204),(1559,10201538649),(1560,13825720350),(1561,7302553858654636807934968194605139),(1562,132506721837225),(1563,16644243545),(1564,5829855740962542395422),(1565,8080547694432385982598),(1566,927825092632322126),(1567,128653061865561),(1568,96768768655499),(1569,824245599737683998),(1570,8634058125027981770890),(1571,8634058125027780444298),(1572,6899906538517657018515),(1573,52896666536813259746492494),(1574,58639839069350577686372486),(1575,1103511113872875695),(1576,157235464626202),(1577,175928370495544),(1578,576504187979350047),(1579,21475827737),(1580,8707921672962785788108),(1581,1080994218401956011),(1582,128657693171867),(1583,13208386729564038815782),(1584,113260167438364),(1585,16175112368),(1586,1135033563760001095),(1587,57128534202868602909147270),(1588,824246703410618515),(1589,579425459663898580501503492230),(1590,4746653365566657063391271668760710),(1591,113810930253963),(1592,7158129430351393734795),(1593,824246703410593945),(1594,76473450479738993033724076),(1595,58639654547857848767987850),(1596,932341339932188702),(1597,113811198763143),(1598,4624869764775942602002249773301894),(1599,6789226075725204021383),(1600,1116991675178483832),(1601,12618554794364461842454),(1602,12618662937380367564822),(1603,13355924648408021327914),(1604,129207314800775),(1605,139104395698349),(1606,7158160953350030549130),(1607,139104396075184),(1608,1693423836756484184),(1609,1666395641519816795),(1610,7505115550093248009750285254524978),(1611,1062978719843836079),(1612,8412557571359201657000),(1613,1026919682631073959),(1614,9298249016208954138736),(1615,8929206002164486258781),(1616,1540364119575298115),(1617,9150404784419448447030),(1618,932356185419800747),(1619,113811198918791),(1620,990912328102273181),(1621,68915671624569631903293594),(1622,12618117945200270843926),(1623,846779546565165203),(1624,1878064824006230066),(1625,626472622208523650349258932401),(1626,9298240006267967250602),(1627,120410617364555),(1628,66195846802871445708161179),(1629,1035941174596657182),(1630,576527279267233884),(1631,1139513522210095258),(1632,824246153117777944),(1633,1053941280395296874),(1634,846779546028318867),(1635,1026919682631098536),(1636,927840490828922958),(1637,8486430115490425069607),(1638,238051448545327),(1639,981870484633411611),(1640,1974501),(1641,981897975645864011),(1642,8633913996085943459883),(1643,8043483057952845250653),(1644,98967590600800),(1645,100065758928919),(1646,569508638951742732826738876463),(1647,1630433370859986986),(1648,4722830405312002252842),(1649,9150620988537844391975),(1650,16443154561),(1651,11142887389289425362991),(1652,16644964481),(1653,8120942647),(1654,792729753027199111),(1655,238050374803487),(1656,14942425704640249831490),(1657,1441218407722090521),(1658,1630397080600928330),(1659,15053106169082507141186),(1660,1058470171944239243),(1661,50180385289837837994913634086216335394),(1662,720663362091032723),(1663,1666447868389384290),(1664,1914089222441812010),(1665,932341891634380939),(1666,1058466873409659027),(1667,932345739992227975),(1668,1012721393799828666724152238086),(1669,1085496716705767594),(1670,856717075553724774155067023386),(1671,1058466322848276639),(1672,1139543211708489904),(1673,9187577559522083152025),(1674,136905372541104),(1675,38689869402176441069002778),(1676,76473561128674390548431036),(1677,1360119526213394470),(1678,11142315362309506523183),(1679,129206173704365),(1680,11585037196439035723823),(1681,139104060121269),(1682,13651108587333000773682),(1683,1139543212647915689),(1684,38689869460746878073782314),(1685,487304290122605574901487157182466651111458),(1686,68723436544042),(1687,1116992773615460380),(1688,871584748658485010823274807387),(1689,9298276025712023183453),(1690,23689879583),(1691,3911160149773885464603),(1692,138554572243041),(1693,247617327592019421023273549858),(1694,175930450829353),(1695,828746454143238233),(1696,252231819058208794),(1697,927827293534535741),(1698,76169300347255247863120028),(1699,932341341542989959),(1700,1135020366264803421),(1701,111230326070596813047300186),(1702,9187527987483609186358),(1703,309515236545904641408615383074),(1704,10552672637127211860092),(1705,86871619592215),(1706,38689205319407381858705439),(1707,626470506071704371203474423965),(1708,5132063720829846696806976905978012),(1709,70727916408125836829089823),(1710,1540340481685938264),(1711,23018790943),(1712,136905372827817),(1713,1062978719373934731),(1714,72543592659925805977813023),(1715,72543592668948399469232222),(1716,15052993577442286780445),(1717,2028481148842748835564244988674054),(1718,15052993577442018426946),(1719,435582699761152971256714688203637463146530),(1720,981884780364947479),(1721,16617195854582279338946088751977283590),(1722,4722803383716654194714),(1723,309515236545922655807124865058),(1724,1103507265045233832),(1725,6863008500583537827867),(1726,842259452384034912),(1727,7584071740),(1728,1612345298024783910),(1729,9150404814659709632569),(1730,1080951331341033569),(1731,1139514620849135674),(1732,1139540462795194525),(1733,109411734719758510718410799),(1734,1080962878159519856),(1735,15052993577442286985282),(1736,5829873742166710771742),(1737,9298212975316300472413),(1738,5132063721132262569601880192155829),(1739,1026919682966642856),(1740,1049464069583937707),(1741,846821717518077642496386228312),(1742,1288131758613020727),(1743,9150639005135377129515),(1744,76169927396911923466059864),(1745,8855491099955487432747),(1746,9298140900131283918875),(1747,8670956114573656211590),(1748,981883686357368922),(1749,1080990361922953287),(1750,871584748658466996424765325404),(1751,9150422813660022513722),(1752,76170370118769692495298648),(1753,708163969013848120577982316575),(1754,871585957584178507620251557976),(1755,623994928666900496128685047864),(1756,1134990677303369817),(1757,10552519481748357857306),(1758,1035911484024823897),(1759,71032730817082911062605962),(1760,9298212957725321977899),(1761,1117024662808625249),(1762,623996742129952822722942402616),(1763,1058470170803527819),(1764,626472622208528155051216896220),(1765,1103514962096447634),(1766,4722884448509946953750),(1767,1035937327380496551),(1768,828762948696719399),(1769,1053955570086527073),(1770,7505387898412236316570225952514151),(1771,276899939471884560332918084593455772982487469420437531),(1772,71032730740514567887077510),(1773,986388934446801043),(1774,11142950441879071055919),(1775,1053911039865626720),(1776,233653402034223),(1777,623996742129853767720530329660),(1778,846820508149126330986011418646),(1779,13577366654731688960103),(1780,76171182140359338062487722),(1781,8486484144393913065499),(1782,7158178974346951868550),(1783,102262702284858),(1784,5111766453829881948429371919024166),(1785,129206509232267),(1786,138546787590233),(1787,8707921662516351344815),(1788,11584825526706189361181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33626fdc199050d 0x1cf26fecc8107be 0x4743a54db39b66 0x21a41ef88349bff) (w 0x37be6f787da9c03 0x3102701c8e710a9 0xcf45014c4182da 0x2f060748bc09c0b)) (q (w 0x83c0578c4904b1 0x280e4b68a029893 0x312662489890d6d 0x26926c2cd850259) (w 0x259c703ccf714ea 0x21ac6db8e0984d2 0xdf43bd87f7108a 0x382e15182969b6f))) (q (q (w 0x36de2ad83df1b6d 0x164620d8a650b21 0x2dc2532c0f30649 0x110c4104e0d96e6) (w 0x4d2221c7470e46 0x4b4093804114ce 0x299e0748b608083 0x6e40d782070625)) (q (w 0x1ff20d7c29d0536 0xa6c0a182111b9a 0x227435f82c5053a 0x50c5b282a09b9b) (w 0x19d46e6876b1496 0x50a6e6c08b014e 0x383e14e829b041e 0x384607b80e90d7d)))) (q (q (q (w 0x314a36fc6df1959 0xa7444f82a30c4e 0x1b7c4128b850092 0x9ac007855b10ce) (w 0x28d41fb8a188dbf 0x29a46148a5f10ce 0xa6c42f81990422 0x1c9c1628add053a)) (q (w 0x1b7a108c825113a 0x17246c746df8116 0x844046808f1852 0x21143fb877b104a) (w 0x1054614408d8066 0x1122047c049081e 0x234047829d0546 0x9ac36f80410e96))) (q (q (w 0x215c6db88890e02 0x26fc3a5404186fa 0x6ba046c08b0156 0x204a047cd65058a) (w 0xd0419e885f0646 0x21143fb877b170a 0x1d2c0478867001e 0x104046855b1b0a)) (q (w 0xdf442b8db70002 0x103c264859c8083 0x251c20a88cf0a5e 0xb4a046c26b0cca) (w 0x29c12c815f116e 0x331c046870104e2 0xa8c16282c30332 0x2b241508cbf1c02))))) (q (q (q (q (w 0x1adc00b820f1c1e 0x211c6db80010082 0x40c6b3404186fa 0x359a046c0fb01e2) (w 0x1adc08080ed01ee 0x1061be8041011a 0x103c1bf84150cd9 0x35bc4b3408d8826)) (q (w 0x189c42287f70ef6 0x1c9a047c825113e 0x22c1e941af96ba 0x10c1bf812d0423) (w 0x23c20a840f081a 0x29e43eb83df12ce 0x2884412408f91a2 0x23442e987d70ccb))) (q (q (w 0x77c24083608cdb 0x217c6d188130986 0x120618f8341067a 0x120420784391761) (w 0x28d4047874b0cda 0x29a42e9864b0c06 0x23e00088d10b56 0x36da240cad30e4d)) (q (w 0xdf442b8041011e 0x37fc07381ae811f 0x23442e980cb0fae 0x23e020837d011e) (w 0x34409783890e01 0x3444678cbc81a3 0x1d2a068c89f0c4e 0x1f5c41280d11442)))) (q (q (q (w 0x34a2068c8d10ba6 0x204c470885f1b46 0x219c1e8845105fe 0x103418f837f072a) (w 0x192c4b38415081e 0x3441ef88d114f2 0x39446740d18d6e 0x174c6ff838981f2)) (q (w 0xf7c06588d112ce 0x404786b701a2 0x1061be88570082 0xa82047c1b719f1) (w 0x264a068c1b5041e 0x11461b4831f11b2 0x383a36fc4390819 0x2b644094889858a))) (q (q (w 0x38041ea82ff0602 0x23440968a790116 0x280a44ec85700a2 0x10444e86b7015e) (w 0x6bc3eb489d86fa 0x1f5a0d7c0fb01ce 0x3941c483df0902 0x22740d786b701ee)) (q (w 0xe4c14e41af86fa 0xa9c3c043898366 0x9ac67982650a76 0x1992132c89f0c4e) (w 0x19b2240c8d10ba6 0x381420746658712 0x19947008967082a 0x38046e646658e96)))))) (q (q (q (q (q (w 0x9ac0b6870104b2 0xb0c2248d8d04b6 0x383c10782a3057e 0x5c3a580411b6e) (w 0x472336c37d0d6e 0xcec42f845f13de 0x219c1e883011026 0x103418f837f072a)) (q (w 0x259c20a8481159a 0x28d44688a790ba6 0x1adc1ef8a6913ce 0x104332866d0fae) (w 0xdf40d7874b10ae 0x6bc2f3874a8083 0x300402080cb06fa 0x2bc4b68bfe8083))) (q (q (w 0x12061c98e0e835f 0x172a2f3c0550b81 0x10e43954665854e 0x2276057896c8cdb) (w 0x22de07b80fb0d91 0x1c64033805311b1 0xf7c4688b2514f2 0x251e20e87230e52)) (q (w 0x315c09680ab0ded 0x227c3138a3700a6 0x264e2ad8cbd128e 0x9ac17f80670e05) (w 0x18c44a882d506d6 0x4bc61b85ab0db6 0x452501c053173a 0x8bc2a6803b0776)))) (q (q (q (w 0xb142d0829d0536 0x19a44b38db5082a 0x4bc639403b913e 0x156c5018992845f) (w 0x264c1178c370076 0x2bbc37b403b8ab6 0xee4c9822f0076 0xbfc270878d14a1)) (q (w 0x29e420a8af100ce 0x2c9439e88d112ce 0x1d1c39f874d07be 0x1042ad89db0076) (w 0x1c6417f8a508077 0x1ca419180670f1a 0x1cb46508c910e16 0x29e44478415083a))) (q (q (w 0x110c6ad83df12ce 0xc8e08b88d10db6 0xa8414e8bb31a89 0x21ddc1b9140a) (w 0x276c1dd83890646 0x4fc28e43238ab6 0x18fc2e48389827a 0xe1c01c809d012e)) (q (w 0x66426984c08777 0x47414e85a307ee 0xeec4378861058a 0x28d413c8a790ba6) (w 0x223c648871714d2 0x106420b84150db6 0x3284468866f08b6 0xcc1ef88d114f2))))) (q (q (q (q (w 0xe4c56e472d8ab6 0xec02083230e5a 0x27404b8d6a8647 0xcc38d8967137e) (w 0xec3b4881d0fc6 0x472396c32307be 0x26fc04e809701c6 0x174c3b487e30066)) (q (w 0x1cb4085827d11a2 0x220a01dc03b0646 0x271465e40e38092 0x1cb666b8cbc8647) (w 0x1cb41078ac90645 0x147429a84de9107 0x117c1c380631622 0x364c437885d124e))) (q (q (w 0x328464884170832 0x234453c89670e2e 0xf7c36d8279111e 0x3492501c23d1327) (w 0x7e43458a21870e 0x2b2400b87f50ffa 0x9f44418a031112 0x220e01d86db04f2)) (q (w 0xf7c38b88050901 0x132c1728480900b 0x104441880509ce 0x512240c03b13b6) (w 0x6d415084d105ca 0x96c1e240d181a2 0xb440f9816d14a2 0xa8c39086310e32)))) (q (q (q (w 0x383c65f85ab164a 0x5c10787290e46 0x105466b841d0f1a 0x9f44c98be512ce) (w 0x276c02080d1047a 0x296a1e2c4810076 0xb14178829b1212 0x3444c983c51112)) (q (w 0x8f413e803b13b6 0xf162ad83df0902 0x3722240ce091275 0x12044158ac909ce) (w 0x1041ef8967082a 0x207c3b4881d0fc6 0x209c01d876b041e 0x137c28c4721878a))) (q (q (w 0x137e298894b084a 0x5b413880a704b1 0x32fc62b80150dee 0xd3426f882b17ca) (w 0x1f8c13e823d12ce 0x83c031881f103a 0x189c36d827908be 0x20845348a35113e)) (q (w 0x1c84068882307be 0x1dac02089db104e 0xee2ad83c50076 0x319418f8a730ea1) (w 0x19c69483bb05fe 0x37044378d9310ba 0x328436d82790066 0x106420b88d114f2))))))) (q (q (q (q (q (q (w 0x1cf411786f4878b 0x137e57283bb0e32 0x1bf4472822f0e8d 0x294426f87d30e46) (w 0xcc03382ff0f1a 0x1c86472874c89bf 0x1ca4402c703045e 0x174c62b84df0fb2)) (q (w 0x328444f862704f2 0x107420b841514f2 0x32441e288d10832 0x1c5c4b386db111e) (w 0x10401d800107be 0x2b941dd873c878b 0x1f4c472874689bf 0x7241fb85d89107))) (q (q (w 0x117c3cc84c309ca 0x1e1c42e826704d2 0x37044378a7f1b26 0x1c5c5348a350fba) (w 0xe021fbc9670832 0xe41ea83d30efe 0x276c500812c8703 0xe41c088589213)) (q (w 0x264e58b8c748703 0x110a501c86f0e52 0x19c26f8c651326 0xcc48484e11406) (w 0xe0404583df13b6 0x107420c8ca11922 0x223c13c8415082e 0x1b6c38b896714f2)))) (q (q (q (w 0xf141ef803311a2 0x26621e2c0410076 0x1d3445884df05fe 0x1f62221c0330e92) (w 0x29e42e983bb11ca 0x105c36d827911a2 0x7ba484c9670832 0x137c0af805501c6)) (q (w 0xcc484874d0886 0x1b6c13c88d114f2 0x220c4b38419082e 0x32441c0808b130e) (w 0x29e444784191942 0x234436d89670ba6 0xb521c0c3df0066 0xec1c0444384d2))) (q (q (w 0x22946da4381878a 0x22961ef8df31107 0x234438b85d31aa1 0x6dc50288a49327) (w 0x1044ed83c50702 0x4f453e875a8703 0x156c1c043c58276 0x229651782fc8703)) (q (w 0x10545068a0711ed 0x266636d8967111e 0x2c42501c1f31881 0x9e41c3851d09fe) (w 0x105c20c84ff8db6 0x227c334823d08b6 0x117c03187c50f9e 0x1d746f787d30faa))))) (q (q (q (q (w 0x315c0514a078fb2 0x7c4b885db14b7 0x3284648803900ce 0x315c117870294e7) (w 0x113c39e4ad38e52 0xe1c5728d9b09be 0x1d9a577c72115bb 0x29cc17f806314a2)) (q (w 0x45c569806715ca 0x19c3904a73847a 0x2bbc569ca5105fe 0x174c313878d14e6) (w 0x281c36d82790cc2 0xfdc3608c910702 0x105c20a804109fa 0x19a422d8419083a))) (q (q (w 0x234453c8ca1113e 0x1002539c03b0002 0x16fc0fd80e10656 0x19c00f89710c6e) (w 0x268442a80630072 0x29cc3b9868b10b2 0x23443308a791942 0x1b046488381140e)) (q (w 0x19a422d8419082e 0x281e1ef803b113e 0x33042ee813704c9 0x234453c808b015e) (w 0x9964728674826f 0x33ea503c55b140d 0x200c53f826704d2 0x106442887dd0f0e)))) (q (q (q (w 0x259c38b8603082e 0x1932401c3df0b56 0x29ce63a8a05039a 0x164629882ab0b21) (w 0x44ed8a731005 0x156c0208a070076 0x13fe22f84fe9007 0x1d743ec87d500c6)) (q (w 0x8bc1324a078fa6 0x189c3968c570c36 0x99646885d3113e 0x18c11e811714b5) (w 0xbe41ac85ce8c37 0xbe6528836505e6 0x7c648861b15b9 0x28a30dc03900ce))) (q (q (w 0x1dcc2df8c57089e 0x176c17c8d9b0c36 0x19c17f801f12e2 0x324411e83870072) (w 0x315c402461b80c6 0x281c132861b0e52 0x107420c8c911942 0x29e43308279082e)) (q (w 0x259c31386c10ba6 0x8f444f88d10db6 0xec1c083df0082 0x319444e899284cb) (w 0x29e4437892700ce 0x186e1ef88d10e2e 0x1d743518591124d 0xe0430d88028b23)))))) (q (q (q (q (q (w 0x7cc285461b8076 0x105455987d10e5b 0xc7c3ec838711c6 0x20164ed84e70996) (w 0x2acc4a7872d0029 0x19443a64a5b89ce 0x19a41c3889d122a 0xd5c22d88e30686)) (q (w 0x50c4028a5b082a 0x2814265831f05ca 0x99430d8be509ce 0x200c1c0803b07be) (w 0x2292132c9db0082 0x156c132438185ee 0x186e581821a84cb 0x12fc26983930b45))) (q (q (w 0x28d420a81a308be 0x266453489671046 0x20743f184811056 0x209c3e588210ed2) (w 0x18f4112480387be 0x67c3c0853b090a 0x14642698383097e 0x1f8c0fc861b0a3a)) (q (w 0x12e41ef8769103a 0x29a451a86db04f2 0x896413845f0f96 0x22c05589bf0e7d) (w 0xc0417c88068a77 0x9640af88b105fe 0x87413782250a76 0x315c6d488230dee)))) (q (q (q (w 0x18b44158be51332 0x259c313841506a2 0x209c3e58821113e 0x43b58a0307be) (w 0x7a2112c0411006 0x201a29dc1f302da 0xbd41a38301098e 0x57c1cb878d1162)) (q (w 0x9bc041825900fe 0x29c29d80150412 0x315c0e088230dee 0x10544158be51332) (w 0x227c4b3862d0c4e 0x1f2c410881f0fca 0x89400783df104e 0x99402088030002))) (q (q (w 0x11fc3cc403b8076 0x168c29784d30ad6 0x1b041ef82a30b42 0x68c5348a35113e) (w 0x227c31380c88107 0xee2ad803a814f 0x32650281cd18e9 0x826024800f1709)) (q (w 0x9965258b2f1c1e 0xf421cbc79b1c1d 0x82414e447f98ca 0xec1c98a4b1c1e) (w 0x186e31687d88413 0x1e663ae862d124d 0x2c4409f82e11c0d 0x9a4648840d06fe))))) (q (q (q (q (w 0x259c49d86c1082a 0x186c3cdc531113e 0xb4413484e48c37 0x12f429a827f033e) (w 0xc7c588851d0986 0xd44206840f06fe 0x189c13c8a35082a 0x1b6c534896708be)) (q (w 0x21bc3ee8865113e 0x13f430d885d0f0e 0x103c19d8be289cb 0x13943cd8967082a) (w 0xdfc19d847e8a6b 0x29e420a840d081e 0x139429a88d112ce 0xf7c020803b0412))) (q (q (w 0x10bc08582ca88ff 0x16841d084f318ce 0x160c34a839b0b3a 0x298425744e5882a) (w 0xe4412c88a502fa 0xf4416d84e500fa 0x10544a7835107e6 0xdfc12d821106fe)) (q (w 0x324420a840d014e 0x1b0401d8a4b12ce 0x11fc4688a79113e 0x8461ef82090082) (w 0x12be4c3896d0689 0x13966eb82c70229 0x1c408e803d1986 0xcf40e080190a76)))) (q (q (q (w 0x37543ea87491022 0x14d6207840d0602 0xe6c2df83a112e1 0x190a30dc00f0066) (w 0xd141af81fb1a12 0x1f4c3a380970c36 0xf4400f82db0ee6 0x5230dc37f07a6)) (q (w 0x14ec08e803d09ca 0xcf435181c100e2 0x14d43ec874d102a 0x22c257861b0602) (w 0x253c1bf83d307a2 0x3244206840f0f1a 0x9e451a841506a2 0x259c36085d314f2))) (q (q (w 0x234436d8a691332 0x11fc1ef8be5113e 0x82401d80410422 0xf656583648077) (w 0xc8a01dc55b0075 0x1c5c493420981e2 0x3b46d842118ed6 0xec1ef82110647)) (q (w 0x20aa104c03b0412 0x32443f188270902 0xf7c44f86c107ee 0x13f41048001078a) (w 0x84601d80cb0082 0x8941b487171be1 0x57c023800f0412 0x114108803f03de)))))))) (q (q (q (q (q (q (q (w 0x1daa108c3df0076 0x3944c943c58b22 0x82410883c51b62 0x18b43e542118076) (w 0xf7c10482111056 0xae421686d08413 0x40c35f86a3124e 0x3682108c0f50202)) (q (w 0x2692079c0f314a6 0x1e640778a6b1346 0x1122079c21101e6 0xf7c079421184b6) (w 0x285a079c03b0412 0x1dac3518927070e 0x276c4fa80cb0646 0x82601d80f307be))) (q (q (w 0xae421683df11fd 0x40435f86a3124e 0xec4fa820901ea 0x220a104c0f313b6) (w 0xfc00782250a72 0xf7c104803b01e6 0x39408e8af08647 0x23444b385d3138a)) (q (w 0x82419183c50196 0x3762191c3df0076 0x22e46a443c59282 0x1ec0778967082a) (w 0xf7c4ed89f50f32 0xec07982090646 0x1ca41dd870880f7 0x36ec20b841d1942)))) (q (q (q (w 0x9e44688a790ba6 0x3ce4b383510db6 0x3c444f86c11922 0x826065803301f6) (w 0x9e420b844f0775 0x19d46ba8a790cc2 0x234436d8967070e 0x1a8c33386251782)) (q (w 0x32c10480190ed6 0xb940a142098076 0x139c50289f50996 0x276c01d80410412) (w 0x13fc392420980f6 0x105c20e87290e46 0x2944403432386a2 0x208c45882ff0602))) (q (q (w 0xc1918821104e 0x96c12c80f302be 0x1054648878d014e 0x8f444f89670d82) (w 0x2f32001c06304fa 0x139c50282931ab2 0x3dc076800313b6 0x104104807900e6)) (q (w 0xf7c03d803b0196 0x50412d82588007 0x10544a080a7028a 0xf7c52f89670116) (w 0x3fc08081030cea 0x1ec01d80cb0006 0x41c4a382248007 0x3ce4b3803b0006))))) (q (q (q (q (w 0x29e41e882ff05f1 0x2c9446883870ece 0x39c3b586a30d16 0x3ce020803b01e6) (w 0x137c2008327101d 0x1d32104c3871b36 0x32841b482091212 0x2c9c0658225082e)) (q (w 0xec084803f0066 0x9e4468866114f2 0x32444b383510db6 0xc079889f0d82) (w 0x2e4c00040f387be 0x311c269805d16ba 0xbe45cc899b0a0a 0x4246988a368213))) (q (q (w 0x259c3348a3517e6 0x104072889f14d2 0xec07983df001e 0xbcc56941098006) (w 0x822112c2f91336 0x1c841c38d9b065a 0x105c6508a07044a 0x23443308a790ba6)) (q (w 0x259c1a886db04f2 0x36ec44f86c11922 0x32c11e88d10ba6 0x3cc08483df001e) (w 0x3ce00180410076 0x7846d48d2304b1 0x1cb448a850b07fe 0xf7c20a845b0cd2)))) (q (q (q (w 0x50c03c807314b6 0x132c5b1831f05ca 0x139c5028a7313ea 0x276c01d80cb01e6) (w 0x3ce001804100f6 0x7e412d8c3b04b1 0x4dc33882d11282 0x10ac15484150c4e)) (q (w 0x1afc4b3889f084e 0x3f4075875d0d16 0x20c2ec41098196 0x643ae868b0346) (w 0x4de1c985a08107 0x20c023840b0d2a 0x20e4b384150196 0x826065811d12b1))) (q (q (w 0x2be419483b1026d 0x1e3404180010412 0x259c46884150ba6 0x3cc020803b0212) (w 0x1cda041c00300f6 0x42646885d3023a 0x174c084811d1b21 0x20c07c80ef11a2)) (q (w 0xc079803b0196 0x42611882ca8107 0xb2a041c3df0105 0x50c55985a301de) (w 0x132c5b182e5080e 0x139c5028a7313ea 0x1ec00180f30106 0x156c01d804113b6)))))) (q (q (q (q (q (w 0xee22f8c868007 0x22c0558c370071 0x25445ff8053025a 0x1b24414886d0db6) (w 0x374203dc55b0006 0xb44041c1df04b6 0x383c15082a30332 0x23d2079c00f041e)) (q (w 0x18640ed887114e6 0x3cc09bc7db0f4a 0x227c2d586270c06 0x2bc400804113b6) (w 0x156c00187a500f6 0x1ee001807b035e 0x4da079c39304c9 0x227c2d586270c06))) (q (q (w 0x1ec02089db01e6 0x18d203dc55b0006 0xf4c18380f38716 0x259c53c835107aa) (w 0x1ffc3c1886d11a2 0x22c019885b109a 0x156c4c380ab186e 0x4de00186c900f6)) (q (w 0xc09b81af00f5 0x5840e289ae80f7 0x7740ed80930446 0x8f453f89bf134a) (w 0x216c3d285ab0c06 0x4de001807b0e9e 0x7c44d28c991c15 0x6cc501884f1376)))) (q (q (q (w 0xe1c58d41af97fe 0x154468866106d2 0x1f6c06e886d0d92 0x77c2f4881683bf) (w 0x20a40d787db01ba 0x4dc364807b0e9e 0x1a3a0d7c0030082 0x1e0c18086dd14de)) (q (w 0x174c22f884d0ffe 0x216c36d84b911a2 0x179c40b886d10c6 0x13f44ed81af011e) (w 0x1b24019807b0e9e 0x156c02081370006 0x141838ae0835f 0x147411082050c0e))) (q (q (w 0x29e43308279089e 0x117c46886db1622 0x8f413e80d110c6 0x161c387ff0f06) (w 0x216c0028b1f0fb5 0x18c007807b0e9e 0x21b44ed8137035e 0x162ad80031052)) (q (w 0x27e45a1831113b5 0xf2203dc0070676 0x383209bc17500b6 0x6cc15041af80ba) (w 0x8261078ac883bf 0x89600781031709 0x2bca191c0f90cd5 0x11dc553432d85ee))))) (q (q (q (q (w 0x6d40fa43938ebe 0xfde02985388777 0x4b2205c007068d 0xd8c5298477970e) (w 0x2cba23fca51068e 0x1302240c1db0332 0x72c1dd44af89aa 0x142c26685050326)) (q (w 0x137e6688aaa8777 0xf240e0815109f1 0x13fe2aa84c689cb 0x14d607b80fb0d6d) (w 0x2c3a29cc1b31551 0x8cc04445918aa6 0x3162044c0c1018e 0x16b443540c189ce))) (q (q (w 0x2f44bd40c78b6a 0x16d647288228467 0x17a62d685af10d1 0x1d2230dc0bd137d) (w 0x189639f873d0eea 0x1dc231ac37310d5 0xabc1c74667817a 0x18b2335c0bd01a6)) (q (w 0x2594573462d817a 0x2f453489670892 0x19c605e8ce08893 0x1a561ab8d1f0ef1) (w 0x1c32368c3751075 0x2f444f472184c6 0x1d7e1b988068e5b 0x20d2063c0c710e1)))) (q (q (q (w 0x2f44b347719bbe 0x14123ccc5b10ef3 0x2f45ae479b8b2a 0x200e17988f28f4b) (w 0x116a402c4e70b9d 0x2f44d2445b817a 0x220e6a18818903f 0x1d82063c5e9018d)) (q (w 0x21a2f4c20d0356 0x17a414d408795b6 0x23ac1df45e9853a 0x227e0cc829e913b) (w 0x23ac07681430531 0x20ea043cadb010e 0x6cc0a147718ee2 0x22e605e8cea914b))) (q (q (w 0x1eca479c3730f5e 0x1ef2484c7c30e2e 0x29fa48ac85702ce 0x2f44464941817a) (w 0x251e46f8856911b 0x221a4acc8b91071 0x198c3a44887817a 0x20164b988048cc7)) (q (w 0x11659680451199 0x46a44cc0bd1131 0x2f408f411b817a 0xf4605e83d0823f) (w 0xffa08ec0bd0239 0x2f41fe43ff817a 0xfee05e83fa87fb 0xf5a1eac0bd07a9))))))) (q (q (q (q (q (q (w 0x2f41e943d7817a 0x100605e840087a7 0x23f21b0c0bd06c1 0x2f446948fd817a) (w 0x259e05e89a691a7 0x1dba2ebc0bd0bad 0x2f449d476f817a 0x249605e89249277)) (q (w 0x1b6a2d5c0bd0b55 0x2f453446db817a 0x234605e88d092e7 0x29f2363c0bd0d8d) (w 0x2f452f497b817a 0x605e80009327 0x1e7a0fdc0bd03f5 0x2f4458479f817a))) (q (q (w 0x266605e8b109163 0x22d24d2c0bd1689 0x2f436c48b5817a 0x269e05e8cdc8db3) (w 0x4821c7c0bd071d 0x2f46944121817a 0x180605e86009377 0x256a4dfc0bd1aa9)) (q (w 0x2f42ec495b817a 0x177605e85dc8bb3 0x1df24fcc0bd1b59 0x2f46bf477d817a) (w 0x281e05e8d169407 0x378a50bc0bd1b89 0x2f46f24a5b817a 0x298605e8bf094bf)))) (q (q (q (w 0xa47fc0bd11fd 0x2f40204003817a 0x255605e89548083 0x29a046c0bd0119) (w 0x2f447140a7817a 0x1605e800491c7 0x9440a2802303dd 0x2d5446840bd841e)) (q (w 0x131c1ac8a9294d3 0x24fc2634a6b8a16 0x2556049895494fb 0x1cd253fca7907a9) (w 0x1ea2555ccdb1aa6 0x108c33549a7934e 0x2b4e66686988cd7 0x279647389e51a41))) (q (q (w 0x47a379c4eb0de5 0xe3a56dc6571186 0x254c1eb438f81a6 0xc5618a831c92a7) (w 0x5fa56ec0270639 0x333c090417f804a 0x7a45a081ea8243 0xf9e1f3863e95c3)) (q (w 0x228c43fc87f0239 0x1c408a4ae7819a 0x2bbe066811c822b 0x2daa579c0f51955) (w 0x19401a801d0306 0x47c08e81dd03b6 0x7611188c30c06 0x2c0e49f81d31461))))) (q (q (q (q (w 0x21ce0d1861910e5 0xd52588c4d510dd 0x7416943558312 0x1a8a00ec63105aa) (w 0x1a8a58bc12701ca 0x22ca58dc0a9014a 0x25944b948b381f6 0x2c9e0078c70963f)) (q (w 0x25ea56dcadb07a5 0x2d3c1654b2d8346 0xa8c40f42cb8b46 0x29e2dc80a69683) (w 0x23825a2c8e70fb1 0x9544594b4f862e 0x22ce2348aff1312 0x17ba5aac0ff081d))) (q (q (w 0x1dc5fb4b5d82ea 0x15544ed4b638202 0x2e161888ad896d7 0x13ae26684eb0b31) (w 0x22ccc387110d 0x7fc6a04b9383b6 0x2ec61c38400973b 0xf5a5d9c2310b41)) (q (w 0x8ec3a74bc19abe 0x2fce0f9800097e3 0x262a32dc65b0801 0x2e041cd4aeb95d6) (w 0x30061ab83429703 0x31f2614c4f90639 0x3362008c0110016 0xaa438e4c3b8b7a)))) (q (q (q (w 0x16f42dd88349883 0x31666458c3a98af 0x286c3d94c658462 0x16f44188833106e) (w 0x30ea633c0011437 0x31c60ad815502b2 0x30ea639c5bd0fd1 0x2484613859f0586)) (q (w 0x328645c87a898fb 0x32940df4cab8fb6 0x32960e580e3068e 0xbcc278835714f9) (w 0x248462b8c73194a 0x32b62b98b0094fb 0x329462b84f10a0a 0x29f64cb8a7d1242))) (q (q (w 0x6f40e0805518dd 0x6fc53d8c6e837b 0x32f62de883098df 0x13c42558347098d) (w 0x142c28689c701c6 0x265c53e8c571462 0x9cc6634a7d9242 0x24fc177427584ea)) (q (w 0x247a177cba105fa 0x132c18f838f0776 0xa8c38e89230dc2 0x28342cf8415157a) (w 0x2e840cc82ef0a86 0x139c45d89970b7a 0x334453e892118ae 0x16f441942ef98ae)))))) (q (q (q (q (q (w 0x20dc5ce87b28777 0x2f545874a7d8b7a 0x154c50d891f173b 0x2c4a666c25b0aae) (w 0x12ac54a4b13895a 0x142c518850d09e2 0x2482518c9c7191e 0x140c2bf4a9598ca)) (q (w 0x37453e457f9462 0x7bc48f805d121a 0x155c11484f90532 0x13c40fa8c3b14a2) (w 0x23dc282855309e6 0xbbc4918a950afe 0x2c4c12d89211462 0x7fc2294229932e))) (q (q (w 0x13e62de883688a7 0x32f425f857f88be 0x319648f83bb0346 0x59c667c5bd0f65) (w 0x319434c860303b2 0x32f40f980010346 0x2c3c48f8c3b0776 0x155c2aa85450b2e)) (q (w 0x13cc27385030b02 0x336e490855309a6 0x24842d18a2918b1 0x28141a3835718b3) (w 0x131c4ed84ad1522 0x336c5d0893f0a0a 0x271c51882290aa6 0x8a617789971242)))) (q (q (q (w 0x315a177c6e10999 0x7fc3eb42298452 0x247c0c68c6699bb 0x2c4c2c0418d84b6) (w 0x2aac1eb4c67895a 0x33861b5812905fe 0x33ae4868aab023d 0x155c09a8ce100b2)) (q (w 0x4c40614cf3932e 0x2d441b580590046 0x1a4c461895119e6 0x40a78c650d32) (w 0x2b841bf83910812 0xb1c28181bd077a 0x30ec2c08b0d046e 0x23042638c67152a))) (q (q (w 0x16845948a0d09a6 0xbd417b8543155e 0x265c2a985550aae 0x8a462b8c7319a2) (w 0x9cc2c040c39242 0x312594cce5152b 0x2c4e5948c3b1626 0x194c512857f0979)) (q (w 0xd8c5c0813319c2 0x1c403b8b13063a 0x155c206837f0736 0xeec18f8555197a) (w 0x13cc26984ab0676 0x2b7c19a82fd1742 0x31cc0618cd10aa6 0x315c49089970452))))) (q (q (q (q (w 0x336c12d8a7c8aff 0x3e448f82d7121a 0xc216bc0cb1446 0x52c61d4b1395ba) (w 0x102416b8b13029e 0x12ac279850d0afe 0xcf419d82fd1742 0x155c0618adf066a)) (q (w 0x31cc66889970aa6 0x30e490822918ae 0x294c07180550095 0x914388404b867a) (w 0x29f42f180cd1222 0x2434555891f023e 0x13e42ab89eb17a6 0x9cc12d859b0aa6))) (q (q (w 0x7d4025814f0b02 0x10e421a804f0a1a 0x13cc2ca8c671876 0x265c2558b131742) (w 0x8a463980c30922 0xb5e62b8cd11242 0x101c1b189d70791 0x7d418e804b05ae)) (q (w 0x319c2c08c3b1852 0x1654273850d009e 0x10e45d084ab09e6 0x31cc0618491086a) (w 0x8a42ab8c5719a2 0x1032025c921132e 0x2fca027c0ef022a 0xb1448f8c3b16ea)))) (q (q (q (w 0x1682061c921058e 0x10e406180ef8aea 0x13cc18f84d31382 0x315c490831b0a0a) (w 0x3bc49040c3932e 0x2077c04b132e 0x33ac02e8b6113b2 0x117c25e86991186)) (q (w 0x134c27c8555197a 0xeec0618135063e 0xc5c176836b11c2 0x3bc2ab840707da) (w 0xc6c62b8505132e 0x30e4cb85530096 0x1740008aeb13b1 0x12f434c88c319d6))) (q (q (w 0x155427c8cbd08be 0x30c2cd85570aa6 0xc7c4cb83bb07da 0xdac18d850509a6) (w 0x238449082f518ae 0xd9422b804b062e 0x12c490831718ae 0x1740a581f48187)) (q (w 0x1434675832300b2 0x13cc248833d06d6 0x30c17e89210d5e 0x334419a82e507d6) (w 0x12c2bc85570096 0x4562a984f881df 0x178451a84bd08be 0x15541dd8cbd01de))))))))) (q (q (q (q (q (q (q (q (w 0x1abc269833b063e 0x30c19a8cd105fa 0x265c490804b05ca 0x8a60f7800081df) (w 0x262c48f81c1144e 0x255448742d78776 0x2e6c01682d7121a 0xd8c4cb83eb0aaa)) (q (w 0xa8c06580ef05fe 0x168426984f316b6 0xbf41da86af075a 0x12c1ec8cd10922) (w 0xb9418f89210186 0x315c19d833d066a 0xeb459a839a81df 0x31cc248895f159a))) (q (q (w 0x3bc49080c30096 0x3be4cb8c5719a2 0x30c4cb8c7309fd 0xc6e1c08a9285af) (w 0x248419b8b0718ad 0xd8e16b82e50096 0xe0654886ab068d 0x33a442783630635)) (q (w 0xb9407780c31242 0xe0218dc5b905ae 0x315c63885a906c6 0x30c02589210636) (w 0x265a025c2d701de 0x12e02580c38aaa 0x29445cd840b1499 0x12c2de880881df)))) (q (q (q (w 0x2b94269844685af 0xc6e22f8301154a 0xfd45a383ab0d61 0xd8e25e869304f2) (w 0xc6a1c0c5bd1059 0x45416b8c5707b2 0x192218dc9971246 0x31921fac4910d56)) (q (w 0x7cc000840b95a6 0x111e1dd827d18ae 0x102e1dd827d0815 0x22c5558a1d0255) (w 0x1a240cf85ea88af 0x1b7425f8139030a 0x22bc51284830912 0x4d422b83d50ca6))) (q (q (w 0x155c2238c3b043a 0x315c27e856118e6 0xeec27c845f0702 0xb5c65e830107da) (w 0xbcc0258af90872 0x102c000892105ea 0x134c27983d9132e 0x154c1fa89c11742)) (q (w 0x12c49083bb0636 0x31cc6388c57132e 0x15e447b431b997a 0x315c4cb89210636) (w 0x35842be8c7c8637 0x248427388f707db 0x1412205cc57132e 0xfb662b899707da))))) (q (q (q (q (w 0xf644918aa50229 0x17aa223c2d7132e 0x4e40c28689033a 0x120c24486dd097e) (w 0x25f20c2c8af144a 0x22c5558b2f14f6 0x40c2865307aa 0xa640fc83a6830b)) (q (w 0x12fc34481990c76 0x22bc51289e70dba 0x115c1ea86530c9e 0x160c10e8185026a) (w 0x158463983d90096 0xc041c08c5709fa 0x2484341855705ae 0x265c2a984f908be))) (q (q (w 0x12411241858776 0x30ec58781f3037e 0x154c57c859b030a 0x13cc269804b0aae) (w 0x248462b84f107d6 0xbd4638899718e6 0x14fc2ca8af8830b 0xfd40c289c0837f)) (q (w 0xeec1f684d3088e 0x32f418d891f0816 0x315c4cb804b1242 0x265c2aa8c7318e2) (w 0x14b42348466830b 0xc6e3258360844b 0xfb61c38115132d 0xb2e4908a290595)))) (q (q (q (w 0xfd627884e70651 0x10344c580eb0596 0x1242165c9210096 0x31c4205c2cb1742) (w 0x265c490892318e6 0x111e62b837f07da 0x115e00780491809 0x3334096860f0001)) (q (w 0x101c1a280490086 0x155c49084350096 0x2f4461481ee88cf 0x70450d8c3b0002) (w 0x3fc07e891f031a 0x96c233841301f2 0x16542aa85810aae 0x111c27984e70b36))) (q (q (w 0xb2c24884ab0aa6 0x265c6388c731246 0x614490837f07da 0x2f441e443ed98ae) (w 0x6340008c3b1852 0x15542c08ccd0aae 0x13cc2cd85950382 0x614255855318e6)) (q (w 0x12445d08921132e 0x315c6398c710596 0x3f407c8921132e 0x2dac265444781fe) (w 0x154c209844709ce 0x111e490899718ae 0x31c41658afd0921 0x24844cb8c5718e6)))))) (q (q (q (q (q (w 0x315c205899689ff 0x102e4908c7318e2 0x16542aa84670b01 0x111c27f840b0b36) (w 0x248416584910956 0x31c44cb8c57030a 0xbd41cd42cb98e6 0xd1400789970aa6)) (q (w 0x12c49084e709e2 0x30ec22b818c8817 0x2a5c2c082310aae 0x102c17e85430aaa) (w 0x31c40258409068a 0x139c27884f318e6 0x24844cb81850aa6 0x168408485808813))) (q (q (w 0xbf4248854316aa 0x31cc6388997030a 0x28f2084c9211706 0x2f4c0c68c3b1652) (w 0xe6c1ce859b00ee 0x15542c0855715f2 0x6142a984e70096 0x42417a8b83132e)) (q (w 0x6fc49084f309e2 0x12c204810905ea 0x139c27884f3132e 0x7fc33e41099242) (w 0x117c667891f0602 0x32f42ab84f9161a 0x12942488b351876 0x42424c84ab095a)))) (q (q (q (w 0x315c27984e70776 0x31cc638899707da 0x32b2084c2cb1242 0x265c2558aaf0922) (w 0x14144908c7318e2 0x1b72084cc570212 0xd8c35c83010c82 0x12e4330840107f6)) (q (w 0x117c25e86930d2e 0xe0462b84fd0b06 0x154c27c83270ac2 0x31620c6c921132e) (w 0x132c06083571ac2 0xb2e4cb804b1242 0xc040e889170e75 0x1674514852f1876))) (q (q (w 0x117c1f689210b46 0x14444ed82cb0776 0x265c08a80c3197a 0x265c6b08c570212) (w 0x904507436398ae 0x19c244851d08b2 0x854457895104f2 0xfec32f865d0602)) (q (w 0xc9c22f8363082a 0x15841f682cb0776 0x30c4ed8cbd1246 0x4244cb81150a22) (w 0x6341dd411598ae 0x32f408a84d309ce 0x248408489230186 0x1fd2061c3ed18ae))))) (q (q (q (q (w 0x6fc56541099176 0x12c4a28581063a 0xbf4255850d11ee 0x31cc63884350862) (w 0x24840c28c57132e 0x6362798ba0822b 0x10d421882fd022a 0x315c4cb8c7318e2)) (q (w 0x28d437541159242 0x33ac56e85e103de 0x30a465e845f062a 0x134c59485570aaa) (w 0x7cc0f88ba11876 0x23dc1dd850d022a 0x154c27c80c30096 0x10d421882fd0956))) (q (q (w 0x61462b8c7318e2 0x265a025c921132e 0x2ac41b041158aae 0x17944a8890b07ae) (w 0x616568809f0bc6 0xc040c28115199d 0x12c4cb8555197a 0x254a025c0c3121a)) (q (w 0x2b4404f83870602 0x154c27c8557199e 0x12c49180c3121a 0x12e4cb8555197a) (w 0xff2061cba105f9 0x196c4724115870e 0x6fe1c3818581ba 0x1ea2025c04b05ad)))) (q (q (q (w 0x85667387d312b6 0x2aac30d42cb9262 0x112c3e542d78476 0x247414543158fb2) (w 0x2aac09083148517 0x2d44544896d0476 0xdac17f8b990056 0x331c61380c903c6)) (q (w 0xbf450283b90332 0x2af41518c8b068e 0xc7c5488357082a 0x140c263859d0b3e) (w 0x12ac25685730af6 0x1b842ab855319a2 0x12c30d40c99462 0x8ec18acaab0243))) (q (q (w 0x14142ab827309e6 0xc762a280c90b02 0xda462e8477068d 0xd8c02e81f486c7) (w 0x8c413985a1063a 0x155c0a985450b02 0x13c427988f71462 0xb2a18ec0c90a0a)) (q (w 0x52c3638597169a 0x44a281f50b02 0x12c02e805300b2 0xb2c23f83688597) (w 0xe1c1eb4363994a 0x12c1b182d68703 0x13c451884f30aae 0x155406488f70a0a))))))) (q (q (q (q (q (q (w 0x36a404f838085af 0x8521b1c5f914b2 0x7cc2cb8001161e 0x2544498836318ce) (w 0x154c2ab86db0d8e 0xbfc5188ca509e6 0x12c11d84f114a2 0x1e9438d436389e6)) (q (w 0x26ac1c3881b0f96 0x1b6c4a883d7103e 0x4b4094808b025e 0x3c52982190542) (w 0xd8c1658369068e 0x294417f831d05ae 0x141427984f1194a 0x12c51880c911ee))) (q (q (w 0x3262aa85570aa6 0x542fa859518cd 0x59c45842d799a2 0x1a8c34580190eb2) (w 0xbf42a18c66863b 0xd8e66880310016 0xd8c5b8831d0001 0xda417f833d05ae)) (q (w 0x155c2a9804b06d6 0x1d6216bc4e713e2 0xc76025868b12b6 0x5425682cb0a19) (w 0x1640008c6f063a 0x334416b805d00a6 0x139c06485550aae 0xbf424883228597)))) (q (q (q (w 0xc7612d894085af 0xd8e25583238b02 0x3344025814f05ae 0x15142aa80c913e2) (w 0xf2c1de42d78596 0x34641b582370056 0x1b5c02c82fd0922 0xb2c2a282d70942)) (q (w 0x32450a89f119a2 0x2e8455742cb8aaa 0xe76025881e85af 0xeee2d083b98546) (w 0x27c417e84910a86 0x84466c43bd99a2 0xa8c2cb8c670b02 0x32c4c9421189e6))) (q (q (w 0x1d641cd809f081a 0x375c4c9439b8096 0x2aac4d38279146a 0x4c403686db12e6) (w 0x31bc000804f161e 0xe6c00a81f3009a 0x230410885a10aee 0x27c42a98cd10096)) (q (w 0x13cc11d855709ce 0x1654191404f8a1a 0xc52027c04b009e 0x13c2a2858104e6) (w 0xef417a84ab1626 0xb5c27982cb0476 0x15542ab80c913e2 0x1602027c9c719a2))))) (q (q (q (q (w 0x2f22036c4ad183e 0x7342d140c983e2 0x8462798a050d2a 0x2bea139c3f50b39) (w 0x12ac38c85810552 0x201c13984910872 0x1474297837f070e 0x20343f081ff0a32)) (q (w 0x1cb431386db04f2 0x12c02785570f5e 0x96c1e1824e8597 0x12ac40485810ef2) (w 0x201c13984150922 0x1f841bf8513070e 0x12c2ab87af101a 0x9ce297804f102a))) (q (q (w 0x1f8402583630921 0x1cf216bc04f101a 0x17fc06580ff0d9e 0x28d436d827905ae) (w 0x12c46885d312e6 0xb2c3e485570f5e 0x160218ac04f102a 0xb0c66484ad15f6)) (q (w 0xc8e2d08b0d0546 0x166c161806d1991 0x1664065829b197e 0xc544038323082a) (w 0x14bc139851d03f2 0x1cb431386db04f2 0x205416587c90096 0xfd4282406d809e)))) (q (q (q (w 0x201c18a85730f36 0x1b44cc837f070e 0x117c02788150096 0x13c4078553102a) (w 0xb5c600406d8aaa 0x139c2658049141a 0x13c0368811140a 0x1f841ab80c284e7)) (q (w 0x358466440c3901a 0x150c06185a3039a 0x281426582730a8a 0x13c036881109ce) (w 0x1b42a989da80db 0x11c600406d8aaa 0x9ce0c984b28187 0x16aa165ca7907ad))) (q (q (w 0x174c08e42d7803a 0xc8e065831591a2 0xe1c1b1cb7b12e5 0x10042278d728737) (w 0xc0c4c88421083e 0xc9c62a89730eea 0x11cc23689988607 0x4ec09f84c2877b)) (q (w 0xef416d83028787 0x28d41e1838718aa 0x16aa181c32712e6 0xc7c1ff43bd951e) (w 0xb5602582d48797 0x116a1f6c60d0d8d 0x289436343f58836 0x13542d7891287fb)))))) (q (q (q (q (q (w 0x7ac0bf81e88813 0x102e025895a82ff 0x2382218c2611281 0x1f410c44478616) (w 0x11665a985aa88af 0x12c18e44678332 0x11de025872c863b 0x173223fc1791a8d)) (q (w 0x293c2cf44ab82a6 0x6d450244f9857e 0x128e11f84a289ff 0x5ee24b817b06d5) (w 0xfb2289c4b90db5 0x144c24243ed864e 0x2a7c07b80608a27 0x2ee229fc1eb164e))) (q (q (w 0x10022bbc2c1057a 0x1eec2bdc387064e 0x164a2bfc7b10f5e 0x2a0414c4593963e) (w 0xd5c5494595938e 0x30ac3d94357898e 0x1f0a2cbcb1d082a 0x2d922d4c71112ce)) (q (w 0x16be2f788950052 0x6cc5b685590c1d 0x31b42a8898a8b9b 0x1742ac8553044a) (w 0x1ecc482845a844b 0x130c20a86970cde 0xda422f898b063e 0x66402587b918da)))) (q (q (q (w 0x1dc11287bf0542 0x1eec6268b650eb2 0x25b402e85cd0b5e 0x195a2f2c7ad15ea) (w 0x262c3d88039151e 0x15545bb87ed0b2e 0x1dc11287bf0bca 0x1d645b282a30096)) (q (w 0x173462685af167a 0x1eb457a896d0116 0x31ec4b6422580ba 0x168c26489ea8b2f) (w 0x1bb41f087450f86 0x43c086812f0f66 0x2400387b1020e 0x351c63d812b0b2e))) (q (q (w 0x27ec02e85ef0f52 0xf222d7cae300ba 0x16bc02e800715c6 0x1ef42a983928b9b) (w 0x130422f84d50f7e 0x1f0c32f8a250986 0xc7c2d18acf07fe 0x32941b4835706b2)) (q (w 0x351c0f681990526 0x1c44188802d0f72 0x3a43d88ad9188e 0x16bc3dd85cd01fe) (w 0x1eb400385970196 0x12540f7431180ba 0x139224ac05d1552 0xdac1b484950092))))) (q (q (q (q (w 0x1396188822500ba 0x1256188849515b1 0x1f0c47b848d1731 0x12c1be83f50f7a) (w 0x24141ea89570cd2 0x1ec417f87590116 0x1f0c1518a088b2f 0x1c4420e866b071e)) (q (w 0x25b21c7c7b30f62 0x1ecc1c780e50b2e 0x1d640cc82250f52 0x27ec1b58311036e) (w 0xda42648337063e 0x896272849500ba 0xc4602582a9103d 0x1f0a1c7c1f319d9))) (q (q (w 0x14c449244958c5a 0x165e53f88d089cb 0x12c46845af8602 0x25022f2ca790b9b) (w 0x18363f685ff8096 0x1b6a307c39517ed 0x8943a9463b8096 0x139c55a42258f66)) (q (w 0x164e15585928c83 0x2632324c5310db1 0x1b0c5e3464f89ce 0x117c13c85190a5e) (w 0x1344025885f0db6 0x7e443389db008e 0x2d3414c88cd0d6e 0x1fe41cb817710ae)))) (q (q (q (w 0x117c4cc465b82ea 0x219c41283870cbb 0x156c297804b0202 0x6cc42f8c030d6e) (w 0x215c32d81b50356 0x5d43fc839702ee 0xafc1618d8c8cb7 0x266232dc16d0cb6)) (q (w 0x1adc22f807f06fe 0xa8444a81b310be 0xf344cc465f90ae 0x217c22f88b11326) (w 0x197c065829309f6 0x219c64e8c490e96 0x155c2ad846910d2 0x363411882370096))) (q (q (w 0x5b40af88471932 0x5dc42b865b02ea 0x1c9c4b3886a8cbf 0x19f612982a08cd7) (w 0x196c32f82c10cd5 0x5d43fc83968cbf 0x3c435b466b8cbe 0x94c14c469381da)) (q (w 0x219a129c65f0356 0x155c2ad80c70b32 0x1adc08088250846 0x211c1298c9912f2) (w 0x197c32d886b02da 0x19ac34987270196 0xee41cb40c782ea 0x31c3fc81ef007e)))))))) (q (q (q (q (q (q (w 0x3632129c1b3000e 0x8c40f48bd703a2 0x92e12582588cb7 0xc4c32fc2791929) (w 0x26140f4828f0db6 0x197c36d466b83f2 0x2654409465f9966 0x16c065831f0e96)) (q (w 0x6d453684d100ae 0x276c42b865f0bde 0x7e40a8866b1682 0x74c266865e8cd7) (w 0x36340d581e903a2 0x15744ed85570cd6 0x81c0fc80c70ab6 0x12c129820f0d6e))) (q (q (w 0x96432d824a84a7 0xef2125c0c704a6 0x197e151865b8096 0x94c063825904b6) (w 0x9bc1388d8c8cd7 0x1a5660b83128d27 0x1a4c38083e3142e 0x92c0da81ab0cd6)) (q (w 0x96412d855710d2 0x31e063855b04a6 0x92e025861b0e95 0x2c435b853503bd) (w 0x92a0efc0c7015e 0x12c4c942538116 0xa84065874b0cd7 0x77e063808b03be)))) (q (q (q (w 0x14402588fd0e95 0x77c12881ef017a 0x31c04587f90546 0x2f412a8298817b) (w 0x323412940bd818e 0x2f406387f90366 0x31e0258972817b 0x1cfa0efc3fd0985)) (q (w 0x94603383d51ae2 0x1d3212ac2630fb5 0x1f5a1fec7bf15a2 0x1eca349c82501ba) (w 0x1544206469792b2 0x154c29185210536 0x7542cd835a8a43 0x15466f086c686b7))) (q (q (w 0x125a34cc1ff12f5 0x7cc5a5430f861e 0x1ac6583806c8d5f 0x916122894911dd) (w 0x281463a81cb191d 0x1b0e67785aa8397 0x97c15380d90239 0x207c461809b04ba)) (q (w 0x12c2d5861b1282 0xcfc0db84d08db3 0x1bae43f82d28dbb 0x323a39dcc2310d9) (w 0x155c436479b9a4e 0x62c2f747f98f7e 0x1df2406c1b503d6 0xb14531477d84c2))))) (q (q (q (q (w 0x6e60dc8bc490ff 0x1d8245dc09f1781 0x14ec0f488c183e2 0x9e428c48ef840e) (w 0x24164db883091fb 0x25443bc8bb707a5 0xc041c046db8db6 0x209c5cf88228703)) (q (w 0x243e5cf8724921b 0x243628d83871219 0x31a489c9930e81 0x1d343a389b51962) (w 0x22662db8898922f 0xf5248ec9c70fc1 0x24861f0891f812a 0x17448180730255))) (q (q (w 0x2dcc6f98c769207 0xb941b6492380ba 0x373c465492585c6 0x10d459f417d82fa) (w 0x25262568c349197 0x12a24a9c2931971 0x55c5ec44a983e6 0x10d621a878c92ab)) (q (w 0x13de62d895509ed 0x150e17a85431a31 0x4b23c6c3df08b5 0x2c4096495b80b2) (w 0x4b24bcc0ff00ae 0x5cc0be497b80ea 0x5f607d8e1082e7 0xfd24c5c5bb05a5)))) (q (q (q (w 0xbec2a143f58b62 0xe2db800285f7 0x1ab2196c35d0659 0x3c5b145438b76) (w 0x82600782088b63 0x183a221c5b90885 0x16b427245b7801e 0x16462ab859089cb)) (q (w 0x131a2dcccd10b9d 0x42263ca91138e 0x16cc122401182ba 0x13d627b84f4848b) (w 0x99227bc5ad11fd 0xb7c079426581f6 0x16ee2de894081e7 0x11222e7c1c710e5))) (q (q (w 0x12c16944498b7a 0x47c2ef86270b7b 0xbc617882fa8c1f 0x1922001c5610005) (w 0x16cc2c942fb8b5a 0x16b60818aa28b27 0x2742275c1b509d5 0x27c30741d583aa)) (q (w 0x1486290852c8b67 0x2fa2296c05b19d9 0x3ac49e46498152 0xb0c15f84748d5b) (w 0x23fe131873490e7 0x2d9a49ec46f0909 0x33414542ad855a 0x27a43a7428b95de)))))) (q (q (q (q (q (w 0x2414289498d8e7e 0x1de2289c831106e 0x24344d049959a92 0x2032486c36313ce) (w 0x287c3b049979402 0x265e4cb8afe9343 0x13a42858d990a09 0xb1404349a79746)) (q (w 0x201c06e87c8810f 0x13cc56049b58e7a 0x1a4c1b989b4936f 0x2400780608d27) (w 0x23fe47f874e80c3 0x21a212ac2550f51 0x3024dac7bd04c6 0x186441d49c7934e))) (q (q (w 0x27a620d881893b3 0x28263a8862d0e6d 0x268c38982b90fb9 0x283e45c88709347) (w 0x23024f4c9e9100d 0xc041e848c183e6 0x103c5c48412942f 0xcc61a583309437)) (q (w 0x1a1e0fd86370d0d 0x312a50ec33d14c9 0x289e2f780f7005a 0x204a518cc9f10dd) (w 0x27c3a34a3d9b56 0xecc3054a638f72 0x1ee404a86fc8767 0x298a305ca1707a6)))) (q (q (q (w 0xf4c1e88ba91812 0x116a531c3d11976 0x2ec1eb4a6599ee 0xffa05dc38700ce) (w 0x196606982d30cb2 0x27f63dd89fd10c5 0x1ba2333c6670899 0x7da53dc30108be)) (q (w 0x5560aa815919a2 0x1eba53ec2a90e31 0x234404f85d318a2 0x282c5bc4a7f9326) (w 0x246e4f3891b1466 0x1ec2505c2610ded 0x12c00e4a819af6 0x1dec42287f7151f))) (q (q (w 0x2182549c74b1523 0x26d21cdc3ed0736 0xb4602582d11316 0x209442f8a2110ad) (w 0x8d45d94a9790ce 0x318420e8a36846b 0x1712552c7791547 0x2abe12e825f1a36)) (q (w 0x7f2558c1a10ce1 0x2a6c1e941fd8132 0x12f24abc9571286 0x121255ac34b06a6) (w 0xbf20c4c1890306 0x1a9c6294acf9a2a 0x10ee21d854095a7 0x15063ea845f0fa5))))) (q (q (q (w 0x1d0256ecc0b0f75 0xbf2571c7b31a82 0x29c22a7c54f169e 0x1e6c0fa4aeb94a6) (w 0x23ac44a4af5991e 0x139c55c80c095f7 0xe1c06e84009573 0x2c4e058895a95fb)) (q (w 0x46a58ec05b16b9 0x31ec12c4b1f812e 0x962593c175040e 0x286c1b682950056) (w 0x5d46a3805b0ab6 0x26ec26a885c9653 0x252c26e4b358982 0x218c42a88651846))) (q (q (w 0xe8459a87f30eee 0xa3c1868cb305fa 0x340258259005e 0x31ec2ae85570332) (w 0x1b1c31886a5144a 0x7cc05e85ab0e5a 0x12c59380110302 0x16c0f68d470356)) (w 0xbe0ba855b163a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,1035928528602734689),(2,614087780763781117068073500769),(5,1026919682631073927),(8,8412526041763293757582),(10,1026919682631073939),(12,1053922586415644778),(14,130870942790162727582318623),(23,37887196843794118373264468445018087498),(24,113812943519879),(28,1540294300586934294),(29,109412029908202684592807978),(30,1085497266461556937),(32,74962256289190918019350625),(34,1094478076094898315),(37,129),(39,1139547611097399503),(48,113260302065807),(51,1540294300586934342),(54,1139547611097399374),(58,103366643605651),(61,599234011486632664189098901639),(65,91280651690958681255829546),(66,6789217058629136621718),(67,76473524082046261934661766),(68,65289816399338940839149714),(70,66196141802131443843530774),(71,1058470171944280203),(83,1139531660124684344),(93,12618090910406958063641),(94,1080966727188471920),(96,76473450479738995181469900),(97,995415378242396315),(99,416),(100,8892204445222357557421),(104,581900129672843494267743715462),(106,117570471193471488694116358),(108,16616688732437931716369072554770653190),(113,13892935819),(119,8634112174271697117388),(121,34760307036575883478515718),(130,837756402579759239),(132,15839289450),(138,1558308699163549722),(140,2066283061724846440470),(141,157232243359766),(142,19193389082),(143,19193389078),(144,253974),(145,1058466323049865370),(155,70729798237272470224715911),(160,873790146729820294),(161,873792345753075846),(162,873796743799586950),(163,124804368777350),(164,14905419600110310195234),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(170,1876145),(174,107214464712872),(185,8486434619646251688071),(189,70126220951337874474057905),(190,842260551895662620),(191,8486322025807343861928),(194,409872651033993247),(196,1612345298024603689),(198,1139547611097276589),(199,128104850071694),(202,623996742093032377855052742828),(211,13355924648406880313355),(212,163425616307353245215308726278),(214,1085496717980590253),(215,7637740263871517638790),(216,1085496717980688557),(220,1058449279075737739),(221,837765199746654346),(222,1053956124741828779),(223,517963989893210143),(224,1053944578930204810),(229,9335137998015013798062),(234,1135037413930401981),(239,576519582752784426),(253,12619041175976855355470),(254,1396148323769171987),(256,21269980662232161768513683247686238242),(258,11289668611578937106450),(260,76473192009125538680750227),(264,9335137998015013953709),(266,91282533493061179851931695),(267,1089973376620331187),(268,1089971177462849682),(269,1089973376486105234),(274,100067303481398),(276,93469629595694),(279,824246153520562329),(281,9150404802562128052254),(282,139102986379445),(284,134706416558269),(285,9335174030106943537182),(290,4612203964823887077398),(293,131951999451158),(294,563016481593057309),(295,576491542320398358),(296,103371201177208933120147526),(297,131951999770736),(298,1116994974383554617),(306,599229174639565999459586367622),(310,118479157797546218477649944),(313,1117024664621465777),(314,9187505471138766872729),(316,3449203),(317,932341341542793351),(325,270248416054075421),(342,114852675792886373519155245),(344,123616354679154344234074141),(349,2515266397298923014271456770277404),(357,235850747658262),(360,1441288236308021308),(362,2621496),(363,4722816879119420375071),(373,1805998431794724930),(375,136905037275306),(376,1139547609620979900),(380,74962293200719308108980422),(381,563016481593196636),(385,38690238431659348105748511),(388,1468229558850871302),(391,8560329705973458714759),(392,483357),(393,626472622208523650349258932396),(394,8590188570),(397,235850546364486),(398,185),(400,247615514018881117781284241414),(401,10402922527),(402,8412701696994047139994),(404,8634067138824709456076),(406,133056813555917),(407,12175256455500821782571),(408,3911160149773885464586),(409,12175328519691929477130),(412,1085496717511073962),(417,981897982156300426),(418,1053955576194228362),(419,1053962173263995018),(422,1630361895557636173),(423,932333094467477639),(426,36271648864092855810228258),(427,70730646945145091423535298),(429,130307833176253),(432,183623744045126),(433,576524531696025650),(435,113812742193227),(448,12618090917005437296662),(452,203417369329699),(455,1085463728806281351),(457,76171477306278366437531848),(459,58639839069354977142194310),(460,119860996235410),(461,4908922518711996159295914645012522),(462,60),(463,133055538421906),(467,921139219441970303187357696050),(468,517250467903357363642553964616033355006018),(473,72846340947973834647601346),(476,189),(477,16980541660),(478,8590426168),(479,8633918497494601515146),(481,199018785882147),(482,581900130890490747562029564038),(483,13892640843),(484,8633913992245169733770),(485,1558357077675171866),(487,1117021357562339383),(488,188022394601542),(489,188022394601494),(490,188022394503190),(491,188021991850006),(499,123314123386405014953541657),(500,76171476923427309207920729),(501,9187505488733100589209),(502,4722852930459380867114),(503,136355079987412),(506,1585335794821455960),(507,129206509101195),(509,1558296054712647754),(510,1288162546550030450),(511,1558296054712582170),(512,1558295504352788506),(514,810742502202261534),(516,563013732679901244),(517,6912663599),(520,990912328102002771),(535,307039356319764441765379588124),(536,8590385177),(537,63140926257732844179407102635525439554),(538,9335169527061702992077),(541,1139544310683238557),(544,8670987648569691291822),(545,21475827753),(546,106394770402106484743733345),(547,1058472920723611849),(548,4612231007314788188191),(549,4243165518151660650518),(550,12765628834750780792858),(551,12765628834200420605963),(552,7637591607696526295066),(553,517946396499173407),(554,70374046031894),(555,1089987120515678387),(556,8590319658),(557,1585337444088905816),(560,194620672491619),(561,108211921663782136115421254),(563,11476664367),(564,1859767),(565,16242262243),(570,124806650757288),(571,413),(575,1040445325121503367),(576,11142819812205606985775),(579,13208337187767436369967),(581,1139543212648358115),(584,9335079443522806939842),(586,138550679396406),(591,931039717589282765553613455448),(592,113812943659143),(593,59822521210098784730594229708680224808),(596,132506654728361),(597,16107610289),(599,13356005721448724906026),(600,1117024664621465800),(601,1117024664621465768),(602,1117020816129196200),(604,3449191),(610,129758144356491),(611,126457730367627),(623,76171514199766512648683714),(624,129207784562827),(625,2515288693821595256373964144181282),(626,37783396492986989851140125),(629,76170997623352613364146330),(630,1139539913509298381),(634,73148867591322213893497014),(635,37783396492990289057349692),(636,1139540460647653546),(637,9298240006267967209642),(639,9335137998015013806255),(647,1121528814205739184),(649,73148646198809851159380006),(650,109412029908191688335450154),(655,1103515515208163498),(656,73450582456313818746601626),(662,932341891634372743),(666,8855279415932480438384),(667,1139547061341741273),(668,69520134529876093897367686),(669,1085468127255675049),(670,13724936103172250435636),(671,510089935987702996093879148678),(672,8634112156672665083962),(673,175930249977885),(676,76473598022154291630325941),(677,9150688575525389566132),(678,1117027414004367540),(679,71032804604064704868483266),(680,70375925309487),(696,1139547609687883957),(699,68915745429563624255717533),(701,12765664871794136965146),(703,856725237389638863760793190426),(712,1121499673859096746),(713,68726725247035),(714,8966049968312351539334),(715,70374650331158),(716,576523980396781594),(724,138550680191030),(725,3539072),(726,1089991518897430667),(727,576517383058481174),(728,8634062628076712550547),(729,4026982431),(730,10552591572328549670943),(731,8966171582545995710611),(732,1117025214578606280),(733,794680),(734,2621500),(735,14351864145614343323654),(736,120410415939723),(737,14647012050793696149510),(738,14315123789751604543522),(739,122407096840672632358789126),(740,15089733908562725388294),(741,15089887040847405711394),(742,428),(743,110024055992072573796343851),(744,8412710712440109154446),(745,3514655),(746,3547451),(747,316950432973831408656149200956),(748,576493741612023834),(749,3186967),(750,22951780374),(751,3383583),(754,343),(755,120410416210059),(756,73450656103665879947215002),(757,14499591230488700059682),(758,14794739135668052885538),(759,1058448728514674830),(760,1769969634775760962),(761,4125806661722910743014263376384913609589063714),(762,990912325216264334),(763,247605539200129040543652315146),(764,1089970077414260850),(765,120410617782426),(766,13872528070710124806169),(767,56),(768,70371898638374),(769,3547439),(770,3186995),(773,103371643899063401802514511),(774,16644489368),(775,4026785814),(776,932356186829086879),(777,9298275992726473170974),(778,3547447),(779,1139543211641249949),(780,21475860539),(781,8590188566),(782,576510785384693830),(784,14020088512500852293692),(785,932341341543014539),(786,579421832443497163427190292510),(790,1024059),(792,3547457),(793,837753101695549498),(794,1135039055814991951),(795,3187015),(796,1085496717980950733),(797,420),(798,1824012830304206914),(799,1837523629186318402),(800,76473708765689471984959700),(802,3187019),(804,788217356300263559),(805,3514703),(806,9335169527061702738093),(807,9335137998013403193519),(808,12765561280205473407007),(810,1396146674501828639),(812,38689020838445948196053021),(813,491576),(814,4722888963655520280658),(815,1548344),(816,3514715),(817,8634058098081557733406),(818,123616354679162591376637986),(819,4722848418613416288282),(821,2080587798),(822,9335169515515353694236),(823,3514721),(824,576517380843626538),(826,711649014735487006),(829,1094477526070542490),(830,842273747042099354),(831,247613398103490327562007412770),(832,16174129257),(833,1139543761330069661),(834,463924642386993199),(835,13320089508371856244814),(837,1035908187906162790),(840,139104060407869),(841,594277112915047844008555700251),(842,626472622208523650349258973356),(843,16644489312),(844,4722884429266077171738),(846,1360143716006092842),(847,940872213253382008009491488797),(849,1089951383434608754),(851,136349642858551),(852,3481969),(853,9335174030110165246157),(854,986375740105891990),(855,1085494515534741673),(856,626472924403062544563535626318),(859,1080944184179867760),(863,702641815480746012),(865,70374851567647),(866,1445688469694529562),(867,3473536),(868,1116972981198831736),(869,15705358563),(871,157233854013466),(872,16912449615),(873,25569501243),(874,307044495029306091031446962228),(875,13893189767),(876,3689646084756601061407),(877,8080367529002653122582),(878,1058470171138973835),(879,1139531116342124698),(880,2040035),(881,702645111263797276),(884,13208413754460270772294),(885,70372770963482),(889,132506923385005),(902,175930249535544),(903,21475827767),(907,68725987041368),(912,1441220608355950647),(918,3383424),(920,14942407690241203339330),(921,990912328639144093),(925,111230326079540233581199463),(930,563003285842886715),(937,113261912268854),(938,1058466323049701515),(940,819735405792378934),(942,837749804301860922),(943,981897976048525402),(944,1026919683100868776),(945,1441222253462618141),(947,927821796849270862),(949,981864992377716826),(951,53332488683580),(952,1135039063197065312),(954,4722848418613416312911),(956,70375254491224),(958,30239925461017),(960,2454431560583041301546289728946210),(962,8633923006042299809964),(964,1135006073687965820),(966,1585337445699559516),(968,13825916982),(969,12214738998),(970,57128644878783260614418486),(971,131953609941046),(972,68725987049560),(973,139104396075177),(974,6715331001493094449206),(975,68725987016733),(976,16107618358),(978,6510043165),(979,6715330993792620085294),(1000,837768498281513018),(1014,136351656902713),(1020,133048960958518),(1025,121510666248348),(1026,76473708761182573486997692),(1030,1058448728514699406),(1039,1048636),(1065,788217906391629963),(1081,1139535512979595432),(1082,1117005965339533409),(1083,136355549659256),(1084,196819561537603),(1085,196819561537571),(1086,3383655),(1087,1139513522008613021),(1088,576493741612089370),(1089,1135020366264647741),(1090,1117019159009239136),(1091,576511335945879578),(1092,626456299680560257235109888134),(1093,708176663915671796788658708502),(1094,70372502528022),(1095,3449209),(1096,3088705),(1097,837722313356206107),(1098,1058448728716075162),(1099,38689869415704834284912662),(1100,4464634536726975152184),(1101,13872496542763753201752),(1102,601709588411321238805166506118),(1103,846779546229489707),(1104,70372771094570),(1105,175930450862109),(1106,7158178969948368552070),(1107,3383611),(1108,131951999328286),(1109,3039553),(1110,576527280542253112),(1111,3481959),(1112,4722884455657577693222),(1113,71032435610619941236367519),(1114,544999334170386520),(1115,9150427321111833264248),(1116,991287),(1117,45084674809887),(1118,1338782651207984607975840436797446),(1119,113813010735243),(1120,8892357563211104788655),(1121,3547423),(1122,1360189902138351663),(1123,16644964472),(1124,131956025860186),(1125,1139543761330233549),(1126,1094478076094898346),(1127,8855419025868775497821),(1128,3506304),(1129,25841073643542),(1130,113808983547975),(1131,1080949679992578107),(1132,13892698183),(1133,131953878376506),(1134,16107651130),(1135,166033168457775),(1136,129207314800838),(1137,38689205310399632647012426),(1138,157236270161951),(1139,166033436925999),(1140,11142887365099633491998),(1141,8965991420966902775942),(1142,1396182408629731366),(1143,596756014607177867081553363110),(1144,1116989472665108589),(1145,927841586917548129),(1146,9150639005139001606187),(1147,139104396075240),(1148,7490080713748104462364),(1149,1139543212648317130),(1150,1896079222515712050),(1151,1116992773749678110),(1152,1139513522008596634),(1153,932341340871843987),(1154,1053968764360220768),(1155,76168193357941247314985006),(1156,1135007167763120182),(1157,3481935),(1158,8458364038432407622423863372963890),(1159,916146356987535491015058538524),(1160,3449143),(1161,711639116311379990),(1162,8855473083357954695207),(1163,73148646198826344638726174),(1164,123615100291544634567647238),(1165,1032518465439183130982259023898),(1166,1597518),(1167,1540279455770402841),(1168,1540284403572727833),(1169,8670902060383414247575),(1170,13893132430),(1171,1134987379708313724),(1172,80273610948704),(1173,6862904954082770862138),(1174,851278747542053002),(1175,1139531116141191322),(1176,3481903),(1177,28521652262),(1178,157232243359769),(1179,104576031436796394391986205),(1180,828762947891413043),(1181,563016481593032760),(1182,1612345298226266150),(1183,136905372827879),(1184,1048632),(1185,3383607),(1186,101716705263788),(1187,11142914410882491932719),(1188,136905372328105),(1189,175930250043445),(1190,199018786103370),(1191,16980418780),(1192,3449175),(1193,66195846811884692344004763),(1194,9335142475223409205418),(1195,124825907931286049741266966),(1196,16643784759),(1197,932332544376094855),(1198,76170997447705630625464474),(1199,76472970792326687528386754),(1200,1116992769656299574),(1201,136351656386614),(1202,3416445),(1203,1024029),(1204,136351656443961),(1205,2434136757675242939008448914014232),(1206,932341340804694166),(1207,932333094467485835),(1208,1747451636638908482),(1209,3408000),(1210,720663361889706131),(1211,544999332492312601),(1212,8080516178032161185927),(1213,6936818032266620067982),(1214,986391133402873998),(1215,563003285842837578),(1216,6899852479376994861102),(1217,842260551895662682),(1218,1058448728581857446),(1219,788217356300238987),(1220,842269348257251467),(1221,21475762236),(1222,916150590515489564039867416606),(1223,1094504467595583658),(1224,3416411),(1225,70370824765462),(1226,9298086840443350032472),(1227,71032730812578761746538665),(1228,576524531696156754),(1229,126457260597382),(1230,1040432130981970062),(1231,1035947768780996691),(1232,9335079442970366541992),(1233,138550948626493),(1234,6510010393),(1235,8892389114799929794740),(1236,1035930179346415677),(1237,1089973374874959933),(1238,13208413748962376736809),(1239,614054529363309102598229131288),(1240,1711543788650594357),(1241,8633787858466026315806),(1242,1117024661197946937),(1243,139104395952301),(1244,981870487116439579),(1245,4722884455657577725994),(1246,8486340030308973068315),(1247,4722803382617142419487),(1248,132505715417264),(1249,68723436503066),(1250,138553096110173),(1251,626470506330030860124707995828),(1252,127007485706375),(1253,8486484158686758821927),(1254,113810661818503),(1255,1117005969499996217),(1256,1135037413930401964),(1257,623996742093032377854448730280),(1258,113809588076679),(1259,102816753819802),(1260,175938772664379),(1261,16242229475),(1262,986391685037965471),(1263,1117027414004408500),(1264,2089335797133173826439968242941962),(1265,2170465435547780508135207559380998),(1266,481918149437308975),(1267,3416435),(1268,9298140911124588765262),(1269,113813010899103),(1270,68723436568618),(1271,7505387856700126030729720984199195),(1272,126458535731405),(1273,932333094467453063),(1274,129207784136843),(1275,12765709902292852490266),(1276,106394622638973022024507484),(1277,129207314800782),(1278,11807033228536776228970),(1279,1966286),(1280,129207784038539),(1281,925756),(1282,1139543212648317098),(1283,4722884429816101527578),(1284,138550948642846),(1285,981868287690743863),(1286,1139544862318485724),(1287,138555109113911),(1288,109417084343102678267330634),(1289,136352528539703),(1290,120410416078987),(1291,1540287703315791951),(1292,13355960682153647882282),(1293,1089991519904153746),(1294,8412701699742826209419),(1295,139102986346675),(1296,13651108587333000847410),(1297,990912328639144083),(1298,3481963),(1299,4766859013517517274544288597885006),(1300,139104060407989),(1301,103915594293390),(1302,96218677321870),(1303,76473708761179824573751496),(1304,9298249004116675018845),(1305,11585073225236054728730),(1306,3416427),(1307,119860592648282),(1308,60487216347533177735584826015986638892),(1309,132506990731465),(1310,1080990368231456839),(1311,76171514199766513923948765),(1312,986403780672577695),(1313,986391134678106271),(1314,1630433364417462346),(1315,133057014022241),(1316,716157561896435770),(1317,14698438810),(1318,126458401513674),(1319,134702725243050),(1320,1053962173465329862),(1321,13892804747),(1322,1135039612953886924),(1323,102816485294234),(1324,819754099772031030),(1325,76171477310773165004947516),(1326,9335151511563212128460),(1327,103371644061172647422713878),(1328,871585959134110393705593569377),(1329,103371644007166290231492690),(1330,1010265462251925879490217705538),(1331,7158183480144327598237),(1332,70374851338269),(1333,596757829582484920746135535792),(1334,1058449279075868826),(1335,15090724718074006855690),(1336,932332544376094859),(1337,626472622208528154501192302766),(1338,15089999657227509891106),(1339,6789113473638415384724),(1340,3514711),(1341,108203325485551235583762511),(1342,927827290380279867),(1343,927841587386638362),(1344,8043618185727237677083),(1345,576527279736946744),(1346,1085497260689260600),(1347,1085463729074946190),(1348,981886983818403975),(1349,1139531665762771132),(1350,986375739837407374),(1351,15975330764082246860831),(1352,1950190587563335711),(1353,1950190590650875951),(1354,9187577554574280925337),(1355,916148777938759212642278965298),(1356,9298240006267967611082),(1357,93696068076206599713513494),(1358,1540284404378034201),(1359,7158129430352400441490),(1360,1094495119531794579),(1361,981897978934206557),(1362,8043708243431100522584),(1363,1135039612953886923),(1364,8486322025257252274310),(1365,100066162573335),(1366,5132066196407620016681475903127746),(1367,7870322672225898957079418149060642),(1368,4722830386070548766731),(1369,1139543212648267957),(1370,199018786078797),(1371,103366642786331),(1372,76473450479738995382894798),(1373,7383693401798483610300883088785451),(1374,9335079443521531822237),(1375,1139540462862213293),(1376,1139543212715376813),(1377,1139547611097522349),(1378,9335169527061367455961),(1379,896312544523829383),(1380,76473192009122789901680778),(1381,132506990485703),(1382,120960977551507),(1383,75264524628591471094153392),(1384,19193585695),(1385,11807033183451094679607),(1386,120411087610010),(1387,8929066404872709161106),(1388,113812742463647),(1389,48384014802966),(1390,8634112154473641828406),(1391,1089992070801293514),(1392,8597218666330316988586),(1393,6715326464351717965850),(1394,12618090917005437370447),(1395,70372703854621),(1396,1053958323832209555),(1397,113810125013131),(1398,76171182131326297667141807),(1399,157234122448925),(1400,9298140884736309698590),(1401,68916852234211894783967389),(1402,1139543212647891116),(1403,73148646149313139567640714),(1404,73148646153823889913397452),(1405,601709890642776143012215996550),(1406,12765664862996902928415),(1407,71032730812578761746538634),(1408,1139544862318362829),(1409,136905372786861),(1410,247606446115881703097323814922),(1411,76473450479740094625972418),(1412,8486434619096563007647),(1413,1094478076094660755),(1414,1139547609687875765),(1415,8929070911221921120426),(1416,9298248946939184652395),(1417,932345738851205255),(1418,16644776141),(1419,599211341913680401271933157490),(1420,139104396075113),(1421,8928940288138948984946),(1422,8670902062582974505095),(1423,157232243359763),(1424,15638061258),(1425,117269494126185788209430562),(1426,4722884453457749278799),(1428,4442360271433633771863545459392647),(1429,130306826453197),(1430,4722848400468722704410),(1431,986391685037899935),(1432,544997684231733304),(1433,1139544862318100653),(1435,76171255940846431783051471),(1436,1094477525197996179),(1437,1666430276136091730),(1438,716156463526002742),(1439,1089992070801252557),(1440,1548416),(1441,8670987639222433071242),(1442,11142923393892625506351),(1444,886441239347285044121161228386),(1446,103366643761299),(1449,29058523178),(1451,626467483757186866425871523994),(1452,16107421726),(1453,76472970792326687394119834),(1455,1103514961828012178),(1456,7158183480144327598234),(1458,873796744135131270),(1460,13825351776),(1462,8929066404873044705419),(1463,122113314242282404788322333),(1464,7158124910807975280774),(1465,113812541137055),(1470,11437499272096421175334),(1471,132503836164269),(1473,1139531115805270173),(1474,1040445325121413255),(1475,100065759912075),(1477,1035927976296177703),(1478,9298244509316563935374),(1479,8043496572600890507354),(1480,127007485845639),(1481,20268302378),(1482,9298140864396686942298),(1483,8634058074443668545626),(1484,128108541304966),(1485,126458401448070),(1486,8929070911222122463402),(1488,136905372827849),(1490,131955221282874),(1491,16107044943),(1493,85770296361021),(1494,1080990368231374945),(1495,7600896314770914394139),(1496,1558308699096301594),(1498,1080977170870575134),(1501,788217906391597191),(1502,788217906391621767),(1503,986376289995923603),(1505,113262180704314),(1507,7158183480145401471146),(1509,131955221053470),(1510,9335169527061367193780),(1511,842260551761551502),(1513,986399381686542483),(1514,102816753819818),(1515,101716571013289),(1517,13825949754),(1518,6862977020473640075402),(1519,16108003425),(1520,138552290541665),(1521,133054732320865),(1522,139104395583661),(1523,1139539913509036205),(1525,842269349196808334),(1526,1080983771161567322),(1527,932333094467510411),(1528,9335137963375833579550),(1529,132503030800430),(1530,891813343278653575),(1531,8634062630277010899082),(1532,16242032754),(1533,16913121404),(1534,1597519),(1535,136353267253345),(1536,995415378242396298),(1537,9335151511563211866284),(1539,1139547611231781052),(1542,113259899002904),(1543,1139513522210095274),(1544,1058470170803527855),(1545,13826023521),(1546,128656685744225),(1548,96768768532615),(1549,1139544862318485692),(1550,7464236253309627766300575099322402),(1552,891425031574052344718624047183),(1553,1657391190910009447),(1554,12064621012759039246370),(1557,6510313560),(1558,14563418204),(1559,10201538649),(1560,13825720350),(1561,7302553858654636807934968194605139),(1562,132506721837225),(1563,16644243545),(1564,5829855740962542395422),(1566,927825092632322126),(1567,128653061865561),(1568,85768349917243),(1569,824245599737683998),(1570,8634058125027981770890),(1571,8634058125027780444298),(1573,52896666536813259746492494),(1574,58639839069350577686372486),(1575,1103511113872875695),(1576,157235464626202),(1578,576504187979350047),(1582,128657693171867),(1583,13208386729564038815782),(1584,113260167438364),(1585,16175112368),(1588,824246703410618515),(1589,579425459663898580501503492230),(1591,1053956123936522411),(1595,58639654547857848767987850),(1596,932341339932188702),(1597,113811198763143),(1599,6789226075725204021383),(1600,1116991675178483832),(1601,12618554794364461842454),(1602,12618662937380367564822),(1603,13355924648408021327914),(1604,129207314800775),(1605,139104395698349),(1606,7158160953350030549130),(1607,139104396075184),(1608,1693423836756484184),(1609,1666395641519816795),(1611,1062978719843836079),(1612,8412557571359201657000),(1613,1026919682631073959),(1614,9298249016208954138736),(1616,102266796187706),(1617,9150404784419448447030),(1618,8634058125027982057643),(1619,113811198918791),(1620,990912328102273181),(1621,136351925583930),(1623,846779546565165203),(1625,626472622208523650349258932401),(1626,9298240006267967250602),(1627,120410617364555),(1628,66195846802871445708161179),(1629,1035941174596657182),(1631,1139513522210095258),(1632,824246153117777944),(1633,1053941280395296874),(1634,846779546028318867),(1635,1026919682631098536),(1636,927840490828922958),(1637,8486430115490425069607),(1640,1974501),(1641,981897975645864011),(1642,8633913996085943459883),(1643,8043483057952845250653),(1646,8855274888140710928435),(1647,1630433370859986986),(1649,9150620988537844391975),(1656,14942425704640249831490),(1658,1630397080600928330),(1662,720663362091032723),(1663,1666447868389384290),(1664,1914089222441812010),(1665,932341891634380939),(1666,1058466873409659027),(1667,932345739992227975),(1669,1085496716705767594),(1670,856717075553724774155067023386),(1671,1058466322848276639),(1672,1139543211708489904),(1673,9187577559522083152025),(1678,11142315362309506523183),(1679,129206173704365),(1685,487304290122605574901487157182466651111458),(1686,68723436544042),(1687,1116992773615460380),(1689,9298276025712023183453),(1690,23689879583),(1691,3911160149773885464603),(1692,138554572243041),(1693,247617327592019421023273549858),(1694,175930450829353),(1695,828746454143238233),(1696,252231819058208794),(1699,932341341542989959),(1701,111230326070596813047300186),(1702,9187527987483609186358),(1703,309515236545904641408615383074),(1704,10552672637127211860092),(1707,626470506071704371203474423965),(1710,1540340481685938264),(1713,1062978719373934731),(1716,15052993577442286780445),(1718,15052993577442018426946),(1720,981884780364947479),(1723,309515236545922655807124865058),(1724,1103507265045233832),(1726,842259452384034912),(1728,1612345298024783910),(1729,9150404814659709632569),(1731,1139514620849135674),(1732,1139540462795194525),(1733,109411734719758510718410799),(1734,1080962878159519856),(1738,5132063721132262569601880192155829),(1739,1026919682966642856),(1742,1288131758613020727),(1743,9150639005135377129515),(1745,8855491099955487432747),(1746,9298140900131283918875),(1747,8670956114573656211590),(1751,9150422813660022513722),(1753,86445796998760756906491982),(1756,1134990677303369817),(1758,1035911484024823897),(1759,71032730817082911062605962),(1760,9298212957725321977899),(1761,1117024662808625249),(1763,1058470170803527819),(1765,1103514962096447634),(1769,1053955570086527073),(1773,986388934446801043),(1774,11142950441879071055919),(1779,13577366654731688960103),(1780,76171182140359338062487722),(1781,8486484144393913065499),(1782,7158178974346951868550),(1783,136351924822074),(1785,129206509232267),(1786,138546787590233),(1787,8707921662516351344815),(1788,11584825526706189361181),(1789,1414224295265525810),(1790,1116991675178483801),(1792,136355548889177),(1793,11142887389284056653871),(1799,58639839069354975732777094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23046598b110179 0x13040568259040e 0x9ac1518a250e06 0x21b44a0881f0d8e) (w 0xc7c19a802f10c2 0x12c18e85571652 0x5d40f68d470332 0xbe2ad8b1d00b6)) (q (w 0xc7c4a0825b1651 0x212c41f88431376 0x5d46a381990096 0xbc2ad8b1d0aba) (w 0xe2c0c389e2805f 0x7e428c851d08e6 0x11640cc84bb0532 0x2504111897313ce))) (q (q (w 0x61e16e881f0546 0x1dfc103c01d0e99 0x16ac16e81871092 0x81e3fd8206830f) (w 0x278c14c838b1675 0x117c4dd81890332 0x25cc4f386c7115e 0xe8400e87468743)) (q (w 0xa8c4a082230b56 0x1b1c51283c3103e 0xe8408e87388743 0x28941e185ab040e) (w 0x3fc0c3894d0d8e 0x61e3638a250196 0x180c00088c5103d 0x12c0c3804b0b56)))) (q (q (q (w 0x15742e685d30036 0x61e2ad802f0002 0x1d221d0c0ff1625 0x1fcc4208777003a) (w 0xe8402585ab030e 0xbe644802f0002 0x20d441989051421 0xe864a789a0830f)) (q (w 0xb52017c009005d 0xe1c5ca44598c62 0x2a4a25dc51d0a32 0x66426684d30a02) (w 0x16430186a503b6 0xdac52885ab0e5a 0x14b4179830d0002 0x155c25984b104e6))) (q (q (w 0x12642ad89db0096 0x1dcc41e801c84e7 0x324c42444b18fde 0x12ce239846d103a) (w 0x311c25a819314d5 0x15741398557001a 0xbe20c9c02f000e 0x9cc2ab8193004e)) (q (w 0x1d42013c02f0aba 0x741038193931a 0x1d1a17cc87910f6 0x279c25982f90962) (w 0x16ac3638973115e 0x9412c81f905f3 0x2bd41b580590046 0x6c42ab84990096))))) (q (q (q (q (w 0x276c017831d04e6 0x2c74000855b0aba 0x259c38d44b5804e 0x20fe5d884dd9056) (w 0x20fc4138a3107fd 0x134418f88d10cc2 0x32c0748295140a 0x276c017804b1626)) (q (w 0x20121ffc55b0aba 0xbe40038a05125a 0xac12c81f907fe 0x425a830d005a) (w 0x9cc2ab8027163a 0x15744ed802f0096 0x9e18e84990ab6 0x2182139c90d12e5))) (q (q (w 0x2164436886f1bce 0x20a405d89ae85f3 0x2ee1118531056e 0x21c4415856700cd) (w 0x8f440f82730176 0xbe402588d114f2 0x7e41478cb31282 0x54c0c086a504b2)) (q (w 0x7dc39682ff0056 0x7b42ab81ab06d6 0x5d46a38b1d017a 0xbc2ad804b00b6) (w 0x1b5a05dc31d0aba 0x280c15185a118ba 0xd1c36b41819626 0x1c2d0859f06ba)))) (q (q (q (w 0xbe4151898a85f3 0xc3602585ab0c62 0x1d1c39f8a210e91 0x1fcc3bb801c896b) (w 0x72258c4b11442 0x12d425887690fc6 0xf1c41f401d8096 0x7458980e90196)) (q (w 0x4139852f061a 0x12cc46886610b56 0x2ec4b989e7152e 0x156c017855d0096) (w 0x2dbc26b8730803b 0x155c4368c23116a 0x150c43781810a5e 0x81c58980e90e52))) (q (q (w 0x1dfc3fd885910c2 0x18c40008a97003a 0x12cc39686a50b56 0x157405d897313ce) (w 0x76017855b0096 0x27320c0c02313a9 0x7e40c08259004a 0x96200ec31d003a)) (q (w 0x32c5d8402582e6 0x5ce268829d063e 0x352c0b9877f040d 0x423384cd09a6) (w 0x1a9446886610b56 0x25cc4f384b30e5a 0x741dc85570096 0x156c2ae89db0176)))))) (q (q (q (q (q (w 0x1cec4334207805e 0x134c6a5817310b2 0x81c5898295099a 0x234433089db0772) (w 0x12c2ae872d0d4a 0x742ab802f0ab6 0x740c08024803b 0x762ae831d0176)) (q (w 0x32c08e81930e99 0x174c4f382a3053a 0x12c4688973103e 0x9640fc83ff0ab6) (w 0x155c0c5879b0992 0xd644a281f5068e 0x1b5c286850503a6 0x9c01780070302))) (q (q (w 0xe4c36b4025803a 0x2c7402d80310aba 0x3292013c01d004a 0x15740138155145e) (w 0x5d40f68d470062 0x9458e805b005e 0x96200ec557003a 0x966cb8c9904de)) (q (w 0x1f34013c62d1075 0x2ee06a8934805f 0x86a042c26f0109 0x4da0aac2590ab6) (w 0x30bc4bb4137800e 0x1c02a853882e7 0x6ac0f881e88317 0xdf438e419382ea)))) (q (q (q (w 0x81e17f88ba83a7 0x99c13485691839 0xc366f484cc8437 0xc7607380e50d91) (w 0x1bcc2858df70375 0x6ee685833709d2 0x1b2219bcdbd1061 0x321c3bb43c78aae)) (q (w 0x20221ffc13b027e 0xe72233c8330cce 0x1b22258c7db0506 0x9843fc44c980aa) (w 0x32d457644d784d6 0x25ba186c1b5061a 0xd3c5df86a301fa 0x250426b87028a73))) (q (q (w 0x1a420044d78096 0x234433080d71326 0x1fec3bf82d680d3 0x100602587a31092) (w 0x139c6478abf15e9 0x2bd4645864c8a87 0x199e18f89f68ad3 0x2f8a379cb1b162d)) (q (w 0x49c0948b1b00a6 0x1f6439480e9025e 0x135c41b82ab0572 0x12c40f84010e9a) (w 0x4bc24089aa8e77 0x16ac3018be30a72 0x135c41b804b0f46 0xe7415184010e9a))))) (q (q (q (q (w 0x180c462839c8903 0x135e3d1804b0b56 0x1ca436b841d0795 0x294c07b80e90d46) (w 0x1d3441b84d70196 0x234433088270802 0x21845a2804b0902 0x1e8c02585ab0c06)) (q (w 0x15cc2b443cb97f2 0xf2c52388f71836 0x1cec437839d0546 0x16c4e443cb906e) (w 0x12061a984e28803 0x1bcc26bc0e710a5 0x138e1e5812f177a 0x12c29cc08b0c35))) (q (q (w 0x17ba379c74d0ae7 0x1bca014c0290046 0xee414e46f381f6 0x1bcc1e581b30e77) (w 0x1efc13083bc8de7 0x1d3458d80af0e06 0x3134151808b0c36 0x1a8c039804b0796)) (q (w 0x10c2039c7fd0de6 0x1c0c3df84318096 0x1c1e58b1b17ea 0x14e43a646a38056) (w 0x1ce039804b0d46 0x247a29cc26b0e19 0x1b643a646a387c6 0xda40248c468de7)))) (q (q (q (w 0x97c6a740499336 0x1fec3bf85570f7e 0x21bc40f89411092 0xf7c436474d8096) (w 0x21823a6c74d0f47 0xc7c536829d19ea 0x10542c58ca901ea 0x1d3438b8779104e)) (q (w 0xae430c87290fb2 0x1cb431383cb10de 0x207c15186c7144a 0x9a43fc458b8096) (w 0x2524523472d84be 0x17e61e58b0d0bf2 0x265c40a81c90735 0x14bc0fc8c99104e))) (q (q (w 0x168412c8683003a 0x1574001817508d2 0x17e443688b90f7e 0x1cb415d81c3038a) (w 0x212c424877f0216 0x207c11182a30796 0x160c025894104b6 0x1ce039858b04fa)) (q (w 0x1fec3bf82690cfd 0x250440f82231092 0x168c0e785908737 0xe6c4368b0d0bf2) (w 0x1cc3948427056a 0x10542c5881f0546 0x1ce025877906a2 0x269438184e30de5))))))) (q (q (q (q (q (q (w 0x1fec3bf85570f7e 0x1cc4d587d91092 0x26820e7c04b103e 0x55412c815302ae) (w 0xe6e00480ad02ea 0x1c0c1cd855d0005 0x21b445c826b0f7e 0x1de420a8073039e)) (q (w 0x250412d83cb1096 0x1e8a039c58b0096 0x138c1fe41cf8aae 0x1c0c02588d10ba6) (w 0x219a1e5c7bf134a 0x35b41b7837900da 0xf2c39482b50b96 0x1efc45c825f10da))) (q (q (w 0x88c42487fb0efe 0xf640258941103e 0x1cc0e7858b00e6 0x5d40bb800280e7) (w 0xef4140824e82ef 0x2b820e7c04b1326 0x13c42dc42818a06 0x20da1e5c2f306f3)) (q (w 0xc7c4f7407380e6 0x1b7c21c837f081e 0x1ca271c0cb07fb 0x108c32c45038ab2) (w 0x14c420444238556 0x156602587748813 0xef22c5c991018d 0x25c21dec04b0fda)))) (q (q (q (w 0x2d822fcc4170832 0x1ca32cc0e9058a 0x2ff43f045538aa6 0xba41728c108cff) (w 0x1bdc1f188288d07 0x1bce1ea83d7070e 0x1c0e37c80951909 0x35e2394c37d1229)) (q (w 0x14442af447b88f6 0x1cb60eb8b428abf 0x16723a6c4151235 0xd641b2451f8a3e) (w 0x1dfe07e88528ef3 0x12c07b83230e9d 0x11fc52986c88647 0x294c65386c888ff))) (q (q (w 0x31e413d88b68f47 0x32c191811b0e9e 0x8ac31385df0542 0xa8c5158c8105a6) (w 0x183c3a7422b8096 0x8ae151822b00ba 0x130a13dc9f514d9 0xbfc0c48b0506ce)) (q (w 0x9ec43188b108be 0x289465786c90066 0x207c3638223115e 0x5d442d89db1282) (w 0x21340f7899d02be 0x233403981d704fa 0xa5a019c04b0456 0x16c3648323041e))))) (q (q (q (q (w 0xce115803300aa 0xdaa115c22b0539 0x20041918a9f03ca 0x11fc554822b005a) (w 0xc8c54f803303ca 0x7ba019c8010456 0xc8c0198d470992 0x2d045a640338456)) (q (w 0x28b4311805b0d92 0x27c019422b8096 0x2d943e0896d0e9e 0x3c19182a1041e) (w 0xce11588010012 0x28ac681805b0299 0x295c14e8c8103a2 0x8ae019822b1002))) (q (q (w 0xce11580330f45 0xc52115c1b50e75 0xb4e065827b8096 0x1b2402b874f0456) (w 0xfe115803f00f2 0x8ac06586eb0e9d 0x6d401f82990546 0x15c45b403f8096)) (q (w 0xfe115803f00f3 0x20a41f6837711e1 0x12c43189dd0457 0x12c1158862862b) (w 0x205c18a807d17ee 0x1e40f18b410332 0x15c364803f00ba 0x1e439d804b00a2)))) (q (q (q (w 0x2bda115c06100f3 0x314406583158b5a 0x205c3a788d10ba6 0x12c03c822b007e) (w 0x27c2ad87c08457 0x1e43a7822b0c36 0xeac32e422b8096 0xe142ae877510b6)) (q (w 0x27c3e0855b00e6 0x7c06d85bf12e2 0x242c2e9836118a2 0x234430d806906e2) (w 0x1e0c42687ff0d8e 0x12c4318829064e 0xfc40b80790e9e 0x2ce4039403f8456))) (q (q (w 0xc8e04f81208457 0x964138826f198d 0x24c3e08705041e 0x1d3c045884f013e) (w 0xcc0f381ab00f2 0xfc02a805b0d92 0x12c03c874f0c36 0x9c647f85fe84df)) (q (w 0x12c3eb88d7103d 0x11fe0258a6886cf 0x2662167c04b059d 0x132602583870a62) (w 0x93a2d6c0d7163d 0x1ca307c04b0116 0x30e43a7461b931e 0x156e2ad80728c47)))))) (q (q (q (q (q (w 0x1ca106c20d00e5 0x14442a6446588ca 0x197647580728a9b 0x1ca235c51108d5) (w 0x149c03945258a4a 0x14a629480728a4f 0x116a10cc5110431 0x12c2b7445b8096)) (q (w 0x15ae025856a8adf 0xe7a2b6c04b0ad9 0xe54039439f8a22 0x14ae2958072872b) (w 0x14022c6c04b0b19 0x12c2c745018096 0x148e29180728b1f 0x1ca10bc511042d))) (q (q (w 0x12c44642138426 0x1dd628889da8dd7 0x175a3d1c51113bd 0x12c12745d78096) (w 0x1efe0258c54849f 0x127a3ecc04b1159 0x12c2d5449f8096 0x1b1e02586c68b57)) (q (w 0x2be21d4c04b0751 0x144456f47e18a22 0x1fe655080728fc7 0x2b123fdc04b1649) (w 0x144459b47fd8a22 0x80602582009003 0x2db240ac04b1141 0x12c451481f8a22)))) (q (q (q (w 0x8e62888238904f 0x22c22a5c5110a95 0x2c2c03948378096 0x212602589989087) (w 0x3272326c5110c99 0x301c039484b8a22 0x21662888bcc909f 0x17f2189c5110625)) (q (w 0x12c44045fd8096 0x1876025861c90c3 0x1802433c04b1375 0x12c11946018096) (w 0x21b602589be8467 0x10ca437c04b1921 0x12c22a44338096 0x176602585d888ab))) (q (q (w 0x225a43dc04b1a79 0x12c22248818096 0x223602589f8888b 0x281a44bc511161d) (w 0x144452d48a18096 0x22b62888d949147 0x2a0a458c04b14c1 0x12c02048c58096)) (q (w 0x23362888a728083 0xcb2046c04b0119 0x144421a432d8a22 0x1ee288807a886b) (w 0x12468c04b11c5 0x144413240058096 0x19c6025867084cb 0x1ca022c04500e5))))) (q (q (q (q (w 0x12c44345e98bd2 0x18960258624910f 0x166244ec89d00e5 0x19ec03945998096) (w 0x238e2888af68cf7 0x852475c5111739 0x14445af42158096 0x1d8e025876291e3)) (q (w 0x2b9a320c5110c81 0x12c34c490b8096 0x16de2db80728d33 0xc0a2d7c04b0b5d) (w 0x12c0ef43038096 0x16562ca807283bf 0x2cfa1f6c04b07d9 0x12c3c6490d8a22))) (q (q (w 0x1b6e02586da8f1b 0x244a27ac51109e9 0x12c2cb49138096 0x232e28888ca8b2f) (w 0x144a48dc51115ad 0x245a289c04b0a22 0x12c4ca49178a22 0xd8e0258362923f)) (q (w 0xab2290c52100e5 0x14444aa42ad8096 0x24d62888a1a925b 0x29fa4a0c04b1549) (w 0x21c03949458096 0x25360258b2c810f 0x2992361c04b0d85 0x12c4fe494f8096)))) (q (q (q (w 0x25be0258ab092ab 0xb5a21dc43b00e5 0x12c23342d78096 0x15a6288856888cf) (w 0x9ce288804b04e5 0x1ca259c5110965 0x14446e5497395f6 0x115e288845692ef)) (q (w 0x108a034c04b00d1 0x12c2a844238096 0x154628886948097 0x1ca34ac5110e05) (w 0x144418a40738a3e 0x144646b87d6862b 0x18ea28fc3110e39 0x229414e47039222))) (q (q (w 0x98432d48d79086 0x1e645c80789317 0x1c02881b71551 0x261e0738986931b) (w 0x168c2d084f10a91 0xfb43d7415b82b6 0x1b1c22f8d0089e3 0x206c1ef88288a93)) (q (w 0x13c627887ba931f 0x25321aac3550a01 0x6640ef499383fe 0xca41d687e0932b) (w 0x266615185bc932f 0xed620a83b50b42 0x270425e817b15b9 0xbf41f7831f062e)))))))) (q (q (q (q (q (q (q (w 0x28944cb83b50fc6 0x11ac2d586c70c62 0x1ff429b84d30f76 0x10543d687b7162a) (w 0x5ee388841d0f62 0x15545d08add1489 0x1edc3f182fd063e 0xc5e3dd890d0f5a)) (q (w 0x289418b899905e1 0x153c23b86c70c4e 0xbc63d687b7121a 0x24fc3dc8add1841) (w 0x265c31d832d0972 0x1ebc2b087bd0f6a 0xed63558b06862f 0xbc431e868d062d))) (q (q (w 0x109c21587ab0f6a 0x1ec43de817b076a 0x1eb420a8711083a 0xee42d1417b8f6e) (w 0x2b7418f84bd09a6 0x2ab417a85550fc6 0x243427e87ad0f6e 0xbc63638a250f76)) (q (w 0x172c18bc2b50739 0x1f042dd826904ce 0x35a4486854f05e2 0x1ed40bd83730f5e) (w 0x1eb43db87ab0eae 0x1c4420e87b1082a 0x5ee2d487b3185a 0x472178c5e50071)))) (q (q (q (w 0x17e42df83b581b6 0xbc404b809d1856 0x1ed41f7c5cd0ba6 0x1ecc1ec87ab0eae) (w 0x16f2213c7b10e6a 0x17fa215c63f0cca 0xa9c2de45378aca 0x8c611882768bcb)) (q (w 0x9de31489650b1d 0xac2258c4b1050d 0x1cac6b685bd10f6 0xf7c3ff884d0f06) (w 0xac623b8c2b0c4e 0x338a332c375139d 0x1d3c04f88d31476 0x1cac18887db165e))) (q (q (w 0x365c0e880011172 0x5440ab823d03e2 0x142c21c84f302b2 0x1aae0ac849109e6) (w 0x1aac17685030b71 0x154c2798ac109e6 0x564287849085db 0x143e59981d109e6)) (q (w 0x1f1c45080cb0825 0xb0c28782e705ca 0x143e1768b330546 0xe8c2f886891865) (w 0x12e45128849156a 0x18ec363845f1856 0x155408487e90fe2 0x158427e82d90fd6))))) (q (q (q (q (w 0x17c40c684908be3 0x56420a850f0a5e 0x143e4db82ed09e6 0x143c2f8cc8b0c99) (w 0xb0c42c42ed85da 0x7fc47e450f82ae 0x1fc43e3845f0c76 0x1aae27985550212)) (q (w 0x117c065889f03bd 0x1aac10c8327089a 0x5c3f281090fe2 0x167c297818d157a) (w 0x8f458180c71322 0x13cc427815902ae 0x185c20a82ed0592 0x30ac3f4418d80da))) (q (q (w 0x30ac4a886948d57 0xf6435583eb0c76 0x185c20a843d031a 0xbb42798159109e) (w 0xb24326418d8592 0x347415d42c9831a 0x16f416a887b04ba 0x216c2d586310c06)) (q (w 0x22e4426878310c6 0x70c2c18be50002 0x140a15dc18d0216 0x1b1a15dc2bb0592) (w 0x12642428617915e 0x22e442d8ce30a0a 0x4502861b08ba 0xaec64781f11b2e)))) (q (q (q (w 0x5640a88157047a 0x63627982c9031a 0xe9a15dcb530b55 0x172c35c868f0946) (w 0xb2612e825f0bda 0x1f3c3ad84a38bfe 0x12e40e1858309fa 0x5fa2f6c63b04f2)) (q (w 0x24f230dc1510356 0x4f42ff82c9047e 0xb0c2cf852f0a32 0x70c2c184fd0bda) (w 0x18ec13c84b909e6 0x4241af86b0847f 0x56425b82110182 0x2e841d940c189e6))) (q (q (w 0x66430041098afa 0x3240008167125a 0x117c2a087f50586 0x3042b0823d047e) (w 0x197a064c2ed0eea 0x13cc326850f04aa 0x20844cf85588423 0x8fc084806c847f)) (q (w 0xb0c2d1859f082a 0x3243e988550fe2 0x56411e82110182 0x3263ba82ed09e6) (w 0x37ac39182a91141 0x28145cb82c88213 0x34c09d8199103a 0x1d8c519828704c6)))))) (q (q (q (q (q (w 0x70c2c184fd0552 0x175431881ff0eea 0x18ec13c84b90b56 0xbb40c680c90212) (w 0x56622f872481a7 0x193429780c1121d 0xb22060c4f30b3e 0x196c502826302b2)) (q (w 0x1c7c06082a3039a 0x9e408480d30e16 0x3240ff863b0972 0x70c2c184fd0eea) (w 0x17c2060c2ed031a 0x196a060c0c11586 0xac44b440c984c6 0xd2420a81c3047a))) (q (q (w 0xbb42cf83b7087e 0xa8c427818d0b46 0x17fc06084f3073a 0x34e20588548183) (w 0x1ea43d886c30e69 0x5661ef8b308213 0x320a0c6c401035d 0x5944f141c386fa)) (q (w 0x28745668758839b 0x10dc17986d70f6e 0x1cca108c33502f6 0x12f466a858519fe) (w 0x28d4526831f10ce 0x18ec063841504f2 0xf643dc8add1856 0x153c3dd87b302f6)))) (q (q (q (w 0x8463db87ad0422 0x18f411fc68d093d 0x18ec1a88425111e 0x15543e08ca31856) (w 0xf643d587b508fa 0x12f2108c2110f66 0x1ee456e8549065e 0x1ef432284d50f76)) (q (w 0xbd42aa84df12e2 0x160c3d687ab0f6a 0x2ec4b842b18f76 0x120c02e83070e6a) (w 0x12946a68add1692 0x1e2c3d48a550932 0xeb43de82110e66 0x153c15882fd0f26))) (q (q (w 0x1eac3ab87b50f5e 0x12e41a8841502f6 0x174c0638a350c76 0x1edc1f586ed0b9a) (w 0x30ac21285830f5a 0xf643d987170f62 0x10ba05dc7b306ea 0x1ee43058ae50706)) (q (w 0xf642aa87ab0f6a 0xfac1a8817b0216 0x3ba158c7b70f5a 0xeac42442ed87e6) (w 0x2b74217832f8706 0x1e4c3de8b0705da 0x1f0c15887af0aaa 0x1eb43d587b50176))))) (q (q (q (q (w 0xd440bd810b0f6e 0x25443d983d91856 0xab410240bb8c76 0x15ac10f838b0f02) (w 0x24ec30488490a32 0xcbc217863d1946 0x1d5c3da87b915ba 0xd440bd810b0f56)) (q (w 0x223c3d983d91856 0x31c4b2863b04f2 0x7ea10fc7bb0f82 0xab623e81fb870e) (w 0x1ed46788ca3047d 0x127a11fc7c10f56 0xac61d583a50d0e 0x10bc4b886370559))) (q (q (w 0x223c4a883510562 0xf642c18c2b0c76 0x42c3d587b508fa 0xab627e87b302f6) (w 0x30ac31d888f047d 0xf6427e82ad0f86 0x1e843e087b308fa 0x287c3d142ad8176)) (q (w 0x5ec3ca887f0b42 0x10aa158c4150f66 0x1d5c3da826904ce 0x189c20c84170f56) (w 0xac43d487c108ee 0x30ac05d87170f86 0xac63d883d90f66 0xac446285370fb1)))) (q (q (q (w 0xac61ec80bb0f82 0x1ec415883ef0e69 0x1eac3ab87b507b2 0x153c10f42b18f66) (w 0x1eb41ba87af055a 0x1ecc15883f30f6e 0x4bc32c40bb8176 0xb142d1832d084e)) (q (w 0xfc40bd843d0f5a 0x87e05d82f705e6 0x146c43082270a79 0x28a06fc20301be) (w 0x1aec2ed80df11ca 0x105c00f863d12e2 0x30ac178838700ce 0x174c31d827912a2))) (q (q (w 0x232c3c8401f8b9a 0x87c3d4801f0f62 0x2c541f885610172 0x1ecc3d587b507b2) (w 0x1f0c1a482f705e6 0x8443a9401f8176 0xf6438b87b10f26 0x7e00f878b0f66)) (q (w 0x109c21b890d0ea5 0x19e05d87b302f6 0x1e9c59e879d0259 0xfc409784d7177a) (w 0xbdc17987b302f6 0x7c03381d70176 0x28e0708698803f 0x207a05dc3df1275))))))) (q (q (q (q (q (q (w 0x284c3ac40df81f6 0xa9c2f9417b829e 0x84638182488407 0x87e02b817903dd) (w 0x17fa113cc3d1011 0x34cc41c42ad84d6 0x90c55b8bb08563 0x1dac4888991064e)) (q (w 0x290415f863b018e 0xb9c1728a1302ba 0x57c0a08c4b0032 0x2d340f3897a82bb) (w 0x360c32d424381ee 0x57412182a3057e 0x295c64d415d81be 0x325c0a0847901ee))) (q (q (w 0x124c0ae81b50d06 0x155406f817102f2 0x28120aec55d044a 0x27fa0fbc1f710e6) (w 0x6d45a681f703e6 0x290c57f41f780ba 0x1740fb8145028e 0x6d434185ef043e)) (q (w 0x5742ae80df130a 0x64193876683ef 0x32c07b89831762 0x98c16742ed8b16) (w 0x3221c1c6310693 0x22e4112438b8546 0x15ec41443a58aba 0x1b2432480cb01fe)))) (q (q (q (w 0x31c3068991179e 0x37c1d2881710c6 0x155411281f700f2 0x2e1445b41f78aba) (w 0x4a45e78134874b 0x229407b897b058a 0x7bc0fb89251722 0x1554112815d00f2)) (q (w 0x195a03cc0010aba 0x2b6417f86f30706 0xf8c4ab85fc8253 0x259444786210e0e) (w 0xb3c31386290c56 0x22c09485f5082a 0x25ec09687ed0546 0x89402e80f7179e))) (q (q (w 0x157406f8555031a 0x2f3c15183bc8253 0x4b45b98b71189a 0x157406f8555074a) (w 0x4a60948b9100ba 0x27fa0aec2ed0259 0xddc423418d8952 0x7de6638cc918c6)) (q (w 0x1dac298838706c5 0xc561768907062a 0xc54105818d03ed 0xfc176829b03f2) (w 0x4a40f481b50aaa 0x636028805700f2 0x260c0be824d120d 0x155414e8b4d007e))))) (q (q (q (q (w 0x4a40c681e300ae 0xe2c01f417d80f2 0x5f42ae8555044a 0x25720bec0790252) (w 0xc3429f8c630aee 0x10243c4418d8d06 0x143452b8d8d1986 0x636151818d05da)) (q (w 0x2cbc14e8aff05d9 0x124c247803f031a 0x5c402880570aaa 0x4a40be81e503ce) (w 0x2f3c0bd403f80f2 0x87c0a040518fda 0x1a0c2f781b90486 0x1c0c123417d836a))) (q (q (w 0x22c121815f0eb2 0x5e40be815d00a2 0x92422287b280a3 0x18ec23b89110cd2) (w 0xa5c045812f03f2 0x262407d8853170e 0x1460af80510366 0x1b240bd80bb1301)) (q (w 0x2ee5e780a9124e 0x93c41481f913b9 0x125c24c8225118a 0x30dc178859705fe) (w 0x5f423580bb0fda 0x20a205dc1ef0366 0x22e441f8883064e 0x3fc074857f12aa)))) (q (q (q (w 0x31c4c8812d0196 0x2ea0aec5ab0c62 0x1440be815d0116 0x98c6fe893a80a3) (w 0x2ee52c87891902 0x57403a802b0295 0x28b424b81b305c6 0x14405d8171031e)) (q (w 0xee40be846b073a 0xfe03c803f0252 0x146000855d0aaa 0x1e64178cd117bd) (w 0xa05dc4d50a91 0x98c2dd4129826e 0x7740b0896a82bb 0xe740e289310446))) (q (q (w 0xaec05c86c70bfe 0x8f43a380030166 0x4011872f0e86 0x3092011c07718f2) (w 0x8418481c50306 0x88c1eb81db03ba 0x17fc1ce89511262 0x1d0c1bf863b0d8e)) (q (w 0x4045847d0e5e 0x1dc63c835f0046 0x254446c83d68043 0x22c3a080210c76) (w 0x1be2010c57306fe 0x14011c839055a 0x2e616585cc8167 0x8403b8181016d)))))) (q (q (q (q (q (w 0x5866fa88708043 0x156a0b8c37d1715 0x131a0bdca15073e 0xe7c1cc82f50a06) (w 0x17fc13583c682fb 0x1dc01080b11982 0x5ee03b802102f6 0x60e1bf808b0171)) (q (w 0x5ec03b81810169 0xbdc19a8398816b 0x1aa461186b682f7 0xf4c4938653140a) (w 0x1a2c3648dfd12fe 0x1334281855309a6 0x5340a5814f028e 0x2e3c1cf89290286))) (q (q (w 0xb9c045833b067e 0x2a418f807706fe 0xd1a0c6c021016a 0x63403b817b02fa) (w 0x290c473875c82f7 0x180c0a181af0002 0xb9c5b280190b56 0x2a40bd833d031a)) (q (w 0x6601080b500ee 0x60a010c12f09ad 0x6600c836505fe 0x269a05ac7291715) (w 0x1e417e417b80f2 0x63603c849082fb 0x520c7c079147d 0x1e4005401580f2)))) (q (q (q (w 0x6e603c83ea8017 0x17420f2c0791579 0x1e43b041ef80f2 0x90e03c895e83ef) (w 0x2d5a123c07916b5 0x1e464c424d80f2 0xb2e03c8cc6852f 0x17a2176c0790649)) (q (w 0x1e413a42fd80f2 0x4603c801084eb 0x365a18ac07915e5 0x1e4358432580f2) (w 0xcfe03c88ee866b 0x355a1bbc079159d 0x1e41d9438380f2 0xe6603c88c08717))) (q (q (w 0x921cfc079138d 0x1e41cd402580f2 0xe6e4b4865480f3 0xb6c18dc31b0b99) (w 0xf7c3f343a585ba 0x29e41e885550ffe 0xeae16f82db0b9a 0x4bc51982a90e29)) (q (w 0x1744b6812b0196 0x27c04a87390de2 0x175453c85dd0116 0x7fc28e86b50d66) (w 0x12221d6c2df05c2 0x59c16d82e10c2e 0x14bc42443b38f1e 0x1bc40dc85810aa6))))) (q (q (q (q (w 0x13a413182610ffe 0xb7c17082d90a0a 0x1ffa16cc5ff04b6 0xa0464b82630dc2) (w 0xb640da83ab047a 0xecc3f742d98bfe 0x154a16cc2d90756 0x1f7c16c87c5075a)) (q (w 0xb6413187fe85b3 0x16e216cc3a50bfe 0x1a143c743a59596 0x1fbc17082db05b2) (w 0x1a0425e42d98756 0x1b1c25c8a250906 0xb8416e82db0c76 0xb643f983ab0fde))) (q (q (w 0x1fbc37487fe85b3 0xb8416d85030aa6 0x119422042dd8c2e 0xb6416e87f6875b) (w 0x147412085dc85b3 0x254425c82790912 0xb7c17082db0c76 0xb661d587ef05b2)) (q (w 0xb7616c855b0f55 0x37e21d9cc890005 0x158c43c43bd8552 0x18ec53c84b907a2) (w 0x155c3ff85cd1092 0xb8416d83ab0fde 0xb7416c87ab05be 0x344080814085b3)))) (q (q (q (w 0x5060ba808f0d06 0xb5216dc0bd0fad 0x101c51442dd84c2 0x2fac52b801085bf) (w 0x168a170c1b5101a 0xa8c40a43ab880e 0x30aa1f1c199078f 0x34e21f5c4150c46)) (q (w 0x12b44ff43f18e2e 0x10ae33785cc884f 0x1b5221bc8b90f85 0x106616c8419082e) (w 0xb4623b862705a1 0x10f63de88b910d1 0x2aca21fc09f0dd5 0x156c3d444799572))) (q (q (w 0x12461908360891f 0xf761ee83210c39 0x1dca24bcd710241 0x129609c813f1b02) (w 0x26521cfc479073d 0x11e64218b4d08be 0x2e0058297181d 0x131e20a878d1069)) (q (w 0x1d2a26ac40b10ad 0xefa169c0f905a6 0x27c12544d7817a 0x34d43c6424b8e96) (w 0x1e32279c74b082a 0x103420a842b8856 0x20d4434839505a6 0x2e9c40943958aa6))))))))) (q (q (q (q (q (q (q (q (w 0x157c00188348a1f 0x5ac06c451b90d2 0x874124811b0312 0x1ef410b809f0caa) (w 0x21143bd851b0aae 0x1f5c0cf845f03f2 0x1b1c45785cd0ba6 0x215c433863b1222)) (q (w 0x48c42f8413063e 0x44b6874b05b2 0x2d9442b88671b46 0x217c004800f002e) (w 0x104c18f83950246 0x144206cc2d300fa 0xaac43542178dbe 0x217c3eb89e5042e))) (q (q (w 0x20d42798868842f 0x15743de840d0aaa 0x36410b800112da 0x3c00b8b6503f2) (w 0xb4c28781230012 0x11e442b40d980fa 0x2fc0888130842f 0x225c5eb877d0e02)) (q (w 0x36344b6874b0f7a 0x20d47008898817f 0x98c2b08a23082a 0x85a088c3951096) (w 0x167c08888690aaa 0x1bc0fc80bf051e 0x104c18f87bd1446 0x48c27a885f0416)))) (q (q (q (w 0xb4c1ca85fb041e 0x364004800f16ca 0x21a2037c01700fa 0x744088817f0aaa) (w 0x54466281ab125a 0x36410787bd00de 0x732037c39500fa 0x21ec0ed81dd04ba)) (q (w 0x11dc31388450bfe 0x416c86c71262 0x18c091885f00de 0x1f406c820f0f7a) (w 0x266444b406f85a6 0x82c23b8627072a 0x2e4a05fc0d9041e 0x6d4088c6c71262))) (q (q (w 0x1bc5fb80bf0332 0x364169807d001e 0x155c33887bc817f 0x22542aa800110ae) (w 0xb4c05f82a10332 0x20dc12083d682a3 0xbfc1b28a3c82ff 0x104c1bf851d02fe)) (q (w 0x77c53c89e7063e 0x215c22f85cd018e 0x217c26b87bd0aaa 0x6641ca800f02a2) (w 0x2fe16980bf0542 0x5462aa84c710d1 0x133c15785d51bf5 0x1c9c196886b0d6a))))) (q (q (q (q (w 0xbb40be818d0a3a 0x3c6df844708ba 0xe441bf83950fae 0x73600b82d30806) (w 0x7340edc04b10bd 0x41ca87d703fe 0x5463378150842f 0x906007820f09ad)) (q (w 0x20d4157c5570081 0x1032176c55d0012 0x5462e682d302a2 0x134c2c385a710d5) (w 0x103c297831f0982 0x5441bf821706c6 0x279436382a3144a 0x7fc169885f1b46))) (q (q (w 0x54600083950fae 0x54468281cd0245 0xe543eb81ff05a6 0x155c425886882a3) (w 0x28944f3811d09c6 0x31c42483670ba6 0x1d2c22f85cd0d8e 0x242c39341cd90ae)) (q (w 0x341419d8a990872 0xb6c3ba81cd10be 0xdfc1ca855d017a 0x1dc169896d0e96) (w 0x73419187bc839b 0x1dc169896d0e96 0x17c4fd8ae880ef 0x73603b800f0012)))) (q (q (q (w 0x1f40e683b913b9 0x81e10388e0839b 0x1dc000815109a9 0x76c0004151839a) (w 0x1dd42ae87bc83b7 0x3c0ed8dbf02a2 0xe540e687d700ee 0x46d1811080ef)) (q (w 0x54616980770246 0x22c1e4815f0421 0x48c007896d00ba 0x7fc0a882d300ee) (w 0x94c0a8c3950fae 0x9840488244839b 0x73403f80810e02 0x5443a587d7072a))) (q (q (w 0x1dc36f886b01b2 0x242c3eb407f85a6 0x5443a5807f0e4e 0x1fc17687bc80ff) (w 0x196c05f89b480ff 0xe5414d82a30472 0x1dc09182411446 0x215a040c07f05a6)) (q (w 0xa740cc855510ce 0x82c11c83b70a9a 0x48c42f808100de 0x104c18f8a23072a) (w 0x1be169807700fe 0x75c5c940778a1e 0x1ef42ae82ae80ff 0x20600488350496)))))) (q (q (q (q (q (w 0x116c12e82b51a75 0x19a416a85bd10f6 0xb64422877b0c4e 0x1c9c41a88cf08ee) (w 0x1ef403b8975025e 0xa8c70785108123 0x5c0048e010ede 0x1dc41a88cf001e)) (q (w 0x246048822f0aae 0xd9a05fc55d0081 0x24048853501ca 0x98436282ce8123) (w 0x2aa40cc87d70a22 0x25b402e80cb01ca 0x2411e89470002 0x180c13e80910e02))) (q (q (w 0x155c43440d98b56 0x1c9c3b1815184d6 0x2ca0e6c4770c4e 0x1ef40e680e50aae) (w 0x244380800901b2 0x1ef2059c55d00ee 0x1c0405980d98862 0xb7438040b38122)) (q (w 0x1ef423b86270122 0x2be28780b3015e 0x262c32d81510f79 0x244380829b0546) (w 0x2ce05787d701ee 0x240598ded01b1 0x244380800f002e 0x2222048c0af0fae)))) (q (q (q (w 0x3c00b800901da 0xb6416b8000815f 0x36604f866a8167 0x5461938abb190d) (w 0x116c1fa82210831 0x177c44786690ade 0x46608d81190bc6 0x170a08dc2d90e61)) (q (w 0xb642e441cd85b2 0x84616c8a6e83b7 0xbaa10bc2d9085d 0xb6431e422185b2) (w 0x90616c89708473 0x16fa122c2d90c7d 0xb641d4424b85b2 0x80616c820084a7))) (q (q (w 0x6a2157c2d91231 0xb644f041a985b2 0xb4e16c8780856b 0x10ca06ac2d901a9) (w 0xb642e342db85b2 0xbae16c8a8e85bb 0x1b62176c2d907cd 0xb646b6432d85b2)) (q (w 0xd9e16c894e86c7 0x86a16bc2d905ad 0xb6445e421b85b2 0xea616c8d76872b) (w 0xfba1dbc2d90bf1 0x15435b42d985b2 0x116132804480ab 0xb82132cbe709d5))))) (q (q (q (q (w 0x1d6c16b43e7944e 0xc4438443ef8f9e 0x106631687508807 0x4742de828300fd) (w 0x16ac2e986310c06 0x294c49a42838b9a 0x10be2ad833d001e 0x218a219c9a30739)) (q (w 0x21943dd87d50e42 0x116e2058746888f 0x11e65ac8ad10f41 0x30dc0468adb0e81) (w 0x2e6c2a980891556 0x10bc00380b7049a 0x3c49a85c100a6 0x10e420983af06fe))) (q (q (w 0x234a044c33d081e 0x2363cb809f0e52 0x10e4098808906c9 0xcf420785c100a6) (w 0x22ec4b18c2a8113 0xd944f882ff09be 0x10541bf8013011a 0x104c044840f075e)) (q (w 0x179c000842f067a 0x2de19187b2811b 0x1e82046c42f011a 0x1ecc3cc8963127e) (w 0x22ec0be87c306ba 0x2341b282ff0616 0x10541bf842f0026 0xcf4209840f075e)))) (q (q (q (w 0x2b2c4cd408d8112 0x1d3c1b284d3031e 0xf7c454837b04a6 0x1d4423b87990d9a) (w 0x22404687430e82 0x24d42e08053000e 0xcf42078415001e 0x22429384e08113)) (q (w 0xcf400789350826 0xf12044c33d117e 0x2240a380891a0a 0x92c120408d959a) (w 0x12f40e381a88263 0x6ea0c7c327190e 0x15ba0d4c4e9098a 0x4720ddc2631536))) (q (q (w 0x9a42e241c79b4a 0x252c1ce85ff056e 0x1b1a120c4770c4e 0x26f408e424d9266) (w 0xc2e1b08cbb0602 0x1f2439e8aef0e31 0x96c49c430b8616 0x42144c2cf0512)) (q (w 0x5560f681550322 0x92a0c8c32b034d 0x1f5c15285c50132 0xb220d3c77b108a) (w 0x117c15388af04f2 0xe74363863b0bfe 0x211442f88b90c5a 0x232195c8570ef6))))))) (q (q (q (q (q (q (w 0x6ba19ecc890676 0xd3e5f7834f1206 0x50a088c1990221 0x32c525435d923a) (w 0x17342e98675023a 0xf161fc8b3a875f 0x16b43df83db0641 0x17342e983010ff6)) (q (w 0x1afc15485d88643 0x1d7452580cb01d6 0xb9417381991482 0xdd41ae42e78286) (w 0xfe6065811c86bb 0xb9e0a182e7075d 0xc9c18dc3010635 0x50c1ae87e8875f))) (q (q (w 0x6de0db8d6286bb 0x472217ccdd0f79 0x1f72260c6731186 0x131620a841b1566) (w 0x56e16381e502b5 0xbea0f2c415014d 0x1b0c3e642c78836 0x1db416b44c79036)) (q (w 0x74e0e98726899f 0x1f3226ac15f0491 0x226bc8330096 0x268c45043c98792) (w 0x734323833289c7 0xcce06586da839b 0x77a274cd3712fd 0x206a01ac035006e)))) (q (q (q (w 0x13ae38d882b0f3e 0x2279c1f10001 0x64c00041ab8356 0x13d618083368327) (w 0x2287cbeb0001 0x12a40004511901a 0xe601c88288953 0x1ebc3d887fb0f71)) (q (w 0x7960f28c2a8a37 0x229ac41d1855 0xc0c40b42e185c2 0x20a4431874f10e2) (w 0x25440dd83d28a6f 0xeda0ddc88f1222 0x30ac53c81fb0c6e 0x1fec39f41fb8b9a))) (q (q (w 0x165a1e9c7470e7a 0x201a29ec1211976 0x2544a882f114be 0x204ac51b0c76) (w 0x2524000451b950e 0x113e227824a8a7f 0x3cc08e80370635 0x230c4a88351142e)) (q (w 0x16ac31d8c2b013a 0x304400040f38b5e 0x153e1b98e008a9b 0xe22b7c8931035) (w 0x16f201cc9510376 0x1dc35b45738406 0x215c42280f280ef 0x12e425283730a9e))))) (q (q (q (q (w 0x1c5c3ee454f8c76 0x1d3a2bbc7cb1bde 0xc8c3d4457b9172 0x1d6c6f780f28afb) (w 0x161639b87c90f9e 0x1b240d981030e75 0x104620a84108b0f 0x27c3ab80f30f5d)) (q (w 0x186a2d1c09f0f6a 0x21d470041f183e2 0x27422745a787be 0xe1c43683b7012e) (w 0x222c3a788630f06 0x113e1ef8def131e 0x16be3bd82d91049 0x14f22ddc1fb1041))) (q (q (w 0x2b443d745a38b46 0x17063b282d68b7f 0x170e3dd83030f61 0x4ec2e3c13903b1) (w 0x13961c384e48b93 0x206a2bfc6cf0afd 0x98c08c45d18d86 0x1e943954119813e)) (q (w 0x176e131843e8bb3 0x1f022eec2ab0465 0x27c3c845e795a2 0xdcc3c688168bd3) (w 0x17a62f481208bdb 0x22eec5dd0ea1 0x21bc42641eb83d6 0x17d613587628be3)))) (q (q (q (w 0x306c2a5815303e9 0x7d6273864d191e 0x1ec22a5c0dd1955 0x24ec3ee45f9865a) (w 0xd922fdc7db04aa 0x178c18f89511aba 0x6161c388e5030a 0x27c3158def0071)) (q (w 0xe63ed87a90e1e 0xf7c0ff826315c5 0x37408b818512c6 0x1f346f783f4830b) (w 0x20ec08c87c28bfb 0x466438885102c2 0x126430c88910ad5 0x163a282c5310a0a))) (q (q (w 0xaac28284d30da6 0x18b440c45058a62 0x1e0c19687c08ad7 0xdf44b4432d909a) (w 0x52420b82388c03 0x11bc23885008473 0x15602d8054882f 0x25a2304c2830001)) (q (w 0x182e2ff89cf06ea 0xb5a21bc62d086d 0x186e42686178f06 0xcf20c6c18d0679) (w 0xdfc1034623882a 0x6ee04f81ba840f 0x1f32196c32d0fb5 0x1f0231bc7db0f1a)))))) (q (q (q (q (q (w 0x17b4434463d8646 0xec41dd45ed8f1a 0xef21d8c3290fc2 0x1f6c3e0872b03fe) (w 0xef640585c08777 0xd9a229c96908a5 0xd9e1b7824507ca 0xa1a2e0c62d10e1)) (q (w 0x1574196463f833e 0x19163168864865b 0x17ac2978689093d 0x13f415182a70b42) (w 0x99c13487570be2 0x11dc360847d073a 0x19a43c68415014e 0x18ec1ef81bb08ee))) (q (q (w 0x29c11f87c2814f 0x11f43c683df0376 0x1b04334863b09fa 0x114c3d940a788ee) (w 0xcb42ae8ca1014e 0xf7c0dd8796814f 0x7fc32a41bb8c76 0x18f40dd87b312d2)) (q (w 0x18ec488855d1956 0x14544a640a7814e 0x91c12180cb063e 0x140a0ddc37f0346) (w 0x26c08f40a7814e 0x8fe199866a823f 0x90e000828307dd 0x206a123c62d10d5)))) (q (q (q (w 0x334c5d8432d88ce 0x92c34d43339036 0xc0a880690036 0x15041b78327076a) (w 0x1f6c3e687d50f52 0x174c3e5875b0f92 0x174c2da41518b9a 0x3cc40343ef8b9a)) (q (w 0x113c36187691042 0x173433085d3022e 0x29c31d82790966 0x113c2b78332889f) (w 0xe7c2e6866107de 0x20ca1f7c0a70eea 0xfbc0a843338666 0x1dd41cf80c7146a))) (q (q (w 0x54627e8583014e 0x17342e9864b0615 0x132c18f80a7022e 0xc2e053877509ce) (w 0xfbe32082f50b71 0x29c273830b0872 0xa2e154828a8617 0x1f4a185c30b02a1)) (q (w 0x45c3e6844f8b0a 0x1c7c1ef80f288a7 0x45c4de80cd0e56 0x17342e984a5023a) (w 0xa22079c63b0972 0x36cc0018177015a 0x3cc40b8a7d175e 0x17342e984770c4e))))) (q (q (q (q (w 0x29c08b85ab0baa 0x114c14180010a3e 0x10e41d840f3814e 0x10d418580f302ef) (w 0x1e9438840f382a2 0x9ea1d8c7b30507 0x16742698549050a 0xdfc28e85170a5e)) (q (w 0x2b741d884390652 0x114c07987b90f76 0x10d4185863b04f2 0x182a079c0a702a2) (w 0x1f6a079c0f3047a 0x131446841519172 0xe3c6f78011070e 0x23340d6800300b6))) (q (q (w 0x23ec19d87cb063e 0xe43e687db0eea 0x29c3ba88fb0676 0x10543b7403981e6) (w 0x444028ab30546 0xc02d838f0062 0x6fc414881b131e 0xcec18f88cd035a)) (q (w 0x1ec20dfc77511f6 0x23ec19d87c1030a 0xfba0c2c1bf0eea 0x187c3308651082a) (w 0x28140cc80dd051a 0x1dd447d84e7063e 0x35459141bf83fe 0xa1c10e816302d6)))) (q (q (q (w 0x229c00888ed051a 0x189c0f981e31286 0x20a4410870f191e 0x7fc0df8769103a) (w 0x66419d8039030a 0x233450281ad11f6 0xe607980a70eea 0x58e00181370165)) (q (w 0x32843ed875b0f9e 0xe43ed87cd01e6 0x1b0c414416b814e 0xc41bc8c44830b) (w 0x4dc30441ad800e 0x3cc05381850006 0x1744084816b0072 0x612084c16b022e))) (q (q (w 0x4260b581091172 0x10e40dfc3110e55 0x14ec5f28c811452 0x12f40cc88f509a6) (w 0x103a0f9c86303be 0x47406580cd0cda 0x17342e9831f043b 0x10e4348865a850b)) (q (w 0x134c3e083bb0592 0x77c25e81f3033e 0x9e42ea8a35050a 0x18ec2d580c70972) (w 0x1e0c42d886308be 0x13f42c180a7109a 0x21043bb816283e7 0x219c18442858f76)))))))) (q (q (q (q (q (q (q (w 0x190c1bf819f07a2 0x354157840d0b8a 0x27413d84150196 0x79411f826704d2) (w 0xf0c1ef878d0be2 0x11dc360866906be 0xa1614285cd14f2 0x1b5c56680030eb1)) (q (w 0xa1418f878d082a 0x22e423b86690112 0x7cc05380c7146a 0x3cc01c816b0212) (w 0x3341fe871c81e7 0x28d40f9c11d0196 0x18ec06385d304f2 0x3cc48288330b9a))) (q (q (w 0x29c01c816b0212 0x1a4a079c8dd0073 0x174401c827b022e 0x2bf43d282168213) (w 0x226c36b8533063e 0x1e341a885af0b76 0x19a400184b307be 0x173433084770d82)) (q (w 0x5ae1af863b04f2 0x5ac45c86c30f61 0x4242e880a7030a 0x3ce07980390b06) (w 0x174c6e1833b0439 0x4263ed88390b9a 0x29c0b5c54f1025 0x96c03c86f4830b)))) (q (q (q (w 0x48459884150126 0x153c1ef85ed101e 0xdcc1de40938006 0xa1645c87b8843b) (w 0x874000809311e5 0xe40798109030a 0x24e05384770cd2 0xdf4037805513f5)) (q (w 0x3cc3ba80930882 0xc6a02ac0a70072 0x10e4207806f863e 0x47406580cd0e3a) (w 0x17342e987cd1062 0x29c02a80f31012 0x1c7421c833c8127 0xcec26881990516))) (q (q (w 0x1dd402a87cd0126 0x85a02ac0f3014e 0x17c444d810b0a66 0xf7c0828351175a) (w 0x21dc0b588e30bda 0x45c02080070012 0x11dc36086690b06 0xfcc01c80a700aa)) (q (w 0xa9c0d3409381e6 0x196c4d681910136 0x26d43de845f039e 0x12e4409885710be) (w 0x29c0638a350c76 0x24c5d2887711e6 0x90a049c03900aa 0x26e0538041026e))))) (q (q (q (q (w 0x24c04d837d0879 0x1f3201cc03900aa 0xe4482883303e6 0x174c13c8a3501e6) (w 0x1542e6863b018e 0xf9416d4039814e 0x202202ac41b0e2e 0x45c227409398a2)) (q (w 0xdd42b5409b814e 0xe401780390136 0x3362e087da8137 0x15623b86cd00a9) (w 0x15b417d849d0751 0x1ea412a84d30692 0x1f2c19d83b30996 0x1f743e9853100aa))) (q (q (w 0x12dc3ba87cf0eb6 0x3ce23b86c10c4e 0x4162e685d3038d 0xecc21b41098c5a) (w 0x29c06680f30212 0x26c27e8039005e 0x3ce1c384508137 0x1b041f2821b0ad9)) (q (w 0x14c423b88b50d4a 0x1f5c3ee87d30936 0x412084c75b0fb6 0x21ac1b988191002) (w 0x29c084862d0eea 0xe401780390136 0x41630282408137 0xadc1f28ab505a5)))) (q (q (q (w 0x98c1a485fb0ada 0x1ac0828205047a 0x9e451a894b0a32 0x18ec06386310d82) (w 0x16ac298884908ee 0x1f543ee87d30a82 0x4263e7875b0fb6 0x2144059812917c1)) (q (w 0x42443884370f0e 0x2ce05380390136 0x42e0cf84db097d 0x26c084862d0165) (w 0x204dc0a70072 0x26c01740b38252 0x28e41d340398072 0xa9c2e586a10d7a))) (q (q (w 0x26e31d8279054a 0x1202084c2ad0e0d 0x99c1348c230392 0x1a940b5c5ff0253) (w 0x4a437e418588ee 0x9ac38086fb0dce 0x67e13b82ce8323 0x123a0d3c42505a5)) (q (w 0x156c2a541c78e1e 0x280a0e4c7cb0072 0x156c540416b82d6 0x72406e88291172) (w 0xe40e340dd8072 0x71e23b86270fb6 0x17342e9855b0bcd 0x3542f285c48393)))))) (q (q (q (q (q (w 0x27413382690eae 0x1b6c0f285f1013e 0x189c065855b07be 0x73a06ac4770d82) (w 0x156c4b487b3013e 0x58a06ac03901aa 0xdfc50b88190676 0x27c206840f0f86)) (q (w 0x5843c686db082a 0x29e423b86690196 0x1e1c428885d0b9a 0x71c0e480d51076) (w 0x9ec053803901ba 0xc01885b88073 0x37618c85b881ab 0x23da0b1c1ad0005))) (q (q (w 0x206ec4e701ba 0x188c3c64137826e 0x7266838000835b 0x73e5c6839306d1) (w 0xd841a580370399 0x71a0e6c09d006f 0x63201cc0390c5a 0x1e6c23a403d807a)) (q (w 0x71e1ef8a84831b 0xf619d84e70079 0x16b41c0809d07b9 0x29e42e987fb0602) (w 0x155401c41f38b9a 0x180c2e482ea842f 0x8762ab80388437 0xc8201bc64b006d)))) (q (q (q (w 0x1f2c3e487a9023e 0x174c3e7875b0fa6 0x90e36182418b9a 0x90c3b4881d0bf1) (w 0x154c10e82170482 0x16aa120c4c70072 0x27b442e42438436 0x274157811c84cf)) (q (w 0x168c1b7812106c6 0x129419187b90f6a 0x12e42e685d3022e 0x174c2be85bf0c76) (w 0x45e10e82170b9a 0x4862f582ed04d9 0xdfc52e8b2b0b39 0x85e28c851d0a5e))) (q (q (w 0x68c392426b88be 0x9de1fa8bec84db 0x2aa211fc3df047d 0x219a145c36d158e) (w 0x332c124428d863e 0x11044e542ad88aa 0xab600082ad0492 0x1f4a091c2070245)) (q (w 0x34343ee42078816 0xdf470042af8f96 0x1f72167c8c907e2 0x24d216dc7cb0bfa) (w 0x3e00780fd0682 0xac41ef82770c69 0x24207ec5ed13d2 0xba4268427786fa))))) (q (q (q (q (w 0x34009835d05ca 0x27ac0004013802e 0x247c1f4888c802f 0x247c1ba822685d3) (w 0xdfc65b81de844f 0xbb631d82790a3a 0xc2612681671c05 0x1662185c74d0b31)) (q (w 0x5b400043198196 0x6d60da800082db 0x20bac1750001 0x5e4000405b80b6) (w 0x5be0b7800082f3 0x17a02bc0570001 0x7a4000405f83ae 0x7b60f6800083d3))) (q (q (w 0x20d9c1b30001 0x17400041e783ce 0x78e0f1800080bb 0x20f0c1e10001) (w 0x28b400043218c22 0xd065548000867b 0x21a5cad90001 0x207c000435d96e2)) (q (w 0xdb60eb8ac886c3 0x21c7cb730001 0x2f9400043a7977a 0xec65e380008753) (w 0x21d9cbdd0001 0x2bfc00043bb953e 0xf762f780008787 0x21f4cc4d0001)))) (q (q (q (w 0x31dc00043ef92da 0xff663f800087e3 0x2212cc190001 0x3314000443d98f6) (w 0x114665c8000889f 0x2332229c1d711d1 0x75c220446783ae 0x120629d80008883)) (q (w 0x1ea247cdf30001 0xe5c000407b83ae 0x72e0eb81ca872f 0x2047c08f0001) (w 0x262400040d181a2 0xbf617e80008937 0x22721dfc1d7077d 0x2b84000449d83ae))) (q (q (w 0x12964598000893f 0x225fc1d718dd 0x29b400040118022 0x131e44a8000898b) (w 0x822132c2650001 0x75c3c2420983ae 0x89611280008997 0x205ec0bd0001)) (q (w 0x2f9c0004515992e 0x13fe27f80008a67 0x229dc6dd0001 0x1abc00045498c9e) (w 0x153e4bc80008a97 0x22b7c9530001 0x1924000433f867e 0x161649180008afb))))))) (q (q (q (q (w 0x2296c52d0001 0xf9c00043998732 0x150e0eb854287cf 0x15a22cecc4f0001) (w 0x1004000456983ae 0x168e58480008803 0x22d6c9730001 0xc34000418b8316)) (q (w 0xa60148000861b 0x203cc0790001 0x9bc00042818502 0xce019800084df) (w 0x2043c0870001 0x8400045af914a 0x7c60f880008043 0x22dac8d70001))) (q (q (w 0x87c00045bb931a 0x6be0d78000843f 0x201fc03f0001 0x261c00040df81be) (w 0x5060a080008b7f 0x22e2cc350001 0x6dc000415582aa 0x4460eb8110836f)) (q (w 0x22e8cbbb0001 0xd3c00045878b0e 0x17966878000869f 0xab21d6c1d70759) (w 0x75c0fa42ad83ae 0x7d6145800083af 0x2145c77f0001 0xe42bd4001855e)))) (q (q (q (w 0xd3e097834e855f 0x1cac20585ff0d4e 0x1f6c41c885b0f4a 0x21da2bdc2af1172) (w 0x157a2bdc57b1172 0x3741a545e7847a 0x17b6157857b0bd7 0x46c24c867708c5)) (q (w 0xc041b888f7150a 0x71c41688311012 0x98c387862710fa 0x15ec27384b70bda) (w 0x17ac5ff411b8bce 0x15ec157811b1072 0x12e458c84848237 0x22e4671885b0c76))) (q (w 0x46c0e5845d047a 0x33645c80cd0af6 0x46e41484230e55 0x71e2d588c31b39) (w 0x16ac4618ad116b1 0x1e941a7872686e3 0x1f5c2ff82610e02 0x1bec37106fa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,57494222524722157626532268071169933338),(1,1035928528602734689),(2,74961887300266249642098785),(5,76471457997162163891142791),(7,1058466319626756211),(8,810742502202130478),(9,1925315),(10,98967590600851),(11,113813010767918),(12,14161666199),(14,113812004331655),(15,119309226369078),(16,716158662683484206),(17,16644243552),(18,3793263735438554786575352534868118),(19,16912220219),(20,1058448726903808046),(23,16912957536),(24,113812943519879),(25,9150517408498549981230),(26,58830448975883),(27,8701416190458640954655119381774342),(28,16644522015),(29,109412029908202684592807978),(30,9335137998014544208066),(31,614088081851533394453029871662),(32,9150666050926625734753),(34,66195625441946408410243206),(36,579425459663898580503449682054),(37,7181131823),(39,1139547611097399503),(40,8523238029752802369582),(42,309521584107537497797025341531),(43,87420772081710),(45,113809051148334),(46,113810124955694),(47,711647365468045359),(48,113260302065807),(51,977381185301667894),(52,50032745373715),(54,1139547611097399374),(55,13623943247),(57,9335115480016474161266),(58,103366643605651),(59,1080984316354281584),(60,626464157661498782070537773102),(61,581898014790542424270735040559),(63,20267261994),(64,131951999737968),(65,91280651690958681255829546),(66,6752323570481717518486),(67,76471716269585345580777518),(68,14698537099),(70,8670960626971927199878),(71,1058470171943985198),(72,131952066846832),(73,1288142749568327706),(74,69521278336098901424799769),(77,4036603680928788265304912132200573380002644002),(81,4243160996958571937803),(83,136354945515551),(87,1139513522344140947),(89,579425459257975626490215931950),(90,1080990366620311591),(91,12214599711),(92,5503500310),(93,4612203994514123972650),(94,1080966727187955758),(95,1117024661265236065),(96,139104395567159),(97,995415378242396315),(99,416),(100,8120664119),(102,1117021915640709175),(104,581900129672843482721797849134),(105,1053968763755880495),(106,5030634340139659610314185108299873),(108,3691241498),(110,9335169526511544615111),(111,6899902026120057217070),(113,13892935819),(119,8634112174271697117388),(121,7637591620890867204122),(126,106394770402125180602794081),(130,1382673813200470050),(132,138548666663033),(133,13356005718149585920045),(136,1400879),(138,1558308699163549722),(139,927843785538019359),(140,623996739915821117420331065370),(141,74961444299153415596490811),(142,19193389082),(143,157233854013447),(144,4549515372653686732755050257302958392226414626),(145,8670956116771672088607),(148,61147003124512628533347503399548428322),(152,30226244885662377158197254),(155,8634008573885799260206),(160,71032730817071915744944174),(161,873792345753075846),(162,873796743799586950),(163,124804368777350),(164,14905419600110310195234),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(168,136351924568119),(170,3772981326741597458334482080841774),(172,544997684231807032),(173,9335137978771412787357),(174,8120967223),(176,138555109113945),(177,344406966280499197356711591482811090935905),(181,911161350079068966706804981794),(182,100616656707630),(183,92919940833326),(184,1035927977437028391),(185,684613671598915609),(186,100616522227758),(187,76473192153253373153615987),(188,127004801294382),(189,1085496717980836020),(190,116561924391106),(191,846785747436581176239911788595),(192,13892771975),(193,14161207366),(194,307045703918259249557937823778),(195,896344759624742164809917399114),(196,1612345298024603689),(197,8486434621845811585070),(198,9335137998015080857772),(199,60149737269758787654810196241998233606),(200,7464521014881514695097006663639097),(201,8892172917275247042606),(202,623996742093032377855052742828),(207,563013732343971896),(211,20771641865699894035115444214281109538),(212,1085496716705767610),(213,102815948431406),(214,12987566294214372171873),(215,7637668199130117226542),(216,1085496717980688557),(217,102815813951534),(218,129205167022126),(219,1062978719373680686),(220,1121515617918664857),(221,60152698801175357777346493382708912175),(222,1053956124741828779),(223,136349911810107),(224,1053944578930204810),(225,12618554794365602693142),(227,102265185058871),(228,932345739991900206),(229,9335137998015013797935),(230,55497418982291310709802031334293692434),(231,76171477306278366437564558),(233,16107405340),(234,1135037413930401981),(235,76473708761182570667728943),(237,1841990940500246534),(239,58830449360938),(240,97318256042030),(241,97318255845422),(242,1139477232688496696),(243,94019452526638),(244,96768433111086),(245,96768432914478),(246,96768164479022),(247,995414828553617550),(248,8892366574258851520558),(249,299616249924855636294346489887),(250,69520872489714884996612142),(251,98968060395688),(253,34760380900124920679956558),(254,1396148323769171987),(256,284757040223120367769809960994),(257,33798608172834084806772845579677294219875745857570),(258,11289668611578937106450),(259,1035930172769361967),(260,76473192009125537338515503),(262,102816485367922),(264,1842129480039260170),(265,102816350888050),(266,11142887389289694806063),(267,7505118023555179703296150748282930),(268,819754100241612915),(269,238050978684959),(270,12483747871),(271,1040424983082360878),(272,220458792943692),(274,100066228879406),(275,1135020366265253985),(276,93469629595694),(277,842266599142613106),(279,824246153520562329),(280,1116996623853338792),(281,1116992773749702686),(282,139102986379445),(284,2028481148843671361931760944611362),(285,9335174030106943537182),(287,986354845357432854),(288,119860593377311),(289,6711271455),(290,224307083640908),(291,138554572144699),(293,1751918947952836614),(294,385062),(295,30790016974870),(296,103371201177208933120147526),(297,7707625170669437038700102800842828),(298,1116994974383554617),(306,8670987630975223283758),(307,9298194897142962077738),(309,61481926848964032129402066930538176562),(310,8633778820476687441948),(311,1116995521522630702),(312,136351656951838),(313,8634112174264918368306),(314,1121498023584948377),(315,131952066846817),(316,3449203),(317,253978),(320,72846525437937515333238830),(321,819740900598439990),(322,126456051998822),(324,792376532571739135308892430362),(325,986376289995808814),(326,914293953456300074),(331,842273747646120104),(342,3456935409417041433049152587507333585489354774),(343,136351925387319),(344,1135043460169924701),(346,255045873156951779398740230154),(349,385066),(355,4612231017211466883163),(356,33801217365467661710479232388333880489371964375074),(357,98967590625448),(359,1135043461647122529),(360,136355549462588),(361,299613227610234533879222730786),(362,2621496),(363,54978735783967),(364,34760307099634528222986271),(365,12987642871351694803002),(366,14942272559708702466054),(367,9335115471219240378523),(368,1058448727105191982),(371,986382336437338246),(372,106394770402106484743929953),(373,1950113617387208735),(374,66194370739048437453832234),(375,136905037275306),(376,63228026224662),(380,76473561155695439026552967),(381,563016481593196636),(382,6936818037214422122542),(385,4612203991214515150879),(388,11142887389281170939951),(389,126039851265290377382780954),(390,9298240006267967332398),(391,8560329705973458714759),(392,483357),(393,626472622134709627167352127603),(394,8080516178031825715357),(395,368669),(396,85219869425755),(397,6912860234),(398,9150301219222755262584),(400,932356186828955694),(401,450591),(402,98967926169768),(404,8634067138824709456076),(405,72544183288995390283014199),(406,8634058124470977789978),(407,63228496027733),(408,3911160149773885464586),(409,104580717454789895864975386),(410,76473745654670719161221198),(411,126454038577241),(412,1085496717511073962),(414,93469830922286),(415,72844680538322124657705006),(416,8486322022506594091054),(417,981897982156300426),(418,1053955576194228362),(419,1053962173263995018),(420,175929981108279),(421,113812742332462),(422,1630361895557636173),(423,932332544577445934),(426,7464223873909382567510261274869794),(427,70730646945145091423535298),(429,130307833176253),(430,7157994304219489812526),(432,6899902023371278147630),(433,1837523630058840140),(435,123323420671536547930841167),(438,76473192009122788559372335),(440,16107421751),(443,9187564032779477336240),(444,9335169526511208865992),(446,8855369502764541861934),(448,12618090917005437296662),(449,76473450376141908490027165),(452,203417369329699),(453,8892375600152152965314),(455,113812541005870),(457,76171477306278366437531848),(458,143617366974359995321851920390),(459,58639839069354975732744238),(460,1085466478256726062),(461,93700901424902233408290847),(462,60),(463,9335137998015014060238),(464,1139531664017686696),(466,1117025214578606279),(467,720663361822449710),(468,139104395567150),(469,9335115471219240435867),(470,71032915284523648157630511),(471,58830785044559),(472,7158183480145401430062),(473,6862968009424483991598),(474,157236269932555),(475,1747451637511463003),(476,189),(477,7158129427602614665262),(478,113254932537375),(479,8633918497493259206703),(481,71032730812578761746235438),(482,111832242766699426004688923),(483,12683960362),(484,8633913987295756763182),(485,1139547061341700301),(487,1117021357562339383),(488,188022394601542),(489,69521278336085707285266462),(490,188022394503190),(491,188021991850006),(494,1058448727910498350),(497,12684976175),(499,581891969423452990986741465134),(500,58639839069339032612814894),(501,9150580442949206417438),(502,486447589735653418),(503,932332544376094766),(504,58639654475795856079536174),(506,1585335794821455960),(507,129206509101195),(508,19194404895),(509,1558296054712647754),(510,6789226075724130082862),(511,1630431714076123171),(512,127007485648942),(513,86871888060446),(514,810742502202261534),(516,4612231017211802509372),(517,6912663599),(520,986399379404070995),(523,24696987749),(524,138549068783646),(530,96767157788718),(531,136904835711145),(533,8120967260),(535,8855274924974552252467),(536,450585),(537,16912957596),(538,9335169526510470668403),(539,138550679904315),(541,1139527816330846322),(542,113809588019246),(543,3758546975),(544,8670987648569691291695),(545,21475827753),(546,12987642871350889250913),(547,96723363845204846522581098),(548,4612231007314788188191),(549,4243165518151660650518),(550,12765628834750780792858),(551,846779545893888046),(552,66195846802871445372493870),(553,11142887365098558840862),(554,5301854230),(555,950359589014364275),(556,3547192),(557,1035914779405180958),(560,194620672491619),(562,129208120270962),(563,626472622171607639805521715247),(564,1859767),(565,15705333875),(570,124806650757288),(571,413),(572,157246270390430),(573,134702188298408),(575,6107160605),(576,1085468126920122414),(579,13208337187767436369967),(581,1139543212648358115),(583,129206508937262),(584,6774572423133676802713414434701318),(586,138550679396406),(587,119858981978143),(589,842260551560159278),(590,579414578187585191953046585391),(591,8597218666330316947502),(592,113812943659143),(593,4126125166683064173642484422404038145540980770),(594,71032435610619941236236334),(596,132506654679086),(597,16107610289),(599,13356005721448724906026),(600,777501304934764180010028122139),(601,203424281813093),(602,916146359718113004726369271838),(604,3449191),(605,111834936455217595212906546),(607,1053956123802296367),(608,23689682970),(610,1058449279075696686),(611,1058448728715903022),(612,563016481593114715),(613,8633923006042299793455),(615,54982024224799),(618,1396207697397170198),(619,128655343484975),(622,138553096110170),(623,76171514199766512648683714),(624,129207784562827),(625,76169189527141825707958298),(626,4612231017210325721117),(628,2535563673971511872201465128402971),(629,1135026963334512728),(630,1139539913509298381),(632,70729761325728686972256298),(633,132503030833198),(634,1035911483152261191),(635,37783396492990289057349692),(636,1139540460647653546),(637,9298240006267967209642),(639,9335137998015013806126),(640,202317723697256),(641,1892466),(642,8891893660009596911675),(647,842268248410013742),(648,1058448728111824942),(649,8634112117639264075814),(650,1062978719843835950),(653,1085462629361762350),(655,10469769275),(656,68312389427989571186147442),(657,16443138162),(658,134705409581170),(659,15235440754),(660,15235178610),(661,14161436786),(662,932341891231440942),(665,1139539913509019694),(666,53332421574685),(667,623996741834705890033129160819),(668,1441220608355950617),(669,1058470171138678830),(670,1035941174596796438),(671,136905372278830),(672,8634112156672665083962),(673,1139543212648267823),(676,9335137998013403193390),(677,1085494515199189038),(678,1058470170803527726),(679,8080516178031087247406),(680,626472622134709627167687671923),(681,2039922),(684,481935743771099215),(685,1499250),(687,136354878374003),(692,9335169526511543672879),(693,138552290164795),(694,1693419988130267192),(695,66195846811884692343840814),(696,1139547609687883957),(697,33800793651308889628624687626983645060412685484066),(699,9298276025716452368442),(701,1117024664419778615),(702,716157013416009774),(703,7018421895296153359916521843056666),(706,8670902060382340440110),(707,74961481332264697276071982),(709,347),(710,1711436585663037532),(711,1711436585663037500),(712,1121499673859096746),(713,68726725247035),(714,7637798826061446824050),(715,5906153494),(716,63228093358106),(718,1103511113872875566),(721,8486434619096227373102),(723,1117024662808436825),(724,138550680191030),(725,432),(726,581890458266155952502844833838),(727,7158178967747667476526),(728,8634062628076712550547),(729,4026982431),(730,58639839069339031471800366),(731,8634062628074497925234),(732,1117025214578606280),(733,8671005642624014049326),(734,2621500),(735,716158662482157614),(736,138555109081147),(737,579421831557904821953730363423),(738,132506721787950),(739,166029410254883),(740,20267261987),(741,15089887040847405711394),(742,428),(743,110024055992072573796343851),(744,720663361621123118),(745,3514655),(746,3547451),(747,37782916774058281973399612),(748,1116978477548707899),(749,8120623135),(750,9298276005923363708958),(751,3383583),(754,1058466322848145454),(756,13825916959),(757,626472622171607642005954617390),(761,4125806661722910743014263376384913609589063714),(762,1441218405171699737),(763,247605539200129040543652315146),(765,76171477058551791911370810),(767,56),(768,136351656583225),(769,3547439),(773,16644686006),(774,16644489368),(775,83016886444082),(777,9298275992726473170974),(778,3547447),(779,1116958684996821023),(780,21475860539),(781,136347495292959),(782,50033081270342),(784,14020088512500852293692),(786,70730204155700334916419614),(790,1024059),(792,3547457),(793,837753101695549498),(795,1585403420759261242),(796,1085496717980950733),(797,420),(799,11585037196439035723821),(802,138554169442363),(805,3514703),(806,9335169526508390031475),(812,9334926302439818911901),(813,491576),(814,7158178972145177116786),(815,1548344),(816,3514715),(817,8634058098081557733406),(818,1117005969500151865),(819,12766061198457352970266),(821,2080587798),(823,3514721),(829,842273747041992818),(830,842273747042099354),(831,1687747),(837,1035908187906162790),(843,16644489312),(844,517946396431958042),(846,1360143716006092842),(847,940872213253382008009491488797),(849,1540297597712261145),(851,136349642858551),(854,986375740105891990),(859,1080944184179867760),(867,424),(868,1116972981198831736),(869,15705358563),(871,157233854013466),(872,16912449615),(875,13893189767),(877,986372987299758102),(880,2040035),(881,702645111263797276),(884,13208413754460270772294),(902,175930249535544),(903,21475827767),(907,68725987041368),(918,8670987639222432776239),(925,12550750362),(930,563003285842886715),(938,1058466323049701515),(940,819735405792378934),(942,837749804301860922),(943,981897976048525402),(952,1135039063197065312),(954,15436898419),(956,130306021105862),(966,193522167455836),(968,13825916982),(973,139104396075177),(974,6715331001493094449206),(975,68725987016733),(976,16107618358),(978,6510043165),(1000,837768498281513018),(1004,66528238829624),(1008,70730278001253119375802483),(1014,136351656902713),(1020,986399381619105906),(1021,517970588104065103),(1025,121510666248348),(1026,76473708761182573486997692),(1034,4026916906),(1043,21475319837),(1051,517972787932479526),(1060,63779392733266),(1068,9335169523759611019379),(1075,517972787932512298),(1081,1139535512979595432),(1085,21475287081),(1088,4243188036700694315030),(1090,1117019159009239136),(1091,50583642456090),(1095,3449209),(1099,6936818044912748806259),(1104,517946946456313882),(1105,76171477202652686336131132),(1109,3039553),(1110,5132063720829219372387287820574835),(1111,3481959),(1112,106394770402113085169139809),(1116,991287),(1117,45084674809887),(1121,3547423),(1123,16644964472),(1127,8855419025868775497821),(1128,3579082731499056414794),(1130,113808983547975),(1132,13892698183),(1133,131953878376506),(1134,16107651130),(1135,166033168457775),(1137,70730241049186286936604787),(1139,166033436925999),(1141,6936818046562150465651),(1144,1103481976277581939),(1148,7490080713748104462364),(1149,1139543212648317130),(1151,1116992773749678110),(1152,1139513522008596634),(1154,1053968764360220768),(1156,1135007167763120182),(1161,86867861258262),(1162,8855473083357954695207),(1163,70730646661362233630933022),(1165,6899902032168378056819),(1167,1135020366264803416),(1168,1540284403572727833),(1171,1134987379708313724),(1172,80273610948704),(1173,6862904954082770862138),(1174,9334894774494520754291),(1175,1139531116141191322),(1176,3481903),(1179,104576031436796394391986205),(1184,981897978934206552),(1186,113261911728154),(1189,175930250043445),(1190,481917599077490714),(1192,3449175),(1194,1441288235905368170),(1196,16643784759),(1197,932332544376094855),(1200,1116992769656299574),(1201,136351656386614),(1202,3416445),(1203,1024029),(1204,136351656443961),(1207,463903200903553035),(1210,720663361889706131),(1211,1103484175300837491),(1214,986391133402873998),(1215,563003285842837578),(1217,842260551895662682),(1221,4026982425),(1223,136354072313945),(1224,3416411),(1225,4243233054552609906714),(1233,138550948626493),(1236,1035930179346415677),(1240,1711543788650594357),(1241,8633787858466026315806),(1242,1117024661197946937),(1244,981870487116439579),(1249,68723436503066),(1250,138553096110173),(1252,127007485706375),(1253,8486484158686758821927),(1255,1117005969499996217),(1256,1135037413930401964),(1257,623996742093032377854448730280),(1259,102816753819802),(1260,175938772664379),(1266,481918149437308975),(1267,3416435),(1272,126458535731405),(1273,932333094467453063),(1274,129207784136843),(1277,129207314800782),(1279,1966286),(1280,129207784038539),(1281,925756),(1282,1139543212648317098),(1284,138550948642846),(1285,981868287690743863),(1286,1139544862318485724),(1287,138555109113911),(1292,13355960682153647882282),(1296,13651108587333000847410),(1298,3481963),(1306,3416427),(1307,119860592648282),(1313,986391134678106271),(1316,716157561896435770),(1319,134702725243050),(1321,13892804747),(1323,102816485294234),(1329,103371644007166290231492690),(1331,7158183480144327598237),(1336,932332544376094859),(1338,15089999657227509891106),(1339,6789113473638415384724),(1340,3514711),(1341,108203325485551235583762511),(1348,981886983818403975),(1349,1139531665762771132),(1350,986375739837407374),(1352,1950190587563335711),(1354,9187577554574280925337),(1356,9298240006267967611082),(1358,1540284404378034201),(1361,981897978934206557),(1363,1135039612953886923),(1365,100066162573335),(1367,7870322672225898957079418149060642),(1382,120960977551507),(1384,19193585695),(1385,11807033183451094679607),(1386,120411087610010),(1389,48384014802966),(1390,8634112154473641828406),(1397,113810125013131),(1400,9298140884736309698590),(1408,1139544862318362829),(1424,15638061258),(1458,873796744135131270),(1460,13825351776),(1470,11437499272096421175334),(1471,132503836164269),(1473,1139531115805270173),(1477,1035927976296177703),(1484,128108541304966),(1485,126458401448070),(1493,85770296361021),(1494,1080990368231374945),(1496,1558308699096301594),(1498,1080977170870575134),(1505,113262180704314),(1509,131955221053470),(1513,986399381686542483),(1514,102816753819818),(1517,13825949754),(1520,138552290541665),(1528,9335137963375833579550),(1529,132503030800430),(1531,8634062630277010899082),(1533,16913121404),(1535,136353267253345),(1536,995415378242396298),(1537,9335151511563211866284),(1542,113259899002904),(1545,13826023521),(1546,128656685744225),(1549,1139544862318485692),(1557,6510313560),(1560,13825720350),(1563,16644243545),(1566,927825092632322126),(1567,128653061865561),(1568,85768349917243),(1569,824245599737683998),(1571,8634058125027780444298),(1583,13208386729564038815782),(1584,113260167438364),(1588,824246703410618515),(1589,579425459663898580501503492230),(1600,1116991675178483832),(1604,129207314800775),(1606,7158160953350030549130),(1607,139104396075184),(1629,1035941174596657182),(1631,1139513522210095258),(1636,927840490828922958),(1641,981897975645864011),(1642,8633913996085943459883),(1643,8043483057952845250653),(1647,1630433370859986986),(1662,720663362091032723),(1669,1085496716705767594),(1672,1139543211708489904),(1673,9187577559522083152025),(1678,11142315362309506523183),(1679,129206173704365),(1685,487304290122605574901487157182466651111458),(1686,68723436544042),(1687,1116992773615460380),(1689,9298276025712023183453),(1695,828746454143238233),(1696,252231819058208794),(1704,10552672637127211860092),(1726,842259452384034912),(1731,1139514620849135674),(1732,1139540462795194525),(1733,109411734719758510718410799),(1743,9150639005135377129515),(1747,8670956114573656211590),(1751,9150422813660022513722),(1756,1134990677303369817),(1760,9298212957725321977899),(1763,1058470170803527819),(1769,1053955570086527073),(1773,986388934446801043),(1774,11142950441879071055919),(1782,7158178974346951868550),(1783,136351924822074),(1799,58639839069354975732777094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be41ce834f1881 0xdf43e685ff04c2 0x17ca1bec9ff06e2 0x7fc15388df0ee6) (w 0x21ec2ff8223040e 0x180c23b86271406 0x108e31d82790b56 0xc2c00d80e10495)) (q (w 0x1adc5be81fd155e 0x2443eb8915104a 0xfdc25984230ef6 0x12dc11e87750882) (w 0x180c06385830ac2 0x18ec13c85ab0c2a 0xdf41b88553019a 0x11b428c40e1819a))) (q (q (w 0x121c405430b88e6 0x1584211846f107a 0xdc631d84b90b06 0x25bc0fe80a10495) (w 0x2df41fbc249155e 0x215c3eb8915085e 0x8f41b8877b108a 0x154c2d586150c06)) (q (w 0x3341be84b701c2 0x322454c808c81c3 0xd3c4d143718676 0x18b41308707073a) (w 0x18b46a8442f8bfe 0x108a231c5ab1186 0x9e418585610c5a 0x91c239c1ff0c76)))) (q (q (q (w 0x33425b820701c2 0x10c437740e186fa 0x230c5688750848f 0x154c066437d8b56) (w 0x48a070c0e10863 0x16ac46186cf0196 0xd7c27683348247 0x25fc06d8330890b)) (q (w 0x1c5c1c386cf07b6 0x48c3e584850fba 0x1f3c3e387cd0e6e 0x230c1af80e1096e) (w 0x48e3ba80cd0b56 0x18e4009833506f9 0x4c242433186be 0x118c31683308027))) (q (q (w 0x33407087750026 0x22c22541238246 0x5c1f782ff063e 0x420d80cb0696) (w 0x173433085e50f96 0x63ba80130fba 0xe1c2cc83db09d1 0x11043e5841b0e2e)) (q (w 0x1f3c3e687dd0002 0x1dd4009835f096e 0x609180cd01c2 0x28412581a10145) (w 0x2df41248aaf03fa 0x1e1c42e882b02ce 0xc2c2d586150c06 0x18b431d827903fe))))) (q (q (q (q (w 0x421784410147 0x3843ba80130246 0x175a000c431019a 0x1344266831f09a6) (w 0x6e455588808027 0x2a244ad412387b2 0x45c39b41818302 0x151460d41178f9a)) (q (w 0xa1c5f983250546 0x7f65028199191e 0x1b42143c00117b5 0x17540fe856b0c5a) (w 0xa1c0ff87750b56 0x7f600080e1019a 0x4bc1d38cfd0d15 0x7f60fe8430850f))) (q (q (w 0x1d440b383f70e19 0x11dc313872f0e8e 0xcc62d586150c06 0xfcc198809f0559) (w 0x3840e585ab0c2a 0x90419842ad847a 0x45c0ff830b055a 0x72c000863b04f2)) (q (w 0x9060fe80e10eea 0xab63e9831b0f91 0x18b440c831b10b9 0x3c396831f055a) (w 0x3843ba81cb0002 0x2f0a007c24103fa 0x4007802f0146 0x7f407087750396)))) (q (q (q (w 0x7ea000c0cd0aa6 0x1e0c2b9400f87be 0x17fc131825f04ba 0x189c13c830b0c5a) (w 0x5440ff84770c76 0x28e000847d096e 0x249a023c047002d 0x4bc01083a719fa)) (q (w 0xc744ba86c8819b 0x3860978021074e 0x203dc05900f5 0x2051c0a30a06) (w 0xfba000c0a30aaa 0x97410140a381f2 0x3e62ff8a0310f6 0x26cc10b84390805))) (q (q (w 0x1d1c20c863b04f2 0x40e381ff0646 0x7ec19184b483f7 0x18ec13c88dd03fe) (w 0x9ac47c41fb8002 0xc844d482a9080e 0x32c075802d1142 0x22c05183ef035e)) (q (w 0x2241e4815f0492 0x9e42d5861507e6 0xd7c0ff80010c76 0xac02441fd80ba) (w 0xdac34c80cb07de 0x7f4024c5a30332 0x27fc000823d00ba 0x138a0fec1fb11ba)))))) (q (q (q (q (q (w 0x1352101c0cb01d6 0x2241f783c90116 0x104210bc00100ba 0x15aa120c51d063e) (w 0x185410b832b06e6 0x7fc0fd82030b56 0x85e46e800103fa 0x24140c382410b25)) (q (w 0x80c10b87711076 0x31c51a863b04f2 0x23740ff81fb0002 0x174024418783fa) (w 0x23740fd8001047a 0x1cfa024c9ff030e 0xec3b241878646 0x228209dc13b0ed2))) (q (q (w 0x11dc31383490962 0x7ee0ff85ab0baa 0x217a0fec2070091 0x9e40ff830b0846) (w 0x22e431d804903fa 0x36244e542038002 0x5240b284d305ba 0x17fc43d81d906aa)) (q (w 0x347442b82851352 0x171c15182a5054e 0x80c0d1899313ca 0x8f40fe81ff0616) (w 0x180c23b86a50c4e 0x12431d82790b56 0x11cc22341498b06 0x11dc313823d10be)))) (q (q (q (w 0x7f40a480490002 0x68c68e826682cb 0x7f40b2820383fe 0x16ac30180490292) (w 0x5260a885550093 0x23fc15480e10e55 0x8f405381fb0d4e 0x1554053c5ff04c6)) (q (w 0x25520b2c0490292 0x11dc313823d0096 0x189c07c885e83fb 0x9e40ff830b08ee) (w 0x16ac30185c90c76 0x11f40fe856111ce 0x1242c185ab0c06 0x1260a4800102ca))) (q (q (w 0x52402488e70c89 0x59400085ab0c06 0x140a07cc5530093 0x12607c857b0092) (w 0x128a07cc8b9037d 0x218c3c1885b08be 0x13f40fd82a71172 0x9e418584b90b06)) (q (w 0x40a881ff0c76 0x29e0a880a70092 0x9543e68def03c9 0x168a0a4c23d0fb6) (w 0x304000823d037a 0x1c120b2c0490a06 0x205c180892101c2 0x22e453c883910b6))))) (q (q (q (q (w 0xabc0b285030b9a 0x29e0a480f9014e 0x1f6a070c3df03c9 0x22e405388630096) (w 0x367c03f40a78002 0x1f446c3857081f3 0xf6461584150a7e 0x12405380c1009e)) (q (w 0x52408b85528293 0x25d208bc7cd014e 0x841d3875d1256 0x45c1238149825e) (w 0x17fc18b82c8822f 0x12e413c85530a82 0x13f400087d30c76 0x1d6c05385610b06))) (q (q (w 0x45c38980490f9e 0x1a7208bc0a70aaa 0x15042514165833a 0x15842c1804909fa) (w 0x9e425c87cf0eb6 0x16ac30181650c76 0x43ea87d3014e 0x45c2aa80a70aa6)) (q (w 0x18fc1644117814e 0x3041918bf0833b 0x6f602480a70ac2 0x1e94392834f1829) (w 0x98400088330dfe 0x117c04d819c837f 0x28d425c85ab0baa 0x9e40ff830b018e)))) (q (q (q (w 0xa1a04dc25f0c76 0xc4439140218042 0x13f404d86fd0042 0x12405385610b06) (w 0x922010c5ff04c2 0xe243b98837079a 0x17fc0df80210272 0x16ac30a81ff037a)) (q (w 0x154c08b863b04f2 0x860538555014e 0x16ac30180010611 0x29c2aa8021022e) (w 0xbcc1c58b008043 0x8f46f785fa814f 0xaac50741178042 0x45e010811703f6))) (q (q (w 0x98437781490865 0x4e601081c70bfe 0x18b43c3809b10b9 0x13f409c86450bfe) (w 0x158400080210092 0x97c695409b822e 0x59c0b285ff04ba 0x1f3c3ea85410fa6)) (q (w 0x180c02484fd0eb6 0x431d84b90b56 0x12410180d28093 0x180c08b85610136) (w 0x12600080210b56 0x34e01c809b8aa6 0x36bc31985890fb1 0x9541a489a30292))))))) (q (q (q (q (q (q (w 0x11dc313823d0fb6 0x154c3e680210fba 0x12602480d30e6e 0x180c024823d0429) (w 0x1772024c0010b56 0x26c010823d0072 0x334219409b8092 0x842ff82610e0e)) (q (w 0x26e024862d0136 0x180c6e0869d10b9 0x26c00080210b56 0x137a000c0490c5a) (w 0x1c3c438404993e2 0x8411e84368137 0x8601081510b82 0x601085550001))) (q (q (w 0x1a940ac81290739 0x1cbc3a1874108ee 0xe43a587470e9e 0xff411a81548043) (w 0x16840d7897702ea 0x4ac086810f01ca 0x2ec2066c3ef00ba 0xda440d831f0b16)) (q (w 0x3342f28a890082 0x1743ba853b0a66 0x8942c283ef0196 0x12dc2c180210002) (w 0x424a87a88043 0xecc2558154819b 0x3940d781750392 0x228a069c3ef00ba)))) (q (q (q (w 0x34c4d18a890082 0x123c066858507de 0xe401083711412 0x2cc3a040218eea) (w 0xe400087350e9e 0x33600087a08167 0x241444288d90905 0x4dc02088351062)) (q (w 0x12e4059805d019a 0x1cd2010c0210c76 0x8401c80010ab6 0x34c2ad822481a7) (w 0x892010c0210002 0x157439a40d38002 0x8401c810d8002 0x43c2ae80d2821f))) (q (q (w 0x24243d840218042 0x3342ab802081a7 0xfc4051835c8043 0x28e1c7805d0112) (w 0x1cd2087c6190f85 0x31ac1b54117844a 0x1b4313810e8253 0x43d4801f08ee)) (q (w 0xd7c01c85530072 0x43e00081170042 0xc02d84e701a9 0x27ec39f40d58e9e) (w 0xf7c06a87510e2e 0x43c010800300b6 0xe43a080390e9e 0x3542ab810e81ab))))) (q (q (q (q (w 0x12f426983a481ab 0x45e1b4836b063e 0x43c2ab80d50165 0x35601085eb0167) (w 0x38c57582570451 0x28c1b483cb068e 0x43c01080d5026e 0x1f3206ac0b300ba)) (q (w 0x139438e40e38aee 0x4de41c883b1036 0x4dc001811b10e1 0x6bc1b480e5063e) (w 0x16141f7804700ba 0x35405985e501c6 0x3cc4154047821e 0xd3c0cc8c371386))) (q (q (w 0x11c0ba8a890452 0x1794065805d01c6 0x2cc2c283ef01aa 0x8406a81cf021e) (w 0x43c2ab80b300ba 0x43a010c10f0ab6 0xb42010c0210aba 0x1f043dc862d030a)) (q (w 0x1ea43ab87b50f7a 0x280a023c4b70002 0x1d0c3a3862d030a 0x1d2c3a787370e5e) (w 0x18b40b540b38072 0x20d4416883101ab 0x172423b86a50f9a 0x642071c5ab0c06)))) (q (q (q (w 0xb3c2ff839d0b06 0x256c083812b025e 0x10400480070162 0x110423b86a501c6) (w 0x8425b80b30eea 0x38c0208059008e 0x8402384b70166 0x18c15a40b3918e)) (q (w 0x11c059855a81c7 0x1ea402587ba808f 0x11c059c0210002 0x1cdc025874881cb) (w 0x3ce02380210072 0x1ba40d188d510cd 0x20e441889051066 0x12e402387cd106a))) (q (q (w 0x2152083c0210c76 0x21043ea885f01aa 0x180c2e484770d4a 0x10408340d58b56) (w 0x38c3ae410f81ca 0x239c0d287cf0fa6 0xe7406a8223038a 0x77403f8d9f0bfe)) (q (w 0x3cc023810f00a6 0x38e01085ab0c06 0x7e4041c0830bfd 0x236c0d1810f929a) (w 0x180c02380d5020e 0x32c02c80210b56 0x38c07280b112b6 0x43c43140d581e6)))))) (q (q (q (q (q (w 0x32c06a87db1b3e 0x180c07180b112b6 0x3cc02380210b56 0x11e072855b01ca) (w 0x1d4406ac4690395 0x11dc31387370c32 0x439a80470042 0x16ac30184530072)) (q (w 0x1832071c0390042 0x43ce8125025e 0x394413871081cb 0x11dc31380010f52) (w 0xdac17f83d481cb 0x22c2e68a7912c2 0x407180e50f66 0x7740d082b481cb))) (q (q (w 0xa94153806300fe 0x39402985bd0eb2 0x11dc2d586270c06 0x1ee43da87a901c6) (w 0x1f0a029c0210002 0x16f430c82a3100a 0x18e25084770c4e 0x39636b8cdf0b71)) (q (w 0x12840318cd50f76 0x1ea40638053146a 0x38c02380210002 0x1f6c00187cc80a7) (w 0xc742ec406380a6 0x2762079c003000a 0x1102083c77508ce 0x14c01080f308d2)))) (q (q (q (w 0x20ea087c0e300c6 0x18c087861901aa 0x14c02384770c4e 0x15042ad40d58042) (w 0x11c3ea8053022e 0x180c0018ddc821f 0x14c03184d70b56 0xb6a031c02101aa)) (q (w 0x18dc0d684150a86 0x19bc3ed80470f9a 0x21c206ac0210b9a 0xa2409782ab0212) (w 0x322406e802d0302 0x32c4f9805906d6 0x18c058895b01aa 0x11dc313804701c6))) (q (q (w 0x35602985ab0baa 0x28d40718059021d 0x37603180d5018e 0xfcc07581bb11f1) (w 0x341af81630ab6 0x1b5c0638a350942 0x175401682890552 0x189c4ad80cb0b56)) (q (w 0xbfc1ef83d108ee 0x11c05880dd06d6 0x29e4071806300b2 0x8406a80530b9a) (w 0x35436b84a10726 0x36031804701c6 0x346cf80e510c5 0x18c02380e30942))))) (q (q (q (q (w 0x8406a80c7146a 0x3ac6208288801b 0x1b5c1b58347005a 0x256c06584a106f2) (w 0x11c07180590162 0x11dc3138063000e 0x14c06a85ab0baa 0x3540e7800d01ba)) (q (w 0x18c02380e300b2 0x14041a985ce801b 0x1a8423085190aca 0x1fc2e5827f0cf2) (w 0x189c352860304f2 0x18ec15282a704d2 0x280c2ff84770b56 0x11e15584f6805b))) (q (q (w 0xe601c810d0019 0x1ea2029c55d0019 0x43da8757005a 0x9a41a88238805b) (w 0x17fc215819b054a 0xeb43d882bb1406 0x1ea425b847d005a 0x8400087b50eae)) (q (w 0x43de87c10f66 0x11a016c053001a 0xf404687c3082a 0x1ea4010807b0676) (w 0x1f041ef80390f5a 0x22ac2de40398002 0x117429782a30a2e 0x10540e58a0d03ae)))) (q (q (q (w 0x1c5c10083870f86 0x841af80390f62 0x341ef875708fa 0x1f0a01cc0010f82) (w 0xeb40e587b10e8a 0x1ea4010803908ca 0x43e0800d07be 0x14c01680010f66)) (q (w 0xb5a006c0530166 0x1cd4016c7b50eae 0x11e04480768073 0x332029caa706d1) (w 0xcd2031c00d0aae 0x1eb4006835f0352 0x43d484950002 0x1b400f855280ef))) (q (q (w 0x1ee000800d06be 0x335403d8d2d0f85 0x8400087a900ee 0x36006855700c6) (w 0xe74154826d0575 0x18e00689fe8043 0x30c203bc0b10ba1 0x8742f4407b801a)) (q (w 0x1e4203dc07b001a 0x4b203fc00d0002 0x32345f9801105be 0x28140db8c8f03c6) (w 0xea4273839f11f6 0x236031807b001a 0xc74059c0031251 0x4bc11783a718d2)))))))) (q (q (q (q (q (q (q (w 0x10cc066c0ab0b7e 0xc5ff40d580fe 0x1b6c045812d00ae 0x14c40b940dd81d6) (w 0x20e441d86f90556 0x37411340e38f9a 0x1fc0068c3701c6 0x14e437c40e381aa)) (q (w 0x22c43e688391076 0x39600686270cd2 0x23406a80e308ee 0x23603d807f0eea) (w 0xc12d841500f1 0x11dc33480e10f1a 0x1e42ec87da80f3 0x1f34413871c80f3))) (q (q (w 0x33423b862700f2 0xc364407980fe 0x4d403b828b1bb6 0x1c7206ac00d01ba) (w 0x20e437c81770bea 0x10d461b80d50f9a 0x11dc313807f00c6 0x1ec0468079001a)) (q (w 0x15c0e0822881ab 0x2f0a06ec00702ea 0x374011800d01e6 0x18c1d4807901aa) (w 0x8e046807b00fe 0x2f0c5f0850517fd 0x18c22280cd186e 0x1fc00684770cd2)))) (q (q (q (w 0xcbc169848280f3 0xc04310810b069a 0x241441982ab1296 0x202441c88311076) (w 0x189c03c87cd0eda 0x289445784770d9a 0x234011800d0d8e 0x2e0c141402380f6)) (q (w 0x130c01d831f0f62 0x119c56e87bb19aa 0x1b1c512862d0f86 0x1ea43d987af0f72) (w 0x343ba80630002 0x2f0c30c8be08003 0x72c23b8627005e 0x8c006877500c6))) (q (q (w 0x1f345c1851e805f 0x68c261831f004e 0x28943e689051066 0x345e140278d8e) (w 0x8407588e280f3 0xc003800900f2 0x16ac301802701f2 0x8c000800d005e)) (q (w 0x362c419402180f6 0x202440d8107120a 0x11dc31380630f9a 0x9e00686c7144a) (w 0x214396817b0685 0x2ac117812f01ce 0x18c0e580e5088a 0x19bc23b80010eea))))) (q (q (q (q (w 0x6013800d0b9a 0x460a804b00f1 0x340118021004e 0x157403f400180f6) (w 0x155c03f40018002 0xe0437e40018002 0x2062010c6f50dee 0x8e40487190f3e)) (q (w 0x603f80010ab5 0x43f4800d1825 0x51a006c27d0003 0x7d43fc854d00b6) (w 0x40da818b0676 0xcec2a687750ab6 0xbe4ff80278002 0x26d2025c8f11805))) (q (q (w 0x11dc31382d50c02 0x216c05d887080c7 0xd8422b8bf680f3 0x1ee0008a570542) (w 0x1fe2d588c308f1 0x2042c20b0001 0xafc000408d841a 0x33615e80008177)) (q (w 0x206ac1b50001 0x40c00040dd8cba 0x396080800081c7 0x2073c0f50001) (w 0x3ec00040eb81fe 0x3d614a800081e7 0x207cc2910001 0x3a400040f181e2)))) (q (q (q (w 0x3de07b800081d3 0x2076c0ed0001 0xa7400040fb8532 0x40614f800081ff) (w 0x2081c29b0001 0xa840004107858a 0x42e00682048213 0x2086c1ab0001)) (q (w 0x84c000410f8366 0x46e1078000822f 0x2092c28f0001 0xb04000412b8586) (w 0x4e61498000826f 0x20a4c9830001 0x293c000415193ae 0x5664be800082ab))) (q (q (w 0x20b1c22b0001 0xdb4000416586c2 0x5ae0068a4882cf 0x20b9c3b10001) (w 0xf7400041778786 0x606287800082f7 0x20c2cbd50001 0xa5c000419187d2)) (q (w 0x6763aa80008337 0x17da03ac0750001 0x2f4c00041a1801a 0x69665f80008347) (w 0x20d4c44f0001 0x35f400041ab88a2 0x6ce1cb8000835b 0x2068c0d10001)))))) (q (q (q (q (q (w 0x383c00041b58936 0x6ee17e8000836f 0x20deca670001 0x127400041bf877e) (w 0x71625280008383 0x20e3cdc70001 0x23ac00041c98cf6 0x73e44b80008397)) (q (w 0x20ebc4c50001 0x99400041e5898e 0x7ee2d8800083eb 0x20fec3150001) (w 0x13e400041ff8412 0x80e26580008403 0x205ec0bd0001 0x13fc00042058a2a))) (q (q (w 0x8262a48000840f 0x2105c5950001 0x19f4000420d8a22 0x84e2c88000841f) (w 0x210ac8730001 0x15bc00042178a9e 0x88e19f8000843b 0x2113c91b0001)) (q (w 0x148400041b18362 0x8be49680008457 0x211ac3e70001 0x16b400042398b3a) (w 0x62e0c580008483 0x2123c00d0729 0x940004249861a 0x7600e8000804b)))) (q (q (q (w 0x20c9c1930001 0x1cec00040298052 0x95e52b800084ab 0x212ec26f0001) (w 0x196400040338066 0x986521800084bf 0x2022c0450001 0x16bc0004087810e)) (q (w 0x7c60f8800084cb 0x2133c5b50001 0x37c000403f807e 0x146028800081bf) (w 0x20a0c1410001 0xb84000426b9bda 0x2e005800084db 0x63a057c0af0001))) (q (q (w 0x2404000400d801a 0x62c38000831f 0x460c0833d0021 0x60643184af10e1) (w 0x27c3e184af0f75 0x1b1c5128181047e 0x8e1b980228303 0x104c12d801904b1)) (q (w 0x57c151831f0cb6 0x2414289810303be 0x9ac0728833110a 0x156c00e82650082) (w 0x8fe0878199017a 0x24137c10f11c5 0x154412c40098082 0x22c3358bb484fb))))) (q (q (q (q (w 0x32c07a813904fa 0x1040ba810d0012 0x58434f807884fb 0x39c0e980231ba6) (w 0x11dc366827d0012 0x262ad8199017a 0x22bc4198a7b1061 0x20e4404855b0d8e)) (q (w 0x2f4017823f0012 0x394084400980fe 0xcc00e826b0166 0x244ff80238112) (w 0x2603f855700fe 0x216c431828d06d1 0x2fcc296402f84ba 0x74e4b4865a80f3))) (q (q (w 0xd145f98d11081d 0x35405d84350596 0xee408140bb821e 0xb5408e88fe847f) (w 0x16ac46184770c4e 0x9fe11f827d8196 0x16c01889f102f9 0x20cc48282ec82fb)) (q (w 0x1e42958bf68507 0x4942af80dd0376 0x354087827f01ea 0xee407d40798012) (w 0x9b403082268377 0x19a406282e880c3 0x9fe48f847707b2 0x9fc46180930e81)))) (q (q (q (w 0x72c014822d0b56 0x39407c81450432 0x6ec03080cb01ce 0x243ba8207011e) (w 0x2812047c02700f2 0x18c42de4093842a 0x8664b4843e81f3 0x19cc22287b30e82)) (q (w 0x8745f9809301f2 0x3ec08482a301ce 0x67429381c6843b 0xeec0b782411b4e) (w 0x45c1cc81f703d2 0x9c047821d011a 0x23e03c800903e2 0xe6400a849f0b89))) (q (q (w 0x7c411382570212 0x1e4004827d033b 0x103c1ad8508838f 0x127c0b7814b0086) (w 0x7a41dd817303d6 0x23408b839903ee 0x1e404781c70376 0x182021c00903e2)) (q (w 0x16cc65d406181aa 0x19c0dc8aab07aa 0x61432b858107b2 0xa8c16680f902aa) (w 0x2aac29e407981aa 0x23c42c083d90372 0x39403c81cb01f6 0x81c140806101ce))))))) (q (q (q (q (q (q (w 0x354013833905de 0x242a986e103e2 0x2e6c1b540618086 0x2b541bb817d03c6) (w 0x1b8a03cc92f009e 0x44c2cb8db912ce 0xa0c0628aab0266 0xee408181f9045a)) (q (w 0xdac17f8b990056 0xc940a885470b02 0x1342858bf303c6 0x12417b8ad513a2) (w 0x7c40ce819900f2 0x10c044855300c2 0x259c38440498012 0x16a4367804d8ea2))) (q (q (w 0x19a03cc5ab1186 0x7c411d804f01b2 0x12406580e700f2 0x12602180090aa6) (w 0x141c56683590fc1 0x545f984ad1a22 0x13e0818553034a 0x2fdc471807d047d)) (q (w 0x124021855302ca 0x8ec026406180c2 0x18406580e7128a 0x124021800903e2) (w 0x88c3ba81408087 0x12606a81e50392 0x53c014817504b1 0x3ec04982cd030a)))) (q (q (q (w 0x3940d584f30336 0x12040fe804901c6 0xee40d9402981aa 0x238a024c043003a) (w 0x43c05d83450346 0x83c0f4404d886a 0xa42ab83a9009a 0x6540b6825880c3)) (q (w 0x238c08d81fb13a6 0x155c014810d021e 0x8fa030c25500c2 0x1842798bf30336) (w 0x2402480618ab6 0xb9c01140498086 0x3843a04023803a 0x97412d811d032a))) (q (q (w 0x5d421281ed04b2 0xeec08680f504ca 0x3942d588c30196 0x10c01485570092) (w 0xfac48940678012 0x96404580ad0cd6 0xbd43f085ff04b6 0x7841928265115a)) (q (w 0x39401180cb0272 0x66c014804901c6 0x10d40338bf309e6 0xa602180090aae) (w 0x2a03cc0b30d91 0x38c07280790052 0x19c5f984f30092 0x2600480430aae))))) (q (q (q (q (w 0x2e23b86690889 0x2fec00589670e39 0x39401180e70012 0x10c2ab804901c6) (w 0x34a004c0430ab6 0x42005c3df02ba 0x95c084814500b6 0xdcc405402382c6)) (q (w 0x1ec401d87ae8053 0x27d40bb40438f72 0x1240b281768093 0x63c1e281de80cf) (w 0x9e4408871908be 0x3fc40781990c76 0x32047c719020e 0x2dc3a0409380d2))) (q (q (w 0x26e40fc818e815b 0x154c3678a210196 0x63205bc81b0f66 0x35450284e70402) (w 0x15b421481a6818b 0xacc4b2888f0b1a 0x67c314862b056e 0x20ac298826305aa)) (q (w 0x34e3d887691042 0x34c16385db0f85 0x3143ba84cd09a6 0x34e06a803303e2) (w 0x46206cc5db0f61 0x2b442ef866907ea 0x32c0f880c507be 0x34c06c818b0046)))) (q (q (q (w 0x2403f80d50066 0x106c260878c81c7 0x32c06c80e30f86 0x3140c580d30046) (w 0xcc004807f03e2 0x19bc3c6402381aa 0x2bc447f82d50c5e 0x31406a80330046)) (q (w 0x8e004807f03e2 0x5542c782a30425 0x282c0dc85810a5e 0x134c415843f04b6) (w 0x17844b280d505de 0xc1c12540d395a2 0x36c20d83b710ba 0xe241eb83fb01ae))) (q (q (w 0x12cc06983871762 0x178c4c889e712a2 0xc7c04f8ad10bc2 0x34e06a86e109a2) (w 0x1bb406cc2391529 0x234415183e10426 0x1f0c1c3841b0026 0xc7c2a987b1003e)) (q (w 0x38e06a86e109a2 0xf8410980d90dc9 0x48c00988d10546 0x1cfc5788751070e) (w 0xa0418f80e301a6 0x154c37082ef09a2 0x31406a8d0b0046 0x4e004807f03e2)))))) (q (q (q (q (q (w 0x4c2011c2190f65 0x36c210841f060e 0x2ec41fd83d701ae 0x17842f1899112a2) (w 0xc7c04f8ad1070e 0x8c2a986e109a2 0x20b43b6881b1076 0x4c3d987411062)) (q (w 0x1fc0f880c501aa 0x30c0f240138012 0x8243ba852900e6 0x8e06a8a0509ce) (w 0x1f0a033c77500cd 0x22e44144073941e 0x18c42b382d48187 0x1ec42d5871700aa))) (q (q (w 0x1cc19187b50f82 0x9c401184b709fa 0x1a5c004807f0026 0x2400980670aa6) (w 0x66445c802e8027 0x8c45c80328047 0x20a413180e08047 0x16c0188382805f)) (q (w 0xc608380870876 0x1c443d889630a69 0x1d3c47f80e080ab 0x157c01880550646) (w 0x3ba018c07f0012 0x1b42ba8579014e 0xc434b405b86be 0x1fc009800900b6)))) (q (q (q (w 0x16e26d81a08063 0x172a011c0130045 0x914318894b0886 0xdec2d584db07ca) (w 0x1ec43e182c70e2e 0x1d5c3da87bb0f82 0x2400980310046 0x25fc1d182448047)) (q (w 0xda426d831f0b96 0x26c41bd887b04a6 0x21c469988630e2e 0x21343c1825d1052) (w 0x11dc31886cd1172 0x2400980310b56 0x110c53a40238046 0xf9422482450c62))) (q (q (w 0x1c5c20d837b0b56 0x1cd43e087b10f86 0xc401187570f6a 0xd6459040238012) (w 0x7c4286850b13a2 0xc7c1c3897e810f 0xa8c0768100818b 0xe740f180850e12)) (q (w 0x1b5c1b4814f12ce 0x14fc04380c5080a 0x62c0c383230ea2 0x4c01880230012) (w 0x482043c07f03e2 0x26c41ce82b714ea 0x1c5c20d837b0312 0x1ec456e87c30bfe))))) (q (q (q (q (w 0x21c3ab87b50f72 0x1b1c31886cd115e 0x158400485ab08ee 0x154c00980310046) (w 0x17fa011c0ad0046 0xc634b80230cca 0x298c1c4821106c5 0x36c067808f06de)) (q (w 0x12cc53c8497070e 0x15fc065863b04f2 0x173433085ab1186 0x20c405b8832810f) (w 0x230c0f8823b010e 0x154c31d82790b56 0x12f44d8805a810f 0xc9c1da841b0312))) (q (q (w 0x1ebc3e180430bfe 0x1ed43dc87bb15ba 0x230c31884970646 0x22bc23b86cd0b56) (w 0x10e2a986c7144a 0x1cfc57883870c49 0x10e04385530086 0xed408f8cd30125)) (q (w 0x206c4048833120a 0x289402187b30e82 0x154c2d586c71186 0x8c03f80090062) (w 0xc01940138026 0x1c0024023803a 0x35401181770092 0xce23f871c8063)))) (q (q (q (w 0x7429d80d1035a 0x206c3a087750026 0x280413640438012 0xc402181770092) (w 0x156c00980090eea 0x97409440438026 0x740118003021e 0x2cc05780328047)) (q (w 0x422019c81b003a 0x7e4019810f14a6 0x20c431d82791442 0xbea019c8331036) (w 0x181c110842109b2 0x14641c2838d0216 0x20ec298894b1092 0x16ac318823d0066))) (q (q (w 0x206c416863b04f2 0x1d0441c89051066 0x4c00480430046 0x16e3af80bc8067) (w 0x289409d85a705b1 0x2eb405e80290d8e 0x2f45da8dd300b6 0x16e1ef82d88053)) (q (w 0xe142ac407f8eca 0x76c1258245076e 0xffc1b783b500d2 0x305451b807f064e) (w 0x28942d588c30966 0x1fe31d82790d8e 0x6c03f83df07a5 0x3b40a7401b8006))))))))) (q (q (q (q (q (q (q (w 0x146c640817501e2 0x1cac240822904aa 0x218c01d89370332 0x97442d8829102e) (w 0x28942e686610e9e 0x24014801b0d8e 0x6e01980430026 0xed400683050c39)) (q (w 0x2414669880900d2 0x1d04418881b1066 0x1b1c4618a250036 0x2402180330b56) (w 0x4c2ab80130ab6 0x5409581a88013 0x17411a834a801b 0x166200ac35f0027))) (q (q (w 0x15c136401b883a 0x1832014c5bb0482 0x6411580dd0afa 0xa4365808907de) (w 0xce004855f01d6 0x10e40b89cf01c1 0x1a643183cf01c1 0xf7c61b857d0001)) (q (w 0xb9c130400181d6 0x5640da852b00ae 0x1b6c20a808b081a 0x3ac2db80011856) (w 0x157c07580290066 0x15f437c40018012 0x254415186a304ce 0x242af863b03a6)))) (q (q (q (w 0xc0403fc8390f66 0xcc00088311012 0x4a000c00901d6 0x4e004835f0b76) (w 0x13bc68f8c010b49 0x3ec046852508ea 0x122442d4033842a 0x1b1c1ef83c1115e)) (q (w 0x30c0398717110e 0x57c01989c50d2e 0x51c02b817b041a 0xeec009804908ba) (w 0xa406580e901ee 0x2411280d50b76 0xd1a009c0010abe 0x311c00b83571516))) (q (q (w 0x199c00b403380ba 0x30ac330898f02c2 0x3a406589c50b9a 0xac1f781390066) (w 0x168c1a5805d0252 0x2400080130316 0x126004822512b2 0x183c0fc865f0205)) (q (w 0x15c2be812d0fda 0x2445f9850a80e7 0x10c1f6837309a6 0x6940068069005e) (w 0x157c03980dd04ca 0x2400980490002 0x89412a810f0332 0xf7c4a0400d8012))))) (q (q (q (q (w 0x1cac20e844c805f 0xbc4148863102e 0x198400680cb01d2 0x4c02480010b9a) (w 0xebc404400d8012 0x34418881b1066 0x600980490002 0x4b4006c0a504c9)) (q (w 0xd2412e825515a6 0x157c03982670546 0x4e00484770c4e 0x89400980e90889) (w 0x12400084770cd2 0x3a403f40138012 0x74c41d83011756 0x400988311012))) (q (q (w 0x2da2000c0090092 0x28c03080bd0082 0x4004821701d6 0x1dd401880228027) (w 0x30dc17840238ab6 0x5ac1f7808b0156 0x742ad80231036 0x2c402b812c8047)) (q (w 0x6c38c402f800a 0x2fcc012401b900e 0x64c11481ed026a 0x156c00d8373017a) (w 0x2c402b817500ee 0x3a407980f700f2 0x96011802f0196 0x1fec24185631091)))) (q (q (q (w 0x156c22f88af070e 0xc0440d88330d8e 0x20e440481c51062 0x240098023004a) (w 0x286419b40018002 0x1b1c36d8a25187e 0x2d940cc8a8d0456 0x1b2c0448341035e)) (q (w 0xda418f808b004e 0x3ac1f7801900ba 0x3ac1f7843d0012 0x14fc27d40138012) (w 0x81420681f70b36 0x95c3ba845703ea 0x35401481e503ae 0x6600480eb0002))) (q (q (w 0xe44000804f13fd 0x8e004807d01d6 0x9d40118d3f123d 0x89454e8c0d0d5a) (w 0x2fdc0fd837f00e2 0x1ec06f810d04ca 0x173453c80eb0002 0x154c00980190012)) (q (w 0x13d461e40238002 0xdfc04580b90db6 0x15c2be8bf702b2 0x4c00c8023000e) (w 0x1be2009c00901d6 0x64405282a31316 0x2241f7843d1252 0x5fa011c00901d6)))))) (q (q (q (q (q (w 0x6641768bf706fe 0x3ac03d890501be 0x202418088330f66 0x962e68a791062) (w 0x3ac01283b904cd 0x243d980230032 0x60c0ac40258026 0x94003805717ee)) (q (w 0x8c00c88090602 0x3ac00987b31062 0xac09440138012 0x62c1f7826d0696) (w 0x19c014401980ba 0x109c0cb40238032 0x9613a81a50596 0x9e2978d1313fd))) (q (q (w 0x7e404282730596 0x9940f381e3004a 0x240968001021a 0x7dc0138272804b) (w 0x42412b822f03f2 0x4bc4a083d9004a 0x4c00c80230002 0x252011c009024e)) (q (w 0x8c606402587c2 0x240098019004a 0x8400681088047 0x37c011808b16ca) (w 0x6401285cd14f2 0x3182006c0090026 0x2fec606812f12ce 0x4c00c8025024e)))) (q (q (q (w 0x89a006c00d0012 0x22c01080a504ca 0x173453c8025001a 0x154c00480130032) (w 0x94010400d8002 0x15f4096808b0aa6 0x17340068a7900ae 0x4c00480010032)) (q (w 0x240798032801b 0x208c14680168043 0x168c0cc85991042 0x4e401089c50aa6) (w 0x4c00080150b46 0x3407980e90196 0x335c08a40178012 0x3cc07480cb0292))) (q (q (w 0xdd400d402381ee 0x3a406580130037 0x154c0048017001a 0x4e4010400d8002) (w 0x640c580150b46 0x27142cc40158012 0x32c006881b002a 0x24009801901d2)) (q (w 0x1242004c0010aa6 0x192c0508099065e 0x173448280b90ab2 0x1ecc03383871066) (w 0xc0440d876d105a 0x242a988311012 0x155c0008013001a 0x95c00840018002))))) (q (q (q (q (w 0x3609283128013 0x1eec3e184090f79 0x66407f40118f82 0x5630989168027) (w 0x263c4b183871175 0x5e2e68a7904a2 0x66000840104c9 0x6404280d50019)) (q (w 0x1eca006c10d047e 0xc7c0c040218736 0x972012c1a30102 0x5c17f836b0016) (w 0x16ac30a8021004a 0x3406a82710332 0x8fc0fc81250032 0x494086804a8017))) (q (q (w 0x214189400d81aa 0x354092810d001a 0x3f401288e2801b 0x173433782710042) (w 0x2c00685ab0c2a 0x494087819903f2 0x428180d5047e 0xd24008400b84aa)) (q (w 0x3fc00482a304ba 0x1ecc21684f68013 0x1f043e1871112c6 0x12343bc81d4801b) (w 0x14a008c50d0a16 0x440f1836b091a 0x12a416581a50206 0x43400580d50002)))) (q (q (q (w 0x5e4c784ea8023 0x100413280850021 0x2c00084a90596 0x3541374011821a) (w 0x86191874e8033 0x27c53b8c3715b5 0x8c41518233001a 0x12a41658237019a)) (q (w 0xdfc00c81fb021a 0x2c0008bf70176 0x354008810f021a 0x69425482ca804b) (w 0x170c3d74027821a 0xc0c41440298f86 0x3244388863102e 0xa8c11980250052))) (q (q (w 0x35400880270206 0x20ea012c0010016 0xc3a013c82b00b6 0x1e344dc402b894e) (w 0x98c22c8d410ce6 0xc62158740805f 0xc2019c4f10f61 0x56c0198021005e)) (q (w 0x99426981790056 0xe84042859f082a 0x12a402682cb08f6 0x4340cc800b0002) (w 0x7e400880d508d6 0x93a010c025024a 0x30c4014809f04c6 0x21400c853703f2))))))) (q (q (q (q (q (q (w 0x400584a90596 0x440108025021a 0x13cc5bf401181aa 0x8600881088033) (w 0x3fc12b801903ed 0x400580210a96 0x9f400085030022 0x5c4e281148017)) (q (w 0x42ae800a8023 0x5e2aa80008017 0xfc281400b8016 0x2c000810d0033) (w 0x74424981e88043 0x1441178249039e 0x96000800b0042 0x9423b86270011))) (q (q (w 0x2c0108051045e 0x2600085030002 0x400481570031 0x87c0a640098016) (w 0x3dc0798001021a 0x2400c80218016 0x42aa800b0002 0x4dc064800c8013)) (q (w 0x97411780ff0546 0x5c028810d0a36 0x2c00080510042 0x157400085030012) (w 0x2d40ec40018002 0xb5a004c6c71262 0x2e23b86a5082e 0x363b9883d05d5)))) (q (q (q (w 0xe4000832308b5 0x44407f40178002 0x40888a048033 0x4e41d540218eea) (w 0xe7c50284e711f6 0x5c2aa8270804b 0xb400040178646 0x200bc0170e6a)) (q (w 0x157400b40298ad2 0x17240058a908057 0x2f2c00085ab0c06 0xb62e482d68017) (w 0x23ea017c557002d 0x1dd4438885b00de 0x1e6c0cd81028063 0x940cc88150546))) (q (q (w 0xce0d88001140a 0x7cc04e8097006d 0xc0422a827b0b9a 0xcc42e88510f0e) (w 0xc625b87750062 0xde664819b0349 0xdc0a983c710b1 0x281401284e70332)) (q (w 0x5c0d880311032 0xac3ba802f0016 0x1c47140258002 0x9ec06581ff0006) (w 0xc441682ea8063 0x186c2d586030b92 0x7e418582ea8063 0x9e4001800702ce))))) (q (q (q (q (w 0x16ac30185c90c76 0xea003c27b0196 0x26e440d81070026 0xc400388331062) (w 0x9ec06580c7146a 0x342d540078c36 0x1e00380008027 0x1724003885105d5)) (q (w 0xef400085ab0c06 0xac0008017004a 0xc040e64007805e 0x186c000402580ca) (w 0x173432580248063 0x9ec2d586030b92 0xc14123402588aa 0x11bc236830b0906))) (q (q (w 0x252c01283b50436 0x1724032800d0062 0x174c11e845504f6 0x16ac30186310b9a) (w 0x431d82790972 0x3600083bd096e 0x317c01a8169048d 0x11bc23688410616)) (q (w 0x186c4a580130486 0x115413d85c900ca 0x12e42d586030c62 0x341de863b04f2) (w 0x4017802b000e 0x5a003c017047a 0x2c01587750066 0x172c1b38740801b)))) (q (q (q (w 0xe742ff82b704d2 0x18c400687511296 0x1cbc2e685ab0cde 0xbc3a7873d0e86) (w 0x310c615400d800e 0xdfc19484150e82 0x4e3a389b31092 0x168420a8c2b0e81)) (q (w 0xe742ff82a30ace 0x5c21a80130a5e 0x1c017874f0056 0xc6a005c00b001a) (w 0x1cf4006800b0cc6 0x1d44003802b0e8e 0x414085400b800e 0x252c00a884900d6))) (q (q (w 0x18c400585830a62 0x1d3c00685ab1366 0x1d0c0158747005e 0x5c11e80070e5e) (w 0x11c42808844800f 0x9ac0df400b88de 0x20a006c0010112 0x3ec0cc814300ea)) (q (w 0x9ac0008a030546 0x5604480470027 0x18ec13c84b30059 0x42d58603002a) (w 0x1c00e8017000e 0x1e1c0134015802e 0xfe4006402590e2 0x12ea006c5cd0ba6)))))) (q (q (q (q (q (w 0x9e16b813d027e 0x419d805f06d1 0x185a016c4e1003a 0xb431d82790966) (w 0x1c017802b0eea 0xa40138001002e 0x54000802d0966 0xac31d82790eea)) (q (w 0x9e00b8007005e 0xee40fc864d0405 0x218c42d88291442 0x133a014c63b04f2) (w 0x9e425980290006 0x12014c01d0c76 0x20e415888290632 0x2414264881a800b))) (q (q (w 0xa401280050006 0x18ec13c84b3003a 0xac013801d001a 0x1c00b8001002a) (w 0xc3a04005805e 0xac2ab874f003a 0xe00b8005000e 0x1613083e30205)) (q (w 0x1e1ce82a30031 0x411381990011 0x5c40ee40098aaa 0x932006c5ab0c06) (w 0x155400082771716 0x32004c0030012 0x1664412400d8aaa 0x3a40068835119e)))) (q (q (q (w 0x24065800301d6 0x18c004c5570002 0x161358004801b 0x180c15180450025) (w 0x3400185ab1406 0x1adc1dc80448027 0x3400180130122 0x205c00788068027)) (q (w 0x2c020847d06e6 0x245b484770d4a 0x20d2005c013001a 0x34004800b017e) (w 0x404480048017 0x280c15181b6800b 0x2ac61b81c28027 0x29e40098a710116))) (q (q (w 0x2c00280090b9a 0x3a009c003001a 0x21a4412804108fa 0x140098845106a) (w 0x24001800b06be 0x256c4ff4005801a 0x3400180050162 0x2e2ae8078800b)) (q (w 0x3dc005801d13fd 0xc006800501e6 0x122c1cf40058012 0x1c0004009800a) (w 0x1c0758008800f 0x32c2aa80110006 0x3ac2e6866101d2 0x1372004c003000e))))) (q (q (q (q (w 0x84005c9c50b32 0x3a406580050012 0x26001800701d6 0x8a006c40b0df9) (w 0x6c196400f81d6 0x4455183328023 0x32c00485cd0cc2 0xc00380eb01d2)) (q (w 0xa8c4c5800c8013 0x7bc05385a10372 0x1b42bc801f0aea 0xd7c00089c90abe) (w 0x3c005800300b2 0x32c00285cd0cc2 0xc00380eb01d2 0x335c2cc40058012))) (q (q (w 0x24002801d0292 0x3cc07580e901ee 0xe00180070196 0xc2ad40058aa6) (w 0x260018502800f 0x2e00380050c19 0x256a003c007002d 0x3604481c10152)) (q (w 0x32007c12f0379 0x2c001800101d6 0x2c097825e801b 0x4e00280628023) (w 0x16e2005c00f0015 0x14305400f9006 0x3c2a18000800b 0x154c008803d09ce)))) (q (q (w 0x4c00280030012 0x148c17c4009800e 0x30425f82030416 0x4001855300aa) (w 0x18c42de82a30d2e 0x154c004800d0b56 0x1400380030022 0x26c3e140018026)) (q (w 0x2c2ff8d2f0572 0x16ac31885bd0546 0x1c00180010aa6 0xb8c000c0030ab6) (w 0x1617280008007 0xd92000c67f0001 0x280010006 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h32 h43 h55 h59 h61 h95 h96 h107 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4100,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1251,(R Z2302 u61 61),Z3540⟩,⟨Z486,Z1453,Z2610,Z3789⟩,⟨Z663,(R u43 Z1763 43),(R (R Z2881 u24 24) u55 55),Z3936⟩,⟨Z970,(R u43 Z2065 43),(R Z3123 u128 128),Z4012⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1297 18),Z2337,Z3596⟩,⟨(R u43 Z532 43),(R (R Z1499 u95 95) u125 125),(R Z2671 u36 36),Z3817⟩,⟨(R (R Z750 u7 7) u31 31),Z1854,(R u123 Z2941 123),Z3954⟩,⟨Z1037,Z2117,(R (R Z3226 u125 125) u128 128),Z4030⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4143,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1355,(R Z2381 u112 112),Z3642⟩,⟨(R Z613 u68 68),Z1534,(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,Z2997,(R Z3972 u112 112)⟩,⟨Z1074,(R u43 Z2172 43),Z3318,Z4048⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4159,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u32 Z1400 32),Z2511,Z3739⟩,⟨Z638,(R u34 (R u1 Z1669 1) 34),Z2776,Z3886⟩,⟨Z924,(R (R Z1984 u7 7) u55 55),Z3071,Z3991⟩,⟨Z1156,(R u43 Z2230 43),Z3462,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4105 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1264,Z2320,Z3560⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨Z670,(R Z1769 u36 36),(R (R Z2908 u104 104) u119 119),Z3940⟩,⟨(R u18 Z985 18),(R u43 Z2077 43),Z3196,Z4016⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1316 82),Z2343,Z3615⟩,⟨Z543,(R u32 Z1503 32),Z2680,Z3829⟩,⟨(R (R Z774 u95 95) u111 111),Z1867,(R u123 Z2953 123),Z3958⟩,⟨Z1044,(R u34 Z2131 34),(R u63 Z3235 63),Z4034⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1367 u31 31) u59 59),(R u63 Z2392 63),Z3684⟩,⟨(R Z617 u68 68),Z1546,Z2736,Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z3010,Z3976⟩,⟨(R u18 Z1094 18),(R u43 Z2181 43),Z3327,Z4053⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1412 32),Z2538,Z3758⟩,⟨Z647,(R u98 (R u65 Z1695 65) 98),Z2782,Z3921⟩,⟨Z936,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3091,Z3997⟩,⟨(R (R Z1177 u95 95) u119 119),Z2242,Z3467,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4109,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1274,(R Z2327 u125 125),Z3575⟩,⟨Z518,Z1479,(R u123 Z2634 123),Z3803⟩,⟨Z713,Z1791,Z2912,Z3944⟩,⟨(R u82 Z1007 82),Z2097,(R Z3200 u61 61),Z4021⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),(R Z4135 u112 112),(R (R u4 (R Z165 u2 2) 4) u36 36),(R (R u4 (R Z165 u2 2) 4) u36 36)⟩,(R u82 Z1325 82),Z2361,Z3619⟩,⟨Z555,(R u32 Z1512 32),Z2694,Z3837⟩,⟨(R (R (R Z827 u72 72) u96 96) u112 112),Z1875,Z2966,Z3962⟩,⟨Z1058,(R u98 Z2151 98),(R u63 Z3267 63),Z4040⟩⟩,⟨⟨⟨Z340,Z4151,Z340,Z340⟩,Z1381,(R u63 (R u43 Z2399 43) 63),Z3719⟩,⟨Z626,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z2752 u119 119) u125 125),Z3875⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1916 34) 40),Z3017,Z3980⟩,⟨(R u82 Z1113 82),(R (R u43 Z2191 43) u59 59),Z3335,Z4058⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4167,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1428,(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨Z652,(R u98 Z1732 98),Z2793,Z3926⟩,⟨Z950,(R u40 (R u8 Z2015 8) 40),(R Z3096 u59 59),Z4003⟩,⟨Z1212,(R (R Z2271 u107 107) u112 112),Z3493,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4113,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1285,Z2331,Z3589⟩,⟨(R u43 Z528 43),(R (R Z1495 u95 95) u125 125),Z2647,Z3809⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z3949⟩,⟨Z1023,(R Z2112 u107 107),Z3222,Z4026⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4139 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1332 82),Z2365,Z3635⟩,⟨Z565,(R u32 Z1516 32),Z2707,Z3847⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,Z2989,Z3967⟩,⟨Z1069,(R u98 Z2161 98),(R u63 (R u32 Z3271 32) 63),Z4044⟩⟩,⟨⟨⟨Z344,Z4155,Z344,Z344⟩,(R Z1388 u95 95),(R u40 Z2452 40),Z3733⟩,⟨Z632,Z1659,Z2761,Z3882⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),(R u127 (R u123 Z3055 123) 127),Z3984⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2223,Z3359,Z4062⟩⟩,⟨⟨(R u65 Z449 65),(R Z1443 u96 96),(R u98 (R u82 Z2586 82) 98),Z3774⟩,⟨Z657,(R u98 Z1740 98),Z2804,(R Z3931 u112 112)⟩,⟨Z962,(R u40 Z2025 40),(R u123 Z3105 123),Z4008⟩,⟨Z1235,Z2294,Z3524,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4101,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1254,Z2307,Z3543⟩,⟨Z488,Z1455,(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z664,(R u43 Z1764 43),Z2898,Z3937⟩,⟨(R u18 Z972 18),(R u43 Z2067 43),Z3177,Z4013⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4128,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1299 18),Z2339,Z3602⟩,⟨Z533,Z1500,(R Z2673 u36 36),Z3823⟩,⟨Z752,Z1855,(R u123 Z2942 123),Z3955⟩,⟨Z1038,(R u34 Z2119 34),(R (R Z3227 u125 125) u128 128),Z4031⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4144,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1363 u31 31) u59 59),(R u63 Z2385 63),Z3651⟩,⟨Z614,Z1535,(R (R Z2726 u55 55) u61 61),Z3859⟩,⟨(R u82 (R u65 Z862 65) 82),Z1900,Z3003,Z3973⟩,⟨Z1076,(R u43 Z2174 43),Z3321,Z4049⟩⟩,⟨⟨⟨Z406,Z4160,Z406,Z406⟩,(R u32 Z1401 32),Z2513,Z3741⟩,⟨Z643,(R u98 (R u65 Z1689 65) 98),Z2778,Z3918⟩,⟨Z926,Z1997,Z3085,Z3992⟩,⟨Z1158,(R u43 Z2233 43),Z3463,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1267,(R (R Z2323 u111 111) u125 125),Z3561⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R u123 Z2622 123),Z3797⟩,⟨Z671,Z1778,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3941⟩,⟨(R u82 Z997 82),(R u43 Z2080 43),Z3197,Z4017⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4132,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1319 82),Z2344,Z3616⟩,⟨Z544,(R u32 Z1504 32),Z2690,Z3830⟩,⟨(R (R Z775 u95 95) u111 111),Z1868,(R u123 Z2954 123),Z3959⟩,⟨Z1051,(R u34 Z2134 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4036⟩⟩,⟨⟨⟨Z244,Z4148,Z244,Z244⟩,(R u123 Z1371 123),(R u63 (R u43 Z2394 43) 63),Z3686⟩,⟨Z618,(R Z1547 u96 96),(R (R Z2747 u119 119) u125 125),Z3868⟩,⟨(R u82 Z901 82),(R u40 (R u34 Z1906 34) 40),Z3013,Z3977⟩,⟨(R u82 Z1103 82),(R u43 Z2183 43),Z3328,Z4055⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4164,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1413 32),Z2539,Z3759⟩,⟨Z648,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2783,Z3922⟩,⟨Z937,(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3092 u59 59),Z3998⟩,⟨(R (R Z1179 u95 95) u119 119),Z2265,Z3488,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4110,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1280,(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨(R u43 Z519 43),Z1481,(R u123 Z2635 123),Z3805⟩,⟨Z718,(R Z1796 u107 107),Z2922,Z3945⟩,⟨(R u82 Z1009 82),Z2100,(R Z3201 u61 61),Z4022⟩⟩,⟨⟨⟨Z194,(R Z4136 u112 112),Z194,Z194⟩,(R u82 Z1328 82),Z2362,Z3620⟩,⟨(R Z560 u107 107),(R u32 Z1513 32),Z2695,Z3840⟩,⟨(R (R (R Z828 u72 72) u96 96) u112 112),Z1877,Z2968,Z3963⟩,⟨Z1063,(R u98 Z2154 98),(R u63 (R u32 Z3268 32) 63),(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z341,Z4152,Z341,Z341⟩,(R u123 Z1382 123),(R u63 (R u43 Z2401 43) 63),Z3721⟩,⟨Z628,(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),Z2753,Z3879⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1917 34) 40),(R u127 (R u123 Z3045 123) 127),Z3981⟩,⟨(R u82 Z1115 82),(R (R u43 Z2193 43) u59 59),Z3337,Z4059⟩⟩,⟨⟨(R u65 Z443 65),Z1436,(R u34 (R u18 Z2561 18) 34),Z3764⟩,⟨Z653,(R u98 Z1735 98),Z2794,Z3927⟩,⟨Z951,(R u40 Z2019 40),(R u123 Z3099 123),Z4005⟩,⟨Z1215,Z2276,Z3495,Z4093⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4124 u112 112),Z88,Z88⟩,Z1286,Z2332,Z3591⟩,⟨Z529,(R (R Z1496 u95 95) u125 125),Z2652,Z3810⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z3951⟩,⟨Z1025,(R Z2114 u107 107),Z3223,Z4027⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4140 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1337,Z2374,Z3637⟩,⟨Z575,Z1525,Z2719,Z3848⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,Z2990,Z3968⟩,⟨Z1070,(R u98 Z2163 98),(R u63 (R u32 Z3273 32) 63),Z4045⟩⟩,⟨⟨⟨Z345,Z4156,Z345,Z345⟩,Z1394,(R Z2458 u16 16),Z3735⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),Z2762,Z3883⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),(R u127 (R u123 Z3057 123) 127),Z3985⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u43 Z2224 43),Z3422,Z4063⟩⟩,⟨⟨(R u65 Z450 65),(R Z1445 u96 96),(R u98 (R u82 Z2587 82) 98),Z3784⟩,⟨Z658,(R u98 Z1742 98),Z2805,Z3932⟩,⟨Z964,(R u40 (R u8 Z2026 8) 40),(R u123 Z3106 123),Z4009⟩,⟨Z1239,(R Z2297 u61 61),Z3536,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4102,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1256,Z2309,Z3553⟩,⟨Z497,Z1464,(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨Z665,Z1765,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3938⟩,⟨(R u18 Z974 18),Z2070,Z3194,Z4014⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4129,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1303 18),Z2341,Z3613⟩,⟨Z539,(R u32 Z1501 32),Z2678,Z3826⟩,⟨(R Z772 u111 111),Z1860,Z2947,Z3956⟩,⟨Z1039,(R u34 Z2122 34),(R Z3228 u125 125),Z4032⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4145,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1364 u31 31) u59 59),(R u63 (R u43 Z2388 43) 63),Z3661⟩,⟨(R Z615 u68 68),Z1536,Z2732,Z3860⟩,⟨(R u82 (R u65 Z864 65) 82),Z1901,Z3004,Z3974⟩,⟨(R u18 Z1081 18),(R u43 Z2177 43),Z3323,Z4051⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4161,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1406 32),Z2525,Z3745⟩,⟨Z645,(R u98 (R u65 Z1692 65) 98),Z2779,Z3919⟩,⟨Z934,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3086,Z3993⟩,⟨Z1161,Z2235,Z3464,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4107,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1268,(R (R Z2325 u111 111) u125 125),Z3572⟩,⟨Z513,(R (R Z1473 u31 31) u61 61),(R u123 Z2628 123),Z3799⟩,⟨Z700,Z1779,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3942⟩,⟨(R u82 Z998 82),Z2083,(R Z3198 u61 61),Z4018⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4133 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1322 82),Z2345,Z3617⟩,⟨Z546,Z1509,Z2691,Z3833⟩,⟨(R (R Z776 u95 95) u111 111),Z1872,(R Z2963 u125 125),Z3960⟩,⟨Z1053,(R u98 Z2145 98),(R u63 Z3265 63),Z4037⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4149,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R u123 Z1376 123),(R u63 Z2396 63),Z3716⟩,⟨Z621,(R Z1552 u96 96),(R (R Z2748 u119 119) u125 125),Z3873⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),Z3015,Z3978⟩,⟨(R u82 Z1107 82),(R u43 Z2185 43),Z3331,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4165,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1418,(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨Z650,(R u98 Z1730 98),Z2787,Z3923⟩,⟨Z948,(R (R Z2010 u111 111) u119 119),(R Z3093 u59 59),(R Z3999 u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2269,Z3489,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4111,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1282,Z2329,Z3579⟩,⟨(R u43 Z522 43),Z1490,(R u123 Z2640 123),Z3806⟩,⟨Z722,(R Z1798 u107 107),Z2932,Z3947⟩,⟨(R u82 Z1011 82),Z2109,Z3220,Z4024⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4137 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1329 82),Z2363,Z3632⟩,⟨(R Z562 u107 107),(R u32 Z1514 32),Z2697,Z3841⟩,⟨(R (R (R Z829 u72 72) u96 96) u112 112),Z1880,Z2969,Z3964⟩,⟨Z1064,(R u98 Z2157 98),(R u63 Z3269 63),Z4042⟩⟩,⟨⟨⟨Z342,Z4153,Z342,Z342⟩,(R u123 Z1383 123),(R u63 Z2402 63),Z3722⟩,⟨Z630,(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),Z2755,Z3880⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),(R u127 (R u123 Z3049 123) 127),Z3982⟩,⟨(R u82 Z1120 82),(R (R u43 Z2195 43) u59 59),Z3339,Z4060⟩⟩,⟨⟨(R u65 Z446 65),Z1440,(R u98 (R u82 Z2577 82) 98),Z3765⟩,⟨Z654,(R u98 Z1736 98),Z2800,Z3928⟩,⟨Z960,(R u40 (R u8 Z2020 8) 40),(R u123 Z3100 123),Z4006⟩,⟨(R (R Z1229 u72 72) u96 96),Z2283,Z3496,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1288,Z2333,Z3594⟩,⟨(R u43 Z530 43),(R (R Z1497 u95 95) u125 125),Z2656,Z3813⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R (R Z1850 u68 68) u104 104),(R (R Z2938 u59 59) u61 61),(R Z3952 u112 112)⟩,⟨Z1027,Z2115,(R (R Z3224 u125 125) u128 128),Z4028⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4141,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1341,Z2375,Z3639⟩,⟨Z597,Z1532,(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,Z2991,Z3969⟩,⟨Z1071,Z2166,(R u63 (R u32 Z3274 32) 63),Z4046⟩⟩,⟨⟨⟨Z346,Z4157,Z346,Z346⟩,(R u32 Z1395 32),Z2488,Z3737⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),Z2767,Z3884⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),(R u127 (R u123 Z3062 123) 127),Z3986⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u43 Z2226 43),Z3445,Z4064⟩⟩,⟨⟨(R u65 Z452 65),Z1447,Z2594,Z3786⟩,⟨Z659,(R u98 (R Z1745 u66 66) 98),Z2859,Z3934⟩,⟨Z966,(R u40 (R u8 Z2031 8) 40),Z3111,Z4010⟩,⟨Z1247,(R Z2299 u61 61),Z3538,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4104,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1262,Z2311,Z3559⟩,⟨Z498,(R (R Z1469 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3793⟩,⟨Z669,(R u43 Z1766 43),(R (R Z2907 u119 119) u128 128),Z3939⟩,⟨(R u18 (R u4 Z984 4) 18),(R u43 Z2076 43),Z3195,Z4015⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1306 18),Z2342,Z3614⟩,⟨Z541,(R u32 Z1502 32),Z2679,Z3828⟩,⟨(R (R Z773 u95 95) u111 111),Z1866,(R u123 Z2952 123),Z3957⟩,⟨Z1043,(R u34 Z2125 34),(R Z3229 u128 128),Z4033⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1366 u31 31) u59 59),(R u63 Z2390 63),Z3665⟩,⟨(R Z616 u68 68),Z1545,Z2733,Z3861⟩,⟨(R u82 (R u65 Z866 65) 82),Z1903,Z3007,Z3975⟩,⟨(R u18 Z1083 18),(R u43 Z2179 43),Z3325,Z4052⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4162,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1407 32),Z2537,Z3756⟩,⟨Z646,(R u98 (R u65 Z1694 65) 98),Z2781,Z3920⟩,⟨Z935,(R (R Z2006 u104 104) u111 111),Z3087,Z3994⟩,⟨Z1167,Z2236,Z3465,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1273,(R (R Z2326 u111 111) u125 125),Z3574⟩,⟨Z517,Z1478,(R u123 Z2629 123),Z3800⟩,⟨Z701,Z1782,(R (R Z2911 u104 104) u128 128),Z3943⟩,⟨(R u82 Z1000 82),Z2096,(R Z3199 u61 61),Z4020⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4134 u112 112),(R Z139 u68 68),(R Z139 u68 68)⟩,(R u82 Z1323 82),Z2354,Z3618⟩,⟨Z550,Z1510,Z2692,Z3835⟩,⟨Z804,Z1874,Z2965,Z3961⟩,⟨Z1057,(R u98 Z2148 98),(R u63 Z3266 63),Z4038⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4150,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,(R u123 Z1377 123),(R u63 Z2398 63),Z3718⟩,⟨Z622,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R Z2750 u119 119) u125 125),Z3874⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),Z3016,Z3979⟩,⟨(R u82 Z1109 82),(R u43 Z2188 43),Z3333,Z4057⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4166,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1423,(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨Z651,(R u98 Z1731 98),Z2788,Z3924⟩,⟨Z949,(R u40 Z2013 40),(R Z3094 u59 59),(R Z4000 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2270 u107 107) u112 112),Z3491,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4112,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1283,Z2330,Z3582⟩,⟨(R u43 Z525 43),(R Z1494 u95 95),(R Z2643 u119 119),Z3808⟩,⟨Z724,(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z3948⟩,⟨(R Z1021 u68 68),(R Z2111 u107 107),Z3221,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4138 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1331 82),Z2364,Z3633⟩,⟨(R Z564 u107 107),(R u32 Z1515 32),Z2700,Z3843⟩,⟨Z830,Z1881,Z2972,Z3965⟩,⟨Z1065,(R u98 Z2160 98),(R u63 Z3270 63),Z4043⟩⟩,⟨⟨⟨Z343,Z4154,Z343,Z343⟩,(R u123 Z1387 123),(R u40 Z2446 40),Z3724⟩,⟨Z631,(R u32 (R (R Z1632 u16 16) u24 24) 32),Z2756,Z3881⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R u127 (R u123 Z3051 123) 127),Z3983⟩,⟨Z1129,(R (R u43 Z2196 43) u59 59),Z3341,Z4061⟩⟩,⟨⟨(R u65 Z447 65),(R Z1442 u96 96),(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨Z656,(R u98 Z1739 98),Z2802,Z3930⟩,⟨Z961,(R u40 (R u8 Z2021 8) 40),(R u123 Z3101 123),Z4007⟩,⟨(R (R Z1234 u72 72) u96 96),Z2285,Z3517,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1290 18),Z2335,Z3595⟩,⟨(R u43 Z531 43),(R Z1498 u125 125),(R Z2670 u36 36),Z3816⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z1852,(R u123 Z2940 123),Z3953⟩,⟨Z1032,(R Z2116 u107 107),(R (R Z3225 u125 125) u128 128),Z4029⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4142,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1343,(R Z2377 u112 112),Z3641⟩,⟨(R Z612 u68 68),Z1533,(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,Z2992,Z3971⟩,⟨Z1072,(R u43 Z2171 43),Z3317,Z4047⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4158,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u32 Z1399 32),Z2499,Z3738⟩,⟨Z637,(R u34 (R u1 Z1668 1) 34),Z2768,Z3885⟩,⟨Z917,Z1958,(R u123 (R Z3068 u107 107) 123),Z3990⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u43 Z2229 43),Z3460,Z4079⟩⟩,⟨⟨Z455,Z1452,Z2598,Z3787⟩,⟨Z660,Z1746,(R u40 Z2871 40),Z3935⟩,⟨Z967,Z2064,Z3112,Z4011⟩,⟨Z1248,(R Z2300 u61 61),Z3539,Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
