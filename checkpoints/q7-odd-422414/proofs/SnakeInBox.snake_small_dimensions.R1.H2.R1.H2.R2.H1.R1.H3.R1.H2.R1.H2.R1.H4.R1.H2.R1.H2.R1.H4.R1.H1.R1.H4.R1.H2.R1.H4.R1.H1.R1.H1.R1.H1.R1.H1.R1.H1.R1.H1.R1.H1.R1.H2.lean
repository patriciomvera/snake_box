import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2082451 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737953558569) (lf 62129454063665) (lf 141838208024582)) (node (lf 10403111059) (lf 1679561) (lf 139104664527069) (lf 10403111059)) (node (lf 106113677893785) (lf 16309182611) (lf 128658296356966) (lf 106113677893785)) (node (lf 15906218125) (lf 16242262243) (lf 15906218125) (lf 15906218125))) (node (node (lf 13355901063) (lf 103366643826842) (lf 63228495937586) (lf 13355901063)) (node (lf 83573018345606) (lf 14564335817) (lf 3326245) (lf 83573018345606)) (node (lf 127005338443943) (lf 5906153494) (lf 127005338443943) (lf 127005338443943)) (node (lf 62125695688721) (lf 66527500755017) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13624369291) (lf 139101174472891) (lf 136905641320629) (lf 13624369291)) (node (lf 10537361555) (lf 5436448781) (lf 3309929) (lf 10537361555)) (node (lf 15637749927) (lf 1810635) (lf 15637749927) (lf 15637749927)) (node (lf 133602945179827) (lf 1117024664621220008) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 79174434898054) (lf 9298010295745849426076) (lf 66528238960696) (lf 79174434898054)) (node (lf 6936696433977169445004) (lf 1712209) (lf 1425454) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 16980353181) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443154611) (lf 68727060930637) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 9799024774) (lf 35737953443865) (lf 62129386946608) (lf 9799024774)) (node (lf 14161436819) (lf 1630279) (lf 139104597409980) (lf 14161436819)) (node (lf 105563922071696) (lf 5973385237) (lf 105563922071696) (lf 105563922071696)) (node (lf 26391433527310) (lf 57181517430822) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 92919001391241) (lf 35738222026781) (lf 134156727894226) (lf 92919001391241)) (node (lf 119307817394325) (lf 14564270217) (lf 3162419) (lf 119307817394325)) (node (lf 100617059360903) (lf 729161) (lf 100617059360903) (lf 100617059360903)) (node (lf 62126769446953) (lf 13282196226605859799080) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 112710479093899) (lf 139100906021037) (lf 139104933028053) (lf 112710479093899)) (node (lf 12550627475) (lf 15906480331) (lf 3252619) (lf 12550627475)) (node (lf 58827026571307) (lf 1663131) (lf 58827026571307) (lf 58827026571307)) (node (lf 102816619585683) (lf 59380809351210) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 114908697059469) (lf 35738222010401) (lf 136905574121688) (lf 114908697059469)) (node (lf 8117414155484147122316) (lf 663569) (lf 1884262) (lf 8117414155484147122316)) (node (lf 837765199746654346) (lf 6241787937) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 31339772796967) (lf 139104396091627) (lf 31339772796967) (lf 31339772796967)))) (node (node (node (lf 4764852231) (lf 32989308665898) (lf 16175169744) (lf 4764852231)) (node (lf 117108525703317) (lf 581639) (lf 3187075) (lf 117108525703317)) (node (lf 1482925) (lf 14832836821) (lf 1482925) (lf 1482925)) (node (lf 11745444006) (lf 127558852821190) (lf 11745444006) (lf 11745444006))) (node (node (lf 2885902347) (lf 68723570860061) (lf 2007157) (lf 2885902347)) (node (lf 972861642219094152) (lf 7181262859) (lf 3342661) (lf 972861642219094152)) (node (lf 819750800968704134) (lf 8120901657) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 32439284441139) (lf 136904835915977) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 1171471) (lf 106115557073053) (lf 1117027414004367540) (lf 1171471)) (node (lf 51131384569883) (lf 14027432077) (lf 100065222246416) (lf 51131384569883)) (node (lf 58827026554891) (lf 6241820701) (lf 58827026554891) (lf 58827026554891)) (node (lf 837769598330101906) (lf 130307900137643) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 936836693155233928) (lf 35738154893344) (lf 2072701) (lf 936836693155233928)) (node (lf 2214830105) (lf 132505178546321) (lf 2031736) (lf 2214830105)) (node (lf 3288703019) (lf 6174670880) (lf 3288703019) (lf 3288703019)) (node (lf 30790016974870) (lf 139104127639725) (lf 30790016974870) (lf 30790016974870)))) (node (node (node (lf 10134610055) (lf 103916399648939) (lf 64329148555315) (lf 10134610055)) (node (lf 3691175955) (lf 14027399367) (lf 3162395) (lf 3691175955)) (node (lf 56628540137479) (lf 5973368855) (lf 56628540137479) (lf 56628540137479)) (node (lf 35737416622125) (lf 127008761233574) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 10403045515) (lf 68723839311901) (lf 13724918087124272185396) (lf 10403045515)) (node (lf 32437539397651) (lf 128656552321162) (lf 3342675) (lf 32437539397651)) (node (lf 7046766631) (lf 136903761928345) (lf 7046766631) (lf 7046766631)) (node (lf 63225878437907) (lf 132506789159081) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 3154239499) (lf 139100905906333) (lf 66528306077785) (lf 3154239499)) (node (lf 103914654638235) (lf 5436432399) (lf 1277980) (lf 103914654638235)) (node (lf 129204361732267) (lf 16980353237) (lf 129204361732267) (lf 129204361732267)) (node (lf 3825639445) (lf 1062978719843958954) (lf 3825639445) (lf 3825639445))) (node (node (lf 3422773267) (lf 12953551008) (lf 68727262249052) (lf 3422773267)) (node (lf 2214797329) (lf 7718215763) (lf 131953878499386) (lf 2214797329)) (node (lf 11611234445) (lf 194620672491619) (lf 11611234445) (lf 11611234445)) (node (lf 12282380438) (lf 139104127393965) (lf 12282380438) (lf 12282380438))))) (node (node (node (node (lf 1138823) (lf 66524816023607) (lf 62129655578704) (lf 1138823)) (node (lf 12013723795) (lf 1745097) (lf 139104664527037) (lf 12013723795)) (node (lf 106113677893777) (lf 133055135768722) (lf 131957099724906) (lf 106113677893777)) (node (lf 1433647) (lf 1892455) (lf 1433647) (lf 1433647))) (node (node (lf 13356032135) (lf 103366643761306) (lf 134706483716307) (lf 13356032135)) (node (lf 100065692762246) (lf 15638077641) (lf 3211559) (lf 100065692762246)) (node (lf 100616656707719) (lf 5503500310) (lf 100616656707719) (lf 100616656707719)) (node (lf 35737416605713) (lf 66528037642313) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 13624500363) (lf 103916399665309) (lf 139104664576213) (lf 13624500363)) (node (lf 102814874558603) (lf 7315628109) (lf 3244397) (lf 102814874558603)) (node (lf 15637749897) (lf 1810587) (lf 15637749897) (lf 15637749897)) (node (lf 102816485367955) (lf 1925227) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 95667109314694) (lf 9298023808193998979228) (lf 66528238829624) (lf 95667109314694)) (node (lf 8117288054694580748428) (lf 663629) (lf 1490998) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 139103053717661) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443220149) (lf 68727060930605) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1543577607) (lf 66524816023593) (lf 132507057856721) (lf 1543577607)) (node (lf 7748434236364146507923) (lf 598087) (lf 139104597278908) (lf 7748434236364146507923)) (node (lf 160532187676712) (lf 7852499029) (lf 160532187676712) (lf 160532187676712)) (node (lf 26391433494542) (lf 56631426072614) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 110511187435657) (lf 68723839311931) (lf 134156727894194) (lf 110511187435657)) (node (lf 119307280490633) (lf 15638012041) (lf 3350935) (lf 119307280490633)) (node (lf 127005875364007) (lf 991321) (lf 127005875364007) (lf 127005875364007)) (node (lf 62125695639569) (lf 136905372803303) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 95118293082253) (lf 139100906021021) (lf 139104933028021) (lf 95118293082253)) (node (lf 12550627467) (lf 13758980237) (lf 3187075) (lf 12550627467)) (node (lf 58827831877675) (lf 120960373571738) (lf 58827831877675) (lf 58827831877675)) (node (lf 133603213631667) (lf 59380809154602) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 720655664502898824) (lf 35738221944865) (lf 16712106216) (lf 720655664502898824)) (node (lf 8117414157133615890572) (lf 7583965201) (lf 1917034) (lf 8117414157133615890572)) (node (lf 1053937981860438154) (lf 5973352481) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 31339772796951) (lf 132507057873101) (lf 31339772796951) (lf 31339772796951)))) (node (node (node (lf 2617434119) (lf 32989308665882) (lf 16175136976) (lf 2617434119)) (node (lf 954862087519248530) (lf 127007083520135) (lf 3195139) (lf 954862087519248530)) (node (lf 12081004712) (lf 16443449557) (lf 12081004712) (lf 12081004712)) (node (lf 11745443982) (lf 127558852821158) (lf 11745443982) (lf 11745443982))) (node (node (lf 10403029131) (lf 68723839311925) (lf 68727597867123) (lf 10403029131)) (node (lf 972865490711134344) (lf 1486246156249423882) (lf 3162443) (lf 972865490711134344)) (node (lf 1035923583082487942) (lf 8120901705) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 63225878454323) (lf 136904835915945) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 1140973579) (lf 139101174472877) (lf 1135041812513849524) (lf 1140973579)) (node (lf 51131384569869) (lf 15906611405) (lf 105562780467216) (lf 51131384569869)) (node (lf 10994736874783114616842) (lf 8389369933) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1089971177462849682) (lf 129758144512202) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 936836693155217544) (lf 35738154827808) (lf 68727329366109) (lf 936836693155217544)) (node (lf 35736342732817) (lf 131955422757064) (lf 2064508) (lf 35736342732817)) (node (lf 4094009387) (lf 5906235424) (lf 4094009387) (lf 4094009387)) (node (lf 30239925518358) (lf 139104396091597) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 11208351879) (lf 103916399648923) (lf 64329148424243) (lf 11208351879)) (node (lf 3691175943) (lf 14564270279) (lf 3178789) (lf 3691175943)) (node (lf 10847144907794660253702) (lf 5973270551) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 35737416622121) (lf 1908841) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 11476787339) (lf 106115557187765) (lf 13724936103172250435636) (lf 11476787339)) (node (lf 32437539397643) (lf 1679437) (lf 3318163) (lf 32437539397643)) (node (lf 3825606697) (lf 136354006204616) (lf 3825606697) (lf 3825606697)) (node (lf 11289920813158069854226) (lf 136904835670185) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 3154239495) (lf 9298023808194401697964) (lf 66528305946681) (lf 3154239495)) (node (lf 121506840682651) (lf 5369315398) (lf 105563585773596) (lf 121506840682651)) (node (lf 102815948431499) (lf 14832803997) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852204085) (lf 129207784521898) (lf 7852204085) (lf 7852204085))) (node (node (lf 5570256915) (lf 12953551008) (lf 68727262249020) (lf 5570256915)) (node (lf 4362346521) (lf 7718199315) (lf 131954281152576) (lf 4362346521)) (node (lf 15906218155) (lf 133606435250403) (lf 15906218155) (lf 15906218155)) (node (lf 12282282134) (lf 1080994218401956012) (lf 12282282134) (lf 12282282134))))) (node (node (node (node (lf 1204359) (lf 66524279136281) (lf 62129655578672) (lf 1204359)) (node (lf 14161207443) (lf 1745101) (lf 139104127525053) (lf 14161207443)) (node (lf 106113677861009) (lf 1744981) (lf 138554572243056) (lf 106113677861009)) (node (lf 26941189316623) (lf 57731273252903) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 22541129293831) (lf 102816283967642) (lf 134706483716275) (lf 22541129293831)) (node (lf 119307280507029) (lf 14027399305) (lf 3244331) (lf 119307280507029)) (node (lf 127005875314855) (lf 1777753) (lf 127005875314855) (lf 127005875314855)) (node (lf 62126769446957) (lf 66528037642281) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 7453250302387237781643) (lf 139100906021045) (lf 139104664576181) (lf 7453250302387237781643)) (node (lf 10537361547) (lf 14027432139) (lf 3309941) (lf 10537361547)) (node (lf 1400875) (lf 1728715) (lf 1400875) (lf 1400875)) (node (lf 133603213615283) (lf 59930564976683) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 2951623176328392572936) (lf 1581121) (lf 66527433523256) (lf 2951623176328392572936)) (node (lf 8117414157133615939732) (lf 663625) (lf 1523770) (lf 8117414157133615939732)) (node (lf 129204361715851) (lf 139103053652125) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443154581) (lf 13429734148749316948012) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 2617319431) (lf 66524816023577) (lf 132506990739664) (lf 2617319431)) (node (lf 86321931657363) (lf 6912811079) (lf 139104060407996) (lf 86321931657363)) (node (lf 1417385) (lf 14564368595) (lf 1417385) (lf 1417385)) (node (lf 25841342136334) (lf 128108608643239) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 900812294115631238) (lf 33539064504349) (lf 134156727763122) (lf 900812294115631238)) (node (lf 720660063086346376) (lf 1663051) (lf 3178821) (lf 720660063086346376)) (node (lf 127005338427527) (lf 729113) (lf 127005338427527) (lf 127005338427527)) (node (lf 62126769446929) (lf 132506789404873) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 112710479126669) (lf 106115557138589) (lf 136905641074869) (lf 112710479126669)) (node (lf 1286173) (lf 14832771277) (lf 3219847) (lf 1286173)) (node (lf 32438747488267) (lf 1810525) (lf 32438747488267) (lf 32438747488267)) (node (lf 133602945163411) (lf 130307900334283) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 936828446616682632) (lf 35737953509409) (lf 16712106200) (lf 936828446616682632)) (node (lf 1318945) (lf 7583965201) (lf 1966192) (lf 1318945)) (node (lf 1053944578930204810) (lf 6174736464) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 30239992635415) (lf 132507057873069) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 11208302727) (lf 32989308600346) (lf 132506990739664) (lf 11208302727)) (node (lf 1237015) (lf 13423403142) (lf 3326211) (lf 1237015)) (node (lf 1368103) (lf 16443482325) (lf 1368103) (lf 1368103)) (node (lf 11745411214) (lf 1044962122311188646) (lf 11745411214) (lf 11745411214))) (node (node (lf 11476770955) (lf 35738221912093) (lf 68727597867093) (lf 11476770955)) (node (lf 972865490711117960) (lf 15772262603) (lf 3342667) (lf 972865490711117960)) (node (lf 1035927981128999046) (lf 8120901657) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 32439284424723) (lf 136905372803273) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 1140973575) (lf 139101174472861) (lf 1135043461982617780) (lf 1140973575)) (node (lf 3394471143134332141588) (lf 14832738445) (lf 1245208) (lf 3394471143134332141588)) (node (lf 102816082665643) (lf 6241755165) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089973376486105234) (lf 129758144512170) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 1812127763) (lf 35737886392352) (lf 68727329235005) (lf 1812127763)) (node (lf 2214830097) (lf 114912656949392) (lf 131953610063926) (lf 2214830097)) (node (lf 3288702989) (lf 1859683) (lf 3288702989) (lf 3288702989)) (node (lf 100617327796375) (lf 139104396091565) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 13355835527) (lf 102816351084699) (lf 63779392733234) (lf 13355835527)) (node (lf 100615582834835) (lf 15638012103) (lf 3227941) (lf 100615582834835)) (node (lf 100617059377319) (lf 5906251846) (lf 100617059377319) (lf 100617059377319)) (node (lf 35737416622097) (lf 66528037642343) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13624270987) (lf 106115557187757) (lf 139104933028083) (lf 13624270987)) (node (lf 1270030489893355530) (lf 6241755211) (lf 3162467) (lf 1270030489893355530)) (node (lf 7046832169) (lf 119311240331416) (lf 7046832169) (lf 7046832169)) (node (lf 102816619602099) (lf 1080992019110232232) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 96216999387275) (lf 9298023808194401697948) (lf 66527500640313) (lf 96216999387275)) (node (lf 103914386186389) (lf 5369315342) (lf 131951865233436) (lf 103914386186389)) (node (lf 129205167038635) (lf 16980353229) (lf 129205167038635) (lf 129205167038635)) (node (lf 12685058227) (lf 1941613) (lf 12685058227) (lf 12685058227))) (node (node (lf 10134659219) (lf 1581216) (lf 68727262117948) (lf 10134659219)) (node (lf 4362346513) (lf 1522279351851835410) (lf 136352327729216) (lf 4362346513)) (node (lf 12684992653) (lf 15705358563) (lf 12684992653) (lf 12684992653)) (node (lf 100617260679318) (lf 1135037413930401964) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1204363) (lf 66524816023605) (lf 62129655382064) (lf 1204363)) (node (lf 12013756563) (lf 14228750536) (lf 139104597410012) (lf 12013756563)) (node (lf 88521156264080) (lf 6241820755) (lf 88521156264080) (lf 88521156264080)) (node (lf 26391433527334) (lf 57181517660230) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 84122371432583) (lf 1548349) (lf 134706483585203) (lf 84122371432583)) (node (lf 119307817394327) (lf 15638143177) (lf 3326251) (lf 119307817394327)) (node (lf 127004935774343) (lf 729173) (lf 127004935774343) (lf 127004935774343)) (node (lf 35737416572945) (lf 13282196222757367775272) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 86321394720907) (lf 103916399599773) (lf 134706483601589) (lf 86321394720907)) (node (lf 12550643867) (lf 14832738507) (lf 3342709) (lf 12550643867)) (node (lf 32438747504683) (lf 1728667) (lf 32438747504683) (lf 32438747504683)) (node (lf 133602810945683) (lf 58830516477995) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 2951695242168969052172) (lf 35738222010417) (lf 136905641238745) (lf 2951695242168969052172)) (node (lf 8117414157133615939724) (lf 925777) (lf 1572928) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 6241853473) (lf 129205167022219) (lf 129205167022219)) (node (lf 1499191) (lf 13429788191944845393964) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1543626759) (lf 1531963) (lf 16175169768) (lf 1543626759)) (node (lf 99516339658901) (lf 843847) (lf 3162371) (lf 99516339658901)) (node (lf 1482921) (lf 16443416787) (lf 1482921) (lf 1482921)) (node (lf 96218677297294) (lf 128108608413863) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 5033287691) (lf 68723570860085) (lf 133605831098546) (lf 5033287691)) (node (lf 972865490711134356) (lf 7181279307) (lf 3293509) (lf 972865490711134356)) (node (lf 127005875298439) (lf 8120901705) (lf 127005875298439) (lf 127005875298439)) (node (lf 1466419) (lf 132506789404841) (lf 1466419) (lf 1466419))) (node (node (lf 918828891648401546) (lf 139101174472885) (lf 1135043461982863540) (lf 918828891648401546)) (node (lf 51129237069837) (lf 15906513101) (lf 1179664) (lf 51129237069837)) (node (lf 58827831894059) (lf 8389369941) (lf 58827831894059) (lf 58827831894059)) (node (lf 133603213598867) (lf 130307900334251) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 936836693155233932) (lf 35738154893360) (lf 16712007896) (lf 936836693155233932)) (node (lf 35736342732825) (lf 132505178579089) (lf 1982578) (lf 35736342732825)) (node (lf 1417261) (lf 6174736416) (lf 1417261) (lf 1417261)) (node (lf 30790016974886) (lf 139104127639757) (lf 30790016974886) (lf 30790016974886)))) (node (node (node (lf 13355786375) (lf 32438948806682) (lf 1990771) (lf 13355786375)) (node (lf 3691192343) (lf 5973352521) (lf 3350935) (lf 3691192343)) (node (lf 56628540203047) (lf 16443416725) (lf 56628540203047) (lf 56628540203047)) (node (lf 96218677297294) (lf 127558852591782) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13624254603) (lf 68723839311917) (lf 68727597867061) (lf 13624254603)) (node (lf 1269787) (lf 15772246155) (lf 3162451) (lf 1269787)) (node (lf 1384489) (lf 136903762026649) (lf 1384489) (lf 1384489)) (node (lf 63225878470707) (lf 136905372803241) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 3154255887) (lf 139100905971869) (lf 2039929) (lf 3154255887)) (node (lf 3394471143134332141580) (lf 15906480269) (lf 136349643374616) (lf 3394471143134332141580)) (node (lf 96218878664843) (lf 8389369885) (lf 96218878664843) (lf 96218878664843)) (node (lf 1482805) (lf 129758144315562) (lf 1482805) (lf 1482805))) (node (node (lf 5570224147) (lf 1581244) (lf 68726792364093) (lf 5570224147)) (node (lf 4362346525) (lf 1728595) (lf 105565599039546) (lf 4362346525)) (node (lf 12684992683) (lf 63229100089443) (lf 12684992683) (lf 12684992683)) (node (lf 12282380454) (lf 132507057627309) (lf 12282380454) (lf 12282380454)))) (node (node (node (lf 11208417415) (lf 103366643826858) (lf 63779392602162) (lf 11208417415)) (node (lf 100615582834823) (lf 13490512009) (lf 3309861) (lf 100615582834823)) (node (lf 96218610196615) (lf 5906251798) (lf 96218610196615) (lf 96218610196615)) (node (lf 62126769446959) (lf 62129454243913) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11476885643) (lf 106115557187741) (lf 136905641320661) (lf 11476885643)) (node (lf 102814874558611) (lf 6241787981) (lf 3342691) (lf 102814874558611)) (node (lf 11342766217) (lf 1810643) (lf 11342766217) (lf 11342766217)) (node (lf 100617462112403) (lf 1117020816129196200) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 96216999387271) (lf 9298023808194401632412) (lf 66528238960728) (lf 96216999387271)) (node (lf 121508719763613) (lf 5369282574) (lf 138548935098396) (lf 121508719763613)) (node (lf 129204227498123) (lf 14832738461) (lf 129204227498123) (lf 129204227498123)) (node (lf 12148170901) (lf 68727060930667) (lf 12148170901) (lf 12148170901))) (node (node (lf 12013707411) (lf 178126521466952) (lf 68726725247036) (lf 12013707411)) (node (lf 88521223381137) (lf 16309199059) (lf 138551351017536) (lf 88521223381137)) (node (lf 15906349229) (lf 16242229475) (lf 15906349229) (lf 15906349229)) (node (lf 35737953558581) (lf 1135039063399170220) (lf 35737953558581) (lf 35737953558581))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1a283c2e705b5 0x59c00445098542 0x14361bd83908a17 0x133a287c39d08bd) (w 0x127a288c4ed05da 0x144e08584af0976 0x734004451584fe 0x14660a083c08a2f)) (q (w 0x146e04f812903f5 0x9d228ec42307a5 0x8a426e451f833e 0x13940a7818889bb) (w 0xcac1b9452189c2 0xdcc22e84088a47 0x73c004445d84ea 0x126c26584a88a4b))) (q (q (w 0x9ba0ddc10b0376 0x8bc23d44a98456 0xf41eb4527886e 0x14a60ac83ed0326) (w 0x14ae0bb817b0911 0x22296c3e90819 0x22297c0c1018a 0x14ce15b85318602)) (q (w 0x64a29ac0810145 0xd74143453782ae 0x14ee19584f08a73 0x9fa29ec1410225) (w 0x125c250453f895a 0x76428944978216 0x10f423641d984fe 0x144e06582228943)))) (q (q (q (w 0x14f22a0c23d04ed 0x150e236846f0882 0x1516110803f043d 0xf522a3c1630321) (w 0x10f4234454986f6 0x15361f984108a97 0x137a2a7c1dd03ed 0x9ca26fc22b0452)) (q (w 0xddc27545518472 0x24a2aac4ef0aa7 0xd7c071455783be 0x103c15183be8ab3) (w 0x4740ca43bf8822 0x2740e481f88ab7 0xa8415384128abb 0x5dc0bf83d68abf))) (q (q (w 0x158e16783fe8ac3 0x1596111808703a5 0x159e167817b07f9 0x15a601a803b00d5) (w 0x159e2098567081d 0x103c2b5c2cf07f9 0x132c247456d8826 0x42c000849b0adf)) (q (w 0x5260a481510ae3 0x546279843309e1 0x123e248848f0001 0x13b2248c43108f5) (w 0xf7423f457387be 0xfc02083da8aeb 0x15de1ee847a8083 0x15e601d803d07b5))))) (q (q (q (q (w 0x11922bdc20304e9 0x10c420e457d873a 0x16060a281968aff 0x160e21882270915) (w 0x139a2c2c3e9090d 0xd6429c45878406 0xd34218848a8a73 0x162e0bb81928b13)) (q (w 0xc0a2c6c1b70425 0xf742464303861e 0x164618a848c8b1f 0x12de25684cb096d) (w 0x1192259c4cb0965 0x11fa2c9c4130736 0xf7c203459587be 0x136e11884da8b2f))) (q (q (w 0x11ba2ccc311050d 0x15bc256459b8736 0x892256c27f0002 0xc4c243456f8396) (w 0x167e14d82948b3b 0x118a0dfc1bf03f1 0xa641cb45a18866 0x109c22845a38546)) (q (w 0xb4c1fe442783c2 0x16961d5841287fb 0x87a2d3c39b0825 0x11522d4c1e103c6) (w 0x44a2d5c11307e2 0xb9c20145ad87da 0x15be0b3856e8b5f 0xdca2d8c3af0725)))) (q (q (q (w 0xcd41b745b385ca 0x16de1ab836e8b6b 0x9fa2dcc12303f5 0x49c2d844b18962) (w 0x11a2093c11307fe 0x5ec1ed45b18816 0x25c19045bb87fe 0x16fe0b385248b7b)) (q (w 0x16c22e0c2e105b5 0xb9c20345b1887e 0x17162df81688b87 0x7dc0fc801f0265) (w 0x17261ce83868b8f 0xe4a2e5c3b308dd 0x10aa2e6c3b3024a 0xa522e7c4410382))) (q (q (w 0x17461c883930046 0x14661c885190731 0x11a22e9c21903a1 0x10f424345d58756) (w 0x17660a083bc8baf 0x9fa2edc43108f9 0x78422a44af895e 0x10422eec429085e)) (q (w 0x4e41d445df85de 0x9fa1d4c3870716 0xe6c1c3427f896e 0xd661ac8486896f) (w 0x222f0c28f0a0d 0x7c0fb45e38106 0x1fc2ab45e583f2 0x16e604f85b88aaf)))))) (q (q (q (q (q (w 0x22dec32d0b79 0x124c0004495892a 0x124e24d810a8003 0x42a24dc49d0215) (w 0x132c25e410b893e 0x12662658498893b 0x126a000c4cd0001 0x12ec257449b8992)) (q (w 0x129e25584a6893f 0x109a24ac4ab0929 0x11040894427861e 0x12be09781d08957) (w 0x5aa25dc22904e1 0xc3c21744bd807e 0x8dc24b430f8856 0x132e21f85d48993))) (q (q (w 0x118a266c01b0011 0x127c26045e7840a 0x17ae04f80088bd3 0x14522f6c24d0225) (w 0x100a2f7c3e307c2 0x112424345f187be 0x17d61f6840e8be7 0xdb22fbc43108d9)) (q (w 0xd9414345f985ce 0xc442ce436386c6 0xf9626183e48b3b 0x10722fdc1e10441) (w 0x103a2fec1b706ea 0x17722ffc4110546 0xdec1e9460186f6 0x1816222842a8c07)))) (q (q (q (w 0x181e15f82bd05b5 0xb6c017800f0929 0x1dc17e400f85be 0x12e2304c31d0642) (w 0xc8403b82fd001e 0xb2415c4077863a 0xfac15a83d285fb 0xb6c01782b28973)) (q (w 0xadc1a5402f85be 0xa741c942b38196 0x14742c2460b8732 0xa9c296451d87d2) (w 0x30c111452d8542 0x22e046808a8c1b 0xc72307c22b04e5 0x116c23e4611851e))) (q (q (w 0x184e0ae822288b7 0x118a30ac3ad0825 0x72c0fb46178862 0x2d403e80928c33) (w 0x924089407d8166 0x118c2c182708c37 0xd7c1ad82868b07 0x187e17083708c3b)) (q (w 0x129624d84a502a5 0x14fe01784b30a7d 0xe9a310c2e706e1 0x8c09843a78bd2) (w 0x11b22f4c3930722 0x18961b78623864a 0xdb2313c3b5050d 0x1742314c34f064e))))) (q (q (q (q (w 0xa1a315c3910536 0x11ba316c339066e 0xb34284462f8756 0xed423742cd8622) (w 0x18c611582708a13 0x18ce22582450915 0x44a31ac0c90011 0x96424646378b96)) (q (w 0xedc237463987e2 0x18f601480b28c77 0x44a31fc3bb0225 0x7e40928641837a) (w 0xb84209464383f6 0x191e220846c8c8b 0x10ba324c5cb0bd1 0x14e42eb464b8602))) (q (q (w 0x193e0bf848a8c9b 0x17b2328c3ab06f9 0xb9c2f845ed84a2 0x11040e2842c8ca7) (w 0x195e025806a8cab 0xa1a32cc3f50911 0x8dc2b8465b87d6 0xedc1d58132846f)) (q (w 0x197622482868ae3 0x17ce29c85f3050d 0xfa4296859d0675 0x94c12781128cbf) (w 0x198e082827c8cc3 0x6960d281a9092d 0x10a20d4c2e106d9 0x16741434665887e)))) (q (q (q (w 0x1462296c3e90a5a 0x44a2cec391054e 0x81c24b466787ea 0x19ae14283fa8cd3) (w 0xdcc232840104e9 0x19b60d781f68803 0x11a2337c44b08d9 0x119c2064469859a)) (q (w 0x44a338c3f3090e 0xc4c229423b8476 0x146233ac46b0ce7 0x214004451986f6) (w 0x4b41be4085803e 0x76233bc163032a 0x4ec0ba82c10612 0x62206ac0d701aa))) (q (q (w 0x58c11240d7828a 0x7660a2819282eb 0xb061d183a50bdd 0x44a03cc0790375) (w 0x9c20ddc2470486 0x1532184c2070466 0x77411243a585de 0x31c111454d8446)) (q (w 0xc4c18684288cf3 0x19f602f81948cf7 0x88a33fc1650089 0x58c0c9468182c6) (w 0x1a161bd867a8d07 0x9e2343c1dd0915 0x73c1104689849a 0x92c05f80e4839f))))))) (q (q (q (q (q (q (w 0x180c1bd85ba8d17 0x1a3615382868b77 0x1a161bd86850c56 0x1a3e0e284410855) (w 0x8ea348c1210321 0x21c10f423b847a 0x3d426c423d8446 0x8c611884d881eb)) (q (w 0x1382349c42f09dd 0x4341df4695832a 0x1a6616282f48d2f 0x103a34dc12b03f5) (w 0x504098469d82f6 0x9ca098c3910732 0x10121c8c22901e6 0x6dc0f7469f8736))) (q (q (w 0x1a8e0bf83fe8d43 0x1a9600d801d0731 0x844336c1150cd9 0x8bc10846a7830e) (w 0xfe424641b18362 0x196e2af865a845f 0xf62346c68d08d5 0x122416381dd0ba6)) (q (w 0x22434683ef090e 0x19ec21e842b0852 0xf6a163c43d08da 0x13b21ecc3d50592) (w 0x15c26745af8b5e 0xf4c1ee85ae80af 0xa3c16f45d38736 0x1aae17584088d53)))) (q (q (q (w 0x19ec14382b50ba5 0x6522e9c46b054e 0x1ab600486a5025a 0x19ec2e984b90d19) (w 0x1a361f683d48ba7 0x13622e9c5d308d9 0x1ac627386af81ee 0xf641ea86a30445)) (q (w 0x1ace11582108d47 0xf6c283c2ad0a0d 0xe411e80088d6b 0x88c0c981910036) (w 0x133235cc1550d6f 0xe60c981910072 0x44a266c6b90225 0xc5422846bb82aa))) (q (q (w 0x7f235ec48d0912 0x8820fec129013e 0xa5235fc22502ee 0xdec1c946c18c16) (w 0x16462c884508d87 0xf52327c64f090d 0x1b1e0ac86c587e2 0x103a227c591089d)) (q (w 0x10f4244459187d2 0xb4e16983fa8d93 0x122a365c16307b5 0x1362169c48905a6) (w 0x47c33e46cd86ae 0x5840048113023f 0x17400446cf82aa 0x1b3c0c986d180be))))) (q (q (q (q (w 0x63e02f818e8d9f 0x1b4e00c801f0329 0x178a36ac17b0225 0x7ec0fb86d78da6) (w 0x1b6e0bf86b88db3 0x176236ec1590d19 0x1b7e235846d054e 0xc4c14185d908dd)) (q (w 0xbd22ecc6df08a6 0xfc11046e1850a 0x16a60f081e30b52 0x5b2371c17b0321) (w 0x19e2372c1950076 0x90413b46798496 0x1ba629c848c8dcf 0x17fa375c3ab081d))) (q (q (w 0x6741c846ed87ea 0x1364267824909ca 0x1ba412984e704b2 0x1352377c3f50dda) (w 0x6c196802d00fa 0xdcc192858b0322 0x138417a8109050a 0xb8408681110dde)) (q (w 0x136426780f302ee 0x1ba412984e704b2 0x13c203ec3f50dda 0x3dc2f980f38a46) (w 0x1364273807d05de 0x1bb4374825904a6 0x122203ec3f505c2 0x14e20bbc44b048a)))) (q (q (q (w 0xbd63198413076a 0x5dc17a840b08d1 0x103217ac44b0c66 0x18ec166846b0902) (w 0x16f426a440b876e 0x11a61db846a881b 0xdca2c5c19d099d 0x3dc20a85bd85c2)) (q (w 0x1056246824b09b2 0x10722f9c55f050d 0xfcc2f946ed8aaa 0x11a42248325082a) (w 0x139a205c3b70816 0xedc237840b0dce 0x13ba17ac2f50226 0x19bc089440b8dda))) (q (q (w 0xa3428a44158c76 0x9c41c3814b0412 0xdcc1b782bf0792 0x155426c84e701de) (w 0x19ec1138257049e 0xa1c26a83050916 0x121c1ee83f30c5a 0xed40eb839b064a)) (q (w 0x119c2c284eb06fa 0x13ba0a5c3ab09d2 0x3dc1b742098852 0xfcc244824f09ce) (w 0xd8c18884d9050e 0x119c089814b069a 0xbd427283b7076a 0x11aa0a5c415064a)))))) (q (q (q (q (q (w 0x103c1f982870892 0x52c20a84130542 0xa362aa84e88297 0xa1a150c34d06dd) (w 0x95c24542bf85e2 0x10560a783c885eb 0x652233c3af0825 0x48436044698242)) (q (w 0x10c1bd811302d2 0x17a414e82948a2b 0x73428a810d02b2 0xa761bd8005038e) (w 0x8c228ac1fb03a1 0x111c28a423181d2 0xad414382ff0852 0x2414980230042))) (q (q (w 0xa76021837b053a 0x10a418b80b10819 0xad4143868505fe 0x5c010828906f6) (w 0x72c29284e30526 0xa1a14ec043053a 0xa4c298440d856a 0xa74217830f081a)) (q (w 0x2214ec37b0086 0x1ad42764531856e 0xa4c29985dd07d2 0xa741ea82890506) (w 0x1414a458586f6 0x43434683c08be7 0x17cc00481270ba2 0xbfc21484470886)))) (q (q (q (w 0x161414383d5056e 0xa761bd829d07b2 0x49a2c2c1c103f1 0xbfc21484470886) (w 0xbac2014127850a 0x13b42f9c06d099e 0xa1c25c82d7059e 0xe6c3528017024e)) (q (w 0x5ec1ee85d1052a 0xdec14e83db0c06 0x6340368056802f 0xbac20984ec824f) (w 0x1b4267805705be 0xd409384e085d7 0xf6c0a2857902ca 0x45414f8299053a))) (q (q (w 0xa7e1bd80170c16 0x177404384810695 0x241808429085e 0x5c1418293053e) (w 0x5e1bd829d0c06 0x180c1ed817b0c6d 0xdec14d82930a66 0x1b5214ec0170882)) (q (w 0x17441ec86030766 0xdec14e8287081a 0xa7600b8441087e 0xe4c01181210b89) (w 0x5c1bd81130766 0x17a40118516853f 0x8428a40238726 0x8c1c78295000a))))) (q (q (q (q (w 0xa7c086815d02b2 0x110421f828707b2 0xa7e1bd842f002e 0x11e423d834d0461) (w 0xf541ee818102fe 0xdec086802302b2 0x21c03f84e50c6e 0xec414980090a4a)) (q (w 0xa74217829f0536 0x5c1bd84310882 0x5c1bd85d309e6 0xfc429585488047) (w 0x10ac0e085cd0226 0x21e1bd843d058e 0x57c118c2b707b5 0xdec00b80870046))) (q (q (w 0xa761d8846e8527 0x7042e682930225 0x44a149c37b002e 0xec42e586490db6) (w 0xf541ec82870536 0x10fc22081d10b7e 0x8c003800306f6 0x174c1498017010e)) (q (w 0xbaa149c01706f6 0x44c2b184e1027e 0xa6e0bd8165006a 0x8c001853307b5) (w 0xa4c2178017010e 0xa2414d429f86f6 0xe4c02186030af2 0xa7c0af81130766)))) (q (q (q (w 0x10ac22080870046 0xa6e1bd80170526 0xfac143855f0b95 0x57c30181130536) (w 0xc3c220829f0086 0x21c01182930856 0xa1a00bc37b002e 0x16ea011c3eb075a)) (q (w 0x111401183c10502 0x10ac18784410503 0x180c09881130382 0xc021816502be) (w 0x14341bd83990282 0x4b4004415f802e 0x10a421581690112 0x5a2149c4410d1e))) (q (q (w 0x2240e28009025a 0xa0214dc4290856 0x44c149829b088e 0xe640a0817b07a2) (w 0x57c00b850d06f6 0x138c10284608503 0x49a14fc4f1025e 0xeb414382c50596)) (q (w 0xa7c05884d4824f 0x1a9400a81270b3a 0x14341cd84e10262 0xa043018145022a) (w 0x2140fc81e50862 0x78422284470bba 0x57c08882930536 0x2161bd80170732)))))))) (q (q (q (q (q (q (q (w 0x1774042812d0a65 0xa4c14d8447088a 0x5c1bd83990222 0x216140860302be) (w 0x224093c4af0011 0x11541d8840c83cb 0x57c0f2842b061e 0x11c40ae82810c06)) (q (w 0xe640a080850226 0x79600b850d06f6 0x49c00281cd0261 0xd3424641278732) (w 0x564093864a8527 0x214089815d02be 0x14341bd83990282 0x1f4208429b802e))) (q (q (w 0x133c0d0818680fb 0xaac00486a500da 0x13b41e0829b0546 0x794279843d00fa) (w 0x1384093842b085e 0x44c0bc815902ba 0x5140af8281010a 0xdec1cc8141022a)) (q (w 0x7ba042c0170a1a 0x7c05884d5040a 0xe6408a81830262 0xdc2f9415f89c6) (w 0x138409680090af2 0x6bc0e081df02be 0xa8c15584450856 0x13b41e0859d0226)))) (q (q (q (w 0x21c1f483f109e2 0x14341cc81410736 0xf541ee83db002e 0x74201bc37b010a) (w 0x21e088812b0db6 0x133c02b81a10315 0x454093857900da 0x13841bd80170732)) (q (w 0x133c0d08404824f 0x72c09886a500da 0x10ac04384e1024e 0xa0c15182ab08aa) (w 0xe640a0839b0782 0x13b41ee80170a1a 0xf641ff81810222 0xdec04283d5006e))) (q (q (w 0x21e17f8428806f 0xdc1d88287087e 0x2141ec80170a1a 0x111c043403786f6) (w 0xdc34680230226 0x5c28683990282 0xde1bd808507aa 0x8c08981c7061d)) (q (w 0x14341cc81410d1a 0xdec04283d5002e 0x10fc28c4023806e 0xec414340878506) (w 0x44c1f880870bba 0x50404481c70852 0xf5400b850d0732 0xdc1bd808507b2))))) (q (q (q (q (w 0x11141ff40378046 0xa1c1d885ab0222 0x8c01b842b061e 0x50404283d507b2) (w 0xdec00b850d0732 0x8e23784f0802f 0x97a01bc3250656 0xe2a042c25d0222)) (q (w 0xcb426b408786ee 0x7840fb41278656 0x57e12982768263 0x7520e3c03b0321) (w 0x77e0fd81f70106 0x6520f2c11d0225 0xb5c02741c7838e 0x394075848d0066))) (q (q (w 0x13a400b84ee8067 0x11ac189865a84bb 0x65212fc46f0ada 0xedc2b642818282) (w 0xa7e0d684068537 0x44a162c28f0641 0xe9a163c37d0242 0x3f426742cb8516)) (q (w 0xd342c7840681fb 0xa1a175c2e70bf2 0x23c05a438f889a 0x3f427343a78c5a) (w 0x1036080868887e3 0x16da1acc44306b1 0x43414d444381ee 0xb2e14782ca8537)))) (q (q (q (w 0x44a226c22904e5 0x5ec0b644618502 0xe22240c191038e 0x7740fc44af851e) (w 0x640fd44d784ee 0x14560e386d88a1b 0x145e0fd812b0dbd 0xf0228cc03f0071)) (q (w 0x5a21e0c3930c16 0x5a61ea83d30086 0x14ae23581e103f1 0xf661ea83d907fd) (w 0x1ada299c6c10731 0xfd403e457982c6 0x163e0ac819080fb 0x8822cec0810441))) (q (q (w 0xfd424644bd897a 0xfd422786588b57 0x16ee0bd821e889f 0x13ba2dfc22704ed) (w 0x9f427345c5838a 0x9f22e6c0ed01ee 0x10b427745d181da 0x180e28d80088be7)) (q (w 0x182e32082470445 0x9f2324c05d0325 0x182c11246598202 0x196e0e5821e8c17) (w 0x7c091864103f1 0x19ee1d5846a8247 0x1362344c6d30011 0x19ac228468d818e)))))) (q (q (q (q (q (w 0x1072335c2d30d7a 0x27c058428d851a 0x143600d850c8d6b 0x114a360c11d0321) (w 0x642229c1cb037a 0x91430d46d383ea 0x6860d084ce8c37 0xf5236cc1250a65)) (q (w 0x11ba205c40b0aee 0x19d61db85778cea 0x8fc2e6c5cd09b1 0x1bbe06480388ddb) (w 0x187a03bc28f00ed 0x136412084f306ae 0xdba30fc6ed047e 0x15d420846f18656))) (q (q (w 0x13cc1ab82270c3e 0x15d611f84d90482 0x13cc1ab86ed0c41 0x13b411f84d90482) (w 0x5c27545758aea 0xcbc22f461f89de 0x7c2160c5ef0582 0x4740fd432f836e)) (q (w 0x17a61d585e88ddb 0x1bce13b82530295 0xa1a37ac43d08d5 0x5b40c946f785de) (w 0x181237cc0030036 0x5743624605838a 0x1bee0cf82728d8b 0x7ca37ec12303f5)))) (q (q (q (w 0x2203ac075036a 0x7c0f185a90b3a 0x7e0f081f703f2 0x13222cec34f093d) (w 0x5fc35b42338466 0x16a60d284c68993 0x12c235bc3690b29 0x10e237fc353069e)) (q (w 0x16ca0edc1db0b52 0xd4c2ce43338666 0x4bc04f81fa8b3b 0x16a620b81de825f) (w 0x46a2d9c3a30961 0xa041e040138026 0x16041e4411b8726 0xf0605f80088727))) (q (q (w 0xf9a2c0c2ff050d 0x5940c942c38586 0x174023867e87cf 0x14ca33fc0c5056e) (w 0x116c1b747018d4a 0x9c419984970dfe 0x126c1f243098612 0x1bac0bd856c87cb)) (q (w 0xfac15a83d688b7 0x1aae0d686aa8e07 0x1a42382c2e906e1 0x167408547078dca) (w 0x1c2e1ab83708e13 0xbc431684cb050d 0xa4a265c5a505de 0xa94209429387ba))))) (q (q (q (q (w 0x18b423742a58556 0xfcc387c3b70e1b 0x1c4621e848a87e7 0x15242e983dd0921) (w 0x6d403a82128923 0x6d60f4818680eb 0x12420f4c6b30952 0x53c108449186f6)) (q (w 0x1932389c1af0a93 0x1c5619c862d07de 0x10420e8c08903a1 0xdd42bf471787d2) (w 0x1c661bd85328aff 0x189a38dc15907ad 0xfde208841307ee 0xfdc15fc2ef057d))) (q (q (w 0x7dc0e386d687ef 0x171a313c12b0d36 0x7842ec469b8e26 0x17fc37446d78dbe) (w 0x1c4e08a84808dbf 0xd8a38ec09d0011 0x128437a8711054e 0x1c8608a83888e3f)) (q (w 0xeb61d682f10825 0x1c8e1d8833908dd 0xc942cdc59b0811 0x1c9e17382eb0e4b) (w 0x77a325c1cd0c95 0x97c2074729823a 0x1cae174837284bf 0x42a396c1550ad9)))) (q (q (q (w 0x9cc0ff82010346 0x584306472f84e2 0x3b429d872a8c1b 0x5e40744731899e) (w 0x1362305c2470c16 0x88a399c32b0b6e 0x1cde0bf873582f6 0x1b2399c73309e5)) (q (w 0x1ccc278473985c2 0x1cc439dc0ff01da 0x4540c286948e7b 0xedc209418580a2) (w 0x8040d382748d2b 0x1674119872e8e7f 0xdcc1b883290dfe 0x3b4397c73f05d2))) (q (q (w 0x138c07f873f899e 0x182c320474189e6 0x29c05481fb0282 0x44a054c46d08d6) (w 0x3a2305c5b90c16 0x102a3a1c223006a 0x44c1d984e906fe 0x1d0c11382470432)) (q (w 0x244237860b0012 0x2a421884530ce6 0x15740d781cb037a 0x44c0a0846e8153) (w 0x7dc1218247014e 0x31c054822103f2 0x2a6279873d0e82 0x1892205c3b704bd))))))) (q (q (q (q (q (q (w 0x8e41ab85db8bb6 0x3b4279860b89b2 0x63a054c0a90e7a 0x8e42ed418f82c6) (w 0x1d0607684d90e7b 0x18b23a1c17f0dd5 0x3b43054745856a 0x2401386b48c17)) (q (w 0x15742368453062e 0x2a605484e68d6b 0xb23a3c57504ed 0x1d1c05447498556) (w 0x1d2e1d983968153 0x13ca397c72f099d 0x1d0239fc4e70e7e 0x2a41a6873f01fe))) (q (q (w 0x1cfe27184e709e6 0x1cfc378c6f109e1 0x1cfe054834d01da 0x36e06f80db0441) (w 0x189206fc31508a5 0x1cfc06f834d01da 0xd3407686f10152 0x182c39d46258152)) (q (w 0x139c31280db0212 0x2a63a380a909e6 0x11ac18882a70679 0x5540c940db88da) (w 0x182e04b84d4854f 0x19ec237831308a5 0xfbc02743138756 0x1c046816b01d2)))) (q (q (q (w 0x1c4424681d302f6 0x155c04180b0809f 0x11b4250844903a6 0x19bc089866f0052) (w 0x1bc637d84ec8c4b 0x1cee11382490296 0x15162f285450011 0x62a39fc5e50011)) (q (w 0x9242dd4741822e 0x91400f84888b77 0x1d3e30b84888e9b 0x7e43a8c09f0e39) (w 0x18cc02782208ea7 0x19e41b0824b018e 0x1a7c235404f8212 0x88a34fc43d07ba))) (q (q (w 0x9240bd864f0686 0x1a7e0cf869e8c9f 0x1596088817b0ac9 0x74c003816b0479) (w 0x8f62b282d30896 0x74c16480890695 0x91410d848507f6 0x21a044c23d0492)) (q (w 0xb2608b823d851e 0x9241ae862d0c49 0x87a1fdc6c90bae 0xd0c1104485897a) (w 0xedc20744bd891a 0x184e12486128eab 0x193c0a5869f09d9 0x9242b2469f887a))))) (q (q (q (q (w 0x18b41f780888acb 0x1a7c2b286250296 0xac39c408981fe 0xd3429c817906e2) (w 0xfbe124848d0446 0x13b42b2c2e706e5 0x52c39cc3250d3f 0x32403183ef0c4a)) (q (w 0xfec0e98005000e 0x3fc076808902ee 0x67c2e1406389c2 0x16ec0a584ed0113) (w 0xe6c01b43ef87ba 0xfbc39d84bc87f7 0x3b402784e700c6 0x1cd2027c4e10152))) (q (q (w 0x92436f80638492 0x189612485aa8b87 0x189236fc3f30ea9 0x14e22e1c5c30686) (w 0x18cc33787358672 0x10c1e8816a8e77 0x123421380630696 0x92c063848b0442)) (q (w 0x9c23abc67906c2 0x147c27647598406 0x147e27884e30406 0x1626231858906dd) (w 0x122a3adc3b90825 0xcac1a186178c2e 0x122c213834a8ebb 0x1d7e178806c884f)))) (q (q (q (w 0xec21385390056 0x88c0b58043006a 0x1d7624282030eba 0x138a322c39b0c89) (w 0x1604214475d8eba 0xee61dc83af06fa 0x1d74113875909c5 0x147c1fa83e909e2)) (q (w 0x89c3ac451f89c2 0x138c19582030e9e 0x139c076851f09e2 0x2a402787570212) (w 0x10c1e882fc809f 0x1c4424683030696 0xd8412580c70916 0x67c39342fd8cf2))) (q (q (w 0xeec32e43d189da 0x19bc237846d0226 0x1b7c089451f8c5a 0xfa41fa8485037a) (w 0x7ea2c0c4e107a2 0x11b423580a70a7a 0x160412482450906 0x27c0ad85e2814f)) (q (w 0xac1dd80b10c82 0x24c316828708de 0xd0c1ae83150446 0xbf42468489097a) (w 0xf5a049c1770aba 0x1d54089435d856e 0x89c12486fb09da 0x3b405381770126)))))) (q (q (q (q (q (w 0x27c37e409389c2 0x42404984e6814f 0x2a4027855d05fa 0x72c03186bc8127) (w 0x1b20bbc2210226 0xbcc00480270a1a 0xfe432d84510506 0x4440bd86250302)) (q (w 0x1b6246848b0aba 0x17ac0fd81230011 0x15741a180cb00da 0x48e285866a80db) (w 0xd401d875f0a71 0xfa40b58043084e 0x18c01485b90246 0x72c0de86bd02ee))) (q (q (w 0x157403682230442 0x32c10d873e806b 0x1b616284e880c7 0x13c4089832b024a) (w 0x72c30c81f9012a 0x13a411e84ea8247 0x14c41ed416b89de 0x16e4092837f02d6)) (q (w 0x15740fd81150226 0x5de10c82450492 0x13a410dc32b0589 0xe0436c823d89e2) (w 0xd741f486f085e7 0x27c08982f30012 0x89c10c8177012a 0x157405482450492)))) (q (q (q (w 0x4940b5417781da 0x454004811302ce 0x5dc0fb85e5044a 0x92412280630246) (w 0x157405484e1006a 0x24c3ab810909ce 0x17ea01ac04f0152 0xd44258404f8486)) (q (w 0x1d64278406386aa 0x10f4277409389c6 0x13cc36685da8247 0x1f40a5412589be) (w 0x5de0cf84ed02d7 0x125c031421984e6 0xbf601a84e485e7 0xa7c1b882270525))) (q (q (w 0x13ba149c2ed04e6 0x113426c429f8942 0x183c27942ed81fe 0x4921a8c58b01da) (w 0x496076835101fe 0x52c1a8c2590b55 0x5dc1b0829309da 0x4940768109099e)) (q (w 0x862149c4e105fa 0xa4c07f84d90452 0x138407682fd024a 0x133c195872a824b) (w 0x494398429389e2 0xd427280ed05da 0x18c334827085db 0x18e1b9836f05ca))))) (q (q (q (q (w 0x136427882290656 0x6740cd84cf01fe 0x3b427282ed0332 0xd6092803509c2) (w 0x139a092c7150941 0xfa42464035806a 0x11b416a862c8453 0x90c02780e501c2)) (q (w 0x9c035404f811e 0x88c0e7815b0012 0x1ba0e7c2470096 0x18b432682d7059e) (w 0x88a16ac4a10672 0x15a411242d782b6 0x5e407042ed8396 0xb5a0bcc2470446))) (q (q (w 0x168c03942d7848e 0xa1c013801b06fa 0xd7c29281cf0bba 0x2340e9815d067e) (w 0x88411180e70122 0x91c025817905ae 0x8cc37f4179818e 0x44c01485688467)) (q (w 0xe3c236415b82b6 0xbf61d3862d0056 0x95c17e83650915 0x1424143435f8896) (w 0x18b405a43a78c5a 0x24418a80e48777 0x11bc236863f050e 0xc5617e862d04b6)))) (q (q (q (w 0xd6e1ad809101c5 0x2ca1fcc08f0159 0x1c8c15585c703ea 0x11bc2368449050e) (w 0xd9411740b38c5a 0x5040ef422f84b2 0xca155c46f0942 0x44a019c08f04ae)) (q (w 0x50437a44278556 0x2940fc81fb03aa 0x16e4004804901c6 0x1261b284270226) (w 0x44c0fd813f0159 0x126024808d013a 0x8bc059871f03bd 0x296088810d04b2))) (q (q (w 0x7ec089801507f1 0xca00ac09f0b72 0x54297804906be 0xce1b080a50a3e) (w 0x11b42b8843f03bd 0x4441fb833708de 0x29604780ae8093 0x97a059c0d70445)) (q (w 0x35e09783ab0092 0x53c2a4866d0319 0x12c0268314825f 0x7fc04c8148827f) (w 0xb9c2cb41498402 0xeac315862e831b 0xc5607b855083ab 0xe6c1e385c10825))))))))) (q (q (q (q (q (q (q (q (w 0xa3c1c481870716 0x132c27584e9022e 0xd7e275818d09da 0xdd4111834907b5) (w 0xa3c0c3838b028a 0xd7c00b84e9022e 0x13b40ea84e886bf 0x13ac1c0818d0592)) (q (w 0xa4056438b89de 0x57404680830226 0x13c110822303a6 0xc5426c404f818e) (w 0x138c1af838b009e 0x1394279805702bb 0x26411b826e86bf 0x80c23181f1086e))) (q (q (w 0x6bc0e28113026e 0x13640638221039e 0xcac2d0844309de 0x13cc02b84f10406) (w 0x16c1af84e509c6 0x1cba02cc05100b2 0x138c279815d07e2 0x16e01a84e109ca)) (q (w 0x88c2bd80c70d5d 0x51427284e309e2 0x138402c805b0312 0x26c0a44059806a) (w 0x87c0d781f303de 0xfba02dc187028a 0x324388848d03a6 0xfcc08940c98686)))) (q (q (q (w 0x10f4364864f05a6 0x1429941498e76 0x8840a4838103a6 0x13a408a873b0192) (w 0x1abc2bd4149822e 0x5240aec4f10eae 0x2b202dc4eb00b6 0x74c03fc07f0106)) (q (w 0x184c089802905aa 0x1cec064822100b6 0x144270805702ba 0x526173840880b7) (w 0x2ca02dc03500b5 0x138c0ae873b0192 0x139427084e300b6 0x56c02b405980b2))) (q (q (w 0x4540fd809f0012 0x88c0a281870312 0x6f418a84d9018e 0x16e2ae84f30a8a) (w 0x52a059c1cb09dd 0xbca064c3d10b86 0xccc103820b046a 0x3dc2c4827306de)) (q (w 0x13c4195875709b2 0x59c3a940c98192 0x1af20aec65b0396 0x32402d41cf8e9a) (w 0x164272803509c2 0xd341b3861680b3 0x103c19b85b080b7 0x44c1cd83f70826))))) (q (q (q (q (w 0x45c147868f0712 0x32626584e906fa 0xe0416485e909d1 0x13b414d80c909de) (w 0x13ac0ce84cf033e 0x1b341b640c989c6 0x15b4170811102f2 0xcac232839b0826)) (q (w 0x13cc06484f10406 0x674267819f09da 0x19141b640c989c6 0x16e2c4805b08ca) (w 0x5dc27882030656 0x138c0cf84ed0192 0xe6c2fa825e82f3 0x13a408b828f0712))) (q (q (w 0x3dc39e41d3802e 0x74c02784d90d9a 0x177a027c4f309c6 0x13c27041d387d6) (w 0x1bfc0d4404f806a 0x13a41cd83a10826 0x10dc00b8465092e 0x6642d0846309de)) (q (w 0x13cc0cf84ed0336 0x80c00bc4f10656 0x138c02781a989e2 0x13b40ce84cf02f2) (w 0x13e01a84e1033e 0x1c5c1f482f10dd1 0x13b42678179009e 0x1640ce819f09ca)))) (q (q (q (w 0x12ba027c03509c2 0xcac2324179822e 0xa8c374421f8406 0x8d62c8871707d2) (w 0xa3c11bc4b708dd 0xfdc27483370aaa 0x15140e586410626 0xc22151c29b0aba)) (q (w 0x196a164c26d04ce 0x1194277839b0ace 0x13c419582c90b42 0x13b40cd81990546) (w 0x13cc0ce84cf033e 0xc0c15986b48547 0x1574236854501be 0xb2400b40df8c5a))) (q (q (w 0x5740e980df09e2 0x13b426784f30546 0x6740cc819f09ca 0xb242d040df8336) (w 0x11b418b80ae8547 0x162159c62d074e 0x37e02784e101be 0xa400485690a25)) (q (w 0x12140e486410b72 0x5741f481ce85ab 0x133c0bb807d05aa 0x6740cf84e509da) (w 0xd4270804f01be 0x1adc37d404f80b2 0x12d401740598b2e 0xf8c1f082cb092e)))))) (q (q (q (q (q (w 0x224204820103fe 0xb9c02c862904de 0x37e11384f308ae 0x11942d0839d04b9) (w 0x13c20aec2030656 0x164275815d01be 0x13cc11384e109da 0x44c14d84f081bf)) (q (w 0x9bc12382430406 0x13cc113831509b2 0x18b431d811282bb 0x13640e982470486) (w 0x89c139831501fa 0x138c06f815d09e6 0x13c4101826e81bf 0x37e271822701be))) (q (q (w 0x136436680f70bb5 0x6ec0e7c4f302bb 0x74c113862d0c76 0x13b4064819d099e) (w 0x37c01a84e1033e 0x138c06f80c90352 0x13c01a84e109ca 0x37e16680e28193)) (q (w 0x6a614380910169 0x97626c80f704e5 0x24a16ac24b044e 0x87a179c4d901ee) (w 0xc0e195836d0c8a 0x92c16a817705e5 0x17e216ac22709c2 0x1392179c2e70e4a)))) (q (q (q (w 0x326064804f05aa 0x86626c80f70431 0x13cc113824702b9 0xd742b1807282bb) (w 0x13ac014815b008e 0x13b437d805901fa 0x29c00484f3044e 0x90c064855d02ba)) (q (w 0xd4270804f0376 0x13c0ae81bb0816 0x110c00f862282b7 0x13cc0ad84d904c6) (w 0x7e02780c902ba 0x97c320857103ed 0x7c0cf84ed0816 0x13c270815d014e))) (q (q (w 0x6bc20e401f8192 0x13bc112837502a2 0x13ac2b7816707b2 0x16627984ed00b2) (w 0x11c039835b057d 0x16413980fd0052 0x16e42ae80c70012 0x110c26c82470376)) (q (w 0x13c419584f3044e 0x136407b873280b3 0xa8c27740a789e2 0x1574063800905da) (w 0x29c0dd85b90052 0x6640ce819b099e 0x13cc278832b00b2 0x13c01a84e1003e))))) (q (q (q (q (w 0x664031401f8192 0x864278832b04ba 0x44c26c813701ee 0x9241258245044e) (w 0x139402784e1003e 0x13bc0e581f8803f 0xe241fd8320809f 0x124c247809b0022)) (q (w 0x12a40a6820103fe 0x45c03a8741030e 0x1ec05e40118456 0xde40db858d0842) (w 0x124424e849909de 0x7fc27484eb0926 0x5140a6814f0402 0x138c0f484a90022))) (q (q (w 0x187407540118456 0x12c1fb82830122 0x9c40cf80fd09da 0x3aa02cc22b0952) (w 0xfdc025834d0122 0x9b427684cf0bb6 0x164008819f033a 0x334279822b02de)) (q (w 0x7a40a3801080b3 0x5e4274401189c6 0x13b412f839b0756 0x3342718011033e) (w 0x16602c807589e6 0xd3405b818101cd 0x53c10a840f0ada 0x13b4275839b0606)))) (q (q (q (w 0x12a40cf8017043e 0x138c02c84f10406 0x24a02cc4f30456 0x1b3426c80f70bb6) (w 0x166279822b00b2 0xe6c1d3814909d9 0x18b4236846f0892 0x2f60bb822f014f)) (q (w 0xd9424683dd0111 0x52c2768177014e 0x3dc22640a7817a 0x29c064c4d9017b) (w 0xd8430b40a782ee 0x13c4271832b0406 0x136407b84ba822f 0x29c2788203022e))) (q (q (w 0xd427084e300b2 0x1d142374059803e 0x10241ee839b07ae 0xf5a053c2e70112) (w 0x10c41ee846d0e8a 0x17da08bc47d08fe 0xf741f5847b0c5a 0xd2409f80e68293)) (q (w 0x45c1a6814907ae 0x53c27580a709da 0x183c35380fd028a 0x13cc11581cf041e) (w 0x45e01a84e1003e 0x536275829b0d35 0xbf404f80490225 0x5240e987550566))))))) (q (q (q (q (q (q (w 0x13b426780d7029a 0x73c08b819f033a 0x83c02c84f30456 0x45e01a84e1003e) (w 0x22431484730581 0x56e19582e70bf2 0xdb423f82e307c9 0xda4145802e82bb)) (q (w 0x56c0ae83530b3a 0x51c249810b0966 0x81c10586a7029e 0x8ac19584a90c1e) (w 0x1e410a402f89e6 0x13ac21b814f0a92 0xb2400b84630b42 0xcac01781990336))) (q (q (w 0x79c27984f10456 0x1e61708592805f 0x42e1b7836d04da 0x7c2708117005d) (w 0xcc064411780b2 0xdca019c20f02ee 0x53c29083cb05b2 0xfa423184eb04d2)) (q (w 0x122c246843107ba 0x83c175836109da 0x136401984f10656 0x8a427640c9817a) (w 0x53c27582eb06c2 0x2f426c80c90d4e 0x32601984f10656 0x10c417085a708bd)))) (q (q (q (w 0xd34136848b06e6 0x67c276810b00b6 0xcc278832b0192 0x16400f803509c2) (w 0xe6c0bc4059822e 0x13b43a1840f09d2 0x1d40bf8011033e 0x13cc1078085019a)) (q (w 0x5fc2b6401189c6 0xe6c0cf84ed081e 0x80c10f84a9002e 0x13cc271801109e2) (w 0x4fc1ad83a68023 0x5241eb8349056a 0x53c27580a709da 0x9cc35380fd028a))) (q (q (w 0x13cc01a84e1041e 0x12412d4017803e 0x74c15982fd013e 0x13b426780d7029a) (w 0xbc00b819f033a 0x89c01a84e10022 0x16400f820f010a 0x96c0be80e28023)) (q (w 0x53c0da8548802f 0x10c42fe84ee805f 0xf7424385d702d2 0x13ac1798089069a) (w 0x9640a584ed005e 0x83c05e84d904de 0x1642718177044e 0xbe2708011003e))))) (q (q (q (q (w 0xba024c12509dd 0x138400f80110066 0xc3c277402f806a 0xa1c1ba81af036e) (w 0x13ac17884150a92 0xe942c8841307ba 0x67c1cd84ed081e 0x24c07e826f043e)) (q (w 0xce27884e30406 0x16e04482c30bf1 0x197c1ae871d0c79 0x130c02d84ed07d2) (w 0x5408984eb0936 0x95c0a2814f028e 0x136407e86a704b2 0x2f413982070416))) (q (q (w 0x13c4195847104de 0x2200ac2270066 0x14404e806b008e 0x16e4014812f03f2) (w 0x15240d782570226 0x3dc031405b844e 0x197c2ff81a880c7 0x44c275802907d2)) (q (w 0x18c26c825700b6 0x13b4267807d074a 0x67c0cc819d0336 0xcc278832b002a) (w 0xd4270802f044e 0x460088059003e 0x5621481d10855 0xd2a00fc17f07a9)))) (q (q (q (w 0x44273402f85ee 0xce17c84ac8023 0x144401ac6a909d1 0x133a02cc10500ae) (w 0x1a84272405b85d2 0x1d6129844e80c7 0x13940db85bf0a91 0x138c270801109d6)) (q (w 0x1f4373801080fb 0x442ba8278810b 0x1f404280898152 0x414149407d89de) (w 0x44379827d01da 0x12841928372810b 0x3b408285110526 0x4403e808504fa))) (q (q (w 0x29e0d084ec810b 0x2a60ee81e30855 0x2a205ec27d0021 0x9dc130856d0ca2) (w 0x15c01a40c98202 0x1d0c0bf841105c2 0x21403e80c904ee 0x138400880bd020a)) (q (w 0x2f407681050526 0x53c28140358022 0xe5c280407d89f2 0x10241e2839b070a) (w 0xb7c144807d080e 0x62c0c4811505ba 0x41402b8511014e 0x13840088035017a)))))) (q (q (q (q (q (w 0xd40428088806b 0x138409784e4806b 0x9f4082805709d6 0x4413b822709c2) (w 0x3d42674035806a 0x21636684f280fb 0x1d1c01a408986e2 0x1b3438240358022)) (q (w 0x29e03e84f3099e 0xa4a064c2e709d9 0x29a066c0ed0de6 0x41406681050202) (w 0x18da066c011017a 0x1641498373064a 0x94c082851101da 0x2f406684e1049e))) (q (q (w 0xb7202cc01104ee 0x78c1308561055a 0xa4c1b9832508da 0x16413b851100ae) (w 0x4040768035019a 0x4427080bd020a 0xb4a008c0110e8e 0x98201ac111088a)) (q (w 0x3ec26a40578aea 0x2f612a827680b3 0x1362066c32d06dd 0x77a06bc4d501e2) (w 0x1c5c24181410772 0x93c12084110826 0x9f408383a50b7a 0xcd413b86610d3e)))) (q (q (q (w 0x60c00884d509e2 0x1bcc39c82aa81e3 0x15d4127866101e2 0x60c00880d704ee) (w 0xdba05ec4e7017a 0xcb426a4085810a 0x3d6288837281e3 0xffc1a581690571)) (q (w 0xa1418680070102 0xec419e80a101b6 0x11b4235838d0cf6 0x153c0fc85c70bca) (w 0x20608881dd03c6 0x13cc26a86cd0199 0x9dc12881830022 0x60c00880810226))) (q (q (w 0x49c042408184ee 0x934042c1830022 0x94404240cd84ee 0x9dc04080cd0226) (w 0x35a040c2770476 0x60c00880810bda 0x40c13e408184ee 0x3d41708694810b)) (q (w 0x3c4040808506e6 0x133a066c1830022 0x33409380850e56 0x9dc02b81830022) (w 0x15e040810d021e 0x20626780f909a9 0x4402b80d7010a 0x15e05e84e70306))))) (q (q (q (q (w 0x1d2042c57309d5 0x94413b40758222 0x17e42398402817b 0x336173839d0a1e) (w 0x6fa06dc0210b3d 0xf7c23c40f7813a 0x15e132805681f3 0x1d207dc0c305ad)) (q (w 0xdec21440758de6 0x40e08782aa8203 0x13a2082c2830dc1 0x7240044107851e) (w 0xb6152802c8217 0x7e40fd81bd03c9 0x4960878728822f 0xf9a093c6e50321))) (q (q (w 0x164273412f80ba 0x23407f80ac80b3 0x51e0b28230827f 0x5260b181c90449) (w 0x220a6c3c10d61 0x11d427941498292 0x56e0f08686829f 0x30e35880c30299)) (q (w 0xd6c037802b0ded 0x1924023805d0ad2 0xce17d80328057 0x44a037c1610449) (w 0x137c272414d8a6e 0x8e4346822082bb 0x6b42674169844e 0x134435584f482ef)))) (q (q (q (w 0x5f6115809282f3 0xedc2d6418789ce 0x17c20c4c4130822 0xb9c2fc80f908b2) (w 0x62e1f485fe81f3 0x13820ccc481081d 0x137427d405780ae 0x135407784d88337)) (q (w 0x71435d40ef89ce 0x19f20cec2230442 0x4843a541a1825a 0x3ee07d81128353) (w 0x4d20d6c60b09c5 0x144354401b8036 0x11b20dfc2e1036b 0x5641c041318262))) (q (q (w 0x7160d081910a66 0x12b2074c18101d1 0x44a03dc30700f6 0xb3405a41cf8c72) (w 0x77e003851883a3 0x13c20f2c05d054d 0x1a740c941e78296 0x11bc1db866683d3)) (q (w 0x4440a542078822 0x9d42734207840e 0x85608e85148417 0x64a10cc7010329) (w 0x774216422382b2 0x56400f41dd83c6 0x37e03480de803f 0x1ce02682ef00e5)))))))) (q (q (q (q (q (q (q (w 0xa52112c08d01c5 0x1d0c35c401d803a 0x8c61ef847a8453 0x6e0c9801b0321) (w 0x6541ca82990039 0x761d7812108ce 0x8e620784c90ad9 0x8ee33d86730c5d)) (q (w 0x12c211cc72d0471 0x11fa121c3270652 0xc9411b42458456 0x8de1478377058a) (w 0x91423d830b0871 0xaa42cc42478456 0x1b4a126c0ad015e 0xa34277424f82c2))) (q (q (w 0x13a411b84ea84a3 0x3b413e8058846f 0x135419682c484a7 0x42c274809f012a) (w 0x10c439c846c84ab 0xdd41d584ef083a 0x94c12a8399072e 0x27c0fa81cb035e)) (q (w 0x13ca010c10b0042 0x42e27584ed0ca6 0x13b427980850809 0x1384127802083eb) (w 0x9560088252849f 0xc0e480110141 0x8612781830042 0xfc2050c39b0b5d)))) (q (q (q (w 0x1a8a127c0ed00d6 0x4ca020c1670082 0x6f40e581fb0476 0x6f433a80030042) (w 0x2b419e41678396 0x414229855708da 0xed420880210212 0xe42bb8737005a)) (q (w 0x192408b80fb0a82 0x72c33a816702c2 0xc01081bd0392 0x71c09585d8805b) (w 0x7ea056c1bd0396 0x190c36b40fb8042 0x3ee01081cb01f6 0x1384276819f03e9))) (q (q (w 0x72c2bb839b09ce 0xe340208541037a 0x6f40e581330aee 0x2b407d810d0006) (w 0xb601081fb005a 0xf52020c6c10225 0xcfc21440ad82c6 0x42610a811281f7)) (q (w 0x1392099c1dd09dd 0x104406441618e8e 0xd5c0bf837105c2 0x2f426c815f09e6) (w 0x8f205ec2770ba2 0xb120afc4d7012a 0x13a40af846d064a 0x9dc0f184d7012a))))) (q (q (q (q (w 0x2f4084415f8c4e 0x19ea02bc05702be 0x86205ec3f7087e 0x474093415f8256) (w 0xcac287411d8226 0x67e21e842882cf 0xaa056c6db0159 0x15aa015c0c501fe)) (q (w 0x2f637585a5017a 0x138a037c0cb00dd 0x41c18e40cb8b0e 0x71e2da84f0837b) (w 0x44a0e4c05709c5 0x5c072415b82b6 0x9242dd848c802f 0x7760ac801a8397))) (q (q (w 0x16002800700c1 0x1d6a0f1c1550035 0x13c20fac287057e 0x72c08940cb8196) (w 0x1c440bf85d68397 0x5de0bb84ec8477 0xb1c383423d89ce 0x65212dc10d06fa)) (q (w 0x111417a4135826a 0x204206807c84bb 0xf4c36a83da8103 0x98607b860284bf) (w 0x98e076827d07e1 0x1c8213bc4410ba5 0xaf429f42838736 0x5c4252428585b6)))) (q (q (q (w 0xa2610982110062 0x3ba06ac29701a9 0x162077c2410496 0x3b4077824184f6) (w 0x2341b0868a81df 0x3b407786b10d9e 0x16cc23240ef8dce 0x9bc1a98367034a)) (q (w 0x8c421b84350b2a 0x92e27684e709d6 0x1b3c061807f02e9 0x9f4014868300be) (w 0x32c125407f81da 0x13a40d4846709e2 0x36c19280df058a 0x4fc05a80950ea2))) (q (q (w 0x2fc003802909e6 0x3b413e86b1011a 0x13c4065857c81b7 0x8e431684e909da) (w 0xa0419282d10242 0x156c038806b032a 0x1b3c04680db016a 0x89c03f86b10052)) (q (w 0x1fe07780ed04fa 0x104427680c90b2d 0x139c27980db04d6 0x2427580ed04fa) (w 0xff4034805f00ba 0x2404680e501c2 0x43402f805d0186 0x15e4076827d0d62)))))) (q (q (q (q (q (w 0x2340e880e480d3 0xa403886cf017e 0x3bc358807f00d2 0x35a034c0ed04fa) (w 0x90203fc059047e 0x1a205fc07f01da 0x932034c0bf021e 0x39402681c30d12)) (q (w 0x23c06380e10442 0x6ec30680bf01da 0x6ec26680690b9a 0x195a034c5cd00d2) (w 0x1722013c05f004e 0x21a05fc28f06ee 0xb3c2d240c3830a 0x6c00840d78dd6))) (q (q (w 0x37e0a1874881b7 0x46a070c05709cd 0xf62077c6a5025a 0x17c4276411b815a) (w 0x14416f414389e6 0x10642638246830b 0x6c41e486b3034a 0x696115823107be)) (q (w 0x9c208dc1630235 0xd5c2db870b01aa 0x6a62f1817481ab 0x5060868141024d) (w 0x3a20d8c3ab08b5 0xcc42c140e9862e 0x50420941c3841a 0xdec25c86848283)))) (q (q (q (w 0x8b40d9821283a3 0x139c0bb820a8443 0x1fc13c41778196 0x4402c801101da) (w 0x82e03483f080ff 0x1fe076807f04fa 0x73435986d103b1 0x76602b84e7035e)) (q (w 0x1740ef83450089 0x764217875302ae 0xdf42e7811d0096 0x1ac427984e50c4e) (w 0x94c02b825500fe 0x64a022c05707e2 0x6941658145030a 0xd3c0a18597027a))) (q (q (w 0x214122836906a6 0x138c275845709da 0x1fc27284f3008a 0x3b412a827d09ce) (w 0x10ac1fb84aa8287 0x51435981af061e 0x2f414d837d0036 0x139c27984e50286)) (q (w 0x98c13e807f008a 0x13ca022c0ed04aa 0x111c080407f810a 0x7fc14440858c02) (w 0x9da09dc13b036e 0x704277414386f6 0x61622084ee82af 0x13ba0d2c44509dd))))) (q (q (q (q (w 0x149427741c186f6 0x8b620b838083b3 0x13ba11cc42509dd 0xbfc277423f8846) (w 0x91618084ee8483 0x13ba123c43f09dd 0x150c27741cd839a 0x93620b837e8497)) (q (w 0x13ba12ac35909dd 0x191c27742638a3a 0x9de34784ee84df 0x13ba13cc65509dd) (w 0x1814277427b8c9a 0xa062e784ee84fb 0x13ba00ac01509dd 0xd427740a98152))) (q (q (w 0x40608084ee806b 0x49203ac41700e9 0x192c2774125882e 0x6760ce84ee8513) (w 0x13ba0cfc19f09dd 0x105c0e2428d8a96 0xa4e36184ee838b 0x13ba05ec0bd09dd)) (q (w 0x105c12840fb81f6 0xa5633284ee84a3 0x13ba11dc23b09dd 0x1a14277425d84ba) (w 0xa6638c84ee852f 0x13ba0e8c1d109dd 0x11427742a38b0a 0x21604284ee808b)))) (q (q (q (w 0x13e20a1c14309dd 0x3fc2ac419b8336 0xaa62a98386854b 0xaae2768511080d) (w 0x3ea159c1af0be5 0xbdc10442b98382 0x46e0e0811a857b 0x3bc09683750725)) (q (w 0x37c05840ef80be 0x37e08681e28163 0x4e0f8801303dd 0xa32040c08107e1) (w 0x10c415941e38762 0x1c040ac822c83df 0x44c0c8c1950322 0x35c143428d8256))) (q (q (w 0x157c2d281050676 0x57426d84fe81af 0x80c1958400820b 0xb0629184fc8567) (w 0x416082815d09ed 0x76a0aec4310411 0x165413882730616 0x4cc07241db8462)) (q (w 0x138a118c0c1048a 0x1a407e42c3840a 0x18ec0dd84cc81fb 0x68c121849703ae) (w 0xc9413281a7047a 0x133c1ab84d906a6 0x94414d819c83af 0x1a040d782ab0c5e))))))) (q (q (q (q (q (q (w 0x89c0b4847708ea 0x3f423881d704e6 0xd5c26c80c7064a 0x204174837306e2) (w 0x13cc33b86d1099e 0x584319854d09ce 0x914004833f068e 0x171413b827900de)) (q (w 0x79c1694081841e 0x43c22b861b0896 0xfec2b2419d8222 0xaa2085c4ed0216) (w 0x15b427481070736 0x58c0ce810b0362 0x15420cec1110a9a 0x18cc279816901aa))) (q (q (w 0x31c1a1821d09b2 0x3f40ce80b70dde 0x204107816109ce 0x31e0dd85788103) (w 0x9f436286910225 0x3560e0811b02c6 0x10408dc3ed0e35 0x51c31a81488083)) (q (w 0xa7414341498252 0x58e15f841082c3 0x7720b4c1c709a9 0xecc149419d821a) (w 0x2540fd81ac8377 0x4341258546838f 0x2140d2810083af 0x8041198504810b)))) (q (q (q (w 0x11bc1cd81790812 0x14441b8827504e6 0x18c40f586b28203 0x37c00d84e5028a) (w 0xa1a0bcc10d09e6 0x125c1da82430576 0x8040ff846f0216 0x1a4c14a81af03e2)) (q (w 0xc94083832305ee 0x440bc804506fa 0x139c271804502de 0xc9414f8011033a) (w 0x44c31d810a82f3 0x776137829f008a 0x17ba0ebc1d70225 0x10c4276847b03fe))) (q (q (w 0x11b431d822b0c62 0x44c27984e5026e 0x79e137829f09ce 0x1aa4028824b0329) (w 0x138c0f3836b09d2 0xc9c0bc81dd03ae 0xc94008826f0652 0xa1c12385f282f3)) (q (w 0xefc2ff824d039a 0xd1409581290012 0x46c36e858f056a 0x46e1f6810d0a52) (w 0x148a094c1250021 0x16e02d84f100fa 0x125c02b81a309cd 0x68e0db81b309c6))))) (q (q (q (q (w 0x40c14683c3046d 0x844271817102a6 0x9400681a303e6 0x125403380650016) (w 0x2e405d80cf01a2 0xa7c33780110306 0x85a005c4a709ca 0x68c24b821302e6)) (q (w 0x13b403a84e6801b 0x4dc0d581a70226 0x16340e4400d801a 0x19c1c880d309ce) (w 0x19bc0058221001a 0x107a005c4e5053e 0x2e40dc82210876 0x14c02a84950066))) (q (q (w 0x90c24f84c50016 0x13641aa84e5099e 0xc941948327053e 0x115c03e837306e2) (w 0x2e053847100b6 0xce431685390ce1 0x2c1708511040e 0xdca005c05b014e)) (q (w 0x1f426a82e9065a 0x13ca006c4cf0016 0x42012c0c902d6 0x7b419140538a2e) (w 0x7bc0f84055810e 0x43c12d405b88c6 0x19e37c812680cb 0x1ba03ac6270021)))) (q (q (q (w 0x146c2ae8009005a 0x181c121402d8022 0x1f604c831b001e 0x179c0f8841b063d) (w 0x7c204bc205012e 0x29e10184630836 0x143c30884310579 0x84401882128173)) (q (w 0x2ee09780088063 0x33e025825901d5 0x38c0ef80c10011 0x16404880270096) (w 0x5a068c0ed0d62 0x27429a808302ea 0x2d409f83110a5a 0x168403b40178122))) (q (q (w 0x2d2041c32b0196 0xb8404140b58a5a 0x13c418280710ab6 0x24405a84f30776) (w 0xfc401486b100e6 0x1b42038c0ed00b2 0x1cc087805f002e 0x1641f886b10052)) (q (w 0x1c4274401781da 0x1cc0fa801708d2 0xfc402c86b10052 0x9a4108401781da) (w 0x21a038c1b7065e 0x5941ae4073822a 0xb842d280c88107 0xc941cd80228123)))))) (q (q (q (q (w 0x8e2b2840908ba 0x160a05ac6cb09c9 0x23c08940d3869a 0x77c12780e30052) (w 0xfc4023805d01da 0x33c08940298d62 0x89c2c64047811a 0x1e41b940b7816e)) (q (w 0x70c1a6816880f3 0x834231843309e6 0x33e07880e109e2 0x138a069c0d306dd) (w 0x33c04bc4f1012e 0x15c04b40cf81e2 0x25e07880cf00b2 0xdbc231847504e1))) (q (q (w 0x34c27940cf841a 0x139c078820d019e 0x15c02c805709e2 0xbdc02d84e280af) (w 0xb0c07881ad063e 0x15e2788057012e 0x135202cc0a7063d 0x18ac2e5405780ae)) (q (w 0x58202dc3b30382 0xad41a28297052a 0x16e02d81c104be 0x15c078809106e5) (w 0x29e141852a812f 0x3c41628095038e 0x41c16281ad00ae 0x33e04b80f109d2)))) (q (q (w 0x62426085530751 0x32417280250b3a 0xdbc1b9856505c2 0x41c02b845701e2) (w 0x33e04b80cf09d2 0x15c07882a10475 0xb9413f860881c3 0xdbc1b98607069e)) (w 0x1c7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(2,9866182799),(5,102265051619472),(6,12483526800),(7,1842016232757452818),(8,1425561),(9,88859811129698100147765288),(10,9003029023752843591794),(11,8892389095005297647649),(13,1035927981598785704),(14,1085494518957334697),(15,1058470169931014317),(16,1121499123834839191),(17,508950742720446496),(18,16711123025),(19,52896887902251792209158279),(20,66498004416753412135280673),(21,8892118859784725340299),(22,1135044007845879961),(23,120959836307539),(24,32989308665867),(25,4243124977508542398470),(26,9335133493863080435826),(27,1900633),(28,96218677207186),(32,72846451511323793389117610),(34,1135044010999431201),(35,5131994377749018893908951772061841),(36,1139547610694230130),(39,102816619348082),(41,9187577558970112614550),(42,34760565381068208910819379),(43,2031768),(44,4464630028177733246998),(45,1121525515335139442),(49,837732756368056358),(50,1053967119858131113),(51,1053944579131539591),(52,102816082436129),(54,15435759638),(55,102816284008587),(56,34759015656392788417978390),(57,752164366870962246),(58,15503646873),(59,513466988275335248),(60,1085434036555808800),(61,28110587807869520008265734),(62,418883698982051863),(63,138554573144173),(64,136901748498607),(65,129758144094347),(66,9150643533480057020530),(67,517972787932479526),(68,138548934737952),(69,63475173277808086433841299),(72,16711999569),(73,1116992767508578336),(75,15503392800),(80,16108036204),(82,7969808679346547925142),(83,75262384594584995663503430),(84,124257498996850),(86,1058470169796796589),(88,70427898675125208245993606),(89,102816619585650),(90,1058470170803429434),(91,851265549442179127),(92,8338473319551376089176),(93,1058442129498579078),(94,76171514199766513923268722),(95,544998784414605415),(97,4243233078742872367119),(99,1058448728514691229),(100,1966161),(101,136352328237113),(102,563016481458937944),(103,10201489440),(104,66498779256567352211415073),(105,9334597485234819104800),(106,8855495628299160641650),(107,1121528813870325904),(109,1035927981263224985),(111,1035930730847658157),(112,1139505823682019360),(113,563012631490248736),(116,606662256222175263997708968090),(119,614090803557909465812704264299),(120,1245273),(121,16643653664),(122,131951059730464),(123,100617461899411),(124,563016481458970716),(125,134155587002482),(126,102816081780769),(128,41875732781492666828910607954814042144),(130,1135012671697158205),(131,1884231),(132,100617394970796),(133,138554573144096),(139,842273747377684630),(141,1085496715094909101),(142,8633913996644156039340),(143,96218610016391),(145,139104933027954),(146,837770147750289523),(147,1053944579131539622),(148,837770147347505267),(151,129204361502859),(152,1121515066753458342),(153,115461405974642),(154,8486322025257118056582),(157,2332739567355529043142499535036462),(160,8892384600202501546153),(161,1121525515335147634),(163,129207784300683),(164,8670987630975894544551),(165,139104932995244),(166,810744151469572235),(167,138546317598781),(168,138555109056627),(171,100617462112370),(173,1139531664017686696),(174,124258907758706),(175,127008761110703),(177,132506990575761),(179,66528239034471),(187,9150666030035837780000),(188,75264118638075766801055833),(190,9150404784415958327328),(194,136905640812658),(195,9150449851752339955744),(197,139104396075209),(198,68727060914224),(199,8670811983992216232071),(200,1040427732801208435),(204,8892384613396641079462),(205,8855301948774091194429),(206,1058472368484507821),(207,1139547610090717298),(208,127005338247303),(210,139104664068210),(212,71031291772857638706036870),(216,9298280541963685781675),(218,9597411408),(221,9187537021624724537458),(222,15435759698),(223,14026924135),(224,129208120270962),(226,8523183987107499745395),(229,9335043396031472877736),(230,100617327632498),(231,9335110968167825211549),(232,1085496718316478578),(233,132506923409553),(234,136905372786914),(236,842271545871089778),(237,309521281802300121991927529504),(241,9335174024612338540658),(242,842269349196734603),(244,1085495065290580110),(254,824256600088977543),(260,134155586912370),(261,105565667057697),(266,12282355881),(268,127008761045158),(269,8121016342),(271,66527433334839),(273,129204361732238),(274,66496823744058005826723980),(276,9187564043223696793773),(278,15705333875),(279,139101979648157),(280,66497598520821549441900658),(282,139104396075196),(284,134705409581170),(285,1139547609687761010),(286,131954281414705),(287,134705409843314),(288,14295916658),(289,27381145676),(290,14161174642),(294,15436898419),(297,1245217),(298,139104060350578),(302,1139531664151781490),(303,1058470170803470504),(304,824258249356419210),(305,76473450479735696176791666),(311,136903694655602),(317,1139547610761724018),(320,1121520564311597170),(321,128104312660038),(322,3911128624576628064326),(324,124257096065138),(332,1058472917166243954),(335,139104932790386),(337,100617461874802),(338,61963241226527355190780044),(339,102816082665614),(345,544997681681326112),(348,1099007517198622834),(351,132505379938449),(352,1116998266073382944),(354,6912933910),(407,517946396499173398),(424,1139543211641249949),(433,139103053611165),(455,1121531011081502901),(470,132506654941329),(479,1117025214578606248),(504,12886081569),(507,1121528812594897041),(560,1049437680969285774),(604,132506923581645),(643,13624025158),(648,16107307089),(653,100617059246215),(659,563016481123033141),(665,127008760971398),(667,96218878427275),(668,16980353224),(669,2031705),(685,100617059377294),(690,7584022560),(694,1135039612953886892),(700,129205234262191),(703,134705409056818),(710,517946946456313882),(712,139104396075240),(717,1121515062055010352),(720,563016481593032760),(724,837770148085809267),(741,136904701575337),(746,1121530463808970968),(752,7584145482),(761,134154512908402),(775,562985691509030944),(778,132506654998729),(782,14832697501),(783,15503081578),(784,7584055328),(787,15503646895),(788,8389304400),(790,136903761952921),(791,136905372786904),(796,1139539913106366621),(797,136905372663977),(802,16174096465),(804,96218677125259),(809,68727060914280),(812,12953297049),(815,1139547061341741273),(817,12953264273),(829,136905574195431),(831,1058442130236776587),(842,136905372598441),(843,1117025214578606253),(844,114912589840528),(847,16106848288),(848,517946396499173414),(852,6912868366),(854,1040455770481770634),(856,12886179873),(860,103366643802285),(863,102816283992218),(867,1139539913509036205),(869,1058470170803527855),(872,96217066512527),(874,130304208887976),(878,1085496717980590253),(881,130303873360038),(886,100617059377302),(887,102816082641051),(896,127008760971407),(897,132506923409578),(900,4612104892778641981480),(902,136904768585881),(903,1121528812057993369),(905,1067481767030939687),(907,139104396075216),(922,1139547609755230361),(931,1581243)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2082451,get4 s2082451 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2082451 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x15c078814b0d3d 0x40e07184f280af 0x15e08380f100ae 0x41c02b80e10205) (w 0x15e04b80cf01e2 0x17ca04bc10701c5 0x94c02b40cf8482 0x1e431380ca80af)) (q (w 0x4427883730192 0x15a070c53b00ae 0x99c09d407580ea 0x92404440f1865e) (w 0x20406385790226 0x32401180f109ca 0x60c1e1862f09da 0x31e02b85cb0022))) (q (q (w 0x42c272844b0395 0x7cc0d781b708da 0x8f40d08533022a 0x3243108023069a) (w 0x31c116862f09da 0x1d427184e70b96 0x1f402b801101c2 0x2441b98371064a)) (q (w 0x1f6070807509c6 0x44c130867f0459 0x4a428d81c50a66 0xc2063c0570256) (w 0x128c2458001044e 0x10c40a8801306c2 0x118c09c80990136 0x87c02c81b70d42)))) (q (q (q (w 0x139406384e30196 0x13c427380fd0656 0xe0c02b80110306 0x603e83f10d62) (w 0x11b40cb857f0e01 0x1c40f98145022a 0xabc1bc4013836e 0x108416d84bf0486)) (q (w 0xc6418d8099001e 0x6dc1c183250026 0xc415d807a801f 0x18b4148828b0b1a) (w 0x4c190831f04d2 0x4e0db8057065e 0x13b4031826d0b35 0x3440c883f7022a))) (q (q (w 0x15c2e580a50226 0xc604884e701da 0x13407580b70549 0x2ac368806a80b3) (w 0x18b40268059011a 0xd3400980950062 0x1394271800f06da 0x139c07e80750122)) (q (w 0x3b402b80110002 0x603e83f10d62 0x51c02b82610211 0xd240c781a8801f) (w 0x2b43658149022e 0x1b740074013828e 0x11b41da838e801f 0x1c3c31681130e1a))))) (q (q (q (q (w 0x3c008403180ae 0x166000824d00ae 0x13c4065832b00f1 0x12e4018405980b2) (w 0x412686dd00b2 0xa1202cc0570022 0x15941b883270652 0xf0c27681070192)) (q (w 0x7ea02cc00100b2 0x86c04a84eb00e6 0x164274828f09e2 0xa0c09840638002) (w 0x29c0fd406b88de 0x1ac192806d012a 0x18c08984e9020e 0x402b8011024a))) (q (q (w 0x1ae00084e880c7 0xa3c35486450711 0x1441cd81e880e3 0x1c614780710712) (w 0x4442d4811500d6 0x18e02b801100c6 0x13c4010806f0011 0x27404f806d0656)) (q (w 0x15c0088117012a 0x5fc01686968043 0x8402b86b90492 0x403180570022) (w 0x13c431d81348043 0x15c00883250656 0xec00180210002 0x6f41a6802e805b)))) (q (q (q (w 0xfc021802d06de 0x2c4237402d8002 0x13c431d8113011e 0x1c05183250656) (w 0x192400680030042 0xe02b8011005a 0xbdc1a5803d0325 0xc1b781bd069a)) (q (w 0xb4324800d018a 0xe00080570022 0xcac278863b0035 0x402b8011064a) (w 0x164001816d0042 0xb840a0801a800f 0xc0b6800706e6 0x401080570022))) (q (q (w 0x6d40ca400380b2 0xb842748071022a 0x43406d817b0822 0x402b80110006) (w 0x20408940038042 0xcac278863b000f 0x6e02b8011064a 0x8427880cb00f1)) (q (w 0xb434a8006805b 0x4400d837305c2 0x4406f800300ae 0x4001802100ae) (w 0x1aa406180228007 0x32427684eb020e 0x16400184e709d2 0x7842d440038002)))))) (q (q (q (q (q (w 0x97a003c1f708d6 0xa3c27681250a0e 0x51c007801304c2 0x15c00884e907e2) (w 0x3e0018001049a 0x13b405f800709e1 0x45402b80110332 0x4274828f010e)) (q (w 0xe1c1cd806909d6 0x13a41f88377051e 0x13ac00080570022 0x1682003c00f0006) (w 0xcac1f484f30196 0x12e401884f1077e 0x15c00886dd002e 0xc0008007049a))) (q (q (w 0x84413584e6801f 0x51420380b5036e 0xab41e983db07ba 0x3c27685e105ce) (w 0x138c12680570022 0xc00084e9000e 0x6540df84128007 0xcc02a8420801f)) (q (w 0x17841cf82af0562 0x4641cd800f09da 0xa3c0438387022a 0x1c27180570022) (w 0x13ac00084e906ee 0x196402b40018006 0x1964331800a8007 0x43a380570002)))) (q (q (q (w 0x4ac0ab81f68003 0x61433d40078002 0x2740fc400f8002 0xd2009c009039a) (w 0x97412b81a50572 0x18b40f1401b8002 0x15c11d822f06c6 0x8ac0ed40218002)) (q (w 0x76032801c8047 0x2a40d280fb0915 0x914356402d8002 0x40e08085028e) (w 0x33a017c0570022 0x14e40d282bf02b6 0x444000856d0826 0x139c35880928067))) (q (q (w 0xb401fc1050077 0xeb40938033071a 0xbc00880070222 0xea019c0570016) (w 0xd401f4043844e 0x401780330086 0xce02b8011000e 0x2841ee827b00fd)) (q (w 0x614007833908d6 0x15c019814304de 0x9540b140338002 0x10e00083f5006b) (w 0xacc27840558226 0x1ac4271803b0336 0xfc02a803b89ce 0x15c00580110c4e))))) (q (q (q (q (w 0x10c05e403f8066 0x1cd411d40438002 0x1660008057053e 0x10c02c80c90111) (w 0xcc089803f00b6 0x435880570016 0x47c14c81268067 0x44000810d0242)) (q (w 0x2c019803f80ae 0xd8412e403380ae 0x1392031c00100b3 0x1c1f88065830e) (w 0x18c27980570022 0x8c400440638066 0xeb430e806700d3 0x44403180ff0056))) (q (q (w 0x15c0088033011e 0xfc40bb40638002 0x19603284f280cf 0xd34077802900d1) (w 0x13ac27680f907be 0x19c07f806509e2 0xbc031801b09e6 0x4400381110002)) (q (w 0x1e0198057011e 0xa9407583470265 0x11407a80ff009a 0xce4316801b0c3a) (w 0x50c137800f064a 0x15c019808f000e 0x3a422a40078002 0x1b1c1ea83490682)))) (q (q (q (w 0x5640af8015003e 0x4400081c104be 0x39a007c11300ae 0x15c07f80470072) (w 0x604033848d0daa 0xd8412c8351091a 0x185200dc0570022 0xd3430e837105c2)) (q (w 0xa60be84e4803f 0xa426982e90581 0xbe06082248053 0xac0d0801f0012) (w 0xcc01480ff0096 0xa602b801109e6 0xeb4004861d005d 0xfc4013804b0056))) (q (q (w 0x15c008802901da 0x149c38440298066 0x6341ef813d0746 0x13ac27680f90ca6) (w 0x13cc01484e509e2 0x44c0b780750036 0x3e0198007001e 0x18401e801f0695)) (q (w 0x175401c812d047e 0x35c0d880050dc6 0x7541d581e9081e 0x402280570022) (w 0x8f408040058042 0x139c00dc001008a 0x1407a83250652 0x1d4010805b008a))))))) (q (q (q (q (q (w 0x1c08980330002 0x8c2734005801e 0x10c27684e50c3e 0x16c22b8045000a) (w 0xcc000802109e6 0x1600780070226 0x862003c361090d 0x4409080010382)) (q (w 0x1d40bb400f80ae 0x3c00e803f07e2 0x3e00280570022 0x172c00e832501e9) (w 0xfc1f8800f0376 0x4400080050242 0x146c05d400580ae 0x3e02b801101ee))) (q (q (w 0x88c097805f0025 0x4005800f0226 0x73a005c0570022 0x4005836104ba) (w 0x7602b8011042a 0x4278832b012d 0x13cc1f8801f800a 0x304045401d803a)) (q (w 0x2412281cd013a 0x3c089812f004e 0x44005801d01fe 0x4410a800100ae) (w 0x374057400b80ae 0x1841a5801901b2 0x20c34c846104c6 0x1c5c0c58591046a)))) (q (q (q (w 0x15c008865f07d2 0x341b0825d0c72 0xfc4079400f8002 0xd2007c00f0a22) (w 0x4200cc00107d2 0xea00ec057033a 0x86005800f0032 0x74000811300b2)) (q (w 0x5200ec0050016 0x8e0008483079a 0x13b4278816709d1 0x1c2188019000a) (w 0x394122834b0046 0x24060808d01fe 0x3c08f8001025e 0x43c1b080570022))) (q (q (w 0x1e010800b003a 0x3e003801f09e5 0x36c1df83cf0411 0x118c00b82f70862) (w 0x33427680cb037a 0x3c27884e90656 0x1402b80110002 0x1e00384f30016)) (q (w 0x2e000804900ad 0x59423587030779 0x9840c283390c5a 0x44000810f04de) (w 0x4bc009400f80ae 0x4402b851b0002 0x8e40a3401380ae 0x73408d800900a6))))) (q (q (q (q (w 0x437681f90226 0x5e02b80110a36 0x1394273823d0c1d 0x2415b81650082) (w 0x4c1f88017013a 0x146c00584f3001e 0x1c00280570022 0x6740e98030801f)) (q (w 0x1da009c0570022 0xfc400980c90c52 0x13a4083817901c6 0x2c279800100ae) (w 0x1e0028007001e 0x4741df871300e1 0x2e404a84ed0546 0x1b44195821b0ab6))) (q (q (w 0xdf414480570022 0x13a427883f10002 0x152005c005000e 0x13cc10a84cf0546) (w 0x38c06482e9012a 0xcac0058373058a 0x427884e9020e 0x2e00280570022)) (q (w 0x32c17b815d08c5 0x13c41958001037a 0x14003837d0016 0x1742ad814c8017) (w 0x14429b8460801f 0xba41b986a9006e 0x13a4004800f099e 0x1c1be82890502)))) (q (q (q (w 0x2c28d8001000a 0x13ca009c0570022 0x6f417b819f012e 0xdf4000805702f2) (w 0x2c00280070026 0x146c00780088027 0x4400082810512 0xb400a400f80ae)) (q (w 0x3c02280010246 0xdf4005801307e2 0x160008005000e 0x7f4004809d009d) (w 0x4400080b300de 0x53c1b7400780ae 0xcac04980d308c6 0x1c27380cb09e2))) (q (q (w 0x7443174009800a 0x15c008800101aa 0x1bbc0ec86be8017 0x5540f282a700be) (w 0x6c02b80110002 0x172c14f81130452 0xdcc192832904de 0x15c00884e70122)) (q (w 0x24000800b000e 0x38c012400b800a 0x15c083817906e6 0x14003800b0002) (w 0x44002820b0012 0x1d1c006400180ae 0x402b80030cc6 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h55 h59 h61 h64 h79 h88 h92 h95 h109 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082451 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1399,Z2878,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),(R u98 Z1735 98),Z3220,(R u65 Z443 65)⟩,⟨Z815,(R u109 Z2109 109),Z4153,Z815⟩,⟨(R u82 Z1121 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1496 u95 95) u125 125),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u65 Z129 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1836 98),Z3496,(R (R Z560 u79 79) u107 107)⟩,⟨Z950,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z950,Z950⟩,⟨Z1192,Z2655,Z1192,Z1192⟩⟩,⟨⟨(R u65 Z238 65),Z1530,Z2995,(R u65 Z238 65)⟩,⟨(R u109 Z651 109),(R u34 Z1918 34),Z3799,(R u109 Z651 109)⟩,⟨(R u82 Z1000 82),(R u111 (R u109 Z2304 109) 111),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1265,(R Z2699 u114 114),Z1265,Z1265⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1551,(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z348 u79 79) u103 103)⟩,⟨Z718,Z2011,(R (R Z3963 u15 15) u79 79),Z718⟩,⟨Z1063,(R u109 Z2365 109),Z1063,Z1063⟩,⟨(R u82 Z1323 82),Z2767,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1411,(R (R (R Z2884 u55 55) u64 64) u184 184),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z452 65),Z1746,(R (R Z3225 u125 125) u128 128),(R u65 Z452 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z2132 34),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z184,Z1503,(R (R Z2959 u123 123) u125 125),Z184⟩,⟨Z604,(R u98 Z1840 98),Z3553,Z604⟩,⟨Z960,(R u48 (R u43 Z2228 43) 48),Z960,Z960⟩,⟨Z1200,(R Z2673 u50 50),Z1200,Z1200⟩⟩,⟨⟨Z282,Z1535,Z3003,Z282⟩,⟨(R u109 Z663 109),(R u98 Z1937 98),Z3854,(R u109 Z663 109)⟩,⟨Z1027,(R u111 (R u109 Z2317 109) 111),Z1027,Z1027⟩,⟨Z1273,(R (R (R Z2722 u55 55) u61 61) u181 181),Z1273,Z1273⟩⟩,⟨⟨Z383,Z1618,(R (R Z3118 u123 123) u128 128),Z383⟩,⟨Z722,(R u48 (R u39 Z2020 39) 48),(R (R Z3975 u15 15) u79 79),Z722⟩,⟨(R Z1070 u81 81),(R u48 Z2450 48),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1343,Z2781,Z1343,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2909 u88 88) u119 119) u128 128),(R u1 Z101 1)⟩,⟨Z498,(R u43 (R u39 Z1764 39) 43),Z3318,Z498⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),Z1510,Z2965,(R u1 Z211 1)⟩,⟨(R Z615 u92 92),(R u39 Z1868 39),Z3641,(R Z615 u92 92)⟩,⟨(R Z964 u81 81),(R u43 Z2233 43),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1236,Z2681,Z1236,Z1236⟩⟩,⟨⟨Z300,Z1540,(R Z3015 u114 114),Z300⟩,⟨Z681,(R u98 Z1944 98),Z3901,Z681⟩,⟨Z1039,(R u48 Z2342 48),Z1039,Z1039⟩,⟨(R Z1282 u81 81),Z2736,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z1629 u31 31) u64 64) u160 160),Z3177,(R Z404 u88 88)⟩,⟨(R u48 Z790 48),Z2056,(R (R Z3979 u15 15) u79 79),(R u48 Z790 48)⟩,⟨(R u18 Z1077 18),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2788,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1478,Z2921,(R u65 Z125 65)⟩,⟨(R u43 Z528 43),(R u98 Z1826 98),Z3441,(R u43 Z528 43)⟩,⟨Z937,(R u43 Z2174 43),Z937,Z937⟩,⟨Z1184,(R (R Z2646 u119 119) u123 123),Z1184,Z1184⟩⟩,⟨⟨(R u65 Z231 65),Z1516,(R Z2989 u50 50),(R u65 Z231 65)⟩,⟨Z624,(R (R Z1901 u97 97) u103 103),Z3706,Z624⟩,⟨(R u18 Z974 18),Z2269,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1254,Z2692,Z1254,Z1254⟩⟩,⟨⟨(R u39 Z316 39),Z1546,Z3085,(R u39 Z316 39)⟩,⟨Z700,(R u39 Z1962 39),(R (R Z3940 u15 15) u79 79),Z700⟩,⟨Z1053,(R u109 Z2361 109),Z1053,Z1053⟩,⟨(R u18 Z1302 18),(R Z2751 u125 125),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u1 Z423 1)⟩,⟨(R u48 Z795 48),(R u43 Z2067 43),Z4061,(R u48 Z795 48)⟩,⟨(R u82 Z1108 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2799,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1401,(R (R (R Z2880 u55 55) u64 64) u184 184),(R u65 Z24 65)⟩,⟨(R u65 Z446 65),(R u98 Z1736 98),Z3221,(R u65 Z446 65)⟩,⟨Z817,(R (R Z2114 u97 97) u107 107),Z4158,Z817⟩,⟨Z1129,Z2594,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1497 u95 95) u125 125),Z2946,(R u65 Z130 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1837 98),Z3500,(R (R Z564 u79 79) u107 107)⟩,⟨Z951,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z951,Z951⟩,⟨Z1196,Z2664,Z1196,Z1196⟩⟩,⟨⟨(R u65 Z239 65),Z1532,Z2997,(R u65 Z239 65)⟩,⟨Z652,(R u34 Z1922 34),Z3813,Z652⟩,⟨(R u82 Z1012 82),(R u111 (R u109 Z2306 109) 111),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1267,Z2700,Z1267,Z1267⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1552,(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z352 u79 79) u103 103)⟩,⟨Z719,(R u48 (R u39 Z2013 39) 48),(R (R Z3964 u15 15) u79 79),Z719⟩,⟨Z1064,Z2374,Z1064,Z1064⟩,⟨(R u82 Z1332 82),Z2768,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1412,Z2897,(R u1 Z90 1)⟩,⟨Z455,(R u43 (R u39 Z1751 39) 43),(R (R Z3226 u125 125) u128 128),Z455⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2134 34),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z2620 u55 55) u59 59) u179 179),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z185,Z1504,(R (R Z2960 u123 123) u125 125),Z185⟩,⟨Z606,(R u98 Z1841 98),Z3613,Z606⟩,⟨Z961,(R u48 (R u43 Z2229 43) 48),Z961,Z961⟩,⟨Z1201,Z2678,Z1201,Z1201⟩⟩,⟨⟨Z287,Z1536,Z3004,Z287⟩,⟨(R u109 Z664 109),(R u98 Z1938 98),Z3866,(R u109 Z664 109)⟩,⟨Z1032,(R (R u109 Z2327 109) u125 125),Z1032,Z1032⟩,⟨Z1274,(R (R (R Z2724 u55 55) u61 61) u181 181),Z1274,Z1274⟩⟩,⟨⟨(R Z400 u88 88),Z1620,(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z400 u88 88)⟩,⟨Z723,(R u39 Z2021 39),(R (R Z3976 u15 15) u79 79),Z723⟩,⟨(R Z1072 u81 81),(R u48 Z2453 48),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1344,Z2782,Z1344,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2910 u88 88) u119 119) u128 128),(R u1 Z102 1)⟩,⟨(R Z510 u66 66),Z1782,Z3319,(R Z510 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2157 98),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1513,Z2966,(R u65 Z225 65)⟩,⟨(R Z616 u92 92),(R (R Z1877 u33 33) u45 45),Z3661,(R Z616 u92 92)⟩,⟨(R Z966 u81 81),(R u48 Z2240 48),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1242,Z2682,Z1242,Z1242⟩⟩,⟨⟨(R u39 Z304 39),Z1541,(R Z3016 u114 114),(R u39 Z304 39)⟩,⟨Z691,(R u98 Z1948 98),Z3903,Z691⟩,⟨(R Z1046 u17 17),(R u48 Z2343 48),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1285 u81 81),(R (R Z2747 u119 119) u125 125),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z1630 u31 31) u64 64) u160 160),Z3194,(R Z405 u88 88)⟩,⟨Z791,(R (R Z2058 u103 103) u112 112),(R (R Z3980 u15 15) u79 79),Z791⟩,⟨(R u18 Z1081 18),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2793,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1479,Z2922,(R u65 Z126 65)⟩,⟨(R u43 Z532 43),(R u98 Z1827 98),Z3488,(R u43 Z532 43)⟩,⟨(R Z940 u17 17),(R u43 Z2179 43),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1187,Z2647,Z1187,Z1187⟩⟩,⟨⟨(R u65 Z232 65),Z1527,(R Z2991 u50 50),(R u65 Z232 65)⟩,⟨Z626,Z1905,Z3756,Z626⟩,⟨(R u18 Z981 18),(R (R Z2270 u107 107) u112 112),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1259 u17 17),Z2693,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u39 Z319 39),Z1548,Z3087,(R u39 Z319 39)⟩,⟨Z701,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3946,Z701⟩,⟨Z1057,(R u109 Z2362 109),Z1057,Z1057⟩,⟨(R u18 Z1303 18),(R (R Z2752 u119 119) u125 125),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u1 Z424 1)⟩,⟨(R u48 Z796 48),(R u43 Z2080 43),Z4075,(R u48 Z796 48)⟩,⟨(R u82 Z1109 82),Z2525,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2802 u114 114),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1404,(R (R (R Z2881 u55 55) u64 64) u184 184),(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R u98 Z1739 98),Z3223,(R u65 Z447 65)⟩,⟨Z820,Z2117,Z4164,Z820⟩,⟨Z1135,Z2604,Z1135,Z1135⟩⟩,⟨⟨Z147,(R (R Z1499 u95 95) u125 125),Z2947,Z147⟩,⟨Z595,(R u98 Z1838 98),Z3521,Z595⟩,⟨Z952,Z2223,Z952,Z952⟩,⟨Z1197,Z2665,Z1197,Z1197⟩⟩,⟨⟨Z244,Z1533,Z2998,Z244⟩,⟨(R u109 Z653 109),(R u98 Z1932 98),Z3848,(R u109 Z653 109)⟩,⟨Z1023,(R u111 (R u109 Z2313 109) 111),Z1023,Z1023⟩,⟨Z1268,Z2710,Z1268,Z1268⟩⟩,⟨⟨(R Z375 u136 136),Z1606,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z375 u136 136)⟩,⟨Z720,(R u48 (R u39 Z2016 39) 48),(R (R Z3965 u15 15) u79 79),Z720⟩,⟨Z1065,Z2375,Z1065,Z1065⟩,⟨(R u82 Z1334 82),(R Z2776 u50 50),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1413,(R (R Z2906 u119 119) u128 128),(R u1 Z91 1)⟩,⟨Z486,(R u43 Z1754 43),(R (R Z3227 u125 125) u128 128),Z486⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2624,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z190 u66 66),Z1506,(R (R Z2961 u123 123) u125 125),(R Z190 u66 66)⟩,⟨(R Z612 u92 92),Z1852,Z3632,(R Z612 u92 92)⟩,⟨Z962,(R u48 (R u43 Z2230 43) 48),Z962,Z962⟩,⟨Z1202,Z2679,Z1202,Z1202⟩⟩,⟨⟨Z288,Z1538,Z3007,Z288⟩,⟨Z671,(R u98 Z1942 98),Z3868,Z671⟩,⟨Z1037,Z2329,Z1037,Z1037⟩,⟨Z1277,Z2732,Z1277,Z1277⟩⟩,⟨⟨(R Z402 u88 88),Z1623,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z402 u88 88)⟩,⟨Z777,(R u48 Z2031 48),(R (R Z3977 u15 15) u79 79),Z777⟩,⟨(R Z1074 u81 81),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1355,Z2783,Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2911 u88 88) u128 128),(R u65 Z117 65)⟩,⟨Z512,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3327,Z512⟩,⟨Z917,(R u98 Z2160 98),Z917,Z917⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z2643 u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),Z1514,Z2977,(R u65 Z226 65)⟩,⟨(R Z617 u92 92),(R u109 Z1886 109),Z3670,(R Z617 u92 92)⟩,⟨(R Z967 u81 81),(R u48 Z2242 48),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1247,Z2690,Z1247,Z1247⟩⟩,⟨⟨(R u39 Z307 39),Z1542,(R Z3017 u114 114),(R u39 Z307 39)⟩,⟨(R Z694 u142 142),(R u98 Z1949 98),(R (R Z3919 u15 15) u79 79),(R Z694 u142 142)⟩,⟨Z1051,(R u48 Z2344 48),Z1051,Z1051⟩,⟨(R Z1286 u81 81),(R (R Z2748 u119 119) u125 125),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z1631 u31 31) u64 64) u160 160),Z3196,(R u1 Z417 1)⟩,⟨(R u48 Z792 48),(R (R Z2059 u103 103) u112 112),Z4046,(R u48 Z792 48)⟩,⟨(R u18 Z1088 18),Z2488,(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z1381,Z2794,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1490,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z127 65)⟩,⟨Z541,(R u98 Z1828 98),Z3491,Z541⟩,⟨Z948,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z948,Z948⟩,⟨Z1190,Z2652,Z1190,Z1190⟩⟩,⟨⟨(R u65 Z233 65),Z1528,Z2992,(R u65 Z233 65)⟩,⟨(R (R Z640 u15 15) u45 45),(R u34 Z1910 34),Z3765,(R (R Z640 u15 15) u45 45)⟩,⟨(R u18 Z983 18),(R (R Z2271 u107 107) u112 112),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1262,(R Z2696 u114 114),Z1262,Z1262⟩⟩,⟨⟨Z329,Z1549,Z3091,Z329⟩,⟨Z703,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3957,Z703⟩,⟨Z1058,(R u109 Z2363 109),Z1058,Z1058⟩,⟨(R u82 Z1319 82),Z2753,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u65 Z434 65)⟩,⟨(R u48 Z797 48),(R (R Z2089 u33 33) u45 45),Z4077,(R u48 Z797 48)⟩,⟨(R u82 Z1119 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2804 u114 114),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1407,(R (R (R Z2883 u55 55) u64 64) u184 184),(R u65 Z28 65)⟩,⟨(R u65 Z449 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3224 u125 125) u128 128),(R u65 Z449 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z2122 34),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z2615 u55 55) u59 59) u179 179),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z172,Z1500,Z2948,Z172⟩,⟨Z598,(R u98 Z1839 98),Z3525,Z598⟩,⟨Z953,(R u48 (R u43 Z2224 43) 48),Z953,Z953⟩,⟨Z1199,(R Z2671 u50 50),Z1199,Z1199⟩⟩,⟨⟨Z275,Z1534,Z3001,Z275⟩,⟨(R u109 Z654 109),(R u98 Z1936 98),Z3849,(R u109 Z654 109)⟩,⟨Z1025,(R u111 (R u109 Z2315 109) 111),Z1025,Z1025⟩,⟨Z1271,Z2719,Z1271,Z1271⟩⟩,⟨⟨(R Z377 u136 136),Z1617,Z3111,(R Z377 u136 136)⟩,⟨Z721,(R u48 (R u39 Z2019 39) 48),(R (R Z3966 u15 15) u79 79),Z721⟩,⟨Z1069,(R u48 Z2448 48),Z1069,Z1069⟩,⟨Z1341,(R Z2778 u50 50),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1447,(R (R (R Z2907 u88 88) u119 119) u128 128),(R u1 Z99 1)⟩,⟨Z497,(R u43 (R u39 Z1763 39) 43),Z3317,Z497⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1176 u88 88) u95 95),Z2630,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨(R u1 Z207 1),Z1507,(R (R Z2964 u123 123) u125 125),(R u1 Z207 1)⟩,⟨(R Z614 u92 92),(R u39 Z1855 39),Z3639,(R Z614 u92 92)⟩,⟨Z963,(R u43 Z2231 43),Z963,Z963⟩,⟨Z1235,Z2680,Z1235,Z1235⟩⟩,⟨⟨(R Z296 u66 66),Z1539,(R Z3013 u114 114),(R Z296 u66 66)⟩,⟨Z680,(R u98 Z1943 98),(R (R Z3897 u15 15) u79 79),Z680⟩,⟨Z1038,(R u48 Z2341 48),Z1038,Z1038⟩,⟨Z1280,Z2733,Z1280,Z1280⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z403 u88 88)⟩,⟨Z789,Z2053,(R (R Z3978 u15 15) u79 79),Z789⟩,⟨Z1076,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z1076,Z1076⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z2787,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2912,(R u65 Z118 65)⟩,⟨(R u43 Z522 43),(R u34 Z1810 34),Z3328,(R u43 Z522 43)⟩,⟨Z935,(R u98 Z2163 98),Z935,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1515,Z2978,(R u65 Z227 65)⟩,⟨Z618,(R u109 Z1898 109),Z3697,Z618⟩,⟨Z970,Z2265,Z970,Z970⟩,⟨Z1248,Z2691,Z1248,Z1248⟩⟩,⟨⟨(R u39 Z310 39),Z1545,Z3071,(R u39 Z310 39)⟩,⟨(R Z695 u142 142),(R u98 Z1950 98),Z3938,(R Z695 u142 142)⟩,⟨Z1052,(R u48 Z2345 48),Z1052,Z1052⟩,⟨Z1288,(R (R Z2750 u119 119) u125 125),Z1288,Z1288⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),Z3197,(R u1 Z421 1)⟩,⟨(R u48 Z793 48),Z2064,Z4050,(R u48 Z793 48)⟩,⟨(R u82 Z1107 82),Z2499,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2795,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1495 u95 95) u125 125),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z128 65)⟩,⟨Z546,(R u98 Z1829 98),Z3495,Z546⟩,⟨Z949,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z949,Z949⟩,⟨Z1191,Z2653,Z1191,Z1191⟩⟩,⟨⟨(R u65 Z237 65),Z1529,Z2994,(R u65 Z237 65)⟩,⟨Z650,(R u34 Z1916 34),Z3774,Z650⟩,⟨(R u82 Z999 82),(R u111 (R u109 Z2303 109) 111),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1264,(R Z2697 u114 114),Z1264,Z1264⟩⟩,⟨⟨Z332,Z1550,(R (R (R Z3092 u59 59) u64 64) u188 188),Z332⟩,⟨Z713,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3960,Z713⟩,⟨Z1059,(R u109 Z2364 109),Z1059,Z1059⟩,⟨(R u82 Z1322 82),Z2755,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z440 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u65 Z440 65)⟩,⟨Z814,(R u109 Z2096 109),Z4078,Z814⟩,⟨(R u82 Z1120 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1395,(R Z2805 u114 114),Z1395,Z1395⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
