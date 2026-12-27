import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2400002 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10201333784) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400995) (lf 6241755149) (lf 1990771)) (node (node (lf 5301739535) (lf 12214362166) (lf 5301739535) (lf 5301739535)) (lf 15906250925) (lf 133604958691475) (lf 139104597409980)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 3825655861) (lf 139103053766861) (lf 3424567)) (node (lf 85837127663781805736280076) (lf 125358554317000) (lf 66528037642281) (lf 3457387))) (node (node (node (lf 10134560903) (lf 10469769244) (lf 10134560903) (lf 10134560903)) (lf 6912548903) (lf 52232238784527) (lf 68727329415253)) (node (node (lf 927820697673220230) (lf 15435874371) (lf 927820697673220230) (lf 927820697673220230)) (lf 1466419) (lf 16443482325) (lf 1056865)) (node (lf 100615582834823) (lf 136901614297241) (lf 12913153249393756454942) (lf 3522881)) (node (lf 18144022421519) (lf 5436416071) (lf 59930565173323) (lf 3424627))) (node (node (node (lf 900812294652502150) (lf 10604027934) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046766601) (lf 53331750412365) (lf 9298276040563618513076)) (node (node (lf 7674638247921714299016) (lf 14630518874) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094107701) (lf 12691900403601361141784) (lf 3211535)) (node (lf 101715094446217) (lf 499741) (lf 1053968771944571042) (lf 3490127)) (node (lf 18144022470673) (lf 58829174317131) (lf 68726792478765) (lf 3539325))) (node (node (node (lf 13624369291) (lf 1335392) (lf 13624369291) (lf 13624369291)) (lf 352267) (lf 132505178595473) (lf 16712106168)) (node (node (lf 12013723795) (lf 16912449632) (lf 12013723795) (lf 12013723795)) (lf 31339772796951) (lf 120960977617050) (lf 3260709)) (node (lf 6107160603) (lf 175930450870328) (lf 1612345848116297766) (lf 3473761)) (node (lf 6509830169) (lf 120410416439435) (lf 8855504637150434525356) (lf 9664503824)))) (node (node (node (node (lf 1204363) (lf 128653061865496) (lf 1204363) (lf 1204363)) (lf 1384611) (lf 13758980237) (lf 1666395641519685682)) (node (node (lf 43432789794823) (lf 12214640694) (lf 43432789794823) (lf 43432789794823)) (lf 8707709976289488486540) (lf 133605361344659) (lf 1139544861982818492)) (node (node (lf 30238650343447) (lf 136355146301546) (lf 30238650343447) (lf 30238650343447)) (lf 8120639543) (lf 139103053652125) (lf 3359035)) (node (lf 121508719730843) (lf 12027628456416746422278) (lf 132506789404873) (lf 3244397))) (node (node (node (lf 11208351879) (lf 128653330300956) (lf 11208351879) (lf 11208351879)) (lf 6912532487) (lf 12322848423588720590862) (lf 112434676543674628493180980)) (node (node (lf 10035389081661512728588) (lf 16643981379) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 7717969971) (lf 14161600663) (lf 3219847)) (node (lf 12282159251) (lf 1116994424628740264) (lf 53332287299617) (lf 3227973)) (node (lf 10551960966121102950414) (lf 7047094345) (lf 1630361895557480490) (lf 3309941))) (node (node (node (lf 2885804043) (lf 131951999451166) (lf 2885804043) (lf 2885804043)) (lf 11342766217) (lf 62128917192783) (lf 2039929)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (lf 12685058227) (lf 50033349713947) (lf 3211543)) (node (lf 828746454143238280) (lf 8389107757) (lf 827491) (lf 3342675)) (node (lf 2214846489) (lf 58829174300683) (lf 110016824868412175078228012) (lf 3441023))) (node (node (node (lf 95117487743115) (lf 15435874339) (lf 95117487743115) (lf 95117487743115)) (lf 94569476931722) (lf 941365585509941392) (lf 2072701)) (node (node (lf 14161436819) (lf 15705350250) (lf 14161436819) (lf 14161436819)) (lf 1396146124410372118) (lf 1810525) (lf 3211559)) (node (lf 87421711769739) (lf 581699) (lf 128108608413863) (lf 3162467)) (node (lf 88521357598865) (lf 981897982156300426) (lf 13577380161132188991568) (lf 131951059927056)))) (node (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (lf 1482921) (lf 15906611405) (lf 134156727894226)) (node (node (lf 87420906365067) (lf 131953610063926) (lf 87420906365067) (lf 87420906365067)) (lf 20267188238) (lf 7852433491) (lf 8658067569)) (node (node (lf 10256524826167014998022) (lf 138554572243056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8120639541) (lf 1135028616763637916) (lf 3506491)) (node (lf 8117288054694580748428) (lf 15503794375) (lf 136905372803273) (lf 3375473))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 114912858267791) (lf 136905641320629)) (node (node (lf 97316511015053) (lf 13825253454) (lf 97316511015053) (lf 97316511015053)) (lf 133602810945683) (lf 14094483606) (lf 3350935)) (node (lf 6715326495144419672198) (lf 3422904347) (lf 106390194929471083827036192) (lf 3162443)) (node (lf 10805829775) (lf 15638012103) (lf 129758144512170) (lf 3424633))) (node (node (node (lf 9597722763) (lf 12214255651) (lf 9597722763) (lf 9597722763)) (lf 15637815465) (lf 62128917192777) (lf 66527500640313)) (node (node (lf 5570224147) (lf 138553095848026) (lf 5570224147) (lf 5570224147)) (lf 12416622741) (lf 12765561280206010400794) (lf 3359007)) (node (lf 2080612379) (lf 139100905906333) (lf 1876195) (lf 3440987)) (node (lf 6509830175) (lf 99740291233316286277107722) (lf 132507057873069) (lf 83572547584016))) (node (node (node (lf 112711552966797) (lf 16107044899) (lf 112711552966797) (lf 112711552966797)) (lf 3020251149) (lf 63228026183699) (lf 14020102025498824900700)) (node (node (lf 46731190542357) (lf 16242221170) (lf 46731190542357) (lf 46731190542357)) (lf 12416639143) (lf 53332555816989) (lf 3440943)) (node (lf 120407194820755) (lf 630857) (lf 127558852591782) (lf 3424615)) (node (lf 88521290481808) (lf 1679437) (lf 132507057856721) (lf 85772107743256)))) (node (node (node (node (lf 2617368583) (lf 100066027552796) (lf 2617368583) (lf 2617368583)) (lf 1876149) (lf 1695823) (lf 2007157)) (node (node (lf 113810124972175) (lf 13825065027) (lf 113810124972175) (lf 113810124972175)) (lf 97318323159184) (lf 7852433429) (lf 8658034785)) (node (lf 10268893331) (lf 101717107974297) (lf 6510338079) (lf 3408193)) (node (lf 8117414157133615890572) (lf 127007486173319) (lf 8855486620552901755048) (lf 3506545))) (node (node (node (lf 84122371432583) (lf 10603749406) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 114363102478478) (lf 139104933028053)) (node (node (lf 97316510998665) (lf 131955220676686) (lf 97316510998665) (lf 97316510998665)) (lf 1482805) (lf 53332287332377) (lf 3547567)) (node (lf 84122774184073) (lf 172626681348122) (lf 106993846205060452603936802) (lf 3359055)) (node (lf 10671546511) (lf 15638012041) (lf 1941613) (lf 3375485))) (node (node (node (lf 10403045515) (lf 13825761358) (lf 10403045515) (lf 10403045515)) (lf 8560118009301034123400) (lf 132505178595533) (lf 13872528070709319761976)) (node (node (lf 10134659219) (lf 15704342624) (lf 10134659219) (lf 10134659219)) (lf 16443154581) (lf 121510733373595) (lf 3490079)) (node (lf 2080595987) (lf 138551150084252) (lf 1892455) (lf 3342687)) (node (lf 53328528777233) (lf 129207314784459) (lf 139104396091597) (lf 100065222246416))) (node (node (node (lf 17043571204107) (lf 16643981347) (lf 17043571204107) (lf 17043571204107)) (lf 12684992683) (lf 16309199059) (lf 139104664527069)) (node (node (lf 117110136348821) (lf 16913309820) (lf 117110136348821) (lf 117110136348821)) (lf 100617327796375) (lf 68725987057693) (lf 3162419)) (node (lf 981871590655615114) (lf 1876169) (lf 62129454243913) (lf 3342697)) (node (lf 352291) (lf 6241787981) (lf 132506990739632) (lf 100065759117336))))) (node (node (node (node (node (lf 1138823) (lf 10201374744) (lf 1138823) (lf 1138823)) (lf 1466531) (lf 14027432139) (lf 64329148424243)) (node (node (lf 2080497675) (lf 113261912113206) (lf 2080497675) (lf 2080497675)) (lf 12684992653) (lf 16309248211) (lf 139104597278908)) (node (node (lf 17044108140563) (lf 138553901154406) (lf 17044108140563) (lf 17044108140563)) (lf 31339772813337) (lf 121510733389981) (lf 3473719)) (node (lf 86322065875085) (lf 1630279) (lf 108807751456828358694338600) (lf 3506539))) (node (node (node (lf 11208302727) (lf 10469810204) (lf 11208302727) (lf 11208302727)) (lf 56628540153895) (lf 43435743043599) (lf 68727597867093)) (node (node (lf 927828394321764490) (lf 15704342595) (lf 927828394321764490) (lf 927828394321764490)) (lf 3691421747) (lf 14832803989) (lf 3162371)) (node (lf 10268893319) (lf 136901614280857) (lf 53332555800657) (lf 3547567)) (node (lf 17044242358287) (lf 5973286983) (lf 1630362445917470794) (lf 3473779))) (node (node (node (lf 1138699) (lf 15369224222) (lf 1138699) (lf 1138699)) (lf 10920940896786378440712) (lf 62127843434573) (lf 9150688575524852891828)) (node (node (lf 7674638256168252850316) (lf 14630559834) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852204085) (lf 1794139) (lf 3375377)) (node (lf 6789122479188201341064) (lf 1024061) (lf 1089997568963535010) (lf 3539279)) (node (lf 2214846493) (lf 58829979623499) (lf 68727060930637) (lf 3359103))) (node (node (node (lf 13624500363) (lf 1876003) (lf 13624500363) (lf 13624500363)) (lf 876587) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 14161207443) (lf 15435874405) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828646) (lf 120960977551514) (lf 3309861)) (node (lf 6107127827) (lf 1441222253529727008) (lf 1612345848116068390) (lf 3490145)) (node (lf 6509830161) (lf 129206509461643) (lf 9298226494919463764140) (lf 15369109520)))) (node (node (node (node (lf 1335435) (lf 131951596797976) (lf 1335435) (lf 1335435)) (lf 1417379) (lf 14832771277) (lf 1666395090623021106)) (node (node (lf 5301723143) (lf 15369420854) (lf 5301723143) (lf 5301723143)) (lf 2886000655) (lf 1089990970819895442) (lf 1056863)) (node (node (lf 30238247673863) (lf 138554169589866) (lf 30238247673863) (lf 30238247673863)) (lf 31339772715033) (lf 1135028616763703500) (lf 3391803)) (node (lf 121506572181645) (lf 13893181639) (lf 132506789404841) (lf 3309933))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (lf 56628540137479) (lf 12322848423038629232654) (lf 112434676557187076642734132)) (node (node (lf 10035389081661512728584) (lf 16912449603) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 7717937171) (lf 1720518) (lf 3260675)) (node (lf 10671546503) (lf 4094058539) (lf 106390194929471084095537232) (lf 3293509)) (node (lf 10551960965571011592206) (lf 7047159881) (lf 130307900334283) (lf 3342709))) (node (node (node (lf 5033287691) (lf 133051511095326) (lf 5033287691) (lf 5033287691)) (lf 15637749927) (lf 53331750412305) (lf 66528306077785)) (node (node (lf 1543675923) (lf 131956025983066) (lf 1543675923) (lf 1543675923)) (lf 12148170901) (lf 12765570287955625001034) (lf 3277079)) (node (lf 828750302635278472) (lf 8389107741) (lf 860261) (lf 3211609)) (node (lf 53328528793625) (lf 58829979607051) (lf 110016824881924623227781164) (lf 3473791))) (node (node (node (lf 112709673787531) (lf 15436374118) (lf 112709673787531) (lf 112709673787531)) (lf 128654404575394) (lf 1080978823225868432) (lf 68727329366109)) (node (node (lf 7748434236364146507923) (lf 16107044965) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639155) (lf 53332555817045) (lf 3457321)) (node (lf 120407194837147) (lf 614467) (lf 127008828350631) (lf 3342691)) (node (lf 88521223381137) (lf 1053955576194228362) (lf 1657395039200706664) (lf 133050571571216)))) (node (node (node (node (lf 1543577607) (lf 86871887822876) (lf 1543577607) (lf 1543577607)) (lf 1876137) (lf 14832738445) (lf 134156727894194)) (node (node (lf 113809185431691) (lf 133053121708086) (lf 113809185431691) (lf 113809185431691)) (lf 166029074677774) (lf 6241853525) (lf 8658067553)) (node (node (lf 10256632912558071889926) (lf 136355683172466) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3825541145) (lf 1135028616360984732) (lf 3522875)) (node (lf 8117414157133615939732) (lf 13490512007) (lf 136905372803241) (lf 3408241))) (node (node (node (lf 7305658333200028598407) (lf 10603487262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 819747502366670982) (lf 113813078204559) (lf 139104664576213)) (node (node (lf 114908697059469) (lf 15369617486) (lf 114908697059469) (lf 114908697059469)) (lf 133602945163411) (lf 1622166) (lf 3449251)) (node (lf 1253401) (lf 172627352502314) (lf 106390194929469984315408416) (lf 3244363)) (node (lf 87421577519247) (lf 13490512009) (lf 1062978719843958954) (lf 3449251))) (node (node (node (lf 10403029131) (lf 12215148598) (lf 10403029131) (lf 10403029131)) (lf 12416524425) (lf 53331750363153) (lf 13872528070710125199448)) (node (node (lf 3422773267) (lf 827488) (lf 3422773267) (lf 3422773267)) (lf 16443187381) (lf 12765570287405265141786) (lf 3408159)) (node (lf 50029859676187) (lf 103915929829532) (lf 1908965) (lf 3490139)) (node (lf 2214830105) (lf 120410416455883) (lf 139104127639757) (lf 85771570872336))) (node (node (node (lf 918828891648401546) (lf 16107462768) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234859) (lf 12470404363979179180050) (lf 14020102025498824900668)) (node (node (lf 86321931657363) (lf 16643981413) (lf 86321931657363) (lf 86321931657363)) (lf 12416639127) (lf 68725718605853) (lf 3457327)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 127008761233574) (lf 3457383)) (node (lf 88521156264080) (lf 5436448843) (lf 132507057856689) (lf 86871619387416)))) (node (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (lf 1026919682631073954) (lf 44535523139655) (lf 68727597867123)) (node (node (lf 113810124955787) (lf 14630469699) (lf 113810124955787) (lf 113810124955787)) (lf 131953275011240) (lf 14832804051) (lf 1056889)) (node (lf 87421443301511) (lf 136901614297269) (lf 6376087631) (lf 3440961)) (node (lf 1302559) (lf 15503777927) (lf 9150634525732254580904) (lf 3539313))) (node (node (node (lf 92919001391241) (lf 113260301500446) (lf 92919001391241) (lf 92919001391241)) (lf 3825541159) (lf 114363102445710) (lf 139104933028021)) (node (node (lf 114910844559497) (lf 133054732320846) (lf 114910844559497) (lf 114910844559497)) (lf 3825639475) (lf 66526963769417) (lf 3383707)) (node (lf 101715094462613) (lf 1548349) (lf 106994141352965631956762658) (lf 3408207)) (node (lf 720663361889681550) (lf 1044949476249747592) (lf 68727060930667) (lf 3391869))) (node (node (node (lf 11476787339) (lf 14630469667) (lf 11476787339) (lf 11476787339)) (lf 1400875) (lf 114912858316945) (lf 136905641238713)) (node (node (lf 10403094675) (lf 16107044960) (lf 10403094675) (lf 10403094675)) (lf 9002857885867424759956) (lf 120410684874907) (lf 3522847)) (node (lf 50029859659795) (lf 1499295) (lf 57731273482311) (lf 3375457)) (node (lf 6509830173) (lf 120410282221707) (lf 139104396091565) (lf 113259361976336))) (node (node (node (lf 1140973575) (lf 16644333688) (lf 1140973575) (lf 1140973575)) (lf 15906218155) (lf 14295916691) (lf 139104664395965)) (node (node (lf 810733705035423890) (lf 128658296356966) (lf 810733705035423890) (lf 810733705035423890)) (lf 12282290327) (lf 105181121517887267174711324) (lf 3309875)) (node (lf 981870491076804746) (lf 1745101) (lf 62129454243881) (lf 3359083)) (node (lf 417827) (lf 7315529805) (lf 132506990543024) (lf 10201096216))))) (node (node (node (node (node (lf 1204359) (lf 15369175064) (lf 1204359) (lf 1204359)) (lf 1859747) (lf 14832738507) (lf 1666395641519816786)) (node (node (lf 43432789794827) (lf 119858981978166) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 14698569875) (lf 139104060407996)) (node (node (lf 30238247673875) (lf 131957099724906) (lf 30238247673875) (lf 30238247673875)) (lf 3825655849) (lf 139103053766813) (lf 3506487)) (node (lf 103914386186389) (lf 56630151028807) (lf 108807751488355205353373736) (lf 3539307))) (node (node (node (lf 13355786375) (lf 15369207836) (lf 13355786375) (lf 13355786375)) (lf 3691307015) (lf 12322848423588720623686) (lf 68727597867061)) (node (node (lf 927828394321764486) (lf 16107044931) (lf 927828394321764486) (lf 927828394321764486)) (lf 7717953587) (lf 16443416725) (lf 3187075)) (node (lf 12282175639) (lf 136901614182553) (lf 53332555800609) (lf 3178821)) (node (lf 10551960966121102983190) (lf 7047028807) (lf 1630362445917470762) (lf 3539315))) (node (node (node (lf 1006739467) (lf 126454441230366) (lf 1006739467) (lf 1006739467)) (lf 11879653543) (lf 53331750412361) (lf 9298262528114529304756)) (node (node (lf 7674638256168252850312) (lf 15369715802) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852236853) (lf 51133398278219) (lf 3490065)) (node (lf 720660063086346376) (lf 8389107741) (lf 1089999767986790562) (lf 3244369)) (node (lf 53328528793629) (lf 58829979639883) (lf 68727060930605) (lf 3383707))) (node (node (node (lf 7453250302387237781643) (lf 1335397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7181000715) (lf 132505178546321) (lf 16712007864)) (node (node (lf 12013756563) (lf 15436914790) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828630) (lf 990912328639266970) (lf 3326245)) (node (lf 6107127819) (lf 175930450870304) (lf 1612345298024710182) (lf 3514795)) (node (lf 88521357631641) (lf 129207314768011) (lf 9298240007367613317292) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 133051108442136) (lf 1335443) (lf 1335443)) (lf 1482915) (lf 15906513101) (lf 134706483716307)) (node (node (lf 5301854223) (lf 126456051843126) (lf 5301854223) (lf 5301854223)) (lf 20267221030) (lf 1744981) (lf 25636634718)) (node (node (lf 30238650327059) (lf 133057014022256) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136281) (lf 995415378645057692) (lf 3440955)) (node (lf 121508719730837) (lf 127007486189767) (lf 136904835915977) (lf 3342701))) (node (node (node (lf 11208417415) (lf 133051376877596) (lf 11208417415) (lf 11208417415)) (lf 88859811120682653817520134) (lf 114912858300615) (lf 139104933028083)) (node (node (lf 10035389081661512712200) (lf 119860592590926) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 92487031301390908245950482) (lf 14094483606) (lf 3293443)) (node (lf 12282224791) (lf 4094058523) (lf 106390194929471084095537184) (lf 3342661)) (node (lf 10805829787) (lf 5973286921) (lf 129207851638955) (lf 3252619))) (node (node (node (lf 2885902347) (lf 136350046027806) (lf 2885902347) (lf 2885902347)) (lf 12416589993) (lf 62127843434513) (lf 66528306077753)) (node (node (lf 1812127763) (lf 133055537627226) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 12765570287955625000986) (lf 3391773)) (node (lf 828750302635262088) (lf 68723570745373) (lf 893029) (lf 3359067)) (node (lf 2214846481) (lf 99739700883462732043010058) (lf 139104396091627) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 15704342563) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 1728595) (lf 68727329366077)) (node (node (lf 1220629) (lf 16108003440) (lf 1220629) (lf 1220629)) (lf 101717107957927) (lf 53332555817037) (lf 3359023)) (node (lf 120407060603027) (lf 680003) (lf 127558852821190) (lf 3359079)) (node (lf 88521290514584) (lf 1053962173263995018) (lf 1657395039200706640) (lf 136349106503696)))) (node (node (node (node (lf 2617319431) (lf 10469269532) (lf 2617319431) (lf 2617319431)) (lf 1482925) (lf 15906480269) (lf 134156727763122)) (node (node (lf 87420906365063) (lf 136351656640566) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833297) (lf 7852466261) (lf 1056893)) (node (node (lf 87421443301523) (lf 138554706460786) (lf 87421443301523) (lf 87421443301523)) (lf 8120639529) (lf 6510338139) (lf 3350935)) (node (lf 8117414157133615939724) (lf 15503843527) (lf 136904835670185) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 10940039198) (lf 22541666230281) (lf 22541666230281)) (lf 1035920284480454790) (lf 114363102478534) (lf 139104664576181)) (node (node (lf 97316511015049) (lf 126457662455886) (lf 97316511015049) (lf 97316511015049)) (lf 819754100241744018) (lf 14094483606) (lf 3482023)) (node (lf 48932092846103) (lf 172627352502298) (lf 1859683) (lf 3293515)) (node (lf 10671579287) (lf 15638077641) (lf 129758144315562) (lf 3187075))) (node (node (node (lf 11476770955) (lf 1335363) (lf 11476770955) (lf 11476770955)) (lf 15637881001) (lf 62128917192721) (lf 13872528070710125199416)) (node (node (lf 5570256915) (lf 1876064) (lf 5570256915) (lf 5570256915)) (lf 12685058197) (lf 121510733439179) (lf 3440927)) (node (lf 50029725442067) (lf 138551150149804) (lf 1941733) (lf 3244381)) (node (lf 53328528777241) (lf 129206509478091) (lf 139104127639725) (lf 86871082516496))) (node (node (node (lf 918828892453707914) (lf 16241279011) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 12470512450370236071954) (lf 14020102025498824769596)) (node (node (lf 99516339658901) (lf 16644874360) (lf 99516339658901) (lf 99516339658901)) (lf 101717107859607) (lf 68725987057749) (lf 3506479)) (node (lf 711654513434574986) (lf 1679561) (lf 1908841) (lf 3539303)) (node (lf 1335331) (lf 6241755211) (lf 132506789224625) (lf 10200834072)))) (node (node (node (node (lf 2617434119) (lf 113260167282716) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 44535523139599) (lf 66528306159701)) (node (node (lf 113810124955783) (lf 786499) (lf 113810124955783) (lf 113810124955783)) (lf 131953275011216) (lf 16443416787) (lf 8657969249)) (node (lf 100615985504407) (lf 101717107875993) (lf 6376087583) (lf 3473729)) (node (lf 18144022454295) (lf 1035941177416278150) (lf 9150666052578913616040) (lf 3359091))) (node (node (node (lf 110511187435657) (lf 119857371365406) (lf 110511187435657) (lf 110511187435657)) (lf 3825541129) (lf 113813011087502) (lf 136905641074869)) (node (node (lf 6493974569610265067656) (lf 136353267253326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074931) (lf 53332287234073) (lf 3293449)) (node (lf 101715631349911) (lf 499765) (lf 106994141370980030466244642) (lf 3440975)) (node (lf 1318945) (lf 1663051) (lf 62129722712141) (lf 3416479))) (node (node (node (lf 13624270987) (lf 14631067738) (lf 13624270987) (lf 13624270987)) (lf 368683) (lf 132505178595529) (lf 16712106216)) (node (node (lf 14161191059) (lf 16241279072) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 120960977617098) (lf 3178789)) (node (lf 2080595979) (lf 1491102) (lf 56631493189671) (lf 3408225)) (node (lf 2214797329) (lf 129206375243915) (lf 132507057627309) (lf 119856431841296))) (node (node (node (lf 2080514063) (lf 16912449571) (lf 2080514063) (lf 2080514063)) (lf 12685025453) (lf 133605361361107) (lf 139104127525053)) (node (node (lf 954862087250813074) (lf 131956831289446) (lf 954862087250813074) (lf 954862087250813074)) (lf 828762948696850582) (lf 139103053766869) (lf 3359031)) (node (lf 981871590588432522) (lf 1876173) (lf 66527500755017) (lf 3391851)) (node (lf 811043) (lf 5436448781) (lf 132506722107568) (lf 113259898847256))))) (node (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 10773348927599370633250) (lf 15906480331) (lf 1666395641519816754)) (node (node (lf 2080497671) (lf 12214599734) (lf 2080497671) (lf 2080497671)) (lf 15906218125) (lf 16309182611) (lf 1139544861982818492)) (node (node (lf 17044108140551) (lf 133056611369066) (lf 17044108140551) (lf 17044108140551)) (lf 3825655833) (lf 139103053717661) (lf 3522871)) (node (lf 121506572230805) (lf 56630151012359) (lf 136905372803303) (lf 3178861))) (node (node (node (lf 10134610055) (lf 126454307012636) (lf 10134610055) (lf 10134610055)) (lf 6912663591) (lf 12322848423588720623630) (lf 112434528969722038816768052)) (node (node (lf 927828394254614662) (lf 16241279043) (lf 927828394254614662) (lf 927828394254614662)) (lf 3691405331) (lf 1098999269653364884) (lf 3195139)) (node (lf 10671546515) (lf 833265998702641304) (lf 53332555735073) (lf 3195205)) (node (lf 10551960966121102983182) (lf 5973352521) (lf 1630362445917274154) (lf 3277173))) (node (node (node (lf 1812062219) (lf 128653464518686) (lf 1812062219) (lf 1812062219)) (lf 12416524455) (lf 62127843434569) (lf 9298276040562678857908)) (node (node (lf 7674638256168252833928) (lf 126458467762266) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416622771) (lf 51133398212635) (lf 3522833)) (node (lf 828750302635278484) (lf 8389107765) (lf 1876069) (lf 3162451)) (node (lf 18144022437905) (lf 50033081278475) (lf 110016382146554406048989228) (lf 3408255))) (node (node (node (lf 86321394720907) (lf 1876131) (lf 86321394720907) (lf 86321394720907)) (lf 129204227498123) (lf 1080978823360118984) (lf 136905574121656)) (node (node (lf 14161240211) (lf 15704342629) (lf 14161240211) (lf 14161240211)) (lf 1396146674501730326) (lf 120410617757850) (lf 3162407)) (node (lf 87421711769747) (lf 175930450837536) (lf 128108608643271) (lf 3539297)) (node (lf 88521357631633) (lf 1053962173398221003) (lf 1974385) (lf 128652524994576)))) (node (node (node (node (lf 89070240874630) (lf 136349643374616) (lf 89070240874630) (lf 89070240874630)) (lf 1417385) (lf 14027432077) (lf 134706483585203)) (node (node (lf 81605370651179753903570950) (lf 128655075131446) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 20267221006) (lf 5973385299) (lf 8658067577)) (node (node (lf 30238650327047) (lf 136355548954736) (lf 30238650327047) (lf 30238650327047)) (lf 3825639449) (lf 1135028616763703452) (lf 3473723)) (node (lf 6936696433977169445004) (lf 113812943986823) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 127005875314855) (lf 114912858300559) (lf 136905641320661)) (node (node (lf 79724190736521) (lf 13825212494) (lf 79724190736521) (lf 79724190736521)) (lf 133602945179827) (lf 1720470) (lf 3326211)) (node (lf 12282159239) (lf 4093992987) (lf 106390194929471084095471648) (lf 3211591)) (node (lf 10805829783) (lf 14027399367) (lf 129758144512202) (lf 3375481))) (node (node (node (lf 5033385995) (lf 138549069316126) (lf 5033385995) (lf 5033385995)) (lf 11879653513) (lf 62128917192781) (lf 66528305946681)) (node (node (lf 3422740499) (lf 136354072559706) (lf 3422740499) (lf 3422740499)) (lf 12685090997) (lf 12765570287955624935450) (lf 3490077)) (node (lf 1269787) (lf 139100905971869) (lf 958565) (lf 3391835)) (node (lf 53328528793617) (lf 99740291179273090748661770) (lf 132507057873101) (lf 3539327))) (node (node (node (lf 112710479126669) (lf 15704809578) (lf 112710479126669) (lf 112710479126669)) (lf 4094009387) (lf 63228026200147) (lf 68727329235005)) (node (node (lf 15944596496403) (lf 16241279077) (lf 15944596496403) (lf 15944596496403)) (lf 101717107957911) (lf 68725987057755) (lf 3408175)) (node (lf 120407060603019) (lf 811075) (lf 127558852821158) (lf 3408231)) (node (lf 88521290514576) (lf 1053962173398212746) (lf 1657395039200673872) (lf 138548129792016)))) (node (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (lf 1876141) (lf 8707854109071898132620) (lf 133605831098546)) (node (node (lf 113809185431687) (lf 138550679928886) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 7852499029) (lf 8658034801)) (node (node (lf 100615582834835) (lf 138555109113976) (lf 100615582834835) (lf 100615582834835)) (lf 8120639513) (lf 6510338127) (lf 3375425)) (node (lf 8117414155484147122316) (lf 13893165191) (lf 9150666052579048063144) (lf 3482023))) (node (node (node (lf 9740205152083657170950) (lf 100066161770526) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1035927981061849222) (lf 936862535504150670) (lf 134706483601589)) (node (node (lf 114908697059465) (lf 128656685744206) (lf 114908697059465) (lf 114908697059465)) (lf 1089970077883973778) (lf 66526963769429) (lf 3514795)) (node (lf 48932092846089) (lf 172627352436762) (lf 63229100089443) (lf 3342667)) (node (lf 10671579279) (lf 14027399305) (lf 129207784521898) (lf 3219847))) (node (node (node (lf 13624254603) (lf 13825064995) (lf 13624254603) (lf 13624254603)) (lf 15637749897) (lf 101553901283135817486237712) (lf 13872528070710125068344)) (node (node (lf 5570453523) (lf 15435874400) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 121510733439131) (lf 3473695)) (node (lf 6107144219) (lf 138551150149788) (lf 2007269) (lf 3318163)) (node (lf 2214830097) (lf 113813212455051) (lf 130307900154029) (lf 10939924496))) (node (node (node (lf 1171471) (lf 16241680498) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 14698586323) (lf 14020102025498287898684)) (node (node (lf 117108525703317) (lf 16912449637) (lf 117108525703317) (lf 117108525703317)) (lf 12282388631) (lf 68725987057741) (lf 3522863)) (node (lf 981871590655615122) (lf 1745097) (lf 66528037642343) (lf 3309929)) (node (lf 319523) (lf 7315497035) (lf 132506990739664) (lf 10939990040)))) (node (node (node (node (lf 9597689991) (lf 119857237147676) (lf 9597689991) (lf 9597689991)) (lf 3691323431) (lf 44535523106831) (lf 66528306159669)) (node (node (lf 711647915559436422) (lf 1876035) (lf 711647915559436422) (lf 711647915559436422)) (lf 131953274978448) (lf 14295916693) (lf 1056881)) (node (lf 10671562903) (lf 136901614297257) (lf 6375989279) (lf 3506497)) (node (lf 18144022454287) (lf 1646665) (lf 1925227) (lf 3391859))) (node (node (node (lf 900812294115631238) (lf 10603986974) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046897705) (lf 1712209) (lf 139104664330421)) (node (node (lf 7674566190327676371080) (lf 138552290541646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852171315) (lf 66526963769369) (lf 3162383)) (node (lf 101715094462601) (lf 499757) (lf 133606435250403) (lf 3457359)) (node (lf 18144022470681) (lf 50033081294923) (lf 62129722712109) (lf 3506557))) (node (node (node (lf 11476885643) (lf 786467) (lf 11476885643) (lf 11476885643)) (lf 7181017131) (lf 114912858284177) (lf 136905574121656)) (node (node (lf 10403111059) (lf 16643981408) (lf 10403111059) (lf 10403111059)) (lf 31339772796967) (lf 990912328639266970) (lf 3227941)) (node (lf 50029859659787) (lf 4094107681) (lf 1612345848116297798) (lf 3440993)) (node (lf 53328528744465) (lf 129207314800843) (lf 139104127393965) (lf 9664462864))) (node (node (node (lf 43432789811215) (lf 16912769148) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 120410819158163) (lf 139104597410012)) (node (node (lf 954862087519248530) (lf 133056342933606) (lf 954862087519248530) (lf 954862087519248530)) (lf 1515577) (lf 121510733455517) (lf 3408183)) (node (lf 85837127663781805736280084) (lf 1876181) (lf 66527500754985) (lf 3441003)) (node (lf 1368227) (lf 7315628109) (lf 1085497268139327664) (lf 119856968712216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172248cc4830955 0x145c212491b8a9a 0xdbc2af491d8892 0x7f42b0491f86d2) (w 0xebc21c492183ee 0xe0c2554923887a 0x249e3e2876c924b 0x1c5c368c7c50da1)) (q (w 0x24ae3d986f09253 0x15dc46f492d8ee2 0x12fc403492f91ae 0x24ce3e287169263) (w 0x202a49ac92906c9 0x24de48788db097e 0x74449cc1610349 0x24ee467884d0a2a))) (q (q (w 0x10e249ec05b013d 0x1ae4390493f88b6 0x240449888d68e43 0xd9c35b871e9263) (w 0x1ecc3d849418db2 0x15b238dc71b1287 0x1f1437649458a7e 0x1ec43d9875e928f)) (q (w 0x14c23d8c5310ebf 0x194a4a4c1d10a32 0x1b443ad494b8aee 0x1aec3e1868c929b) (w 0x25463e287c2929f 0x255634689538eb6 0x1f1438449578a62 0x23f422a87e48e13)))) (q (q (q (w 0x212422a87d492b3 0x1cac3ab86e292b7 0x1dca4aec373040e 0x25862b2895f8d6a) (w 0x1a344a8c9510f5d 0x1bb649986ec92c7 0x13724b2c3df09b9 0x9c21d49678906)) (q (w 0x25ae3e2879092d3 0x25b622d845f0701 0x1b6a4b7c0e50c2d 0x96c2d849718d72) (w 0x25d63d6878892e7 0x1ca24bbc5c90dbe 0x17261b985c912ea 0xa32362c7650d89))) (q (q (w 0x251c3c84975844e 0x232c278882a92f3 0x1f363e6868c92f7 0x1b6c34686b90f9d) (w 0x1bcc3cb86d68db7 0x25fe1a0882a92fb 0x69a4c0c1230965 0x26160e8898382c2)) (q (w 0x24c028829f0511 0x261e005821b00b6 0x20f24c4c5770bdd 0x20fa4c5c5150a32) (w 0x262e4c588c10a3a 0x1f7a4c6c263051d 0x17ba4c7c1d1039a 0xd9c29889918ca2))))) (q (q (q (q (w 0x264e38b875b0f22 0xab436e87b50df1 0xc2417146f9840e 0x265e1a18360932b) (w 0x12ca4ccc2d30c8d 0x25ac3b6499b875e 0xe024cec5e90edb 0xebc1ce899f88b2)) (q (w 0x268e4be81a69343 0x1a024d2c2c70569 0x1c5a4d3c27904f6 0x17342fb49a98e12) (w 0x26b62e685b49357 0x1d724d7c62d0c29 0x13024d8c7bb0f7a 0x512260c6a90e96))) (q (q (w 0x1aec3dc46a9823e 0x1d2e3b287628d77 0x26d629789b38e3e 0x1e5c39f49b786ca) (w 0x26e6350883e8e7f 0x1d024ddc6a11001 0x26f637a87418eca 0x14ba359c6b30e01)) (q (w 0x1ef438c49bf929a 0x270e1b289c18f76 0x1d6c3a6c7c50e99 0x271e35b8710938b) (w 0x1b4c4e4c7bd0e15 0x271e4e387529397 0x23024e6c69511c1 0x217400749cf8d42)))) (q (q (q (w 0x274643f800e90bb 0x1cb24e9c861001d 0x275637283730d62 0x1a324ebc3950869) (w 0xf4c27147c98f92 0x26cc1b249d98a02 0x217404d88ac93b7 0x277e35a86f293bb)) (q (w 0x1a024f0c71d0522 0x8642aa855706a6 0x26c45749e3842e 0x251c3dc49e593a6) (w 0x27a617f82e693cf 0x5de0bc800902ed 0xe040bcc867001d 0x235428a88c490cf))) (q (q (w 0x238428a88d093d7 0x1bf63e286fc93db 0x27c617389ef8e2e 0x1c124f9c2a10669) (w 0x155c33f47058d6e 0x1acc36a49f58aaa 0x17bc35c879a93ef 0x1b6438282e893f3)) (q (w 0x214e429800e8e0b 0x1a3437987970f95 0x1bda4fdc2910de7 0x14041c049fd8d72) (w 0x28063de87ba93ff 0x20fa35bc6b70db1 0xc2446f46d9936e 0xdca502c8871407)))))) (q (q (q (q (q (w 0x155c3404a078e4a 0x21fc10d4a098aaa 0x1ac4372487f91f2 0x38c27046b1840e) (w 0x282e31686608dcb 0x28362a885570c25 0x12ba507c4a90879 0x17642fb4a11890a)) (q (w 0x25de4bb82069427 0x16c250ac62d0c25 0x1f1439c4a178a7e 0x1d3a50cc75b0e73) (w 0xe2c21d4a1b8f7a 0x287e316865c943b 0x17ea510c73f0dad 0x1a6c46f4a238bb2))) (q (q (w 0x4640a44a258d42 0x1c064958700944f 0x13061b984c10e4d 0x10ec21a805d013d) (w 0x24ae1f084dc8e4f 0x28a61a183411061 0x1a341b289330f85 0x24ce1a088268f87)) (q (w 0x158a515c3411059 0x25040d44a2d8aee 0x28be3b685ee9283 0x211242cc859001d) (w 0x211a518c8d70a32 0x28d64258a338a6e 0x237451bc53711b1 0x235251cca350a32)))) (q (q (q (w 0x20d251dc8430a32 0x2302430c8610a32 0x184251ec82102a6 0x6a251fc5510aae) (w 0x65a520c29112fa 0x17da521c50906a2 0x11ec2574a458bba 0x8d60ff8234948f)) (q (w 0x2926122824b0bf9 0x17ec2fc83b50b35 0x293636d81a89497 0x293e2a985570cbd) (w 0x2302528c6b50f29 0x294e41088e109e6 0x295613c82850b69 0x295e2aa840d0bc9))) (q (q (w 0x11ae1bb837b08d5 0x1ebc52cc7c50ef5 0x29761cc843a94b7 0xd1452fc263066d) (w 0x1a2c4f0836694c3 0x298e4bc85ea93c3 0x2f2532c7b30f41 0x1dea533c05500b6)) (q (w 0x1f143ce477b92d6 0x17e420685e28f8b 0x25ae10982550bfa 0x29a610782150651) (w 0x2782535c24d0531 0x27041b14a6d844e 0x29be27c834b0cea 0x29c64428227118d))))) (q (q (q (q (w 0x29be34581db14dd 0x29ce2d18a590f71 0xe0253ac7c50f21 0x1ef437f4a7788ee) (w 0x1aec3ce4a798f3e 0xd1430386bb8cea 0x10f23cec68b0552 0x9541dd4a7b872e)) (q (w 0x29fe21f843a94fb 0xd8a540c5550bc5 0x26a419a4a838e2e 0x146c4604a8586c6) (w 0x1ed43514a87915e 0x81c00086dd1513 0x2a3630d884c9517 0x1dba547c7bd0f3d))) (q (q (w 0x2422548c79f0f7a 0x2a344274a938612 0xa3c3768364951b 0x2a5634583430ddb) (w 0x1a8e35286a30001 0x1e4a352c4bf0a65 0xbc21d4a979402 0x2a6e0b889d29533)) (q (w 0x1c2c54ec7bd0ddd 0xc1c184880e8e17 0x2a864d48336953f 0xc245374aa386c6) (w 0x29be30d8517103a 0x2a9646e85171175 0x2a9e44385171105 0x2aa646f85171179)))) (q (q (q (w 0x2aae45f851711c1 0x2a1c28a85171159 0x2ab622e8380950f 0x19d235cc6b90e25) (w 0x1c4e34584f9068a 0x150a557c2270ac9 0x1ee22a1c2050aa2 0x2ace19a8ab18e12)) (q (w 0x16da55ac6b50e05 0x10f255bc05f00c2 0x4ac4e94ab987be 0x16c02e85b69577) (w 0x2afe1848366957b 0x1a2c560c4550bdd 0x2b162e685b09587 0x20ea35ac6b50e39))) (q (q (w 0x20fa563c5170a32 0x2b1e56388af0a3e 0x19fa564c98b07be 0xd045424acb8c32) (w 0x1ad43ca4a858d16 0x2b3619d86828d6b 0x173433f4acf8c32 0x2a161548a8495a3)) (q (w 0x2b4e3f985191001 0x2b564438519106d 0x181256bc2a90c15 0x13f44ff4ad98c96) (w 0xa3a56dc4dd13ff 0x21840074add94c6 0xd8c4f782e490c3 0x2b862ba83ba95bf))))))) (q (q (q (q (q (q (w 0x81c3a387b50db9 0x1e7e54e879e95c7 0x2b9630285b91595 0x211a573c6190d05) (w 0x1e02574c8d90a32 0x1c3e38787818f2e 0x2bae34282d70cfd 0xcd23b9cab50ee5)) (q (w 0x98c2d34ab58552 0x169c387833695db 0x2bc63de877c95df 0x2162579c5a90dfe) (w 0x169257ac9d30a2e 0x10ea387c3370e1e 0x14dc2d44af788ba 0x2bee2dc868495f3))) (q (q (w 0x1ecc3bf4afd8676 0x18142d187a18f42 0x2c0635c833295ff 0xa3a581c5890bed) (w 0x2c16561897992f2 0x27723beca9d0ef9 0x106404e89e50a2a 0x145446349dd950e)) (q (w 0x14544644a9d91ae 0x12843424b0791b2 0x235c28b88b49613 0x2c361848aa89617) (w 0x1d1e39287b50e8d 0x22fa398c7b50e61 0xf7c2734b0f8c36 0x2c4e34583669623)))) (q (q (q (w 0x19da58ac6390d05 0xe2c2594b178b76 0x2c6e24184e69633 0x1dc258ec5bb0bd9) (w 0x298c14847718f66 0xa3449685628f67 0x298e1ca843c925b 0x12ba58fc0590871)) (q (w 0xe2c21a4b218252 0x2c9606f84ae9647 0x12aa593c40509c1 0x9442cd4b29890a) (w 0x12d2595c5f70bf6 0x1c041464b2d872e 0xe02598c2e7165f 0xb4c3224b338936))) (q (q (w 0x12ba59ac65d0cca 0x6c421c4b3781ce 0xa7c107829c9673 0xa7e24d84ae853b) (w 0xe2c271840b0702 0xd1435d86089677 0x12aa35dc68b0552 0x2b942d14b3d885a)) (q (w 0x2d0630c865c967f 0xbfc5a1c5750cc9 0x198412a8598968b 0x1db42b14b478cba) (w 0x19923b6c68b0bde 0x29cc33b4b4984a2 0x1e042d34a738d16 0x25e64bc85ec9697))))) (q (q (q (q (w 0x16ec14789e70ced 0x1bda4f3c68b04c6 0x1fdc00746f793f2 0x454487248fef) (w 0xa9c545472586e6 0x28bc2b049f98546 0x191a517c577044e 0x28ba544c67b05ae)) (q (w 0x8240074a2f8d16 0x19742ab8b348413 0x2d3e131870e969b 0x2cbe1138b2f05d1) (w 0x1a2c2dd84f30ced 0x2cbe597888696a3 0x23622a0c5510a81 0x14b25a9c8b70a2e))) (q (q (w 0xdec2884b5593b6 0x1154298450f8a1e 0x2d5e030843c8a23 0x13825acc09b0376) (w 0x1d943cc4b5b8906 0x2d7624184ae8f33 0x13845afc4a10c21 0xf7c21a4b6188fa)) (q (w 0x2d962ca865c96c7 0x95632e82550cc1 0x27be17289ef06cd 0x139a5b3c07d0fb1) (w 0x15ac2a14b27964e 0x2da63de86d28ad7 0x254634689510cad 0x25542964b6b8c36)))) (q (q (q (w 0x2dbe50d87c696db 0x13bc5b8c68d0996 0x1c925b9c5150d26 0x15c21dfc3bf078e) (w 0x18421e3c3b5075e 0xa1433f4b758a7e 0x137403083ea96ef 0x27dc0d44b7989c2)) (q (w 0xd2c1b14b7b85ca 0x183c3214b7d8d2a 0x10442f14b7f859a 0x16a4198860a8bc7) (w 0x2e0e25484a69703 0x2e162ba86190ca5 0x1025c3c5bb0b45 0x94c5c4c0250766))) (q (q (w 0x2e362c385fc9717 0xd9a3a7cb690e9d 0x54c2674b69862e 0xa042f14b8f878a) (w 0x6922f1c5fd0bee 0x1ec432c4b9182a2 0xfa23d8c577097e 0x1025c9c38108ee)) (q (w 0x7e06380c3003e 0x2c7a5cac3950969 0x94c01f4b1f80c2 0x1abc38a8736972f) (w 0x16ba39bc001079e 0x2e6e1ea8b998ba6 0x1d8a5cec0990875 0x12544ea47638f32)))))) (q (q (q (q (q (w 0x162c2b74799840e 0x111429849d5845e 0x2e8625f852c973f 0x24e25d1c2450469) (w 0x1f1c3464ba58db6 0x2ea627c8b6c974f 0x1f1a5d5c4ef16d9 0x1eee34687bb0f7a)) (q (w 0x1cb41b947c78ce2 0x2eb617b84ae8e5b 0x1f3236dc6db0349 0x19da5d7c7530eca) (w 0x1f2c3464bb19382 0x157a5d9c7970f97 0x17c432e499d933a 0x2ed635c87ce8be3))) (q (q (w 0x12aa5dbc68d0672 0x2ac433b4bb9873a 0x2df25ddc345066a 0x1c8c3834b7d8e42) (w 0x1a3417287cf0e0f 0x12ac01784ae977b 0x2f060f08b6c977f 0x2f0e21c802b0869)) (q (w 0xe5c5e2c0270879 0xd1419a4bc7965a 0x2f2e38382e89793 0x19925dccbbf1771) (w 0x11242f64bcd863e 0x2f464b1894a979f 0x13345e9c9c50a5d 0x1e525eac16103a2)))) (q (q (q (w 0x15dc2af47959766 0x15bc12386649767 0xbac3094bd78b1e 0x163c117856e97b3) (w 0x18c4157861297b7 0x1ca6394837297bb 0x19725efc3990ae5 0x18b433f4be18b0e)) (q (w 0x2f960b0833897c7 0x19d25f3c039017d 0xabc30a4be98c32 0x14d42af4beb8c62) (w 0x2fbe0b084ce97db 0x1a32395c72b06e5 0xb343234bf18a3a 0x19625f9c6110c2e))) (q (q (w 0x2fd6186896392c6 0xdca5fbc75f0ca5 0x1d943a943738e8e 0x1d4e5da868c8e8f) (w 0x129a5dac5750abd 0x13f433f4bf981ee 0x16bc03183e897f7 0x1d4c19a4bfd8b62)) (q (w 0x2fc44a9852e8ea7 0x2dbc266495389de 0xe542554b6f8d1a 0x2ffe2c385f697e3) (w 0xd9a600c07f034d 0x8142a04c03860e 0xade10182b68a83 0x8da119c1ff0465))))) (q (q (q (q (w 0x155c321423783fe 0x19162ab86448c87 0x9a22a2c2050a89 0x80413542698402) (w 0x19062ab864084d7 0x266215ac2030569 0x155c32349998aae 0x17862aa85e08c8f)) (q (w 0x16622cbc5530b2d 0x154c2ce45998aa6 0x17962aa85e48b3b 0x26922cdc5530b35) (w 0x27744c549a58406 0x2dfe2ab8b7e93bb 0x252a544c4a11511 0x153c314494b8d2e))) (q (q (w 0x252635089488c53 0xf3a1e8c36b07a1 0xdac1e643cf86d6 0x160e2a58582879b) (w 0x18aa2c2c54b0b09 0x153c313462b8a9e 0xab60fd82ac8c4f 0x171a2e5c54d0b95)) (q (w 0xdb423945c78a9a 0x11d61b6847488e7 0xe22116c1f70459 0x7f429d438986d2) (w 0x14e60fe85388a77 0x291a29ec1fd0a79 0x1c45214c058232 0x24e628e89389487)))) (q (q (q (w 0x2612288c69d0a21 0x7ec37c49858a32 0x1cde1b587368df3 0x2d521dfc36b077d) (w 0x14545d54b558d42 0x254e28c89529757 0x264a3d8c6990f61 0x1ab400049938d36)) (q (w 0x1abe35780008d5b 0x2353c6a70001 0x1b7410340018d56 0x1b7636f82068d57) (w 0x81a36fc6e1040d 0x1bac12142078dc6 0x14863ac85208487 0x1b32346c7cf0d19))) (q (q (w 0x1e5c12146cd8f7a 0x1b3e3b286ce8487 0x1da2363c7230d8d 0x1ed435f46e18f6a) (w 0x1b8e3da86e68d7f 0x1b72353c7b70d4d 0x1eb439446dd8f5a 0x63c780008dcf)) (q (w 0x1af236fc78f0dbd 0x1d5c39a46bd8eae 0x1ab63ab86ac8dd7 0x1aba391c7570e55) (w 0x7fc00746af8e2a 0x836106800e83ff 0x3a102c205001d 0x80400741f583ea)))))))) (q (q (q (q (q (q (q (w 0x80e101800e8403 0x3a105c20b001d 0x2194007471590aa 0x1cae41a800e8e53) (w 0x3a39ac86b001d 0x21cc007475790ee 0x1d9640b800e8eb3 0x3a3b4c87b001d)) (q (w 0x1f5c007478f90de 0x1e003821a801f 0x86a005c00b0435 0xdbc29d400d801a) (w 0x14e61b785388437 0x86a29dc36f0a79 0x152429c421b8a92 0x14ee2a4853a8a73))) (q (q (w 0x2dfa29ec5510a89 0x155c5444545893a 0x1eb634a89968f2f 0x254a3dac6931755) (w 0xe0c21a47b78d26 0x1f3e11882b48f7b 0xa04107859b0bf9 0x205e59587d79502)) (q (w 0x269241ac1571791 0x384257485585de 0x21ae52885ea90cb 0x1c101486f8f96) (w 0x101421c48738016 0x21ee1a0836290ef 0x2caa4a9c4110bf5 0x15fc4ae49978bb2)))) (q (q (q (w 0x253c38b4a898afa 0x2eae3ca85ec96ff 0x2f261b286b50bd9 0x2d7a603c101095d) (w 0x127430b4b5f8936 0x28840d34c098c26 0x1741f64c0b8856 0x2a02606c43b086a)) (q (w 0x303e2fb85fd0502 0x304634182850bc1 0x1ac2609c47917e1 0x18bc5f04c158692) (w 0xd0c35a8364982f 0x306e5d883649833 0x1daa60ec5350c2d 0x2a5c3394c1f8d5e))) (q (q (w 0x308e5bf83669843 0x1c6e1b3871b0cb1 0xa84612c46d0c29 0x30a610e8570984f) (w 0x3072615c1010375 0xcda60ec2a108da 0x16e460d4ab19562 0x168a60dc5870bee)) (q (w 0x16ec5d54c2d95e2 0x30be1cd84b49757 0xefa618ca650e79 0x1eec33a4c3388e2) (w 0x2dfe5bf8362986b 0x132c30285a10ce1 0x180c33a45a19402 0x30e61508608986f))))) (q (q (q (q (w 0x179261dc49d0d05 0x30fe2db8c3d84f6 0x2fc421685430b5e 0x4042594c418956) (w 0x311630c86049887 0x1e2a623ca8f0c09 0x171e13a85c70e46 0x14dc4a58a5b170d)) (q (w 0x1dc21e494b8c36 0x31261a08b7e94b7 0x312e2e285c312b9 0x19fa626c2f30cc1) (w 0x313e31c8c119822 0x12ba628c6390cfd 0x18643304c5388da 0xd9c35a85ee98ab))) (q (q (w 0xd2c4e18b5098af 0x2d4616b86849387 0x1d4262cc2d70c85 0x36c07e475194ca) (w 0x1a1262dc199032a 0x12aa62cc67f18b2 0x2474265838308da 0x16ba62ec7390e9a)) (q (w 0x9cc2e54c5f880a 0x76c5aa4c618b46 0xdce1b9847498c7 0x2dc223ac3c50995) (w 0x47c2574b71878a 0x141c284838098cb 0x2fe2634c68518cf 0x12d2635c63308f2)))) (q (q (q (w 0x1ac43c64c6d88da 0x31c60f0836298df 0x122a639c5bb0ce1 0x31d625984ab01c6) (w 0x16242b64c778722 0xddc63b4c798722 0x31ee29a860698ef 0x316263ec1af095d)) (q (w 0xe442b64c7f86ee 0x320e09284b29903 0x2ff2642c3910965 0x14fc63c4c8786ea) (w 0xec41d785f69913 0x17ec1da85f89917 0x323e08f84b2991b 0x15ca648c479095d))) (q (q (w 0x2602649c39b0462 0x14fc5f94c958736 0x326608f81ba992f 0x18a264dc53f0b5d) (w 0x184264ec6590586 0x32863198c9f88f2 0x15c264ecc9d0ca5 0x18d43094ca38722)) (q (w 0xfd42124ca5855e 0x1d5427d43f987f2 0x35c23944fb8dce 0x16ba06bc6070c0a) (w 0xf423aac5cf07b2 0x329e21484250096 0x2fa654c409017d 0x4bc6174cab83d6)))))) (q (q (q (q (q (w 0x32b61c184b2985f 0x32be1ff83f50b45 0x12aa658c6b10ef1 0x26c42964cb38722) (w 0x14b265bc675196b 0x15c265cc3631366 0xe442c484af05f6 0x32f613c82689977)) (q (w 0x2c6a639c61b18e5 0xf942714cbf82de 0x96601d82589983 0x15ba661c3bd084d) (w 0x318a662c5730762 0xb5c3234c638682 0x326c2028bfc998f 0xe6c2594cc98a7e))) (q (q (w 0x33361c984b29997 0x692667cc8b0955 0x173466749bf937e 0x33463068680999f) (w 0x2ff2669c0f301d5 0xe0c2b64cd199a2 0x335e18a87ac99ab 0x19d266cc3430f85)) (q (w 0xc541b04cdb8c9e 0x19d431286231896 0xebc63a4cdd8cee 0x4046294cdf86ee) (w 0x338e236860899c3 0x3fa672c5d918b1 0x3660a5814d01b2 0x2b3e4a88acf06c5)))) (q (q (q (w 0x339e28184ff0701 0x16bc2db84111879 0x33a630c865e987b 0x28041b1867505fe) (w 0x14bc3b3875d0e42 0x332a675cc1b087e 0x4ac2594ced8256 0x33ae2c38cea99df)) (q (w 0x19924aac9550a5d 0xaac3044cf1849a 0x33d6018823299e7 0x2cfa67bc5d90cfd) (w 0x1384271846d077a 0x15bc67a856c967f 0x198267ccbd719eb 0x33d267dc36305fe))) (q (q (w 0x15bc5eb866505e2 0x173c23185f699fb 0x34062e785ae99ff 0x9a2681c5910701) (w 0x16bc2db85d700be 0x34162c6856c8baf 0x332a640c58d1901 0x128459a4d07825e)) (q (w 0x342e2c38be11a13 0x34361bb85911669 0x343e2ea8a550d09 0xd8a688c5d30701) (w 0x5b42704d138686 0x345e1a183649a2b 0x197a68cc58719f9 0x2e6268dc63b0636))))) (q (q (q (q (w 0xed459a4b9987b2 0x29943024d1d86ee 0x11b46324d1f8f92 0x348e2ba85629a43) (w 0x1912692c31b0cc1 0xd443424d2785ae 0x1972695c5d51a53 0x163c5e64d2d8c72)) (q (w 0x164c67885f89a5f 0xec0a54d318b9a 0x34d62a185ae9a67 0x191260ccc190bdd) (w 0x34de5a385990422 0x30ca69cc38318e9 0x29943e4446f88de 0x34963188d249867))) (q (q (w 0x17fa69dc4890c2d 0xd0c6754d3d852a 0x34fe2dc868099d7 0x13726a0c1090349) (w 0xe026a1c411080e 0x1b405e4d458816 0x35262ed86809a8f 0x352e1c085d917c5)) (q (w 0x1ef26a6c47d13fe 0xe542b647bd877a 0x354613d82689a9f 0x25a61cb89690965) (w 0x354e1bb8639168d 0xe026aac0930879 0x1cc41e74d57893a 0x12744b24d59940e)))) (q (q (q (w 0xc8467c4d5b8942 0x313c1c04cf98cca 0x27fc6288380989f 0x357667384e298a3) (w 0x357e1bb838b18e9 0x16dc6b0c05b0871 0xf546804d6387c6 0x359623b8bf09a03)) (q (w 0x14b26b3c61b0ce9 0xddc286475f8ebe 0x15fc11185609ad3 0x35b61c1855e9ad7) (w 0x189e39187a90c4d 0x10e26b7cc530999 0x121c5904d7187c6 0x11e431786109643))) (q (q (w 0x24fe1ea893e9ae7 0x2ab26bac3d50869 0x16446074aad88b2 0x2c8a6bbc38108ba) (w 0x121c2574d7988ba 0x35f612685fc9af7 0x35fe2fd827d0d01 0x1f5a6c0c38b1819)) (q (w 0xb2415a47d7880e 0x1f5e3eb8b2a9b07 0x32326c2c3bd0879 0x10145994d878b9a) (w 0x362639187a89667 0x353a6c5c7630a61 0x15d46074d8d8b0e 0x10e41c183d30abe))))))) (q (q (q (q (q (q (w 0xe6421e4d8f8876 0x364e13285a89b23 0x15c25efc23117bd 0x122468a42318462) (w 0x12cc0718bf09a2b 0x12745f84d95872a 0x39c06f8b949b2f 0x366e17a86609b33)) (q (w 0xd925fbcbf70a61 0xdec6724d9d8676 0x367e192866499cb 0xe346824da18b1e) (w 0x91612282329a0b 0x1a126d1c40d0701 0x9bc3584d9d9b3a 0x1d8e3b185ee9b4b))) (q (q (w 0x6ea6d3c4550a22 0x121c2554da982ce 0x4640a24dab8716 0x36be3008d5e9b5b) (w 0x12aa4e3c9c7066d 0xe2c2554db189aa 0x19826dac4831b67 0x18ec3334db78c76)) (q (w 0x36ee24d8bb89b73 0x19726dec10916f5 0x16442fb8dbf8cf2 0x370e35c83369b83) (w 0x312a6e2c7730abd 0x1332625c6250c46 0x38c0ff4dc782ae 0xe5c2594dc9805a)))) (q (q (q (w 0x37361a089da9b97 0x214a6e7cd210999 0x16ec4474dd182ce 0x12d421984e69ba7) (w 0x22526eac171090a 0x47c3fc4dd7862e 0x13bc4da8d169bb3 0x225425f8dd8936b)) (q (w 0x377629f85b69bb7 0x10f26efc3450ced 0x3786596839709b6 0x2c726e8c1691ba1) (w 0xc5c65c4de38d6a 0x5743574cb9897e 0xb0c33a4de582b2 0x345a6f3c34706c6))) (q (q (w 0x318a6f4c3431542 0xc3c1b14c6389e2 0x141c58a4deb867a 0x288e2318a22962b) (w 0x2e245c582570cc9 0x3400588529717 0xa41224ded9116 0x37b60038dec848b)) (q (w 0x36126f7c1e31369 0xb243414df180ee 0x15ae300856a9be7 0x37d627180e709b9) (w 0xfa26fbc40307d9 0x32726fcc5b1080e 0x222c6f64c9d9b12 0x37b635087cc9b13))))) (q (q (q (q (w 0x2fc061824f1711 0x1c6e2bb871a9713 0x36e0ca80db0331 0x31c12b83b9003d) (w 0x9f414086849bf7 0x326c29f8c3e9bfb 0x37fe13e85fa987f 0x380606f8b1f10a5)) (q (w 0x380e0a9851d034d 0x16d433a825b1561 0x2c92558c5410c32 0x381e4c58e05890a) (w 0x16d4424825b1609 0x14f42ba8459081a 0x15cc2b887d50702 0x25c24184771336))) (q (q (w 0x21845e380270052 0xe5421e807700b2 0x2b1c51d8d9913ae 0x368a014c5191316) (w 0x2c165b185af1336 0x2c743028acb109d 0x2b2e345879b0f4a 0x2b1a6ccc1d91025)) (q (w 0xcec19b4e099b96 0x2b2e56586850d72 0x2aca705c09f0871 0x2ace30a86770542) (w 0x31062da8c410b72 0x2c5c3dc870914c1 0x17c1a28c4115d2 0x2efc427881310c2)))) (q (q (q (w 0x27fc673814f01be 0x137427384e90942 0x11dc25788490d16 0x28ec563898b0702) (w 0xe0423b8ac7167a 0x117c230898b1476 0x218259ecac708b6 0xd145a74c4181be)) (q (w 0x1a0c5328c44969f 0x1694427833b0efe 0x16e41318b4f0e1e 0x135c0b784171026) (w 0x10e2387c46d029e 0x2d3e59e8ac70126 0x31161cb8097086d 0x2c94706c4e71315))) (q (q (w 0x2182707c98b090a 0x2b1c6228e0f169e 0x25c21d4b4f967a 0x38144304c45872e) (w 0x2d3c1f08b3d188a 0x1382707cac71316 0xbfc5be4e1193fe 0x1f5c6c786610eea)) (q (w 0x128440981d50faf 0x2b4c41f84e119ce 0xe045b08a39180a 0x28c4564854107a6) (w 0x383c708884f072a 0x2184242843b0716 0x2d3c1f08b3d188a 0x75651d898b158e)))))) (q (q (q (q (q (w 0x12140ea84330955 0xf8459e8c4510c2 0x756563898b169e 0x2df6094812f10c1) (w 0x2cfa707cdb3158d 0x2182709caf1151e 0x383c2428e15988a 0x2b1c4c583e1167a)) (q (w 0x2c944304e0f969e 0x138425583971c2f 0xe044ff84771c33 0xf841e98a3b1c1e) (w 0x383e563898b169e 0x339c539834b1025 0x2d8451c84e109d2 0x21841c084851c0a))) (q (q (w 0xe5c1c58a310a82 0xf4c1de8a3b072a 0x16ec563898b07c2 0x7544248e0f109e) (w 0x7565a78ac915d2 0x212c2418b6117e5 0x213c42684bf1296 0x2cf45948e149297)) (q (w 0x2d3c563898b07c2 0x37c27341d583aa 0xe5c4c58861095e 0x2a32539cac70956) (w 0x2804389861919f6 0x1a2c3ba876f0e42 0x1972594c84f068a 0x1a945694b3d9a12)))) (q (q (q (w 0x178c092874b087e 0x1c4c4248ad50f7e 0x213454685770f3a 0x2ca42af8575167a) (w 0x13a41c1884f0d16 0xe2c673881303b2 0x20fc51d898b158e 0x28e442581d50faa)) (q (w 0x102c257838116be 0x150451d8e0d163e 0x2b1c255838b0ab2 0x2b1c539892b14e6) (w 0x2d1c4a546a59316 0x28e43eb85591092 0x339c5af84a11026 0x1504574884f09b2))) (q (q (w 0x10cc21683bd0ab2 0xe046028ad303be 0x218451d838b07a6 0xe5c4c586a507c2) (w 0x7543ea8ac70956 0x2c942704713907e 0xf8443087130f3b 0x12ac1cb898b0d4a)) (q (w 0x34dc59a46a5958e 0x181453a85e88e27 0x1a2c4268a8d0aee 0x252e22e84348faf) (w 0x2632539ca910c09 0x157c3ba8a7593fa 0x138c03b85e30aea 0xe041eb8b1f0872))))) (q (q (q (q (w 0xe5c1c588611342 0x2ba42ac8a3b0706 0x120c51c8477090a 0x2a46563898b0d4a) (w 0x10d41f0896910c1 0x2a445568ac71316 0x11dc2428ac71476 0xe02548c98b0d4a)) (q (w 0x9c7044b259a3a 0x2c941ba87129653 0x262c24184771476 0x2b1c1e98434964b) (w 0xef421a4b4f9316 0x17a43c88a59170e 0x1f5422a8ac70d16 0x2d862dd883f03aa))) (q (q (w 0x8421a83e110c1 0xe042598b6115c2 0x2b1c51d8b25169e 0x1f5c23b84850ab2) (w 0x20fc0ea87d508aa 0x2124574884f0b76 0x120c4258a391522 0x86352846d1316)) (q (w 0x84592c38b0e25 0x212422a85bb0fae 0x11dc4258a391522 0x2ba4352846d0906) (w 0x20fc4c58ac71476 0x213c2ac81d50faa 0xe042068d628043 0x28ec1cb838b10c2)))) (q (q (q (w 0x1a965648ac70b5e 0x103452b8d790701 0x16dc13d86a516c6 0x120c23b85430b5e) (w 0x262c5638a3b090a 0xd1455947d79592 0x16dc2da85430b72 0xe044308d5b00be)) (q (w 0x1a2c257840b01be 0x139c0a784e9178e 0xe2c67388131592 0x262c56389650956) (w 0x2c7c70b4a919476 0x1f5c5e384e71522 0x2b1c42780211592 0x2b6a010c5591316))) (q (q (w 0x2182548c4ab0716 0x2c1421e802700b6 0x11dc2a185b70d4a 0x2b2454884850906) (w 0x2a464c58ac71476 0x16fc15f82410f31 0x2ac2998ac30b7a 0x1e442d286050c16)) (q (w 0x2bc454786c50e96 0x98c37786f5128e 0x204c42481d9131a 0x13a4282839f08ba) (w 0x1644ec84e30702 0x10fc03b8b2910c2 0x28ec3458435087a 0x210441c8833158e))))))))) (q (q (q (q (q (q (q (q (w 0x2ba40ea87d5107e 0x212c23b848508da 0x2a444c584831472 0x1cca120c5590042) (w 0xf3415f85338dba 0x182c11085bd0b7e 0xa342d285a90c0a 0x1e444fe8a590f8a)) (q (w 0x16e42f642bf8f36 0x181453c82e68e67 0x1974332861905fe 0x103456588488f33) (w 0x11b4387843f1342 0x138c1318053029e 0x120c51c884b15d2 0xe5c43085591522))) (q (q (w 0xe0401089ff090a 0x11dc56382410716 0x17ba120ca3b1316 0x3672387c5a90ef6) (w 0x1a2c22a85ed0b72 0x212422e89688ef7 0x384c38c87930ef6 0xe2c4c08ad303be)) (q (w 0x136c26a838110c2 0x28e412083d307c2 0x121424184771096 0x1f5441f8ac71476) (w 0x2a44574898b03aa 0x38620eac5590042 0x7544c58ac71256 0x9046d989fe8483)))) (q (q (q (w 0x844c58ac71476 0x2fc4422402183aa 0x1cca0eacac70042 0x9064a385b50f22) (w 0x21246a782910a7a 0x35e41da821d09b7 0x21841c0805b078e 0x2ca421f807713b2)) (q (w 0x1a2c4eb843d0052 0x21141ca883f1476 0x120c2428ac70042 0x1cce4c581d508ee) (w 0x14f41c08dc91989 0x1ccc56483d307c2 0x75424184770966 0x21141ca898b1476))) (q (q (w 0x12ca0eacac70042 0x15cc399c4ab1b92 0x8442283950a7a 0x2b1c4c583e11592) (w 0x21141ca898b1232 0x21823bdcac70042 0x10f42558b29090a 0x844228ac7072a)) (q (w 0x144a53cc98b0ef6 0x138c23b841119ce 0x15cc29e84ab0b6a 0x275c0ea8a3b078e) (w 0x262c41f80291636 0x1dec21e8a7900b6 0x2b1c0108845072a 0x906120829083ab))))) (q (q (q (q (w 0xe046bc83b509b5 0x275c21f84e30816 0x2c6c1ca843d00ee 0x20fc0148a3b0d16) (w 0x10f453c805b1316 0x8442283950ef6 0x35940ea821d158e 0x262c5638021108a)) (q (w 0xa65f88ac68043 0x185c30a83451561 0x2c7c410886101ca 0x2384274840b19ce) (w 0x350c56d84dd029e 0x28ec34583d3164e 0xe5c01480210a32 0x262c56384ab0716))) (q (q (w 0x16d42dc8bba83ab 0x37c150886100be 0x12bc30a814f1042 0x2c6c47084e909fe) (w 0x2b2454889651ab6 0x262c1cb80290d16 0x12ac1c581d50702 0x8428c8a3b158e)) (q (w 0x384495886089b7 0x15046048b5f095e 0x28ec0ea838109b6 0xe2c1cb80291316) (w 0x15920eacac70956 0xc1c26dc2e70ee6 0x2b545188a39044e 0xe0c257810116fa)))) (q (q (q (w 0x3014569802903aa 0x2b1c255839710c2 0x19d41a288208ee7 0x24ac3bdc4e909fe) (w 0xf8456d88e10d16 0x262c563838b0ee6 0x280401085191476 0x28e42ba855f0ede)) (q (w 0x28c4255838303aa 0x29e63328c550052 0x54426f84ff1041 0x19b419b4ab1829e) (w 0x2bc43ba86b90b4a 0x15d42af82630ede 0x2cf4495466d9462 0xe2c1f08adb03aa))) (q (q (w 0x28ec4c58ac70956 0x4ec07d4ab38ee6 0x137c253816f05a2 0x157c3b78a010ef6) (w 0x2acc2ba865b0cda 0xe0c3458a791562 0x28c40ea8a3915d2 0x2b6c47080090052)) (q (w 0x12ac1c5877307c2 0x146451d898b158e 0x2b8a07dc4af0042 0x35c12f82a50afe) (w 0x1f1419b83350abe 0x1ee41a286b9124e 0x13fc3bd88210f82 0x234c4c584c30d16)))))) (q (q (q (q (q (w 0x1234010851910be 0x3ec46f892b0c36 0xf8456d88e11562 0x28ec5748a390ee6) (w 0xe0c0148a311316 0x237456384ab0716 0x35e010851903aa 0x139c257805f1881)) (q (w 0x262c06b8ac90b6e 0x150c56384ab072e 0x2182014c02903aa 0x13742058b1f1c0e) (w 0xe041e984e7072e 0x28ec255838b0052 0x2182014c98b158e 0x27f414740d78126))) (q (q (w 0x75637b829081f7 0x15fe21a8d79133d 0x19b6430805909c5 0x1bde259843d004e) (w 0x2b1c4c58029090a 0x15d459a892e8edf 0x1a2c33485bb133a 0xa424184771476)) (q (w 0x28c401085191316 0x1e9435c8a5e8ee7 0x186419d877b8c0a 0x2374236867f0d0a) (w 0x14644c580290906 0x53c3b988e10042 0x1a945748a3909c6 0xe0c1ca8a310a86)))) (q (q (q (w 0x116420688db0ede 0x120c2428ac7087e 0x262c01484770702 0x1a9601085191476) (w 0x1a944b4866d0871 0x262c0148485158e 0x19b41c586f68cdb 0x262c0148485158e)) (q (w 0x1f41838a6c8cdb 0x28c42598b7d15aa 0x1f7c0e38733078e 0x21844c08ad308be) (w 0xe041c5848507c2 0x146451d802908ee 0x262c563866d07a6 0xf8443089690042))) (q (q (w 0xa42428ac70cda 0x2a443eb466d9316 0x19e433d89868d4b 0x12cc32e831f16fa) (w 0x15d44978d1b0cca 0x28ec4c589ff0716 0x146446d8ac70cda 0x25c06b46f78042)) (q (w 0x262c0148485158e 0x28ec59189fe81af 0xa433684d5158e 0x73454a476f9316) (w 0x1dc06b87df04c6 0x2b1c4eb86a515d2 0x262c014866d09aa 0x8428c876f11c2))))) (q (q (q (q (w 0x19b426a8ac70872 0x90206bc98b0052 0x15b41e3853d043a 0xafa120c3b5087e) (w 0x234c261841904c6 0x10c46e846d10be 0x28e4574848510c2 0x24f41208a310d4a)) (q (w 0x1f7c03e899b004e 0xe2c22e88db08be 0x11dc2058381158e 0x19b426a80d71476) (w 0x14644c580290906 0x1e6215fc68b0042 0x238437b8ad5044e 0xafc2f78b1d125e))) (q (q (w 0x28c43528ae91472 0x1a2c013893d0482 0x135424188dd08da 0x4041da838b087e) (w 0x1f422e88db1336 0x102c1c0845f0fbe 0x262c01484770cda 0x146456380d71476)) (q (w 0xe2c26a843d0042 0x11dc336840b0702 0x35c51d898b0052 0x100c2344021958e) (w 0x35e55083648053 0x27fc41083451555 0x90654388d519ce 0xafe345830715bd)))) (q (q (q (w 0xd9a336c30713dd 0x38410146a593e2 0x138c24d8d448def 0xb3415a476f89ce) (w 0x1f5e30b86110ee7 0x10ea430c48712dd 0x27c41b1496f9bee 0x261e3458341060e)) (q (w 0x185a4c5c4830c2d 0x26762418611059a 0x185a137c26f1515 0x2676241899d056a) (w 0x19b24cfc5bb1555 0x5c457a466d8d16 0x27be543802102e6 0x1a924f8cde31a2d))) (q (q (w 0x49c42e46a5860e 0x92c1194a318256 0x12ca51cc56d0ae6 0x297e5438a3b872a) (w 0x16a43c2872106cd 0xef41f188c904c6 0x10f429a81e1060e 0x28c40dc8a390ffe)) (q (w 0x221452f812b023e 0x84345839506b6 0xb9a52fc8c1150e 0xd9c38b86fd1886) (w 0x323c3ff81e1060e 0xd6c44282270d16 0xaa460f853a94f3 0x98c1308017019e))))))) (q (q (q (q (q (q (w 0xa4417382e30aca 0x251c37e8927051a 0x89c34583670e2e 0xe0c44d885b1523) (w 0x3fc0b481ba9563 0x37416c89dd10ba 0x47c6328147093a 0xbfc18386610ffe)) (q (w 0x29e41cb835b110a 0x2a1c4608a5f153a 0x5a442e4ab38042 0x47c63281bb01ce) (w 0x1f743ff881f0132 0x2b0e0f181e103b6 0x2ac41848ab3119d 0x221453c83971586))) (q (q (w 0x2304543802106b6 0x1ffa52fca5f153a 0x98c1464ab183c2 0xa3438583369567) (w 0xd040eb83648e17 0x2b1e07981469587 0x221c17f83071002 0x2b2e2438cd29593)) (q (w 0xaa40ee88dd1002 0x2b2417189e10542 0x1acc38b8ac31042 0x1a2c14886f1128e) (w 0x1dc093835b110e 0x2a1c04c87df036e 0x1bc652f85150042 0x1bc41138d9511ad)))) (q (q (q (w 0x14541ad8887150e 0x6ea378c02114be 0x8409386f1166e 0x311458f89d28de3) (w 0xe5c4e949e188c2 0x51a564c43b163e 0x2004569cc65093e 0x75c54882ff060e)) (q (w 0x2d640b483831042 0x11641c08dcb13a6 0x22744f589e10fbe 0x266c1ad888710be) (w 0x277401081bb1592 0x2a1c52f85150de2 0x75c22d87de93c3 0xbfc24e8a910702))) (q (q (w 0x217c44e8665168e 0xe0c3b6892f0aea 0x156446d8227087e 0x2d640b48821095e) (w 0x6ec564899b13d6 0x221c54386f113ba 0x14544f0802106b6 0xe5446b49e194be)) (q (w 0x372c4e98b5913c2 0x297c28a8a870042 0x77458949e18de2 0xf5c21c845b0fbe) (w 0x354c4704ac98702 0x2b5646d892f0f5a 0x2b7e18381dd1521 0x118421c80571711))))) (q (q (q (q (w 0x2b2456a8adf0fbe 0x1bf44af87170ac6 0x2a7411382e70e06 0x27ac1c183950716) (w 0x277442f889d150e 0x1bc409589d30202 0x278408f8801060e 0x1454010835b110e)) (q (w 0x11843ef4ac994be 0x17bc1b388db03ba 0x1e1457887930e42 0x15c429a85750b52) (w 0x87411388d71472 0xf8c46c82631662 0x10ec21e843f077a 0x274c40083071592))) (q (q (w 0x2784080812b023e 0xd6c44386f113ba 0x1a2c5438a5f0a2a 0xef438746f18042) (w 0x264230843d11b6 0x1c3e21f80210d16 0x29641478df10b51 0x7741b38717128e)) (q (w 0x14d42ba870f0fbe 0x1e4e34585730ae2 0xf7c3b781b30879 0x841ca879311b2) (w 0x6ce1e388d50de2 0x5c44e9809d1b21 0x841ef876f02e6 0x5cc54d49dd91aa)))) (q (q (q (w 0xe6421881bb13c3 0x236401081b30f26 0x6ce37883c713ba 0xe6421689e10edd) (w 0x10c646a86f10042 0x6ec08d811513a5 0x843b783e1085e 0x2b0a3c9c8d50de2)) (q (w 0x5ac41083411542 0x297e010868b029e 0x1e4c40083070365 0x15d438787df14be) (w 0x10c42b985710a6a 0x235c1e389dd11b2 0x6ce10e86f1044e 0x2362218c35b0041))) (q (q (w 0x6cc1e389dd04c6 0x89c46b821d0de2 0xe020d9c431110e 0x139c1c6841108fe) (w 0xf7c5b185b509c6 0x235412d826311b2 0x238466289fe88ff 0xcec1a185350326)) (q (w 0x237415483330c16 0x1bc4236848901ba 0x14d42d4470f91aa 0xf7c21988d90ae6) (w 0x208438784e7077a 0x2bc454787171586 0xa3c37789471392 0x2743ef89e508fe)))))) (q (q (q (q (q (w 0x8434580770132 0x235c10e84190de2 0x6cc2188887044e 0x237415482be8867) (w 0x2084514861503a6 0x13847088ce70942 0x45407080e31002 0xf4c1f089d30702)) (q (w 0x10e40808399071a 0x8421981bb0876 0x89c46b88d50de2 0xafe0d98431110e) (w 0xafc4f0809d14b9 0x8411388d70366 0x6ce21888870de2 0xf7c46c82630e15))) (q (q (w 0xd040a781b31786 0x1bc44f0816b1042 0x2a4446b42bf8042 0x10f429f83050706) (w 0x23741ef85b7040e 0xa8c15488d90d5a 0x98c12e8261054e 0x1c24146833504b6)) (q (w 0x1a2c1b28717128e 0xe6642f88d3113a 0x235c5a38a2f11bd 0x16dc4ee8d5b0a6a) (w 0x96c13188d907be 0x1c2c46d843f11aa 0x118422d845f0702 0xafc1cc81d70fbe)))) (q (q (q (w 0x2084008809d0682 0x840a7816b13c2 0x10c444388d50de2 0xed433242bf8366) (w 0xc1c40087930733 0x10c444382ff140a 0x1dc6154433857e 0x251c37e829105ce)) (q (w 0x274c08d80fc88ff 0x37424f82d90376 0x64c34183e1085e 0x208428284e109c6) (w 0x1eb419d834111c2 0x10cc23f871706c2 0x221c37880210d16 0x10ce15f81b30862))) (q (q (w 0x27401e82970189 0x3f400380730bc2 0xb6414389d30702 0xf7c1f080dd093e) (w 0x64c0ca86830d0a 0x276428284e109c6 0xcec1a088e11042 0x8434583610f5a)) (q (w 0x10cc15f88d50de2 0x4541f089d280e7 0x840dd84390236 0x2b1c410470b8de2) (w 0x6e43ef89e51586 0x20043858099013a 0x1a2c03982ff060e 0x10c444384190042))))) (q (q (q (q (w 0x2002039c433057e 0xa4418380770e16 0x1cc38b894708fe 0x6cc21888870042) (w 0x274a039c433057e 0x6e404a80911422 0x14d456b41b38042 0x139c2db8aa508da)) (q (w 0x332c05042bf9636 0x98c46c82bf00ba 0x251c3e2828f04b6 0xd9c536871711ae) (w 0x2a9c345830703ba 0x840dc807706b6 0x2aaa218c1b30fbe 0xac4c0443395ce))) (q (q (w 0x1cc218880108ff 0x2cd4502470b8de2 0x2aac64787ad0762 0x2b0c4108ce70a0a) (w 0x841ad88d50d16 0xafc1318b528e1f 0x251c3e2828f0f27 0x139c24d870f0e2e)) (q (w 0x17402d8b1b09c6 0x10c4400870b0142 0x1bc403b81b30fbe 0x84039835b154e) (w 0xafc12d8b2e8367 0x2c2c29b88d907ca 0x2a3c30585351472 0x2a9415482e50dfe)))) (q (q (q (w 0x40423684830952 0xc1c095812715ea 0xd6c553811f1002 0xe4451c42bf8042) (w 0x14dc12088d70863 0x1e044e485a90666 0xaa417287030dfe 0xd6c5538aa50a7a)) (q (w 0x1bfe0108b5304c6 0x1ab4103833f06c1 0x87c11282a70546 0x1c8438382e705ca) (w 0x267429a85a90f0a 0xf945a982630dfe 0xafc27384e1077a 0x200457a83070086))) (q (q (w 0x404095811f024e 0x1bc434581b30376 0x2a9c42f88d3113a 0x6ce010807306b6) (w 0x15943ba872106c1 0x15ca15fc2270d16 0x87411388d70736 0xbfc3308a048dff)) (q (w 0x14d430c86ff05c6 0x1acc532860b0c12 0x2a9415483350e1a 0xd04257846d0906) (w 0x5ac4f781b51042 0xd6c55381b3029e 0x1ce03986f10042 0x6ce2db8d510b5d)))))))) (q (q (q (q (q (q (q (w 0x82385c77d0b4d 0xac25941b7836e 0xd04282881c8e1b 0x1a2c54a86ed117e) (w 0x150c64283808e1f 0x2d4c2da85b70822 0x138c0f1870f04c6 0x24402e805b0fb6)) (q (w 0x1bc423b848510b2 0x840db88b300ee 0x120c38680730a2e 0x840dc86f1095e) (w 0x1c3609387f6836f 0x1cd4387c3950ae5 0x1dc10281ff14da 0x1dd6010809d0136))) (q (q (w 0xfa3bec1b90041 0xbfc259814b0716 0x3c03981e30eea 0x26c04e82090132) (w 0x27404d88530042 0xd6c3be8021036e 0x6dc04e809b0fee 0x6dc3788dd50042)) (q (w 0x1bc23c2c77d0042 0x1df401081b71baa 0x214c18387748efb 0x8404e809b06b6) (w 0x1e143be800f03be 0x6dc04d8099013a 0x3fa04ec0730042 0x1fdc632814708ee)))) (q (q (q (w 0x2a120dbc2ff060e 0x26743ab81b703b6 0x214c3b28205041a 0xe6c15f8b0a836f) (w 0x267425a85350706 0x2a9c5428aa50906 0x940a542bf8682 0xbfc18387fd0966)) (q (w 0x2a9c40e81db057e 0x1cc28b81b71bc2 0x5cc0b5814f06b6 0x8404e86f10376) (w 0x10e41d7876e836f 0xf840b982bf887a 0xb9c29b8af28eeb 0x267418382630eae))) (q (q (w 0x1e3c4298227040a 0x15cc1de83df0e6a 0x1dd40ff8205087a 0x261c67387648efb) (w 0x89c0da84e103c2 0xe541c584a90e6a 0x47c38681010efa 0x4ac3ba812d10a6)) (q (w 0x1df635982e88eeb 0xf840b98a0f09cd 0x1e140bc87748f0b 0xe441c047758256) (w 0xf942a084a10f0b 0x18542708b270956 0x2a942418b1b133a 0x78433682a10552))))) (q (q (q (q (w 0x21644f78aa70ffa 0x47c09587751166 0x840db8101025a 0x27403985170de2) (w 0x5c409381ba80e7 0x1bc4010809d00e6 0x2761ca8a3880e7 0x5c611482211515)) (q (w 0x1a0c34084110a19 0x19b629b8604836f 0x1bc603981ad0041 0x19dc1de85b90b69) (w 0x1d34500825b09a2 0x236438b87191bd2 0x28a44e18d1702ae 0x238403981bd0d16))) (q (q (w 0x11b452988c11042 0x1cc0d7802089a3 0x134626884af0eeb 0x11dc2418b250965) (w 0x17aa4c3c8d5095e 0x19842ba86191842 0x1ac41a685c50cca 0x47c400830b0606)) (q (w 0x1a2c17f8a03130e 0x238442f88d30bce 0x840cd84c30a42 0xe0c54843038832) (w 0x840d784b30617 0x217c44e8073037a 0x20842ac8303069b 0xc1c1a6430389a2)))) (q (q (q (w 0x221c18181e51002 0xc0e010835b00e6 0xe0c2b2836f1521 0x89c14681f90966) (w 0x1c5c4938947035e 0x1cc0de868b06ce 0x2cec21e434d8042 0x1fdc1f084d18872)) (q (w 0x201425784851b96 0xe2c64745218ffe 0x261e26883d30702 0x261a4e1ca4f11e9) (w 0x30624c3c4af08ee 0x1f7446784551686 0x7a44e1898711a2 0xbfc18383090a42))) (q (q (w 0x8434581af069a 0x14543788073037a 0x2a5c2f7434d8606 0x27760d780729387) (w 0x134424283e110a5 0x1dd44f2c4af1b96 0x14541a6888b110a 0x84378835b0606)) (q (w 0xd6c44589e48607 0x221c28a8885035e 0x84378835b00e6 0x27965478608869b) (w 0x1f724f7c9fd0519 0x1ffa507c7df0a2a 0x1d5a517c8010a2a 0x28446e584af0906)))))) (q (q (q (q (q (w 0x1c5c37e82e30552 0x29760de830706ce 0x261e0f289e3130d 0x23c452fc2a905c5) (w 0x1c5c58d84d10dfa 0xc1c52e836707c2 0x6f426189870a42 0x226c1858a788a43)) (q (w 0x251c14681f91182 0x6f434583670e2e 0xc2e113802100e6 0x23c2bd80350485) (w 0x97415186c10d56 0x227446986a70d46 0x7e4024830b0a2a 0x1bf4146829105c6))) (q (q (w 0x42c38b871d128e 0xc1c3528367020a 0x1cc0de819b0d16 0xd601082270832) (w 0x1b24182811105cd 0xa8c35386ad040e 0x974130807b054e 0x1c241468291066a)) (q (w 0x55c38b89470dfa 0x217c41083411586 0x1a2c28a889d11a6 0x1db203dc0210336) (w 0xc241c188cf1686 0xc2c53c845505fe 0x7a4507807b1182 0x148401a8a2f03ca)))) (q (q (q (w 0xc0c039868b044e 0x843788775069a 0x1cd40ff8cc4806b 0xf4c1f0853d0702) (w 0x120c23b848507be 0x1ee6e584af09a2 0x15442a98d4f11c9 0x4140d7807a820b)) (q (w 0xd401086f100e6 0x221c28a888480f7 0xe543ba84b28217 0xd601a807b153a) (w 0x1ee46d85151195 0x90e46e85151199 0xcec1a1868313d9 0x6f434583648547))) (q (q (w 0x145446742a780e6 0x90a181c3091406 0x197418182e30552 0x1bf449385630aea) (w 0x126c15182a70e2e 0x90e1138479093a 0x17dc13185751259 0x10e41ea8407160e)) (q (w 0xe2c12183811342 0x89c25784b30706 0x27ac6e58a3b153a 0x1ec010835b0216) (w 0x1524545407b806a 0x6bc03d410b86de 0x219a03dc02100e6 0x90e25784771632))))) (q (q (q (q (w 0x23b423082990bf1 0x84c10b85530aaa 0x5e41e984d08547 0xa8c26842438486) (w 0x121412183e10872 0x1ec3ba8dcb095e 0x235201ac6f1006a 0x1dba03dc8b30a2e)) (q (w 0x306c69a42439336 0x194554827704d6 0x10442098a6f0bf6 0x339c1c08aab1452) (w 0x2a1c0de868b13fe 0x2a9c03981ad00f6 0x842748aa506b6 0xa9e1d884b28547))) (q (q (w 0xc0e17f86651619 0xe0c1c88b0b1522 0x6f415182a70966 0x138c58d835b154e) (w 0x6b412184e708ee 0x2264543807b00e6 0xd4010851710ae 0x251c5598b528547)) (q (w 0x150c38b82270eaa 0x2aa460d8d171616 0x2aac5148a6f0617 0x33344ff8ce70702) (w 0x145c45c82a315ea 0xd6c55381bd0d16 0x138c2748b1b154a 0x6b412184e708ee)))) (q (q (q (w 0x2a1c03d802100e6 0x186c18542a3806a 0xe0455588210d76 0x1a2c4ff824119ce) (w 0x1ec5438073037a 0x13a4552835b154e 0x96c3c9430b8042 0x2a1c4a387c5051a)) (q (w 0xd6c5538073035a 0xc0c553434d8042 0x2c2a181c02106b6 0x87411385350ade) (w 0x1f141a684d18c16 0xa9c18183670e2e 0xa8c46d82a90616 0x2a9423684770486))) (q (q (w 0x1a2c58d84e309ce 0x6b403d8a87037a 0xd41ad8aa700e6 0x134417142438042) (w 0xd9c38b86fd0f8a 0x1cc0de868b0606 0x841ad8aa70552 0x345c19d84328547)) (q (w 0x2a3c38b83330c12 0xa3437789471392 0x14f45a986ff04c6 0xe041ed83d915ea) (w 0x6f434582a3054e 0xaa426a847708da 0x1ec2578483154a 0xd6c5538a8700e6))))))) (q (q (q (q (q (q (w 0xf6c42c43038042 0x15cc63c839b0702 0x2a1c10e82271616 0x1984586430b80f6) (w 0x186418582e305fe 0x1f1430586090a6a 0x79440e430b8dfa 0xd9418383410ffa)) (q (w 0xc2c38b843386ce 0xc0c28b88b90552 0x2a9c0de868b0486 0x2a9423b846d06b6) (w 0x8403984af0906 0x10ca121c035150e 0x16c45a9430b837a 0x17b412d82630b72))) (q (q (w 0x1f6c1a084550666 0x1a2c0f281e9103a 0x10ce28b80730042 0x16bc4ff899f16a5) (w 0x21641ed85b909c6 0x15d41cd83810bd6 0x2c2c2b78573198a 0xc1c171821d044e)) (q (w 0x182c29a84330ffa 0x1bf438487c514a2 0xaa418587170e3a 0xd6c553868b0a2e) (w 0x120c552847708da 0x1cc0d6807b095e 0xd40108243150e 0x182c11385388617)))) (q (q (q (w 0x1f141a689e70dc2 0x1c5c2108447140e 0xfc460c86bb0c42 0xe0455583651042) (w 0x13a44ff824119ce 0xaa42718575054e 0x234c45783030546 0x2a94121830b113a)) (q (w 0x12bc236848308ee 0x1a2c1ad81ad154e 0x2a1c03981bd0042 0x2a1c508803500f6) (w 0xd601089dd006a 0x195203dc67b1a4d 0xa9c1c041ad8c36 0xdd44cd8d808483))) (q (q (w 0xa8e547860a8487 0x1cc01081b10069 0xd628284e28043 0x10fc2f6407382d6) (w 0x89c46b41b18b72 0xc2e1c78af68607 0x23221a6c5870add 0x1ba4116438f8a6e)) (q (w 0x3bc0bf44218d4e 0x14dc30340ef82aa 0x10ce2c885f682ab 0x184407489a50cc1) (w 0x148631684d18c26 0x18862d884070b6d 0x1f52345c69f15b9 0x1f6a35dc081011a))))) (q (q (q (q (w 0x1b0635d883b00fa 0x221a374c08d1499 0x120c30843038606 0x20ec0a8881c8ddf) (w 0x21240a8882a8de3 0x1bfe0a888208dfb 0xe023b6c5d10b61 0x31c4c747759ae6)) (q (w 0xed43314793837a 0x249e580868c8f8b 0x1c3ab492d8686 0x122a4c3c8f10016) (w 0x1caa4cfc4d70936 0x3442180070016 0x30244cc49dd9086 0x103454049998c26))) (q (q (w 0x195a4f3c5f90bfa 0xbb419446578ebe 0x15ca3afc247058e 0x14fc2b749eb8a7e) (w 0x280e584864293db 0x13a4507c48509c1 0x19065018640945f 0x280e22584551171)) (q (w 0x297627784f11061 0x29b641784bf0fe1 0x29be46784bf0ffd 0x1ec253cc2a70b35) (w 0x109a3d8c1df08aa 0xf142124a858e72 0x2a461e28426950f 0xfae2738b2707d5)))) (q (q (q (w 0x234254ac47b0701 0x297652e881f09f2 0x1a0254dcb0f1175 0x14dc4464a9d8c5a) (w 0x178620885e09543 0x294a552c6191849 0x16ec4234a5394ba 0x1a042f0868294bb)) (q (w 0x12bc5df81308bc3 0xf142da8846954f 0x204147842704b6 0x2aae0f1883e9553) (w 0x319c20589ff0a19 0x5bc2714ab38942 0xda56ac3e51593 0x81a00ac3ad002a))) (q (q (w 0x2ac13880150d7a 0xdec23440158152 0x2a612685f8806f 0x9c604980970e55) (w 0x184a1d6c4490a5d 0x17aa35ec2d3058e 0xa5c4ee4add8aee 0xf40a24adf852a)) (q (w 0x2b9e6cb8aac95c7 0x2ba62e68b5115a1 0x2ace3408ab30d09 0x37fa579c5870bf1) (w 0x330c5544af58bb6 0x1d9c3ad89fd0e72 0x1b040f186a10a5e 0x20ec41f8021087e)))))) (q (q (q (q (w 0x13a423287d508ba 0x2552554c5db0d0a 0x204c0ec8af78d42 0x13a4554883d0a0a) (w 0x8421f85db0d0a 0x2aa623287d5107e 0x176c554827d1919 0x98c68788469553)) (q (w 0xa4350840b0dda 0x75c19d883f08d2 0x1f5436083511026 0x210c2ed8aa91566) (w 0x19fc5738a4a9603 0x2ab422c84fd18a2 0x37342974ae79086 0x2b9c41e8b0589e2))) (q (q (w 0x2c04010883f0d42 0x10fc10787d503ae 0x2acc1a8881304fa 0x2b9e42185db1552) (w 0x2c0635081db1609 0x38440bac06102e9 0x12fc3f98c0509ba 0x210c2fc857517ee)) (q (w 0x19fc24e8619109a 0x2c0441e8c5109fa 0x20fc1c081db0d42 0x204c57384630042) (w 0x2aa4559835104fa 0x2aa62ed8843087e 0x2f02573ca650c15 0x2c1e0108b018d42)))) (q (q (q (w 0x181a584c63b0cb9 0x21141548a351866 0x91c18f856f106e 0x164c69886650a7a) (w 0x1a84316884b0c32 0x2c2e41f82550042 0xff407883a706e5 0x5fc297852d0552)) (q (w 0xcd46e380ef0302 0x1c243a686cd0e96 0xd8c38b87190e3e 0x20f4409834102ae) (w 0x1a0c27489ff18ce 0x8441f86a103c2 0xc8c18d87f3106e 0x20e442182ff059e))) (w 0x3be2c8863b1082 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,24846642993039092099223435417743442141459050012686),(15,515043509127709532471063355532),(16,95),(20,941365585442832528),(26,1139531115805253786),(27,959381633421082768),(57,1139531115805270173),(61,1103514964445528253),(78,1040455772629549190),(84,1085497268139139241),(107,576493740471091226),(108,64079857652130375701569672),(109,8117414157133615882380),(119,626472924403053513723237089310),(125,29058482190),(130,15369625702),(133,245127845437653925773738852358),(170,13651113095330943262770),(184,2089335797133173812926420246216714),(186,914317596245057682),(187,119857371906203),(188,125903880405126),(214,113643749973274493660758072),(216,1657454969027035249),(217,129207784521866),(219,9335151499467107565724),(234,4722875446807511744526),(250,80273610948643),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,194621209362531),(278,10847144912192706764806),(280,1044962120432017543),(281,100066833784966),(282,126455112851590),(283,126456052375686),(288,1049464071731642518),(289,1053962173465305238),(290,100067437764751),(298,16712106153),(300,70124486732194071539032209),(308,11544125578),(309,15704883371),(311,16616688737389691836617105506075492358),(312,7637663695530959691806),(334,16107577488),(335,14832803990),(337,1878064273109434418),(339,15638012054),(342,11289920813158069854226),(346,100067639189650),(347,133052988022930),(351,8412701699742960402574),(385,126456051793959),(389,1085481323139809415),(422,1121528813870399654),(452,1468216364308684806),(455,8634058074443668545626),(460,136903225057464),(470,871548477452536443168008822816),(479,2028466290842674116885172300431366),(483,127007620407462),(486,12175256455500821782538),(487,12175328513094859710474),(488,12175328519691929477130),(501,8634062630277010899082),(508,12322848430735546228806),(528,2068969203979630533421375311396870),(536,1040455772226896006),(537,1121528814205796553),(565,131955691233424),(567,2332724719933924086383570313297926),(569,1522266157712302098),(570,104576031423286146071412815),(575,10268827783),(608,297135835857880420980431011864),(616,1121530463943147702),(621,31133455732197912253612054),(637,2515266406971510306941989988876316),(647,138553297944732),(648,106389641527148872540094481),(656,1139547611231699126),(665,12212194965348715659298),(668,194620672491619),(669,194621209395299),(670,16242262243),(672,15705358563),(673,16242229475),(674,136355885244595),(693,124807925784691),(703,8892357580805170086086),(705,13282196222757367775272),(706,13282196226605859799080),(715,1117024664621465768),(716,1080992019110232232),(717,1117020816129196200),(718,1117024664621220008),(720,4650209049288385189583074884517069763633700946),(739,2271899778577775247328590166507581),(740,2515288693821595292415957181939756),(741,13429788193594314162220),(747,1058470171004977307),(752,9335151511563211866284),(753,76171219020335037466517712),(754,1135039063399170220),(760,1121530463809020113),(784,129207784546474),(787,2434178864865468816033824912195636),(788,13724936101522781667380),(789,13724936103172250435636),(800,9150688575525389566132),(801,1117027414004367540),(802,1135041812513849524),(803,1135043461982617780),(811,2596448045819348736855267885908000),(822,13651113095330943262802),(837,508966138500431886),(838,28992077918),(849,14351864145614343323654),(850,4722614201742019207190),(851,14499438098204019736582),(852,720663361822556296),(853,14315123789751604543522),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,3023169),(859,3514655),(860,3547451),(861,86871082917903),(862,133605830893749),(863,3186959),(864,113260302041103),(866,3514641),(867,3547409),(870,3416349),(871,3514653),(872,3383583),(876,391227741508810096009319546910),(877,4722789838828884672534),(878,14647165183078376472610),(879,14794739135668052885538),(880,3187043),(881,3186983),(882,990912324880752787),(883,14647165200672710262850),(884,4722789864667475075094),(885,3318091),(886,576493740471091214),(887,134156727894235),(888,927828395126538267),(889,20335034462),(891,98416425255046),(892,282280554095039643588122443794),(894,1080950782457413659),(895,85768349671451),(896,2548015),(898,1292563332980850710),(899,3547447),(900,3383611),(901,1364650067902414890),(902,5866749245605387747352),(903,127008761307302),(905,623997044361407791260415721672),(906,80273610948675),(909,38690090848697359949824032),(912,3547457),(913,14942313105852063088706),(914,2028448957264014187361744988487686),(915,7674777888648294695046),(916,80273610948709),(917,711649014735487006),(918,15052993570294320398402),(920,3187019),(921,13288923274),(922,1035908187906162790),(923,262466865186225991416331452422),(924,3383631),(927,3481935),(928,3514703),(931,3514715),(933,3514721),(934,3383643),(935,2842911),(936,3039579),(937,576512433376870426),(938,1085496717980950733),(939,1089951383434608754),(940,1080944184179867760),(943,136351858450599),(945,1589841044790116432),(946,702641815480746012),(948,1116972981198831736),(950,1085496717980573866),(951,8412701700842472407194),(952,3449191),(953,134702389682322),(954,9187573048776301576392),(957,35063092001900240965173274),(958,1896045683048497174),(960,3481963),(962,1040456872476901575),(967,1053922586415644778),(969,7674638245172531699743),(970,24764219486),(971,136355885326525),(972,616564261504849560192244039702),(974,120960977617043),(975,3039535),(976,3039595),(982,21475860536),(984,299615645461932319828600889361),(985,4722875449008145612814),(986,563003285842886688),(987,4612122917624390877215),(989,25569525854),(990,114363101438023),(993,70375052902432),(994,1121530461661241528),(995,4722929496601989464156),(996,28186771550),(997,28455207006),(998,28723642462),(999,8523206508404238598279),(1003,1094498968359321746),(1019,684627416971264024),(1035,5111781311226121239412233716990152),(1050,1414199008578387997),(1065,819735405792378934),(1066,101716839293074),(1068,927821796849270862),(1070,981864992377716826),(1072,133605830647955),(1074,14094327955),(1075,7822338331537795268742),(1077,1914100217960824936),(1079,576522881959002206),(1081,8412526043962317013138),(1083,995409880751382670),(1085,1441222253261094941),(1087,1135006073687965820),(1164,16309248198),(1165,13429788191944845393964),(1166,12322934001327489499206),(1167,196819561537603),(1168,196819561537571),(1169,113813011112078),(1170,1720391),(1171,576512433376870442),(1172,2629919),(1173,990912328639307915),(1174,576529478088802346),(1175,1117019159009239136),(1176,1117019161626460249),(1177,126454307012669),(1178,157788509012000),(1179,1117024659184681049),(1180,1288079523354763286),(1181,86447346669378134168313878),(1182,770202407363797126),(1183,1058459725644046478),(1184,38689094467773164385648654),(1185,3449209),(1186,1094503917638443206),(1187,3383599),(1188,1585320401054597151),(1189,1085481323207401670),(1190,2892063),(1191,27717009502),(1192,4722911482202540408888),(1193,1085489020191482032),(1194,4722803383716721328160),(1195,4722803383716452892704),(1196,8855473062466563088465),(1197,8855148803293056737310),(1198,2028448957264014187371642338213922),(1199,3481959),(1200,1914086473058533414),(1201,4722911475605470642232),(1202,1058466873409683663),(1203,133605428519114),(1204,13960339591),(1205,76171219020309195453202601),(1206,1026937277300465809),(1207,70730204160228680669446282),(1208,3547423),(1209,129758144512043),(1210,166033168457770),(1211,2515288693821595256373964144181282),(1212,4722875449006535032846),(1213,8855419025868775497821),(1214,2482463),(1215,131951865233469),(1216,13288808583),(1217,10551960998556763152398),(1218,1288082825849069582),(1219,8929034874177625145458),(1220,13577380165530571038800),(1221,133605831172274),(1222,20267753486),(1223,9663946783),(1224,111225898316026437010325561),(1225,124523824041332733221928992),(1226,1396182408629731366),(1227,626472622171585122908373622984),(1228,9298276039463032791218),(1229,14027399318),(1230,1094498968963301522),(1231,1089992620019769490),(1232,72846267160992591470190726),(1233,11179150264627227738126),(1234,101717040849042),(1235,139104596893867),(1236,2629947),(1237,1139543212648366288),(1238,1139543212648120490),(1239,1139547611231568050),(1240,3121505),(1241,2892097),(1242,38690238350587407987507232),(1243,38689205319407381120516128),(1244,10604257310),(1245,10201604120),(1246,2744623),(1247,2596388618048186500197491214073878),(1248,3121473),(1249,1715941834356490320),(1250,2892123),(1251,190769294295066),(1252,3416379),(1253,2580767),(1254,16912490592),(1255,14630789210),(1256,1134987379708313724),(1257,80273610948704),(1258,1085494518957400233),(1259,127007553347786),(1260,1139531116141191322),(1261,194072392728608),(1262,810742502202261534),(1263,3481903),(1264,986375739971518560),(1265,16980418716),(1266,1878064824006098994),(1267,9298244509318241452204),(1268,1396217593001721878),(1269,1094503917571063974),(1270,1094503917638443174),(1271,29058482214),(1272,4722929494952654798880),(1273,172635338539034),(1274,16980418780),(1275,2547999),(1276,2028404385074964498368057458114566),(1277,70375052722190),(1278,3547439),(1279,1139536064883155144),(1280,3416445),(1281,1080977166776803345),(1282,136351656443961),(1283,14315123807345938333762),(1284,16980418748),(1285,139104933011640),(1286,16309330098),(1287,120960977158291),(1288,14698070163),(1289,1139543212446843085),(1290,1139547611231699122),(1291,1094504467595583658),(1292,2892111),(1293,3416411),(1294,114363102470286),(1295,139104933011688),(1296,2744607),(1297,1139543210634641553),(1298,2031745),(1299,828746454009012360),(1300,16912711741),(1301,133051376877629),(1302,13208413754460270542886),(1303,120406859210845),(1304,981872140075745370),(1305,8633787858466026315806),(1306,8929278060856559296542),(1307,1053905541636317280),(1308,1040455772025569414),(1309,15503843478),(1310,981870487116439579),(1311,16309330130),(1312,3468159040237502382094),(1313,9334975834338937225364),(1314,1085495067505434797),(1315,14295416979),(1316,132505111175335),(1317,74962293209726508034556072),(1318,4722789838828884639758),(1319,16711983288),(1320,3481969),(1321,138553096110173),(1322,129206173802669),(1323,1135039063399211180),(1324,3383659),(1325,113813011087375),(1326,8633787863964255625246),(1327,1396179110161997862),(1328,1414199009651957786),(1329,127007486197902),(1330,3449203),(1331,6494024117452704669832),(1332,136351858475181),(1333,101716705247376),(1334,9150287705671201398812),(1335,9150566928848098377817),(1336,1035947773277192231),(1337,1616856045618741330),(1338,29059014670),(1339,1026941125725356232),(1340,1117020816128934038),(1341,113813010628743),(1342,7674750867052342616200),(1343,113812742193233),(1344,1135037413930401964),(1345,1855553419247812640),(1346,15237433987234829778958),(1347,100949253964441708053258310),(1348,20106703344301110340738612848971055138),(1349,2028404384168011861222355525255174),(1350,9298275992726473170974),(1351,3416435),(1352,100949253964441708053258254),(1353,1117021357562339383),(1354,1026936727209050259),(1355,3121521),(1356,936862532081139847),(1357,9298248997517256466510),(1358,1139547611231781052),(1359,136349642858551),(1360,8486321992267675230262),(1361,4722636729636431855642),(1362,133602609111123),(1363,945855987910377618),(1364,9335137983717805637662),(1365,86863633432593),(1366,1085492868750647503),(1367,1612345298024710199),(1368,981868288160776225),(1369,9335115476167445512380),(1370,1414193508939915290),(1371,129207784136843),(1372,1058466322848465038),(1373,716155363678830688),(1374,129207784038539),(1375,1441222257623359520),(1376,13577380161131920498705),(1377,175930450616337),(1378,1139543212648317098),(1379,6789122481387425939603),(1380,990912328102027403),(1381,73448811289628777125167251),(1382,139104597278781),(1383,6490997537324055928356931486810144),(1384,1139544862318485724),(1385,7859141725703306944662),(1386,1058466873409249419),(1387,1666395090623021111),(1388,111830102944390724457275474),(1389,9335079442422691348680),(1390,13577380165530571079783),(1391,8892141388778314014750),(1392,936859236700323945),(1393,7416311777694326096017),(1394,111834973357709642949214290),(1395,1896078671618916402),(1396,1139543212648267957),(1397,139104060407989),(1398,199018853261386),(1399,3984978645767348895770),(1400,3416427),(1401,1121528814205984944),(1402,1139543210836074669),(1403,436900847076114464),(1404,13355960682153647882282),(1405,139102986403949),(1406,139102985756733),(1407,35063092006408789468790858),(1408,436900847076179993),(1409,1085497268072218825),(1410,38689205319406831364472861),(1411,53332488683545),(1412,139104932921525),(1413,9335174030106742210590),(1416,1058466323049865370),(1418,1139547609218121885),(1419,114852675792884724251983932),(1420,13893181590),(1421,133605361270938),(1422,13577380167729594327120),(1423,114363102093451),(1424,16308953235),(1427,120410617782426),(1429,74962293209726508034818248),(1430,115462613680263),(1433,1026942225236975816),(1435,10403102867),(1436,936862535503847583),(1438,9298280542513307353309),(1439,7505387898412236316570225952514146),(1440,16712007797),(1442,16710967353),(1443,9187577558973267345608),(1444,136901547139241),(1445,1914089222441615402),(1446,1135044011537268948),(1450,3579091739248066789408),(1451,932353984919879819),(1453,133605428519066),(1454,16309248150),(1455,133605831188693),(1457,1058466322915647686),(1458,136905573867689),(1459,819734300642762767),(1460,1441222257623171097),(1461,38690238458685344117882936),(1462,4722803383716721393696),(1463,4722789871818260496410),(1464,38689574254288856049926223),(1465,563003285842837578),(1466,1099011915513651410),(1467,1139544860908822701),(1468,8634067138824709456076),(1469,232749654376493142173167042574),(1471,576512433376919584),(1472,916185041101089603360561643547),(1473,9003002016999626956948),(1474,13873055053439984148568),(1475,13356005721448725102666),(1476,62871485144761566481203340),(1477,136902553567369),(1478,1121528813870252208),(1479,856686849419560108616812060701),(1480,10551960966121103007766),(1481,68916557171886655438127242),(1482,127007687565462),(1483,900821639964467334),(1484,1139539913509396685),(1485,1139539913509298381),(1486,936862535235395729),(1487,871548476862227118711013711904),(1488,871548477747684348347361263641),(1489,126455716831366),(1490,4722789871264544841750),(1491,27918336094),(1492,38690238350587407785787421),(1493,4722929494952654913616),(1494,14094360755),(1495,23287824478),(1496,11843386224800560807996),(1497,13208413754460270772294),(1498,1612416766616289350),(1499,576512432705716250),(1500,126457931743432),(1502,4722789852024635015190),(1503,1720455),(1505,114363102478471),(1506,932356186828890247),(1507,115462614106247),(1508,4722875449006535180320),(1509,1950088878576943126),(1510,136904768413865),(1511,13577380161132188934223),(1512,38690090862213657397018712),(1513,104879037654952797627088928),(1514,316941969976585272188058861599),(1515,136904701657257),(1516,1099011914909294775),(1517,1121523315976364201),(1518,1121529913046130869),(1519,1040455772629557383),(1520,136905574195431),(1521,1139547611231781084),(1522,1414180314129186847),(1523,62870046267194771252543623),(1524,14020628948305098539068),(1525,1121529911972389045),(1526,1612413468148555846),(1527,12765570287955624935455),(1528,15503868111),(1529,76171477315282266889027794),(1530,38690090808160015501156377),(1532,9003002017000365203609),(1533,1139544861982810325),(1534,8707921672962785788108),(1535,1121528814205984976),(1536,86441664446133808216096785),(1537,1441222253193986073),(1538,14295441555),(1539,1720343),(1540,133605831123122),(1541,232756606401022273084432007182),(1542,8634058125577939419334),(1543,9298244509318241714380),(1544,9335151511563212128460),(1545,133606166667471),(1546,123617277192007761833295906),(1547,1121529914053157077),(1548,4722929494952453472288),(1550,133597307232307),(1553,70375052869664),(1555,134156726722611),(1556,127558852591655),(1558,1878060425422848074),(1559,127007687368839),(1560,3039567),(1562,4722929496601049923644),(1563,940873120095320660024565923891),(1564,1666430276203339858),(1565,1139531666299707580),(1566,9298240006267967611082),(1567,76171292834334579537576138),(1569,1622039),(1570,114363102011527),(1571,1878064824006230098),(1572,576512433108287517),(1573,20771641895413477735266988153133924386),(1574,136905573720215),(1575,626472924366164552817562976456),(1576,76473745632148873740386504),(1577,1228883),(1579,4722875446807511892000),(1580,9335169527061367455956),(1581,544757697290793403921059741836),(1582,1022572628183219959589130330186),(1583,1062978719844114637),(1584,7383693401798483610300883088785451),(1585,436900847009071133),(1586,14094164121),(1587,1139536064882999453),(1588,9335115476166841434269),(1589,9335146996967058677913),(1590,13288783955),(1591,13466573562360965169186),(1592,11806492721256757395481),(1593,940873120095347694268727517276),(1594,133055538430150),(1595,133056410894537),(1596,132506655146185),(1597,1666456664482406450),(1598,14094180511),(1599,9335169527061367455945),(1600,136904701657289),(1601,13289054361),(1602,15503794326),(1603,8707921672962785788105),(1604,1094507216374653129),(1605,132506990485703),(1606,132506990485680),(1607,13288857753),(1608,16309198998),(1609,127008761110663),(1610,15503401095),(1611,623996742166823858302160109778),(1612,720663361889706126),(1613,1094504467595583690),(1614,4192714342501109059612010883309064809450373186),(1615,134156727894229),(1616,139104530219221),(1617,127558852616358),(1618,1139544311555612853),(1619,6775141880085588885621298107613254),(1620,62871706699349633019265160),(1621,62869935586730328995233928),(1622,1228871),(1623,1630361895557636173),(1624,13318999609771288756258),(1625,15503868105),(1626,115154907121677145612156960),(1627,2596457949339663019897467078934560),(1628,316949223642192432152898175001),(1629,1085494517883805879),(1630,12684976266),(1631,1094495119531548811),(1632,1058466873409224843),(1634,127008761258150),(1635,1135043461982617789),(1636,73450951463264434129682638),(1637,15503376519),(1638,13490110599),(1639,1139543212648186057),(1640,5132051339918259620950751416254652),(1641,63475173277808086433841299),(1642,127558852821063),(1643,175930250043433),(1644,70377133555744),(1645,940873120095347681622732800057),(1646,4237577170420660731499775367793933014593404962),(1647,133055538405577),(1648,679959),(1649,1666447868389384242),(1650,9335169527061703000269),(1651,1026942225773822109),(1652,136904768422005),(1653,5050916748228390501086357476835360),(1654,15503450247),(1655,13288857735),(1656,136904768364713),(1657,1666395641519685651),(1658,1044962122311057576),(1659,1139544862318362829),(1660,1121523866068074649),(1662,136904768807138),(1663,1085496718383489169),(1664,1085496717980852429),(1665,9187564044325960188108),(1666,1121523315976560841),(1667,15503646855),(1669,76171514204273961842016477),(1670,9298280542513911333065),(1671,1139539913106604205),(1672,9335119983616638746824),(1673,1441222257891803168),(1674,1094495670428213395),(1675,175930451402784),(1676,136905372786914),(1677,1139547610493149365),(1679,4722888963654916227154),(1680,10671562835),(1681,1612416766616059942),(1682,136905506611381),(1684,1139540462862180509),(1685,1139539913106366621),(1686,139104932921557),(1687,136904701305001),(1688,1139547611097555113),(1689,6789163015433339715729),(1692,133055538430023),(1693,1094498968963268755),(1694,8892393620597372199057),(1695,139104597016685),(1696,86441664338047417159204889),(1697,130306826453197),(1699,53199119357155448965939336),(1700,1139544862318100653),(1701,626472924476876542457211945160),(1702,626472924476876542457144828104),(1703,127558852821199),(1705,9335174029561080611029),(1706,932356186828841099),(1707,1103507267192979656),(1708,2150183031385254387290908018622474),(1709,1103511116020621519),(1710,8412701696994047139994),(1711,133055538389193),(1712,936862535503929483),(1713,1058470171206344843),(1715,114852675792889122835365948),(1716,995415378108162204),(1717,13208413748962376736809),(1718,1612398074985767010),(1719,12765822490634336559130),(1720,1058460275534053515),(1722,1058460275534569670),(1723,623997044324487280414646984908),(1724,132505044336841),(1725,16308682899),(1726,1085495067505270953),(1727,9335151512113102061741),(1729,103916064104594),(1730,113812742193227),(1731,1139543212648112304),(1732,819754099772031030),(1733,111528129662833257819537440),(1734,1121528813870399695),(1735,59488064575352934710003715779228131426),(1737,1630361895557480459),(1738,15503843475),(1740,5829873742162616893457),(1741,1121530459916132503),(1743,136904768299161),(1744,136904701190297),(1745,1067478470241165512),(1746,123616354679158742481960994),(1747,316946806048821131826755272721),(1748,5903674262249538740366),(1749,133604555956371),(1750,720660062952120456),(1751,119860660609139),(1752,121510733373638),(1753,14094557385),(1754,133605361311945),(1755,139104932528309),(1756,1139547610493157557),(1757,1035949424625959112),(1758,232749654376493142173167067150),(1759,1139547610829095133),(1760,9335174030110232281289),(1761,238048294289434),(1762,1400676665629884486),(1763,12765570287955625000989),(1764,116009685147786),(1765,13892763783),(1767,104577950150383289458450458),(1768,6715331001493094449206),(1769,8633895950355312517174),(1771,1116992766971658265),(1772,819742553489719320),(1773,74960116147105199498666038),(1774,1094503917571096746),(1775,14020102025498287898653),(1778,15089733908563597942790),(1779,114859759356126423664730144),(1780,576529474598993946),(1781,1441222253059768345),(1782,28723388510),(1783,38690238350587407987507217),(1785,1139544860908757171),(1786,120960977551507),(1788,71032730812578762820239498),(1789,70427603630808318149271692),(1790,139102986313901),(1791,1085497266528559277),(1792,62871780391747587306209334),(1793,10551947455322220896270),(1797,62871780481821228651331718),(1800,9335079442422691332250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400002,get4 s2400002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1982078c5cd0d01 0x277431d8b0901de 0xf1426740ef9616 0x2c26232838086e7) (w 0xe72539ca730abd 0x2c2e2458c75000a 0x1982586c34f0d05 0x16ac268861305d6)) (q (w 0x14fc5ec84d0961f 0x2c8e13185a49627 0x299c555caab0fa9 0x105c21f8c19037a) (w 0x95c128826900aa 0x326c2da8599041e 0x299e2ba88490d3e 0x13bc22489c30ce9))) (q (q (w 0xf6441d883d107e 0x212434f8a6707aa 0x20f24e1c3430aea 0x240d94a6789de) (w 0x2774592c22f056a 0x14fc30886170c62 0x204c19d81969653 0x162c592856e965f)) (q (w 0x16dc61f827b13ba 0x2192592c53f1936 0xe6c3954b3181d2 0x2cee0318b31166b) (w 0x2d0e1cd84870e55 0x14fc0318b3b0c2e 0x11f44328b349677 0xe441c08c0907ca)))) (q (q (q (w 0x14fc4218b3b0c42 0x19cc2798b2e90cb 0x1a3c4a787b90ce2 0x18444278619094a) (w 0x15c03084791942 0x219441e83e90a36 0x16e41c8838116be 0x210c59d85b10c42)) (q (w 0x21341ca883b0a7e 0x184431b8b2490cb 0xdec60484791942 0x76c36c4b258a7e) (w 0x20fc52983450892 0xb5c16c81971026 0x167467a82af0c26 0x104441e851b0422))) (q (q (w 0x21344248697109e 0x30435d868a8db3 0x15bc2ba825104ae 0x277430982b5045e) (w 0x174c42486d90c8e 0x2c941c085cf081a 0x2455e805f00aa 0x16e41ca883b1086)) (q (w 0x16dc12d8c9b04f6 0x2fca345c53f10ca 0x210c5a18b251a22 0x1aee4328c9b0a7e) (w 0x17c35d468b8d16 0x21942db868b1636 0x15ba345c3910a7e 0x9ec4ee858f1652))))) (q (q (q (q (w 0x1aee345853f1936 0x33d401882b30e55 0x9a410789c30ade 0x100c202840717fe) (w 0x210c1c086210d76 0x1a2c318862f0c32 0x2d0c1c8853f0c2e 0x2d0c30846bb909e)) (q (w 0x285a35dc53f0d76 0x2f6c4ee85d5134e 0x18b42908613055e 0x2c3c2db46d98a7e) (w 0x1b6435d82670b62 0x1992432c53f0d16 0xe042c68cc505da 0x99c31088650c5e))) (q (q (w 0x210c1578bdb13ba 0x14fc34586d90d76 0x2431882b485db 0xbb434586d90d76) (w 0x1a2c29f82ed09a2 0x210c310878485db 0x219629f82ed1812 0x21941338bd713b9)) (q (w 0x1aec17686130c62 0xbb629f868b0db2 0x1a2e2e785890701 0x1a2c2ce8375187d) (w 0x184c60486310c6a 0x326c51c89dd055e 0x210c001806304ce 0x251429f85730496)))) (q (q (q (w 0x1f3c39546bb85da 0x15cc35d87328f9f 0x28e235dc2ed0a7e 0x15cc3e780050566) (w 0x219627486848f9f 0x1c0a4e1c4870c2d 0x1fcc18682e310d6 0x87451c802d0292)) (q (w 0xb2c41b86970ae6 0x184c15082af058e 0x16744ee83b90c6a 0x17342ea884d1092) (w 0x15cc12585750db2 0x16c42dc82ed128a 0x1eca36cc53f0d76 0x2af41f180c10d82))) (q (q (w 0x8744a285750f9e 0x16e42db82ed0ae6 0x184c29f86bb0b62 0xddc1da83b90c8e) (w 0x25142b9824b0b3a 0x213c424869105da 0x17941438281042a 0x1aec2d886d90c42)) (q (w 0x16343ba46d98a7e 0xbb44a288430db2 0x1b6629f86bb0c42 0x1a2c4ee8637193d) (w 0x92c42186d90eda 0x16c417689450ae6 0x5f2176c53f0d76 0xbec259463780c2)))))) (q (q (q (q (q (w 0x1aee1ef84388d17 0xd6236cc6651099 0x27321abc357042a 0xd4434443598d42) (w 0xc1c611470398ce 0x1f2a3b6c1e10d42 0xada3bac53712c2 0x183e166860f01d2)) (q (w 0x2ee23d9c46d0c2d 0xf3a3e7c4ab0762 0xbdc3b9486b8a66 0x11e4257861101c2) (w 0xbb442547739812 0x27363498dee92c3 0x2c3e1ba83ed1245 0x3502592c59313cd))) (q (q (w 0xec433241bf837e 0x2aaa597c4ab1653 0x174c342498f931e 0x224422488829557) (w 0x2cee12d85b4966b 0xb6a5a1c0f50299 0x19d407682a10c32 0x2724500817f066a)) (q (w 0x1aba076c3450d9a 0xe0216dc72d0106 0x76c4db463f8c7e 0x6d40c746cd8682) (w 0x3d45a18145059e 0x45408d8852936f 0x1ee250807a969f 0x9c24cfc0e7133d)))) (q (q (q (w 0x4745a742718132 0x2d3e3198bfa823b 0x2fba5a8c6951a2d 0x1a4458e4b538a3a) (w 0x21ce0068872963b 0x359a5acc45d0865 0x1a4458b4b618d1e 0x2df628d8b8e962f)) (q (w 0x260a5c7c51f1801 0xde468649838a3a 0x2f0628c8dec9777 0xeb2085c1fd0215) (w 0x1a5c56e43ad8d3a 0x2f663508c7095bb 0x354a5f7ca3f17e5 0x153c3134bf386fe))) (q (q (w 0x2fde1b58d588c4f 0x1c0a4f8c69f13e1 0x14544e64703842e 0x2c961078b24939b) (w 0x26da5e8c69717a1 0x1a3c5b549b783ca 0x2fee3488c1896d7 0x32e24dac5151369)) (q (w 0x1a546f34c018d32 0x306e2a68c4a9833 0x5c260fc69d0bd5 0x152c544417183ee) (w 0x21be347886e9513 0x2925b4c69b16d1 0x31aa051c0a30006 0x145c1d640a58a0e))))) (q (q (q (q (w 0x308634b8c72875b 0x37a2612c51518c5 0x1a7c6014c2b8d2a 0x2dc628d8b709807) (w 0x30024dac6a11369 0x1a5466c4c0183c2 0x24b634a892c9867 0x1c6a352c69f0d49)) (q (w 0x1a84675471b8d3e 0x31061a087c2987f 0x312e60486470c25 0x158262ac27512b9) (w 0xf7c15f4c638a6e 0x22fc22587ee98d7 0x31ce1ba8a8098e3 0x2ff264fc40307d1))) (q (q (w 0x15542fc4cb98aaa 0xe742594cc38aa6 0x166e639859a99b3 0x31ce2b78cc50b39) (w 0x33ae4818577122d 0x16c42d7806304d1 0x32c6658858299f7 0x11363ef844d115d)) (q (w 0x1fca684c65f1099 0x18842f24d0d824a 0x15dc4894d118b62 0x15dc4844d1791fe) (w 0x343b44d1d91f6 0x349e47a80070016 0x12ba69ac3c50b51 0xee40204d37893a)))) (q (q (q (w 0x1d620a80748773 0x35062ed86411a91 0x1c005800d0409 0x340ff4d458aa2) (w 0x191624e86449aa3 0x354e488861b1219 0x1952389c4a10e25 0x120c5df4d598aee)) (q (w 0x2fa65f486609acb 0x2a5e58b8a971639 0x15162a2899f0d05 0x279a58ec6390cc1) (w 0x1eec5b0459b8b36 0x2a9433a49e78d1e 0x1d1c3dc8aa5899a 0x211a5b0c7cd129e))) (q (q (w 0xb92176c84b05da 0xc7c6a24d678552 0x18c58d4d738636 0x4ac3864d8180be) (w 0x2c00687f69b23 0x365e4028007100a 0x1e3a5bbcb770d05 0x23a4006800b000e)) (q (w 0x3400382009b3b 0x2c00388589b9b 0x220a6eac8b3001a 0x207a6f0c8b5044e) (w 0x69c4c18de382a2 0x98c385898c9bcf 0x2c8c3d086068e17 0x33d23d0c2a90a6e))))))) (q (q (q (q (q (q (w 0x1e7c1464de98b0e 0x15d4674479f8c0e 0x98c0a888289bdb 0x1b4c4e48333066a) (w 0x98c5774def9bce 0x22bc1e288c095df 0x37de23183809be3 0x2efa6f1c1611bc5)) (q (w 0x3522702c3810936 0x20445d4d498cb6 0x3826131888e9c0f 0x274a706c69912a9) (w 0x383e005800d000e 0x1c3b281d9001d 0x255a0ecc00b001a 0x5844094e138d32))) (q (q (w 0x2a444414e1582ae 0x72c3ef4a91911e 0x25f44c141c7838e 0x23547074e17851e) (w 0x3400387349c1f 0x297a70cc8e50016 0x98c113828d0e02 0x237444388d911ae)) (q (w 0x261e00689868e03 0x26f614789bd084d 0x1a3270dc07d1c2d 0x387611389ef93de) (w 0x387e44a82271201 0x2462710c4610bf9 0xebc48c4e238762 0x80c1f087ce9c4b)))) (q (q (q (w 0x246430a856701c2 0xe042508b5f1aca 0x2c9c5ae8b1b1c46 0x302a713c48309c2) (w 0x1a443e54c0b8a3e 0xa34024826e9c53 0x5440df4e2b8522 0x38b648d85ea837f)) (q (w 0x1792717c6f7095d 0x48c1004415882a 0x18ec5124e318232 0x2344574e3386b2) (w 0x63c037850a9c6b 0x1f44a04e378326 0x155c2a9865c9c73 0x223c11388fa9c77))) (q (q (w 0x2ec271ec291131a 0xa6a5d8c7ad0d2a 0x2415a4e3f849a 0x2fc127829a9c83) (w 0xc246114e438186 0x271e4e384ce9c8b 0x391e14382810185 0x69a724c4e90329)) (q (w 0x386a725c16100fa 0xc5c5ec4e1b84c6 0x3936292867497b3 0x1cb21a3c3471829) (w 0x344227ac4f709ea 0x12ec5cf44f784b6 0xa3c00c822c973f 0x19c0c7422d851a))))) (q (q (q (q (w 0x1aac371822c982b 0x1b8e03b843a845b 0x16922e4c3ff0b91 0xf7c6fa4e4f8f02) (w 0x394e1ef8bc29ca3 0x395604983e10871 0x197a72bc15d0d45 0x393c714465f8b0e)) (q (w 0x370c3464e598b76 0x14640e88b7e9b87 0x39761ea85b49cb7 0x286c5524e5f8b9e) (w 0x43c3514aa59402 0x5c1d387249cc3 0xff402284990196 0x694296852f0cea))) (q (q (w 0x1ee40c0817f034e 0x1c2436786b70e96 0x54427c83350e22 0x1163498519068a) (w 0x371a065cc8d13fd 0x1244315417f89e2 0xff630c8ce28303 0x356224cc62d0d05)) (q (w 0x10fc5ff46cf8d2e 0x398e04686ec99c7 0x1612691c3831a45 0x16162b08565074a) (w 0xe04732c58d0cc9 0xa4c0d182e89ccf 0x395e0ac8e569cd3 0x4347304e6b8d56)))) (q (q (q (w 0x39b625d852a9cc3 0x27a2493c263124d 0x17641c04e6f8202 0x39ce31c8aac9ce3) (w 0x60630381810c15 0x1ac437087ab0a72 0xf1c5814e758d56 0x21c04186ac9cef)) (q (w 0x39ee12e828c9cf3 0x17ea73ec6330d05 0x25f41474e7f8b9a 0x13bc0b08aa49d03) (w 0x2af402f82be9d07 0x27cc7414e858b6e 0xf145a949f382c2 0x3a1e0b8828c9d07))) (q (q (w 0x3a2613b82810b69 0x17ec2fe85dd1a05 0x118e2318b088bbb 0x98c19945dd8bba) (w 0x340e03680c29613 0x3a2e16982cf0d01 0x25da746c75518a1 0x2042134e8f862a)) (q (w 0x3a4e2328b029d23 0x195432c84950c51 0x31be63785ca8c53 0x60274ac3f70b95) (w 0x31a274bc2ab0f56 0x2344c14c699d26 0x34ee1598d3a9d33 0x2d0a576c3c515d9)))))) (q (q (q (q (q (w 0xc2440c4e9b8632 0x245c27788ce9d3b 0x38862c58e209d3f 0x3a860d4897d0525) (w 0xd9a751c0fb0d19 0x1540cb4ea5860a 0x3aa627786749d4f 0x1992755c3010d55)) (q (w 0x3ab61c085958b2a 0x3abe142827d15e5 0x3ac644685871121 0x280c3ed84490fd1) (w 0x30d62778c349407 0x11842c982970bf9 0x2a7c6eb87f89d67 0x3ad604681a89baf))) (q (q (w 0x19826e6c00b1b99 0x3ae631d8eb78646 0x17ba72ec5d31cb9 0x89c4fd47958f2a) (w 0xfcc04382da93f7 0x133c7018471091e 0x286c1d38971099a 0x2e9c4aa868d16da)) (q (w 0x1b220a9c15309e2 0x261a16dc1130d4e 0x20437643a791e2 0x1fb418487d8891f) (w 0x1fbc27787dc930f 0x299e533884e9c07 0xd2e415834b1221 0x3aee1d689b306cd)))) (q (q (q (w 0x13ea75ec6a30f0d 0x29ac3324ebf9186 0x226c5b888a29d83 0xc541a34ec386da) (w 0x225c22589cc9d8b 0xa843a949cd8fb2 0x22b40ab881c9d8f 0x3b2e12882989d93)) (q (w 0x3a8a766c6b71781 0x3a8e76681a7065e 0x3b362a7854b0ca5 0xc4418a833f040d) (w 0x32340144ecf8e46 0x3b4e197828e9da3 0x2dfa76ac71f06c9 0x3b5e42688370612))) (q (q (w 0x199276cc5230999 0x56c3924edb8b0e 0x1a8c11e86aa8e4b 0x19d41fd85c6847b) (w 0xa5468145c78ce2 0x286c1f984ce9a07 0xfce2768ba712aa 0x1f0a76ec06d0329)) (q (w 0x11846814edf8676 0x3b8603781909a07 0x18da76ec3511db9 0x642771c41701b6) (w 0x3b9e27f8ee581ee 0x64a774c0f50285 0x2162775c0f5069e 0x2572776c16f02da))))) (q (q (q (q (w 0x98c4844eef89da 0x7443508ea29de3 0x34ce18e8d329d47 0x2a72089c6c90225) (w 0x51a364c5d506a2 0x2347514ef381ea 0xda41b58c0a9d47 0x391634d8e449deb)) (q (w 0x2fa710c2971c41 0x1a7c3e14ef780ce 0x3b8e77181949df3 0x224277dc2a90ea5) (w 0x78c3e94efd875a 0x14d42b24eff83b6 0x39b62228e6c9e03 0x11be267846f0999))) (q (q (w 0x3c0e19186310cc1 0xa4a57dcafb0b4d 0x16ec45c4f0580ee 0x3a744174f07916e) (w 0x220c18488bc9d3b 0x36241848d269e13 0x3c2e28286849a4f 0x2c003800d0eb1)) (q (w 0x3c3e0ed881c9e1b 0x3c4635081db1881 0x2322789c4eb0e59 0x64278ac90b09de) (w 0x1ab2141c3550506 0x3ab278bc16302ca 0x11b42724ead97e6 0x1abc1f9872c89cb)))) (q (q (q (w 0x20c04381a10346 0x2f961318be48343 0x94478cc2771b99 0x3c761138c629e37) (w 0x3c7e4238e4b0fcd 0x3c8641d8e4b0fb5 0x1f4e0e281cf0fa5 0x2982791c23318e5)) (q (w 0x245c417884d02a2 0x2ec05c84169e4b 0x2ee4c688b68173 0x213a793c2631209) (w 0x36643ea4f299306 0x7145c847d38fa6 0x3cae2aa8cfa9b33 0x25e612d85b912f1))) (q (q (w 0x23220e0c1c11041 0x14dc5914f1f9e3e 0x202a797c8271e5b 0x7843f94f3183c2) (w 0x3a643f94f3383a2 0x217279ac7fd0ffe 0x3cde006800b000e 0x22f2786c8ed1e19)) (q (w 0x108279cc7fd097e 0x17bc148858103ee 0x3cee74c88ca8843 0x36da79bc8c51e6d) (w 0x12fc48b4db78636 0x13e445f4f3d9022 0x392c3f74f3f903a 0x3ce422489369e83)))))))) (q (q (q (q (q (q (q (w 0x1fca7a1c52d0a5e 0x1f427a2c1cf03be 0x3d167a287d50396 0x3d1e45680810fb9) (w 0x3c1e45f8f070ced 0x63c0ca84a301f9 0x3d2e1ef81b29e93 0x32727a6c8731429)) (q (w 0x173467d4497892e 0x3d3e2248956993b 0x15ca794cf2911a1 0x5844684f518952) (w 0x3d566cc8a6c9ea7 0x69403e81610fb9 0x4bc1024f578352 0x10fc4eb4f598252))) (q (q (w 0x3c9679289089eb7 0x22b27aec16f09bd 0x1144174f219e42 0x22a443c88f3122e) (w 0x3d864c188ca9ebf 0x3d8e4888b6b1219 0x35527b2c2631215 0x2a6c4a84d5587c6)) (q (w 0x3d8c4874a9b8dd2 0x1d6c2258a849ec7 0x2fc424e8c74950b 0x1c6a84f67872a) (w 0x31fc5954d518016 0x3da60b088ac98ff 0x3dae0d481a5011a 0xe027b6c57712c5)))) (q (q (q (w 0x34dc3214f6f8776 0x113c22884968c87 0x384c5b68bd10f5e 0x82a24bc577129e) (w 0x742104d37963e 0x2b062bb8ac08843 0x1e5265fc3e5197d 0x56421047958aee)) (q (w 0x29340d3829102ba 0x1adc0e7807d08aa 0x1e444fe8ac10f9a 0x27ba210c94f0d1a) (w 0x24e440f4f7182e2 0x14dc59f4f739722 0x1f1e2dd87c6967f 0x3dd611782510add))) (q (q (w 0xa3a7bbc2010b6d 0x2c5c46549a39346 0x3dee30d8bd09ef3 0x2f406183b70081) (w 0x381e70387ea9efb 0x1d21dcc2570771 0xa1c20a4075850e 0x364608f8d90882b)) (q (w 0x2a1a713c5531c4d 0x14540bf4a878a36 0x366628c8d9882ff 0x2e7a7bfc69f06cd) (w 0x1a647364b9f8a2e 0x2b0634b8ac09cdb 0x32c2525ccc31495 0x8546a04cb18a96))))) (q (q (q (q (w 0x17262a685c89a83 0x38e275fc89b1d7d 0x15346374e39839a 0x1b3635086cc98df) (w 0x396a28cc519137d 0x71402249bf8d42 0x27e60fd89f8808b 0x30d22eec2170bb9)) (q (w 0x1a8475d4c358d26 0x147e28f86e89cb7 0x27ca374c6bb1b1d 0x7e400a49f38a2a) (w 0x337634f8cdc802b 0x2e7a0a9c51502a5 0x145c7364b9f8d32 0x363e3498ea88a2f))) (q (q (w 0x2ec21b9c51b06e5 0x14747254bb18686 0x2f3e34f8bce8a3b 0x2eaa725c69b157d) (w 0xa542ee4bab8d22 0x145628a8c348bbb 0x27ca237c51b08dd 0x7140a9451b8d26)) (q (w 0x716225842682a7 0x232a01bc377006d 0x9ec6e649f395ba 0x20b4797882884f7) (w 0x39b624e867e986b 0x20a2754c5b91e59 0x249c3a98ebb82ae 0x286c54785a09e5b)))) (q (q (q (w 0x156e2ad86528b43 0x3cbe4b18b6b19d5 0x23227c0c2851a21 0x231a796c9271e5a) (w 0x345a7c1c82702ae 0x292a797c9631e5e 0x70441f459b8b36 0x3d8a0e0c7d30fbe)) (q (w 0x125c48147d39e5e 0x310e1c18c429e5f 0x3d8e2bd857912b9 0x1f42536ca6d1041) (w 0x237a7c2c4bf08aa 0x309c6e34f5f9ebe 0x309e384874d066a 0xe027c3c1510669))) (q (q (w 0x27cc4674cb39966 0x2f4442249f3918e 0x2b727c4c849109a 0x27141b94d3f9a7e) (w 0x3e2e0ab84f1075a 0x6b27c6c15706e5 0x24dc3d7880d0aee 0x253c25f89311e7a)) (q (w 0x80468841ad8fa6 0x3e3e0948a109a23 0x2042124c2490469 0x3dec4064f919866) (w 0xc5c4058811100e 0x22ac7974f938fa6 0x253c3d78ecd1866 0x3e5661989109e5f)))))) (q (q (q (q (q (w 0x2444405834317b1 0x3e441a18e4c9f2f 0x12fc79e87b90c9e 0x6b67c9894f035a) (w 0x6b43008f2f1f29 0x39362508614835b 0xbde257851305ee 0x6b61ad8f330359)) (q (w 0x1ee466e85251865 0x1fec1a1894f0e2e 0x3cf449b88030fea 0x6b60d684bf0976) (w 0x213a4aec8ab12b9 0x3dee422884b1ef6 0x2db427a83470f85 0x257643e895c9f27))) (q (q (w 0x21a445083470e59 0x33ac2c085c313ce 0x17b42a58d170aee 0xd1e29285290bde) (w 0x81c5e8861d0e45 0x24542278451067e 0x3be443e88ab1206 0x3dea2c0cc331c26)) (q (w 0x16062c081d106b6 0x345e0e8835b1091 0x354c329857d1f26 0x21c4452891111fa) (w 0x3b3418a83110b02 0x16064a787af0fa6 0x25723e9c2ff05f9 0x113c2a682750686)))) (q (q (q (w 0xc5418889930bd6 0x1c5c7bf8ef90ca2 0x12ec25b894f0f22 0x253c3c883470ca3) (w 0xd921a3c4bb096e 0x2444424834303a2 0x1c5c2c0835b068e 0x32d46c74347929e)) (q (w 0x193c689458189de 0x32d63008f2e92bb 0x2b742f784511835 0x15dc48f892117a2) (w 0x1f243b8894f0f22 0x3cbe1ad88449aa7 0xc546a9835b109d 0x32d40e88f2f1eda))) (q (q (w 0x5bc6ae4cb5868e 0x244468b8c329aa7 0x1e547974cb5996a 0x1944797c52903a2) (w 0x11245434651996a 0x1c5c32787ac9ef7 0x232c1a1894f0a2a 0x12bc24186511222)) (q (w 0x6b41a38cb5024a 0x27fc22f8436835b 0xf8427384e30952 0x21c39243478126) (w 0x1b6c30e84ed08a2 0x2f445b68e13149a 0x369c18b87d08ca3 0x38e2392c5770e36))))) (q (q (q (q (w 0x201c3f28845062e 0x1b440d447258e4a 0x11240468993196b 0x200c328880c9b4f) (w 0x19463ff87fb0fea 0x38e656e85b90d0d 0x1f444c9807d1969 0xe0265ac4bf1f0a)) (q (w 0x38e27c2c38b13b2 0x2db43c8861909d2 0x38e619d894f17a2 0xc5c40187fb092d) (w 0x19443f94f958e36 0x1c6c7ca83170c02 0x21145d288c68ca3 0x29bc5d287f29f2b))) (q (q (w 0x19467ca8651097e 0x1fcc1a38da70ff9 0x1c9438d8317100a 0xd1c79c471b8202) (w 0x20143f98cb51b4e 0x22d265ac101097e 0x239442283471b4e 0x194465a87250e36)) (q (w 0x10c0d68669025a 0x38e477c43478202 0xd1e09283468e37 0x14b435784511e25) (w 0x1c9625f81030a62 0x7ac0338edd1c85 0x264c3a38ed8996b 0x5844a787cd08da)))) (q (q (q (w 0x12fc53787f3095e 0x113c3924da78e36 0x3dfc38f874b1292 0x21144638317020e) (w 0x22844718931100e 0x19a43288da710d2 0x362c2f741078086 0x35c60498d708ca3)) (q (w 0xc54188854d18a9 0x2b74227891f1242 0x1e444c987711efe 0x253c3e48ef90e2e) (w 0x12dc25d8c558aee 0x24c65a471b8e36 0x1f94274843f116a 0x10845b68e131e9e))) (q (q (w 0x319c76e44219142 0x32d605f8e43007a 0x256404981eb00ce 0x209a6c5c8e5087e) (w 0x3b52210cc250842 0x362c26689330e8e 0x253c4c94c258a46 0x112461288b49b17)) (q (w 0x1084257846d1b16 0x1c6c42288c702c2 0xd1c1ad82dd020e 0x24cc5aa4107835a) (w 0x362a210c4e90a0a 0x11dc7c288b50892 0x1c6c47284af0966 0x41e0d68347020e))))))) (q (q (q (q (q (q (w 0x116c6338ee50701 0x19c0498cb508be 0x11243ca8844868f 0x204c42183471076) (w 0x7441ad8f33131e 0x6b408381bd03b6 0x20c39282da820f 0x1d6c35b8983010e)) (q (w 0x2e944a787cd07e6 0x49450842db82c2 0x125c30e8bd08e4b 0x247c62a854d096e) (w 0x1e443b8845115ba 0x15dc4a787c90f2a 0x3cc0f5814296ab 0xd6c16d884497a3))) (q (q (w 0x238c450886905ba 0x201a16dc8c70192 0x3dfc0c9831703d6 0x1c5c19d893312b2) (w 0x3744a78ef91c26 0x24c2210c42109c2 0x1cd416d84210e4a 0xb6e08381ad0e36)) (q (w 0x32210c35b0e55 0x319c76e8193069e 0x1c6e079803b007a 0x210c409811717a2) (w 0x10841ad8f33131e 0x15dc0de896305fe 0xd6c42287950a52 0x41c16d81db03a2)))) (q (q (q (w 0x37c59b4107835a 0xf4633868685b7 0x30c05f8e4304fa 0x1e5456e843f0b72) (w 0x22d2210c94f0f22 0x362c21f8449163e 0x6b4083866916aa 0x2e8c12480c08a53)) (q (w 0x2d5416d87348493 0x14a40d681070cd2 0x37c09287f68a53 0x3e2430c84208d0f) (w 0x263c0bb88451086 0x7440de835b1e66 0x16402981ad0a52 0x5bc4094421820e))) (q (q (w 0x7440ed842106b6 0x108608385291e5e 0x133c266849117ed 0x204c0b6883c9263) (w 0x98413189310e56 0x113c22887471b86 0x1f341af85270892 0x21047c48f6d0f2a)) (q (w 0x3cbc210835b108a 0x14a40e881db029e 0xcfc7b84107820e 0xcdc210c2bd019e) (w 0x22944828f2717ca 0x58434686b911d6 0xd1e0f583468a53 0x2524706893712f6))))) (q (q (q (q (w 0x1fa42948d71087e 0x3cec5d2851d1172 0x1d6c02188ed1196 0x24c63e686b7129e) (w 0x234149855d0855 0x241479388b90b52 0x25661de83e507c2 0x14144bdcf111055)) (q (w 0x2124498895909c6 0x1d044fe8af106b6 0x6b43e6868d174e 0xe020d6c10711fa) (w 0x16dc22f85431922 0x1fa42948d71127e 0x3cec28e81011172 0x232c1ad88490db6))) (q (q (w 0x1840a7804311da 0x1f3435b805f00b2 0x5bc4bd493191fa 0x6b608381ad1262) (w 0x167c39b8c5309a5 0x21c04183f30a52 0x2e944c281610202 0x232c1ad88491e76)) (q (w 0x1d1c35b80c910e2 0x28bc5b645298f9a 0x1cdc39289368e6f 0x1d6416d87590a52) (w 0x345c08388fd035a 0x3d543f94107820e 0x29ba0d6c101024a 0x40409287f31272)))) (q (q (q (w 0x40436d8d0c8a53 0x1cde23c86148e4b 0x204a498c1eb031d 0x30544acc1db03a2) (w 0xb2416581bd06b6 0x74441d42cb856e 0x28be28284e092f7 0x1caa59bc1d11089)) (q (w 0xcfc5444bf783a2 0xc5c5ec8deb12c6 0xd9a612c94f0e2e 0x1c5c22987c31d9e) (w 0xf405f4453929e 0x245a62ac1eb18a7 0x15e47774cb59866 0x17bc4aa84930af6))) (q (q (w 0x1e443ad84550a22 0x5c47154511929e 0xd1c40781030626 0x260c0468087117a) (w 0x22a443c884d1276 0xcfc02188f511e6 0x1fb41ad88cf067a 0x22a443c88cf0a22)) (q (w 0x27f43e686b711e6 0x3be419e833f0d1a 0x1c5c7bf8f11105e 0x27ba1a3c90f129e) (w 0x3bc448e85a90aba 0xf841f288bd1212 0xd1c28284e3077a 0x3c443a08af1105e)))))) (q (q (q (q (q (w 0x32d448787cd174e 0x38b21a3c1071202 0x81c146857b04c6 0x20c73c81710f16) (w 0x21340b0898307e6 0x23cc454887906b6 0x253c3c88c330192 0x1a344fe87cd0d6e)) (q (w 0x144677c833d067e 0x14444678505141d 0x3c44619882f122e 0x240448783470ed2) (w 0xcf47b14347820e 0x29441b285ef067e 0x144636887170dae 0x15763e687471add))) (q (q (w 0x21322bcc6db0202 0x233c2bc855d025a 0x1e2e0838347029e 0x3bc477c842117c9) (w 0x1ae45d288f31152 0x16dc210c9090d1a 0x18402189010a86 0x5a4426890f00be)) (q (w 0x233c3c584f1105e 0x2402507c107068e 0x213448780430842 0xd1c278882f02d2) (w 0x108608388cf0f16 0x144423c8c071275 0x248c2e9843f0702 0x22a443c85b5163e)))) (q (q (q (w 0x16403088f511e6 0x144474c4c0780be 0x21e460388bd0892 0x213446788f31152) (w 0x245c0b48a0f0842 0x13c427684ef105e 0x2404467878b09d6 0x1086083890f068e)) (q (w 0x20bc1a08ef9121d 0xd1c083842102de 0x108416d87688843 0x21321a3c347020e) (w 0x41c1a381d106b6 0x122c1bb8cd8820f 0x10860318d60868f 0x194c18a857d1f25))) (q (q (w 0x1f244a1861b16d6 0x9d42638dc28a23 0x14dc59185a918de 0x21f44818311062a) (w 0x3d9448a8c231e2a 0x13b43da8ba715e2 0x5843f9457d96da 0x4b40928b690e4a)) (q (w 0x122a329c94f0e2e 0x2c8c25785b91cda 0x1e2e0048847146a 0xddc1de84390739) (w 0x12cc236848b09a6 0x5844c18077095e 0x24329835b0f16 0x2bc43e687470d6e))))) (q (q (q (q (w 0x10fc5b684e9174e 0x41c2f3857d1c26 0x4040968f948f17 0xcec61d848a941f) (w 0x21140b08337095e 0x23ec1318a0f06b6 0x13a42be878b0012 0x1ae408385e716da)) (q (w 0x4b4294478b8d1a 0x299c03e8f288a53 0x11847068e0309de 0x205e40b8b6b887e) (w 0xe7440b8edf0d05 0xd6c1bb837f06f6 0x12cc245849d0936 0x1e2c25f8529095e))) (q (q (w 0x41c00487cd0d6e 0xd1e1a384ae8f17 0x384c21f8d630ca6 0x358a329c5430012) (w 0x126c1ad8ad116d6 0x12bc1a3848b093a 0x1adc32984bf0a52 0x150c00481070f9a)) (q (w 0x30943f946538f16 0x283c5d288331072 0x13b42758101024a 0xc541b3478b96da) (w 0x13ac2768452941f 0x23dc43e88ab0fde 0x114e3da8b6d1c26 0x7ee0fc81fb176d)))) (q (q (q (w 0x2dae4858be5109d 0x2edc19d84c715f5 0x2bee2748263124e 0x1cb43e18ec506cd) (w 0x253c38b8b730786 0x2bee1508afa8787 0xbf24cbc9970701 0x19c03b89990492)) (q (w 0x20c42298f290542 0x1f3435b854116d6 0x13c43da868d0d72 0x2666709843f16da) (w 0xa5c17e8afb1e3d 0x176c5d1800b049a 0x265c15385f70bfa 0x10fc4cc8ca513ea))) (q (q (w 0x2db4709878b09d2 0x1f3435b8541020e 0xf0a4cccba715e2 0xdac0b088411066) (w 0xf0e2778b730aba 0x3ca45d280cf0341 0x21f44558b6b109e 0x1ae43e686b711ee)) (q (w 0x58442341a18d1a 0x2bee27783c30aba 0x20ec5b5c243132d 0x2dc421f81611086) (w 0x2a603c9550aba 0x17f479085db052e 0x265c15382431916 0x148c4fa8a871342))))))))) (q (q (q (q (q (q (q (q (w 0x1d0435b8c0709d2 0x301e25983830f9a 0x7ac4c18077017d 0x26844cb8067007a) (w 0x20a44048f1f108e 0x6846528c0711d2 0x12cc236817f15f6 0x12dc25d8529095e)) (q (w 0xd6c3b98999097e 0x15043e686b70e8e 0xd9a57dc1070ca6 0x13bc4aa85c70c9e) (w 0x12dc4a787b90e2e 0xdac1ad88410976 0x1574236816116e6 0x1f3435b8529095e))) (q (q (w 0x13bc083859f0bce 0x30ee57d87b5097e 0x213c6b88e99117d 0x10fc3e686b708a6) (w 0x22fa65ac35b1c26 0x213c74c8f411ae2 0x12cc23c89a106b6 0x32d425f8529095e)) (q (w 0x41c47c87cd0d6e 0x30ee61d865315f6 0x10fc5688b851355 0x2db4709894309d2) (w 0x268421049438f92 0xf8c2d785b50aa2 0x12cc23c8c8b073a 0x1adc25f8529095e)))) (q (q (q (w 0x30ec2e687cd1286 0x194e3298afb020e 0x2bee64589a1132d 0x210c3f98c05132d) (w 0x2da44c18271170b 0x90c21c8077013e 0xbf417f83669877 0x265c15385fd1746)) (q (w 0xd1c25780e908f6 0x33941f6878b1876 0x13a421f835b13ea 0x179c2be852d0a62) (w 0x253c3ad8717020e 0x2e8e32987cd0d6e 0x212c4238a8d0b41 0x684277855d02c2))) (q (q (w 0x2e1439545a1974e 0x25542ae843f02c2 0x1d5c754867e970b 0xe0423d849d0f1e) (w 0x2e1427489f519ca 0x29aa61dcba715e2 0x30d40a2814903d6 0x16e42ed85fd01ba)) (q (w 0xa9c1d9848b1e6a 0xddc66f8d5f1916 0x339454a4c358966 0x30ec27488e50e6a) (w 0xd6c2d08c35170a 0x14a4257846d02fe 0x2e8c25f84b70976 0x2e9c35b874715e2))))) (q (q (q (q (w 0x168632981070f9a 0x2162472c2b31385 0x2fba4e1c72b1d32 0x270a54ac9d1090e) (w 0x265c12184af090e 0x1dcc3c58a9513ea 0x1ed4274843f06b6 0x194c083852d0a62)) (q (w 0x253c3ad85a10a82 0x21fa3c5c7cd0d6e 0x2ab41e18243132e 0x270c104820b08da) (w 0x1dcc0bc878f041a 0xd6c2948b21095e 0x1e2c25f84b70976 0x194c08387cd0d6e))) (q (q (w 0x35020bcc5a10a82 0xf0e64e8ac504f2 0x3cc22981eb028d 0x308c61282ff1022) (w 0x240c43e88ab0252 0x13ac2768a5313a2 0x16022d0cb6d0f6a 0x213a2c0c61b0686)) (q (w 0xef45b984d302c2 0x12bc236835b0366 0x1f3435b87470a52 0x168425f85430786) (w 0x5e432985430786 0x2b1462545a1820e 0x814100820d0406 0x5e42d08b210f17)))) (q (q (q (w 0x2caa0bcc653020e 0x10d41ba837d080e 0x16044e845a1981a 0x11644cb45818eae) (w 0x10fc63f465386f6 0x23145b6895709d2 0x2bc413185a50b72 0xf0c4648537174e)) (q (w 0x41c2a18c3311a2 0xf324e1c8cd118e 0x281c1a387310832 0x12fc25b84bb0a52) (w 0x1adc42e80431386 0x16a42d283f70f9a 0x98c29b8ba715e2 0x30cc46883c31192))) (q (q (w 0x226c46188c7119a 0x19fa4e1c1070a86 0x2db42748aeb0c86 0x301457d4a958252) (w 0x4a454a8a6f0966 0x14dc2d285b91386 0x23441e188c904c6 0x41c5d38af11866)) (q (w 0x23342a188c7118a 0x2b3a54ac1791387 0x1f0a567c94f0e2e 0x90c4568afb9d46) (w 0x4941ad8997107a 0x328456783170ffe 0x30cc46889430a82 0x2db44ab84e9087e)))))) (q (q (q (q (q (w 0x2344c64943918a 0xe2c4d588ad1192 0xd6c4cb883d054e 0x11e44d08c3311a2) (w 0x12fc29484af0966 0x1a3435b89fd1286 0x250e08388c50f9a 0x32720bcc179152a)) (q (w 0x1d5a5c2cac504f2 0x1cd40fa87150a22 0xe0c6474ba38e52 0x32e33e80ca986b) (w 0x254454d866f109d 0x1c5c5b6831717b2 0x4040928f91129e 0x303c2a982408cdf))) (q (q (w 0xf8423b835b0cde 0x10fc083817907b6 0x2e8c4e8424192ae 0x138c12084850cdf) (w 0x5e45b684e909c2 0x12141f2866e8483 0x2db2337c4e109c6 0x5e4120866f09d2)) (q (w 0x25741a186748483 0x12cc3258d6c8cdf 0x204429b81251a3e 0x19bc48189151216) (w 0x139c271846d09d2 0x1dc44a787b90e2e 0x2be4485464b8f92 0x30cc48189151eca)))) (q (q (q (w 0x2e9c578864b077a 0xf943fb464b897e 0x12fc25784e7024a 0x2574338466f9f1e) (w 0x31c24aec7b90e2e 0x10fc4ae881118aa 0x144c15f838112aa 0x1542aa85b909d2)) (q (w 0x16dc2d784e3157a 0x253c3aa84bf0366 0x2a6e61989d092bb 0x11dc54d83e512b9) (w 0x9047c7864b0cde 0x90608381790a86 0x201c4068b3f1011 0x257652482348c97))) (q (q (w 0x3a415b82cd1be5 0x192c092895d05fa 0x138456782ff062e 0x2db44ab84e9087e) (w 0x2bc43e48a6502f2 0x9042a183c3174e 0x14140d64b3f820e 0x2e8e25f84e1095e)) (q (w 0x1a0c0a482d90c85 0xd941b3833b05fe 0xe0409284b30766 0x192e67289f50c96) (w 0xbfc3278c3905f9 0x25741b283671456 0x14144aa81ad087e 0x11b423b864b09d2))))) (q (q (q (q (w 0x2cfc25f835b1746 0x1c5c35b8a6515e2 0x253c3e687c9174e 0x9042a181070786) (w 0x5e45ad824182f2 0x150427f8bee8c97 0x12bc337812d035a 0x1f3425f86b70906)) (q (w 0x13a40bc824116da 0x4b45d141ad8c96 0x2db435b8483095e 0x6b432584e90f9a) (w 0x27420d6c1790482 0x12ba120c85d0f6a 0x2342325c4bf0a52 0x226c46388cd0a22))) (q (q (w 0x253c3d7857d1d9a 0xd1c1ad88168a23 0x14a41bb837f06f6 0x192c073848b1386) (w 0x1f3435b8511097e 0x53c08385e703f6 0x160442e4511835a 0x3d945d488288afb)) (q (w 0x16065148dc304c6 0x1602337c14f02de 0x53c3378a9b02da 0x3d945148dc28cdf) (w 0x205e0b7814f1866 0xd0c4e1c2ff137d 0x7fc4e8872b05fa 0x205c1ad86870406)))) (q (q (q (w 0x144433784bf1f1e 0x2adc0d64511835a 0xbf2337c5110a86 0x10fc61182ff12ba) (w 0x41c06f80e512ae 0x3960d6866f0afa 0x12bc073835b02f9 0x19bc07284bf0d0e)) (q (w 0x28a43e140e5835a 0x150c55b8a9b02da 0x3960d6851101ca 0x2b3c5b487250fa5) (w 0x2c7c1ad820303fe 0x14464a78717029e 0x15f63928317159d 0xbfc19d854505f9))) (q (q (w 0x257456787c30a8b 0x14445bc814f0afa 0xd4a288cce506b6 0x3e3c288457d859e) (w 0x2db44ab84e9087e 0x41c0728a95035a 0x1f0c2a283668a23 0x11dc4fa89a112ba)) (q (w 0x12bc259871709ae 0x12fc1ad8725129e 0x41c0d6814f0a22 0x3941e180e5152a) (w 0xbf2072c1070a86 0x92405f81990282 0x1c9419d82a103d6 0xcdc5db84531022))))))) (q (q (q (q (q (q (w 0x13a42758169184a 0x16448188ab1eca 0x160435c843f00a6 0xfcc12087b516da) (w 0x53c0fd868d12ae 0xd6c4cc817c8283 0x6b44a181411942 0x3c7a0a0c54101ca)) (q (w 0x301c79a83b31956 0x27d44d08b1f132e 0x14c02c81a1194a 0x13bc1ad817702fa) (w 0x11e42ae84b309d2 0x25c4325852908da 0x6b40a781070d1a 0x12fc07289430a82))) (q (q (w 0x21840a084bb096e 0x5062a080e5035a 0x29b20d0c4e909b9 0x12bc0928b6d1e22) (w 0x1840b784dd09d2 0x2184241898b0406 0x6b407285410282 0x120c17b84dc8283)) (q (w 0x5bc2da85cd0b9e 0x6b43c5806100be 0x5e40728141020e 0x1f42072c1ad05b6) (w 0x14520a0c1e303c2 0x212c4278a8d0686 0x2caa0bcc1d1107a 0xf1441d824308c2)))) (q (q (q (w 0x2c8c13185b90b52 0x20f44218a35108e 0xf0c0e88ba715e2 0x263c59b812502f2) (w 0x394083835b1e66 0x13bc6b741798a86 0x7ee2308d70835b 0x90613185c11d0d)) (q (w 0x8a41c38f010b5d 0x145c26583bf077a 0x7ec257883b08da 0x188c2dc8241108e) (w 0x145433b81630c4a 0x299c4278343035a 0x1dc44a787b90eb6 0x286c34689fd0f92))) (q (q (w 0x210441e8043174e 0x2daa0d6c8331072 0x18642ad424188c2 0x1494293867f084a) (w 0x2dc42d485b909d2 0x20ec23683c515da 0x211c1318241095e 0x2e9c578894f0f5e)) (q (w 0x210c41e87cb0e7e 0x265c15389aa8483 0x90c4cd8df68487 0x210c0d680a50482) (w 0x41c5fb812503a2 0x2cdc4ac898f1e66 0x2b2a124c0e506b6 0x256412482b3022e))))) (q (q (q (q (w 0x5e4072835b1e66 0x2944d682408493 0x17c09281d1035a 0x3ccc0838bf70c6e) (w 0x39459b8959131e 0x5e4124835b05b6 0x6b60ed876482f3 0xbf42fe831915bd)) (q (w 0x34cc4d0823514f2 0x74442181250966 0x2fdc0338ee70596 0x25644c781bd020e) (w 0x3940bc835b1e66 0x2fba11ac1791f1e 0x139c28283e50a82 0x19c773848309c2))) (q (q (w 0x25644c78f33037a 0xacc08b8cd28483 0x8d41208bf70912 0x5e41ad89591e66) (w 0x5b45fb411781ca 0xd6c4ac811702de 0x142a072c0e502f2 0x744421411796be)) (q (w 0x245c1e18ef082f3 0x2be211acb51051e 0x10e44848ef1077a 0x1fb445e83c308c2) (w 0x147474c891700ee 0x1adc5788c33130a 0x41c46787cd174e 0x24041ad884d03a2)))) (q (q (q (w 0x90607289130a86 0x8d2124c4611ca9 0xa940b8423580fa 0x92457d88bc8597) (w 0x1c5c4fe82350fda 0x744083894f0d1a 0x150c3b4835b109a 0x1eca120c24101ca)) (q (w 0xef45f284d30542 0x7ec21c85411212 0x1dc3f688bd08c2 0x5844c2851d1d32) (w 0x1a3435b87470d72 0x21340e881070f9a 0x1da4467824106b6 0xd0c28d42f781ca))) (q (q (w 0x3b4c3e143bf9392 0xf8415f8077034e 0x27f43e686b711ea 0x4045ae44538d1a) (w 0x1adc22988bd1d6a 0x90417b81d10f9a 0x3943b4835b109a 0x10e432983ec8483)) (q (w 0x22f41e18b0f08c2 0x3a643f6891700ee 0x27f411a8c33130a 0x253c34686b70e2e) (w 0x23d408388cf0f9a 0x241ad884d03a2 0x8d607285430482 0x90217bc1011421)))))) (q (q (q (q (q (w 0x90459082351f1e 0x9060948b5c846b 0x114e1ef876f16c5 0x241a26bc12f1b95) (w 0x85c795451184c6 0x18cc39b45278aa2 0x151602e843a8a53 0x5122adc3db09b9)) (q (w 0x32b42b1455d893e 0x154c2aa85f68b03 0x188e1d8839c8b83 0x365439982050e1d) (w 0x10ec02e866f872a 0x156e2ad8b788d0f 0xe44399c68b0ae1 0x2de41f284dc8e6f))) (q (q (w 0x1ece1da87328ecb 0x8ca26dc22709b5 0x15c41dd8a490046 0x1c4c5a340238b12) (w 0x1f4611389948e27 0x11f61bd847d16f1 0x23f23e9c09b0375 0x35ea40bc8910fa2)) (q (w 0x82c6884861824e 0x5cc66048f5840a 0x25763c289189287 0x20624ccc39719dd) (w 0x12aa4d6c88f14c2 0x1ad41b04a35875e 0x2ee429f87d68d6b 0x98412e89f89493)))) (q (q (q (w 0x2a3606e80fc94f3 0x3fa54ac49b18c9 0x2a6e0a2814b05a2 0x2342565c5cd17f9) (w 0x2be648588bf06e6 0x232257dc40507cd 0x9c2594b0f9ef2 0x3a6445b402b8056)) (q (w 0x1a444874b3f9192 0x2dc4423468f8d1e 0x13325adc83d1076 0x1d3c5b5c02102c2) (w 0x391446f4ba39272 0x29bc5834ba9910e 0xe72583c8c10ffe 0x77c5b64bd98056))) (q (q (w 0x22bc3ed87fd1e72 0x98c4f74c078042 0x303e01088b71bc2 0x840de83590a5d) (w 0xd640f1852e984b 0x15e261cc02111c2 0x71c41f4c3b82c2 0x22ba0e3cf451002)) (q (w 0x74446c497b92f6 0x22bc0f187da98ab 0xd0c2268a9698ff 0x1fa2655c8db11b2) (w 0x32b61a181e3162e 0x1f9a65ac1e30fb9 0x33c37c4cc183c6 0x334e0e8883c8df3))))) (q (q (q (q (w 0x271a66ccc55108d 0x337e01083c51c2a 0x2062688c1c90fe1 0x8441787f117ea) (w 0xdcc1978b1697eb 0x1e043a387b90b4e 0x1a4471487cd129e 0x202268bc0210b76)) (q (w 0xd0c5874d5f83c2 0x35860108b6c961f 0x35b64658e831091 0x2d826b7cbaf1b8d) (w 0x55c5b0c0211d8e 0x337e1318cde9b17 0x32e26cac34316c1 0x846194cb98aa2))) (q (q (w 0x391c048820a9b4f 0x17ec2088a811c0a 0xdd41bb850a9503 0x159c35e8ef29be7) (w 0xa5c14a8c0f1baa 0xd6c45985e31502 0x102c08f84b310c2 0x1ff4632849b0a16)) (q (w 0x369c0de8c7f03c2 0x22bc1ac8df30a1e 0x16a460e84ca8bc7 0x1c241e282631612) (w 0x1af60108a590e9a 0x6d415a82c91829 0x2d7c2578615040a 0x381424d84a30942)))) (q (q (q (w 0x330c540840b0a16 0xd6c4308df30a1e 0x261c0f18a0494b3 0x19d417f86190cc2) (w 0x261e38b87b906c2 0x261a540ccc111b1 0xd642748a810d7a 0x47c77946bd8686)) (q (w 0x18643308dd71a4e 0x1ee41b0867505fe 0xa544c3c94f0e2e 0x1af452c8b5f852e) (w 0xd6428784e906b6 0x369c0de83430bc6 0xd0c5af45e38042 0x32d41ad8a590042))) (q (q (w 0x369c0de85e31182 0x178e1ac850f09d2 0x112c0408a850a5d 0x11b45b846bd8042) (w 0x20040ee87de94b3 0x9dc76541418282 0x10442da85fb0bee 0x37cc24d8b330a16)) (q (w 0x21845244a858b82 0x3a2414b89869493 0x10442028a850bf6 0x292424d850b0816) (w 0x37cc28784e906b6 0x6f41a185e306b2 0x38722f1c0211b4e 0x3194408498784b6)))))))) (q (q (q (q (q (q (q (w 0x225c5b8876d08da 0x2384274890b06b6 0x178c45f835911a2 0x261c4814a858042) (w 0x142c2088cc90b6a 0x225c524849b1666 0x23e46f98a8506b6 0x178e01083590bc6)) (q (w 0x23846388c390fdd 0x31c474887ee91f3 0x2daa4c3c021117e 0x2a162368a49975e) (w 0x2d825afc74f06e5 0x280466d4c0f82c2 0x845d38b6d137e 0x30761318e62982b))) (q (q (w 0x8411386f30525 0x49452c84ae8de7 0x20fc4238f3306ba 0x369c4bd835909d2) (w 0x98c4e34a598bc6 0x13a462a8161078a 0x369c4bd8a590042 0x230252cc3430bc6)) (q (w 0x369c52c8c3999a6 0x104408b4a598bc6 0x189a08bccc90a7e 0x125422084451832) (w 0x1ed44aa87211402 0x843468ba70a2a 0x164c2e889dc98ab 0xd82638c5fd0bf6)))) (q (q (q (w 0x2cac21f852b0c9e 0x28043a586770b72 0x2e9c3e685150e42 0xd0c274884d0d1a) (w 0xd72295c0211086 0x31c2660cadf1a4a 0x126c692850b0816 0x14ac6608bb906ba)) (q (w 0x45c1ac8df3107e 0x178c6d3898f14b2 0xd642748343181e 0x296620e8b528a57) (w 0x28045f4c2ff17d1 0x26fe0108ba7137e 0x303e14b82951e6d 0x233a4a9c40b12a5))) (q (q (w 0x334c1a18c15137e 0x13a429588c1107a 0x15e2295c3590bc6 0x2caa4dfc1610042) (w 0x254a60ac40b0822 0x3ca24a9c4051d12 0x25544b88a1b14b2 0x213c468868d174e)) (q (w 0x164c5e64a598042 0xd640e88a58979b 0x213c45f88e109d2 0x3c1a295c52b0bc6) (w 0xf1468b45e38686 0x31c6415882914b3 0x2c3a659ca3f1965 0x32b454047bb8f76))))) (q (q (q (q (w 0x28046558a0312aa 0x3cc2587c021174e 0x16ec23688db18ca 0x145c66e4cab96e2) (w 0x236443689051212 0x32b634786770a9a 0x21244878c651f2d 0x2dc42dd846d11b6)) (q (w 0x3b0c1a18677195a 0x28043a581610bc6 0x2e9c3e68d950e42 0x13a4010868f0d1a) (w 0x14ac34784e90f76 0xd146c547bb8042 0x2d6e5b58b5a995b 0x6ea52cca591ad9))) (q (q (w 0x7945ecc4b317b2 0x236c4248f97023e 0x21ae42b886a9983 0x21a466dc5171835) (w 0x8ac5164d1791ae 0x145c1c28f17110e 0x15dc4908c1b040e 0x132c1b5886b1a2e)) (q (w 0x5941ad8bb908da 0x170c2e286250a9a 0x20cc66d41658042 0x59441d883f1072) (w 0x5846608cd702c2 0x2d8433b8675029e 0x280450d868d0e42 0x1dc43e6874b174e)))) (q (q (q (w 0x1a3c1a180210f92 0x145e08f8bd882cb 0x7840a7884d101e 0x30cc5b083bf037a) (w 0x237c0108343174e 0x143c6f9811702ca 0x167c295868f09d2 0xe1465341658f76)) (q (w 0x332410388c70dd6 0x111c2dc85c50c4a 0x337433b867506e2 0x1c84500874119ae) (w 0x13a43468ba70f9a 0x216c461889b0b3e 0x1a3c0108343115a 0x14ac3dd88cf1196))) (q (q (w 0x32ac62a416582ca 0x19dc30088db120a 0xdc60108ba71402 0x6ec1dfc0910f1d) (w 0x784404811f1996 0xdc42dd88d91866 0xd0c33b886103ce 0xdc60108ba71402)) (q (w 0x2c3c1b88a59108d 0x28042f18ec318e2 0x32b40a781611436 0x14ac2748d95174e) (w 0x45c01081650c92 0x23a46f98b4686e3 0x1864308846d16e2 0x15042f183430cea)))))) (q (q (q (q (q (w 0x2e9c50084e902ca 0x111e010852b06e2 0xdf45a3860d1879 0x126c265850b077a) (w 0x286c2748bb908da 0xdc46f98447174e 0x596010852b02ca 0x1921b8c0e110a9)) (q (w 0x38ec5a340a38146 0x59634a8164888f 0x1b4c28dc9c90a35 0x102c2098dfa8b87) (w 0x19742b386108b8b 0x189652e88488bc7 0x23222f1c5e30955 0x230408b8449152e))) (q (q (w 0x14ac46588ad09d2 0x2552347c1650686 0x1bae01088cb0d22 0xe743ddc02b17cd) (w 0x32d4558811f0966 0x104c37581bd19a6 0x2ee424d850b0816 0x11246f9868f09d2)) (q (w 0x59446588ad1182 0x2f4c5a941658a56 0x225a347c02103a2 0x1c841ad8367060e) (w 0x79461288110ece 0xf14347884f037a 0x238445f84491216 0x3172375c8d10d3e)))) (q (q (q (w 0x47c408486b8042 0xeb404881e10376 0x1bac435875b11f2 0x218467689d102d2) (w 0x242c1e2868f109e 0x143c47081170892 0x1a7c46888bf09d2 0x45e29581651222)) (q (w 0x1334408814f0a2d 0x255450d81bd03c2 0x143e01084e9174e 0x11b42878bd5109d) (w 0x37cc4708bb90892 0x1a7c45f88d109d2 0x45c29581651222 0x70c68841178042))) (q (q (w 0x11d623a884682cb 0x232a287c35b110d 0x14ae45685178892 0x1a3e4608e99107d) (w 0x74c18b82631545 0x20743fe88b70682 0x20a2375c8bd1d92 0x21ae0108b711b8e)) (q (w 0x2184257812d0fad 0x2e9c50d886a91f3 0x1a2c011486b8042 0x1a2e2c483910ae2) (w 0x29664568ba31075 0x20743fe83171891 0x3dca52ec021117a 0x11b442384af0202))))) (q (q (q (q (w 0x286c70a886b06e6 0x843e686b7174e 0x26061c98980952f 0x11b4388874702fd) (w 0xd041318c65066e 0x3b2440e88b70dd6 0x1bae51288af115a 0x2fd2388c021129d)) (q (w 0x375c1b0834114da 0x3c444604a6d944a 0x3194236886b103e 0x10442fb857514da) (w 0x289438887170816 0x2062536c02109d2 0x375c7968bbd0682 0x12bc63282a10202))) (q (q (w 0x29b4286849b0a52 0x1bac0108a2506b6 0x323c2328c068dd7 0x22cc63383910d16) (w 0x2e844044a6d89d2 0x2dc43a588d91212 0x2db2551c0210f9a 0x2c3e01088c114de)) (q (w 0x33d25a3ca251546 0x2d862a882130aa6 0x323c2328141168d 0x2d8463383910d16) (w 0x32cc1ad846d14da 0x141c2848a2509d2 0x2ea536c1170dd6 0x79408f81bb00ee)))) (q (q (q (w 0x3ce458087fc8177 0x13340a780bb1603 0x2e9c3468a1b13fa 0x289427488af115a) (w 0x13a455140bb8042 0x2d1e6af88d89547 0x13a45838aa316e2 0xefc3f34aa3944a)) (q (w 0x53c22583930376 0x2364266852f18ce 0x2dc450d874b11d2 0x842748ba70f9a) (w 0x233c722888496c3 0x845128b611743 0x6ec1c983be97a7 0x23a40a78c671502))) (q (q (w 0x842748b71099a 0x22141318e1c877f 0x2f4c1df88c9118e 0x12cc1ad8ba71436) (w 0x2ec55181e5023e 0x29b42a088f908da 0x218451281170dd6 0x3c4440e40bb8042)) (q (w 0x2082375c021115e 0x1d2c7a188d91f1a 0x845d387cd1436 0xd044e34a6d944a) (w 0x20846f8826302ae 0x21aa4e3c02111b2 0x28945368c6508da 0x11243664a6d8dd6))))))) (q (q (q (q (w 0x29b440f88c11196 0x2082366c0210dd6 0x55c1c1882b123a 0x1d0423683730956) (w 0x2e9c3e6886b1436 0x2d1a1b9c021078a 0x21ac1b9846d18ca 0x207c0ed88c086e7)) (q (w 0x289437586cd06e6 0x22b40bf881c86e7 0x13a41b946cd915e 0x323c58043738176) (w 0x22bc4598c670722 0x2d1a375c02109d2 0x319c1d68391191e 0x1d2c47488d9120a))) (q (q (w 0x8427487cd16e2 0x141c659846d144a 0x2c3a375c6eb0a12 0x319c1c88c8f1562) (w 0x13a437588c51182 0x45c1b980bb144a 0x22e45aa88bc8dd7 0x24442c486b8042)) (q (w 0x47c64781bb0726 0x6f463f81e10ffa 0x286c266814f10d6 0x22cc45a8c67174e) (w 0x289433484e9115e 0x286c1df486b8042 0x12cc0108ba716c2 0x21ac55181e5023e)))) (q (q (w 0x2ec4308a25022e 0x150447c846d06e6 0x24405f43bf8dd6 0x1aa442e8cb50316) (w 0x266c1d9839312aa 0x323c22481e5023e 0x23044658b0718ce 0xdcc1df88c5115a)) (w 0x45c27488610176 0x5dc021144a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,3033037474736217297268485768767508926985019406),(15,515043509127709532471063355532),(16,95),(17,8892371089404626256054),(20,941365585442832528),(21,1171591),(26,1139531115805253786),(27,117112015798416),(34,309515236545801049819280826397),(57,1139531115805270173),(58,130302598029450),(61,134706416558269),(78,1040455772629549190),(81,510092353212071850506194092171),(82,1139544310682984601),(84,1085497268139139241),(92,71334740848004539675189385),(93,74962366987690655144853663),(101,76473450448211049077776560),(107,576493740471091226),(108,64079857652130375701569672),(109,8117414157133615882380),(114,614087779472288341232139903070),(118,69289822828910869462437631636137025562),(119,9335174030106943537182),(120,1139544862318485692),(125,29058482190),(130,15369625702),(131,614090803521052000414520320094),(133,29922832695026112912244742),(137,14462490561363849658374),(139,1135040711592984782),(142,716156463526002742),(160,10201727009),(169,2596433185703174020308356240236573),(170,13651113095330943262770),(178,85772107784223),(184,255045873673483131460744527882),(186,914317596245057682),(187,119857371906203),(188,125904685375521),(191,1558298803491717149),(192,921139219441970303187357696050),(208,120410617757789),(214,5756041752418271895585),(216,1657454969027035249),(217,129207784521866),(219,9335151499467107565724),(223,10551960978765486727193),(224,86871888756769),(226,100948885029553636389298190),(227,86871620321313),(234,4722875446807511744526),(236,564555065922452715531917860897),(250,80273610948643),(253,1085496716705276043),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,194621209362531),(278,6125540270295956658545212006924322),(280,1044962120432017543),(281,100066833784966),(282,614087779472378416523691958366),(283,126456052375686),(286,16616688727486171559200521059907477510),(288,133605361115283),(289,5132063720829809803324328655847574),(290,100067437764751),(292,1085487920612253835),(298,16712106153),(300,70124486732194071539032209),(308,11544125578),(309,15704883371),(311,16616688737389691836617105506075492358),(312,932325396946477086),(317,1067478468093370536),(321,623988277693590458920372224148),(334,16107577488),(335,14832803990),(337,1878064273109434418),(339,15638012054),(342,11289920813158069854226),(346,100067639189650),(347,133052988022930),(351,8412701699742960402574),(357,2332732150293615577381795015049226),(365,1269907),(374,1040418382992457758),(379,14698045463),(385,126456051793959),(389,1085481323139809415),(419,73148498570856949995421830),(421,1135039057962598461),(422,1121528813870399654),(427,16912982172),(428,2064513),(440,12416606359),(452,1468216364308684806),(455,8634058074443668545626),(460,136903225057464),(467,1089970077414260850),(470,12987016787981905813536),(476,128103306305670),(481,9335169527061703123170),(483,127007620407462),(486,12175256455500821782538),(487,12175328513094859710474),(488,12175328519691929477130),(501,8634062630277010899082),(505,38689205319406831163146266),(508,12322848430735546228806),(510,1666466566462398514),(522,138554573168781),(528,114363102224523),(536,1040455772226896006),(537,1121528814205796553),(547,1121530463741853896),(550,927820695659610193),(553,71032804604059206840533146),(561,1085492868750647441),(565,131955691233424),(567,57491443542417847953778846112267059206),(569,1522266157712302098),(570,7018293126557901801699310532419614),(574,8966171583096624423118),(575,10268827783),(583,4722722300228375150609),(587,1427416492866838577283415079489927483971092512),(588,1139547611231649980),(608,297135835857880420980431011864),(616,1121530463943147702),(619,13893034119),(621,3800470670434315460630),(626,990912328102002771),(634,123315045737123898500644930),(635,9298240006267967209515),(637,2515266406971510306941989988876316),(647,10671095862),(648,133056611369003),(650,563013731606028348),(651,8855418993431705952335),(652,316941969902744220258676195350),(653,126039482375448200147861535),(654,1288079523354763281),(655,576504185160458262),(656,1139547611231699126),(659,1925349),(660,139104530112690),(661,8855419053355559501905),(665,12212194965348715659298),(668,194620672491619),(669,194621209395299),(670,16242262243),(672,15705358563),(673,16242229475),(674,936862535571259531),(685,8634067138824709456011),(686,7859263322892843270280),(693,124807925784691),(700,38689094629935186631188506),(702,103916265373852),(703,8892357580805170086086),(704,1612371136950886438),(705,13282196222757367775272),(706,891425031574052344718489354278),(714,136902688047273),(715,1117024664621465768),(716,1080992019110232232),(717,623996742093032377854448730280),(718,1117024664621220008),(720,614091105900292572028834799814),(736,16175112400),(737,86749393237972751969910815),(738,70428083376767420421308561),(739,4237315833064222388369022851401518292576829506),(740,307042076882487431396084695084),(741,13429788193594314162220),(747,1058470171004977307),(750,1121528812594897041),(752,9335151511563211866284),(753,1121530463943188690),(754,1135039063399170220),(760,1121530463809020113),(775,16443400371),(784,129207784546474),(785,1049465170840576134),(786,8855491084563197567006),(787,297140974714950986839901093940),(788,7627107077052457967525339045756980),(789,13724936103172250435636),(795,981896329801457810),(799,9335156008563756302517),(800,9150688575525389566132),(801,1117027414004105366),(802,1135041812513841332),(803,1135043461982617780),(805,5801383230798068915598770639151136),(808,316946806048821131826755665952),(809,626472622171585122908306514120),(811,2596448045819348736855267885908000),(815,1121530463808970936),(822,13651113095330943262802),(823,127007485673606),(835,8523332624589384106118),(837,132506654998729),(838,28992077918),(839,10552519481748491984928),(849,14351864145614343323654),(850,4169211879530732658710),(851,14499438098204019736582),(852,720663361822556296),(853,14315123789751604543522),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,202868485750840),(859,3514655),(860,3547451),(861,1058466322915647630),(862,38689205310393034637312017),(863,3186959),(864,113260302041103),(866,3514641),(867,3547409),(868,9335174031210683146397),(870,12766128796985943801934),(871,13872496542763753201720),(872,3383583),(876,1044936279223894046),(877,4722789838828884672534),(878,14647165183078376472610),(879,14794739135668052885538),(880,3187043),(881,114363102445583),(882,990912324880752787),(883,14647165200672710262850),(884,7261726632732959085979889155498082),(886,576493740471091214),(887,134156727894235),(888,927828395126538267),(889,576517380843585550),(891,98416425255046),(892,282280554095039643588122443799),(894,1080950782457413659),(895,85768349671451),(896,8929278100444279472184),(897,9335151509361906786461),(898,1292563332980850710),(899,3547447),(900,3383611),(901,59380809154574),(902,5866749245605387747352),(903,127008761307302),(904,3383424),(905,623997044361407791260415795400),(906,80273610948675),(909,5132014178744612506526785484234889),(912,3547457),(913,14942313105852063088706),(914,453133812519817181157262573592),(915,7674777888648294695046),(916,80273610948709),(917,711649014735487006),(918,15052993570294320398402),(920,3187019),(921,127558852591799),(922,1035908187906162790),(923,127558852616375),(924,3383631),(927,3481935),(928,3514703),(931,3514715),(933,3514721),(934,3383643),(935,2842911),(936,3039579),(937,576512433376870426),(938,1085496717980950733),(939,1089951383434608754),(940,1080944184179867760),(943,136351858450599),(945,1589841044790116432),(946,8117553796213143863435),(948,1116972981198831736),(950,53332622630937),(951,8412701700842472407194),(952,3449191),(953,16309305557),(954,38689869460746878073749542),(957,35063092001900240965173274),(958,1896045683048497174),(960,3481963),(962,1040456872476901575),(965,74962367019223544285446278),(967,1053922586415644778),(969,7674638245172531699743),(970,4722911480553876996176),(971,136355885326525),(972,616564261504849560192244039702),(974,120960977617043),(975,4280162592937189130278),(976,4280162598438572974135),(982,21475860536),(984,299615645461932319828600889361),(985,1040446426378191031),(986,563003285842886688),(987,4612122917624390877215),(989,7674566194725924208775),(990,114363101438023),(993,70375052902432),(994,1121530461661241528),(995,38690238436166247341867100),(996,28186771550),(997,28455207006),(998,28723642462),(999,128108541395150),(1000,1396182411850997810),(1001,7637672709877644050571),(1003,1094498968359321746),(1019,684627416971264024),(1035,93700606493217119598936114),(1050,1414199008578387997),(1065,819735405792378934),(1066,101716839293074),(1068,927821796849270862),(1070,981864992377716826),(1072,16308756627),(1074,139104060145757),(1075,7822338331537795268742),(1077,2821381867603614773348103011032305480279670862),(1079,4612231016111955312734),(1081,1026919683100868776),(1083,995409880751382670),(1085,1441222253261094941),(1087,1135006073687965820),(1138,133605830877331),(1146,9298240006262598221958),(1164,16309248198),(1165,13429788191944845393964),(1166,12322934001327489499206),(1167,196819561537603),(1168,196819561537571),(1169,113813011112078),(1170,1720391),(1171,576519582484234290),(1172,2629919),(1173,990912328639307915),(1174,68725785378858),(1175,1117019159009239136),(1176,56825306493165181198278796),(1177,126454307012669),(1178,157788509012000),(1179,1117024659184681049),(1180,1288079523354763286),(1181,86447346669378134168313878),(1182,770202407363797126),(1183,1058459725644046478),(1184,38689094467773164385648654),(1185,1058466873409265803),(1186,1094503917638443206),(1187,3383599),(1188,1585320401054597151),(1189,1085481323207401670),(1190,2892063),(1191,27717009502),(1192,4722911482202540408888),(1193,1085496717645291693),(1194,4722803383716721328160),(1195,4722803383716452892704),(1196,86871888371745),(1197,8855148803293056737310),(1198,8966158076695788814540),(1199,3481959),(1200,1058472916629209118),(1201,4722911475605470642232),(1202,1058466873409683663),(1203,133605428519114),(1204,13960339591),(1205,76171219020309195453202601),(1206,1026937277300465809),(1207,70730204160228680669446282),(1208,3547423),(1209,129758144512043),(1210,166033168457770),(1211,2515288693821595256373964144181282),(1212,8744526876850935955470),(1213,113260301500449),(1214,2482463),(1215,131951865233469),(1216,13490135175),(1217,1288079523354763278),(1218,1288082825849069582),(1219,100954604024655382099796042),(1220,13577380165530571038800),(1221,133605831172274),(1222,20267753486),(1223,10604380193),(1224,111225898316026437010325561),(1225,124523824041332733221928992),(1226,1396182408629731366),(1227,626472622171585122908642083016),(1228,13892837511),(1229,14027399318),(1230,1094498968963301522),(1231,133055739748507),(1232,72846267160992591470190726),(1233,3468177054636011896846),(1234,101717040849042),(1235,139104596893867),(1236,2629947),(1237,1139543212648366288),(1238,94909310735715788762038298),(1239,1139547611231568050),(1240,3121505),(1241,2892097),(1242,563003285842821152),(1243,6678437513345541177480),(1244,10604257310),(1245,10201604120),(1246,3468348217263261040654),(1247,576511335945469983),(1248,3121473),(1249,101711335620639),(1250,2892123),(1251,70730204155699235673309275),(1252,3416379),(1253,2580767),(1254,76169041899136147046129718),(1255,14630789210),(1256,1134987379708313724),(1257,80273610948704),(1258,1085494518957400233),(1259,127007553347786),(1260,1139531116141191322),(1261,194072392728608),(1262,810742502202261534),(1263,3481903),(1264,986375739971518560),(1265,16980418716),(1266,1878064824006098994),(1267,4612231017210527318076),(1268,1396217593001721878),(1269,1094503917571063974),(1270,1094503917638443174),(1271,70375052754982),(1272,563012083009585184),(1273,111230326070596813047300186),(1274,16980418780),(1275,2547999),(1276,247607957162471252242194317318),(1277,576517383460937742),(1278,3547439),(1279,1139536064883155144),(1280,3416445),(1281,1080977169931051089),(1282,136351656443961),(1283,14315123807345938333762),(1284,16980418748),(1285,139104933011640),(1286,16309330098),(1287,1441222257623244832),(1288,14698070163),(1289,1139543212446843085),(1290,1139547611231699122),(1291,1094504467595583658),(1292,2892111),(1293,3416411),(1294,114363102470286),(1295,139104933011688),(1296,2744607),(1297,1139543210634641553),(1298,2031745),(1299,828746454009012360),(1300,16912711741),(1301,133051376877629),(1302,13208413754460270542886),(1303,1139531116342124698),(1304,981872140075745370),(1305,8633787858466026315806),(1306,14094573769),(1307,1053905541636317280),(1308,1040455772025569414),(1309,15503843478),(1310,981870487116439579),(1311,16309330130),(1312,3468159040237502382094),(1313,9334975834338937225364),(1314,1085495067505434797),(1315,14295416979),(1316,4722789871818260496415),(1317,9150670557827942449320),(1318,4722789838828884639758),(1319,16711983288),(1320,3481969),(1321,138553096110173),(1322,129206173802669),(1323,1135039063399211180),(1324,539804122637721456801663418390),(1325,113813011087375),(1326,74961001577310490511130656),(1327,1396179110161997862),(1328,1414199009651957786),(1329,127007486197902),(1330,3449203),(1331,9298140884736309698590),(1332,136351858475181),(1333,101716705247376),(1335,9150566928848098377817),(1336,1035947773277192231),(1337,35063091988392191936053318),(1338,29059014670),(1339,1026941125725356232),(1340,30225580708309478966362118),(1341,113813010628743),(1342,7674750867052342616200),(1343,113812742193233),(1345,1855553419247812640),(1346,7785102511540955471903),(1347,12322906976431257542726),(1348,2454431560583041301546289728946210),(1349,2028404384168011861222355525255174),(1350,954879131560116373),(1351,3416435),(1352,6774904225824438227951665614864398),(1353,1117021357562339383),(1354,121510330359961),(1355,4746623636869945140443698545942560),(1356,936862532081139847),(1357,64078972100324597892792456),(1358,1139547611231781052),(1359,136349642858551),(1360,8486321992267675230262),(1362,69290938346567771454956415572857290778),(1363,945855987910377618),(1364,9335137983717805637662),(1365,1139539913106628796),(1366,1085492868750647503),(1367,1612345298024710199),(1368,981868288160776225),(1369,9335115476167445512380),(1370,1414193508939915290),(1371,129207784136843),(1372,1058466322848465038),(1373,716155363678830688),(1374,129207784038539),(1375,1441222257623359520),(1376,13577348635934461796369),(1377,175930450616337),(1378,1139543212648317098),(1379,6789122481387425939603),(1380,990912328102027403),(1381,76473450479738995181469900),(1382,139104597278781),(1383,626464155521392693811075285024),(1384,1139544862318485724),(1385,7859141725703306944662),(1386,1058466873409249419),(1387,1666395090623021111),(1388,111830102944390724457275474),(1389,9335079442422691348680),(1390,1657391190910009447),(1391,8892141388778314014750),(1392,936859236700323945),(1393,7416311777694326096017),(1394,111834973357709642949214290),(1395,1896078671618916402),(1396,1139543212648267957),(1397,139104060407989),(1398,1630362445917413455),(1399,486447588594647066),(1400,3416427),(1401,1121528814205984944),(1402,1139543210836074669),(1403,436900847076114464),(1404,856730678146176996341057290266),(1405,1053963823470985419),(1406,139102985756733),(1407,35063092006408789468790858),(1409,1085497268072218825),(1410,38689205319406831364472861),(1412,172630506700850),(1413,73148498570860252624437448),(1414,1139544860908757149),(1416,1058466323049865370),(1417,9187577560622870356153),(1418,1139547609218121885),(1419,14020088508102268911676),(1420,13893181590),(1421,133605361270938),(1422,139104932765880),(1423,114363102093451),(1424,16308953235),(1425,199018853261410),(1426,9298280541963685331113),(1427,120410617782426),(1428,136902688170168),(1429,74962293209726508034818248),(1430,115462613680263),(1431,136903292166328),(1432,1466515),(1433,1026942225236975816),(1434,8855364996965891448886),(1435,1035914782559707169),(1436,936862535503847583),(1437,129758144315435),(1438,9298280542513307353309),(1439,86446830160570457639878687),(1440,16712007797),(1441,6789217058629136621704),(1442,16710967353),(1443,128653061865505),(1444,136901547139241),(1445,1914089222441615402),(1446,1135044011537268948),(1447,1139544312226996437),(1448,21475860512),(1449,1558296054712582175),(1451,932353984919879819),(1452,1121528814205788361),(1453,7018293144695921463849176135327826),(1454,16309248150),(1455,10588913034053053702170),(1457,1058466322915647686),(1458,136905573867689),(1459,819734300642762767),(1460,175929980878873),(1461,1558296054712647711),(1462,4722803383716721393696),(1463,4722789871818260496410),(1464,4722848418613416312911),(1465,563003285842837578),(1466,1099011915513651410),(1467,139104597278893),(1468,8634067138824709456076),(1469,232749654376493142173167042574),(1470,104576031414278396255133725),(1471,576512433376919584),(1472,916185041101089603360561643547),(1473,9003002016999626956948),(1474,1139543212648317117),(1475,13356005721448725102666),(1476,62871485144761566481203340),(1477,136902553567369),(1478,1121528813870252208),(1479,10551893412126692425745),(1480,10551960966121103007766),(1481,68916557171886655438127242),(1482,127007687565462),(1483,900821639964467334),(1484,1139539913509396685),(1485,1139539913509298381),(1486,936862535235395729),(1487,12987052816778052313120),(1488,9150566945340571467808),(1489,3394610782210772688918),(1490,4722789871264544841750),(1491,27918336094),(1492,1116992769589231648),(1493,563012083009699920),(1494,14094360755),(1495,23287824478),(1496,68726725247032),(1497,13208413754460270772294),(1498,1612416766616289350),(1499,576512432705716250),(1500,126457931743432),(1501,1135044011537342665),(1502,4722789852024635015190),(1503,1720455),(1504,28723388447),(1505,114363102478471),(1506,932356186828890247),(1507,115462614106247),(1508,4722875449006535180320),(1509,1950088878576943126),(1510,136905372393641),(1511,1657386792527863887),(1512,55616380669045303061651592),(1515,136904701657257),(1517,1121523315976364201),(1518,1121529913046130869),(1519,1040455772629557383),(1520,136905574195431),(1521,1139547611231781084),(1522,1414189112973738015),(1524,114857139918467956908458041),(1525,1121529911972389045),(1526,1612413468148555846),(1527,9298276039463033012434),(1528,15503868111),(1529,1139547611030405333),(1531,5829828728713110102049),(1532,9003002017000365203609),(1533,563012082808258592),(1534,8707921672962785788108),(1535,1121528814205984976),(1536,4464548966684787441689),(1537,1441214006856777753),(1538,14295441555),(1540,133605831123122),(1541,23879015370781403396653070),(1542,8634058125577939419334),(1543,8892312527214696603738),(1544,9335151511563212128460),(1545,133606166667471),(1546,74962293182703810289180872),(1547,1121529914053157077),(1548,14020966716625668972576),(1550,4722848411464509947935),(1551,1657386792527921249),(1552,114852565094406983399596124),(1553,70375052869664),(1555,8377239354493023094520142836768794),(1556,127558852591655),(1557,68722295570458),(1558,1878060425422848074),(1559,127007687368839),(1560,3039567),(1562,10671562823),(1563,940873120095320660024565923891),(1564,119857371365409),(1565,4722789871818260086815),(1566,9298240006267967611082),(1567,616566985867709923647397003296),(1568,70375052673053),(1569,581655),(1570,114363102011527),(1571,1878064824006230098),(1573,9298276039463032750258),(1574,136905573720215),(1575,626472924366164552817562976456),(1576,76473745632148873740386504),(1577,62871558931738411075223692),(1579,4722875446807511892000),(1580,9335169527061367455956),(1581,544757697290793403921059741836),(1583,1062978719844114637),(1584,7383693401798483610300883088785451),(1585,13208386729564038815782),(1586,14094164121),(1587,1139536064882999453),(1588,626470506366937860168507170961),(1589,8670996655768945770638),(1590,13288783955),(1591,307042983687456028022492430370),(1593,9150666051479267508390),(1594,133055538430150),(1595,133056410894537),(1596,132506655146185),(1597,1666456664482406450),(1598,14094180511),(1599,113259361976353),(1600,136904701657289),(1601,13289054361),(1602,15503794326),(1603,8707921672962785788105),(1604,1094507216374653129),(1605,132506990485703),(1606,132506990485680),(1607,13288857753),(1608,16309198998),(1609,127008761110663),(1610,15503401095),(1611,623996742166823858302160109778),(1612,720663361889706126),(1613,1094504467595583690),(1614,1139543212648317100),(1615,981899631557959818),(1616,139104530219221),(1617,127558852616358),(1618,1139544311555612853),(1620,62871706699349633019265160),(1623,1630361895557636173),(1624,297137347494716228791800496162),(1625,1094501717272838348),(1626,981863890114265121),(1627,2596457949339663019897467078934560),(1628,1058471821144867020),(1629,1085494517883805879),(1630,12684976266),(1631,1094503916765421707),(1633,16175112368),(1634,127008761258150),(1635,1135043461982617789),(1636,73450951463264434129682638),(1637,15503376519),(1638,13490110599),(1639,1139543212648186057),(1640,5132051339918259620950751416254652),(1641,981871586695659553),(1642,127558852821063),(1644,128653464518689),(1646,517282369375258677201055587897399556145186),(1647,47758325740864593552072764),(1648,679959),(1649,1121528814205984849),(1650,9335169527061703000269),(1651,1026942225773822109),(1652,136904768422005),(1653,9298276032309361516649),(1654,15503450247),(1655,13288857735),(1656,136904768364713),(1657,1666395641519685651),(1658,1044962122311057576),(1659,1139544862318362829),(1660,1121523866068074649),(1661,129758144512172),(1662,136904768807138),(1663,1085496718383489169),(1664,1085496717980852429),(1665,72845418363038630533013646),(1666,1121523315976560841),(1667,15503646855),(1668,9003056044249485082654),(1669,76171514204273961842016477),(1670,824245603361079320),(1671,1139539913106604205),(1673,1441222257891803168),(1674,1094495670428213395),(1676,136905372786914),(1677,1139547610493149365),(1678,9150639029324163661929),(1679,4722888963654916227154),(1680,10671562835),(1681,1612416773058781222),(1683,9150404814659709632569),(1684,1139540462862180509),(1685,1139539913106366621),(1686,139104932921557),(1687,136904701305001),(1688,1139547611097555113),(1689,6752269527285920612497),(1690,13355924648408021327914),(1691,7674777874904198037638),(1692,133055538430023),(1693,1094498968963309715),(1694,8892393620597372199057),(1695,111230510556028852398596199),(1696,9335169527061702738093),(1697,130306826453197),(1698,124806650757288),(1699,53199119357155448965939336),(1700,76473745654669618575777965),(1701,626472924476876542457211945160),(1702,626472924476876542457144828104),(1703,127558852821199),(1704,1026919682631073959),(1705,8412701696994047139979),(1706,1058459725174284427),(1707,1103507267192979656),(1708,113643749955257346237980728),(1709,1103511116020621519),(1710,8412701696994047139994),(1712,576514084792107040),(1713,1058470171206344843),(1714,16309248135),(1715,1396179110161997846),(1716,995415378108162204),(1717,13208413748962376736809),(1719,4722789871818260496413),(1720,1058460275534078091),(1721,1121521114201645228),(1722,1058460275534569670),(1723,623997044324487280414646984908),(1724,132505044336841),(1725,16308682899),(1726,1085495067505270953),(1727,9335151512113102061741),(1728,133605361016971),(1729,103916064104594),(1730,113812742193227),(1731,1139543212648112304),(1732,819754099772031030),(1734,1121528813870399695),(1735,14020088509750865256508),(1736,87421308977176),(1737,1630361895557480459),(1739,810742502202212376),(1740,1288082821822521366),(1741,1121530459916132503),(1742,1053941280395296874),(1743,136904768299161),(1744,136904701190297),(1745,1067478470241165512),(1746,123616354679158742481960994),(1747,1024032),(1748,5903674262249538740366),(1749,133604555956371),(1750,720660062952120456),(1751,119860660609139),(1752,121510733373638),(1753,14094557385),(1754,133605361311945),(1755,139104932520117),(1756,1139547610493157557),(1757,1035949424625959112),(1758,232749654376493142173167067150),(1759,1139547610829095133),(1760,9335174030110232281289),(1761,576512433376804890),(1762,1400676665629884486),(1763,12765570287955625000989),(1764,116009685147786),(1765,13892763783),(1766,1026919682631098536),(1767,104577950150383289458450458),(1768,6715331001493094449206),(1769,8633895950355312517174),(1770,927840490828922958),(1771,136351656902713),(1772,819742553489719320),(1773,74960116147105199498666038),(1774,1094503917571096746),(1775,14020102025498287898653),(1776,1035941176207327271),(1777,119857236664347),(1778,15089733908563597942790),(1779,86446239585475344420036622),(1780,9187564043226314096808),(1781,1441222253059768345),(1782,136901546647657),(1783,4746623636263194528103375608995854),(1784,981897975645864011),(1785,138553297944777),(1786,120960977551507),(1788,71032730812578762820239498),(1789,70427603630808318149271692),(1790,139102986313901),(1791,1085497266528559277),(1792,62871780391747587306209334),(1793,9298140877039728304144),(1795,1089984369185931279),(1796,128655074705451),(1797,62871780481821228651331718),(1798,4464548966684787605536),(1799,98967590600800),(1800,9335079442422691332250),(1801,4464548966684519170080),(1802,86871888322587),(1803,409850657982636046),(1804,1035926881885814886),(1805,481935190055444497),(1807,1117019163639873575),(1808,1085494517682217105),(1809,133606300934345),(1810,133605361328329),(1811,133606300934298),(1813,50180385245267462592221979176201240582),(1815,115460734533766),(1816,94018513068170),(1817,16443154561),(1818,113256140365839),(1819,5111707026057354508643886771110033),(1821,2040037),(1822,1360215745762869262),(1823,131953811923116),(1824,100067639189643),(1825,72543223797119520225738892),(1826,66526762164256),(1827,8744693534779314937998),(1828,6936696433977169379421),(1829,175929981067296),(1830,1094496219781808306),(1831,1914089222441812010),(1832,1058466873409659027),(1833,1058466322915647623),(1835,14351864145615215878150),(1836,4612194984015730294826),(1837,4169401060405050540064),(1838,1139539912234213546),(1839,1085496716705767594),(1840,117570471175457090184601610),(1842,136904701452472),(1843,9187519005579833606328),(1844,767614100285683726121861111835),(1845,2028404384168011861222356397809670),(1847,1396217599444312102),(1848,9335137999114659856584),(1849,76473745672688417816322255),(1850,4125806661722910743014263376384913609589063714),(1851,1085497268072161446),(1852,14942159955973921456143),(1853,20267245606),(1854,1139544311153205436),(1855,1139543212648169648),(1856,19260588046),(1858,71032804635591001771688075),(1860,129206173704365),(1861,139104060121269),(1862,5132066196709925290091024949665992),(1863,20605488376131206670254114306051637282),(1865,1085497268072161425),(1866,13429788193594314154028),(1867,1010270902270517682980094640147),(1868,1288079526508888095),(1869,6752323570481717518472),(1870,1116992773615460380),(1871,9298276025712023183453),(1872,28411306458600357314609166),(1874,1441222253194059808),(1875,66497856824778177679360139),(1877,117269494108169190139822114),(1878,626472924366146538417979588777),(1879,1121528813870096557),(1880,9187527987483609186358),(1881,1121528812259319953),(1882,10551960991959693385750),(1883,136905573703833),(1884,139104932503705),(1885,1053928081825947675),(1886,13466420430076284846086),(1887,539779337260333621221463228444),(1888,1121523862443753616),(1892,981897978934050843),(1896,72846488436349784127045776),(1897,166030349656078),(1899,614073271440088721703009779742),(1901,136905372786872),(1902,76472675437228434505547921),(1903,103912439529504),(1904,66498483964537087903039633),(1905,39216688545572550453213172169052496012),(1907,66196547657538609962229900),(1908,55617266144289887205113992),(1909,76472675473257231524511897),(1910,8080601732130087682126),(1912,136355146301483),(1914,2914887322415409610766),(1915,62870046285209169762017416),(1916,62128715694112),(1917,4722884448507866308634),(1918,871582329921136333856434470944),(1919,85771571437601),(1921,136905506594969),(1922,166035852705830),(1923,7707939643711617773674649356976188),(1924,1117005969499996217),(1925,1139540462795194525),(1926,1080962878159519856),(1927,927827291655487521),(1928,6510329885),(1931,14942272563556993163270),(1932,1026919682966642856),(1933,1049464069583937707),(1934,13208386729564038815799),(1935,708172432675177037099459919904),(1937,74962256293718160368271494),(1938,94909975115782900881260664),(1939,131957099724843),(1940,86447494243330724112629774),(1944,1080947480969617441),(1945,86871619936289),(1947,981883686357368922),(1948,9150512885652569923662),(1950,9298275989428407902297),(1951,9298086840441269624910),(1953,58491062446391488167112047417361137696),(1955,981897978128842767),(1956,465519862336850895076083253388),(1957,1058470171944542346),(1958,626472924476817994559859818664),(1959,38689795628729638756933664),(1960,1040455772897853591),(1961,1135026961186545691),(1963,86446239531432148891590678),(1964,124806851911818),(1965,127007486197841),(1966,8117553796212875042955),(1967,76171476923409713867259935),(1968,86447051521447660141928462),(1970,138554169589803),(1971,1103514965116666063),(1972,981897973699174427),(1973,86446239810655325788561430),(1975,70126110207823587592159368),(1977,86446239585475344420036630),(1978,1040455771018895529),(1979,8670987639219748421766),(1981,100949475383920686996774982),(1982,435805674616520401644369838214),(1983,175929444204576),(1984,76171182140359338062487722),(1985,1035947771532460059),(1986,76472970792327787375550618),(1987,1414163271698866205),(1989,34156102444244244965359645),(1991,14698340499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x289441d897b0af1 0x20fa1b9c0211c2a 0x286c46c882116fa 0x8454b8ba712b2) (w 0xdce2748373144a 0x20f40ed83411839 0x22b440f88c11192 0xdce05d8a2506e6)) (q (w 0x256441081c3107d 0x37c45a9883e877f 0x1704633457991b2 0x38430b468b8d16) (w 0x24ea375c4af0fae 0x12bc37581010c96 0x1a2c2a08b5b08da 0x15e44aa8b6d087e))) (q (q (w 0x2e9c3e68a1b0d6e 0xdcc05d8a2509d2 0x1baa325c021022e 0x23e623684af024a) (w 0x1194345854116b6 0x15e4799817918ce 0xdcc512811709d2 0x192c5d780bb131e)) (q (w 0x18a2325c021144a 0xd8c19f833d1512 0x52c09288848c53 0xf431482ff0612) (w 0x1f743d488c703d6 0x110422587230d16 0x1ebc53784b7087e 0x253c5b689550e42)))) (q (q (q (w 0x19a430084e90d1a 0x233c42d88c31136 0x844628c67073e 0x22b44608cd30c53) (w 0x2ec51281170c96 0x1504375464b86e6 0x11b42578cb3024a 0x1d2c2bc8f4316b6)) (q (w 0x845d387cd1436 0x845b584748d17 0x1424274868a88eb 0x11d2345c1170a0e) (w 0x13a4659846d175e 0x842838509144a 0x2d6c47c8f3288eb 0x845d38a1b0af2))) (q (q (w 0x1a2c4bd84750a82 0x2ec512811709d2 0x38321b9c64b06e6 0x23044658cd30892) (w 0x192c1b988ad119e 0x2ee01084e90176 0x3c421b9c0f31b59 0xd6c21844758042)) (q (w 0x15542088ca10702 0x10c6664853f19da 0x847648dcf14b9 0xd8c18b87248af3) (w 0x204c42683411dae 0x11b42578101174a 0x1a3450d8721099a 0x192e0108e15174e))))) (q (q (q (q (w 0x1c841b3835b1409 0x1a2e0108a250d1a 0x28943458c3b107d 0x1432345c02109d2) (w 0x332429f84111942 0x19e45428b748e4b 0x8408b84e91992 0x1a2e34588c091f3)) (q (w 0x371c1d689971055 0x1f3450d874b0af2 0x14341be840b174e 0x13a45dc846d0936) (w 0x35a22bcc021144a 0xeb4465495986ea 0x1c7c08f874b0486 0xc2460083630ffe))) (q (q (w 0x233c40f88850682 0x13a41ad8579115a 0x1434205837d144a 0x1c944ac8bb90936) (w 0x8434581170176 0x192c23a881e8487 0x1a2c51284e90486 0x155c15a86128487)) (q (w 0xd6c63382190aa2 0x333c76f8cd086fb 0x31a2bcc0210b9a 0x52c0c58a691c7e) (w 0xf41ad86a90c97 0x3d0c50181e5023e 0x1f3421f874b0af2 0x142451284e912aa)))) (q (q (q (w 0x2ec430837d0042 0x1aa608b82430d16 0x844628c3b1085 0x20ec22488489087) (w 0x25542bc89bf14bb 0x18a428b45798042 0x22b401084e912aa 0x13a44218c670af2)) (q (w 0x1aa408b8509144a 0x90e05d868b0486 0x143228bc12f1999 0x25645dc8c150936) (w 0x18a62e689e31992 0x11b40108d6f1041 0x1c944ac84e91772 0x20fa345c0bb022e))) (q (q (w 0x1aa608b843111f2 0xd8441f812d1409 0x11b4259833b16d6 0x17346678c8b19a2) (w 0x1e5420f8a2c9087 0xd6c44389fb044e 0x107e01087c90ee2 0x4941c18bed0dd5)) (q (w 0x11b440084af0956 0x107c41f8b6b0392 0x1dc442188db125e 0x1f343e487170e8e) (w 0x319c35488d7129e 0x142446a88af11be 0x2ec08b84e90d16 0x289446080210486)))))) (q (q (q (q (q (w 0x209c2248988883f 0x371c366882f1056 0x253c3e687910e8e 0x76c40f468b8042) (w 0x2ee4236868b0d53 0x13a4314872512b2 0x45c05d8243144a 0x5340a04629883e)) (q (w 0x3514126824f052e 0x33441a7818d06a2 0x32e41c08ccf1b0e 0x14240de85cd17fa) (w 0x21841be418d8a0e 0x2d0a1becc6702f2 0x92c3af8873007a 0x184c4c78f33128a))) (q (q (w 0xe442b985d50cf2 0x6f4664853f0862 0x19c5c4437986f2 0x6e41d781410863) (w 0x12ac5df8c650e1a 0xd822b9c1bd095e 0x16c0dd811f1bae 0xd441de85b504d2)) (q (w 0x3344265833b0312 0x6f4274857308da 0x62601081e10a12 0x89c1988f050375) (w 0x3cc44488817023e 0x2f3c0a7890f11fa 0x11b42dc886b099a 0x13a40f085730312)))) (q (q (q (w 0x253c3c8871710c2 0x1c1c4fe87cd0e8e 0x6f4512835b0d1a 0x18a40c6837d06f2) (w 0x2ec08b8243083e 0x29743ca41898042 0x2cdc0e8884d1092 0xde451281890042)) (q (w 0x107c314818d06fa 0x62608b80bb0486 0xd6c4cd864b0289 0x32d4669811f007a) (w 0x6341be81891562 0x2ec08b841f0c52 0x230205dc243037a 0x47c1934189938e))) (q (q (w 0x159c0db84b3059e 0xd6c4d28a150a52 0x18b412a865d1416 0x2694309418d90c2) (w 0x21840c6854106b6 0x82a0c6ca0b0c5a 0xc9c68385c50146 0x2122051c41303da)) (q (w 0x2e8c40988471f16 0x273c6f185188487 0x31c5018243107a 0x40409f813d14b2) (w 0x269450a85670966 0x9f44d380a30642 0x102c20982cf06a6 0x121c24d850d036e))))) (q (q (q (q (w 0x9542c385e308da 0x1974505818915f6 0x6340bb84e90c5a 0x211a051c1170176) (w 0x37bc41e883b19be 0x7b413e801f0d82 0x104c19d832106a6 0xa844d282c70816)) (q (w 0x184c243850d036e 0x28c2a08bb91942 0x18b412a8a0b09d2 0x45c05d8959031a) (w 0x2ec0c683bf0042 0x121c42a401f822e 0xa9c2a087cf0c26 0x282c00f8c670b1a))) (q (q (w 0x2ec316865d1c76 0x18b4589401f822e 0xb3c52a83528147 0x18b44ac81b71666) (w 0x4f624d8a0b1c76 0x236c34f844d18ad 0x6245018af68313 0x63c03381410042)) (q (w 0x8141a782d102d2 0x4ac0d78521064e 0x121c17f8c8f025a 0x23045d1883e8313) (w 0x6be3508578831b 0x6bc4568e5b1195 0x63608082ff031a 0x236c41f869f1491)))) (q (q (q (w 0x35120d7c0211182 0xc8c19085210d92 0x6240c681af1e66 0x319c2c883b1054e) (w 0x1f3c236813d0a12 0x282c274801f0146 0x19742ba82551c76 0x7e08b80bb0c5a)) (q (w 0x28e15a89a51685 0xd9a05dcab31655 0x55c61341179bae 0x843e1413d8042) (w 0x6360108b7e8313 0x5943f981d31025 0x6be18387fe82cb 0x69a0dbc49b1c99))) (q (q (w 0x2ea2121c02116be 0x391444143798042 0x2e821bec021117a 0x112448243b18042) (w 0x842158429078a 0x23f411388908827 0x133601087c8883f 0x22ba2b9c0211c89)) (q (w 0x74442645799e1e 0x74441b45c591be 0x845b745e3910e 0x28242e680ba8c53) (w 0x192e31682548177 0x17da345cd451e99 0x36ec58546cd8b26 0x195a392c01f1772))))))) (q (q (q (q (q (q (w 0x3d7c42646578042 0x69601081a48ebf 0x14c20d4c0210351 0x8429645318042) (w 0x69e01081a68a5b 0x133a0d5c0210355 0x8426544cf8042 0x14be010852e8997)) (q (w 0x264a269c02109a5 0x8421347c38042 0x10a60108428884f 0x10aa212c0210849) (w 0x84526442b8042 0x205e0108a408f93 0x2dea40fc0211281 0x845c848438042))) (q (q (w 0x21ae0108bbc90ab 0x21ba47cc02112a1 0x84346486f8042 0x25060108ba68d1b) (w 0x1f2a3e6c0210f99 0x845db47cb8042 0x1b6e01086da928b 0x30fa1fcc02107f1)) (q (w 0x844ab494f8042 0x24b6010892c92a3 0x347a3bac0210ee9 0x843d849578042) (w 0x1db6010876c8f63 0x25524c4c0211881 0x8454849558042 0x26f601089bc9327)))) (q (q (q (w 0x279a4e3c0211bcd 0x843a949e38042 0x6fe01081be8ea7 0x38324f3c0211c25) (w 0x8472c4a418042 0x249e01089269493 0x2a92526c0211755 0x845824a598042)) (q (w 0x27be01089ee94db 0xfca4fdc02113f5 0x846e143f38042 0x2a160108f429503) (w 0x3be2544c0211b79 0x8477d4a918042 0x125e0108496952f 0x268a551c0211e3d))) (q (q (w 0x843e349a38042 0x2a960108ea08f8f 0x3dca0e2c0210389 0x847ab4af78042) (w 0x258e010896295f7 0x1942580c0211ed5 0x8407246518042 0x2c160108c2281cb)) (q (w 0x41a583c021196d 0x847a741078042 0x1e560108794961f 0x3ad2589c0211749) (w 0x845674b558042 0x860108234959f 0xe9a11ac227102d 0x17c433f4b5b849a))))) (q (q (q (q (w 0x2d864fa8d4a96bf 0x17ea175c2eb1349 0x2a9a5b6c5d11d12 0x2a9e21c83ed0012) (w 0x1b4a5b7c07f0351 0x9d46584b75988e 0x19ba5bdc5ef0bda 0x310c2144b7d8056)) (q (w 0x276e4ed852e96ff 0x2f8476d82d30c89 0x2e8603381909723 0x1cb25d2cce109a5) (w 0xc9a5d3c4b9097a 0xe0c2144ba985a6 0xf1413189bc9757 0x26ce4d98530975f))) (q (q (w 0x2b0c5dbc929034d 0x24c21d4bbd82a2 0x2f560948a4697a7 0x2f66060806d03d9) (w 0x1e4429783ff0bd9 0x355a5f3c44f0eb6 0x2fb633286610b22 0xbf25fac08d0851)) (q (w 0x14ba307c6610c1e 0x1662600c44109da 0x5440d34599854e 0x305608186ae980f) (w 0x6a25adc27716b5 0x1d6c2984c1b9d02 0x8ec1464c1d8da2 0x4e009823c9847)))) (q (q (q (w 0x13400e823b04dd 0x69c148828f019a 0xb044b889fd0352 0x9be2428b94847b) (w 0x33400e804d0d5d 0x2d540d38291051e 0x309604686d1128e 0x9625eccbd90189)) (q (w 0x966117858b063a 0x14ba18ec63917c1 0xa045c64a199432 0x26cc1b34c2797fe) (w 0x17462e88af29367 0x30ce1318b511235 0x8b261dc23f1961 0x92c2cc422d9846))) (q (q (w 0x92e25786650c1e 0x1c841b3823d06c9 0x92e190824a847b 0x81c180833d06c1) (w 0x89412e82610d5a 0x27f4148828f043e 0x31063468c3f8e42 0x3240b381bb00ee)) (q (w 0x21d445388ef188f 0x20b41ad88930d42 0x74442581bd03b6 0x25404887569893) (w 0x61e0c3814498ab 0x3dc0c18463017d 0x1a1262ec8f1028a 0x60c0c280bf0362)))))) (q (q (q (q (q (w 0x29e20c3c187028a 0x1eb45408753060a 0x1e440c389150686 0x243434687110e42) (w 0x1d5c008803918ba 0x31540dd814f02d2 0x1a8445388ef1892 0x78c3f5835b1126)) (q (w 0x78440681db105a 0x61e0de81d11096 0x141c633846318a5 0x203408f81868363) (w 0x61e0e881e11096 0x6ac53cc9710d19 0x1c843dc8cdc9893 0x1a541a1868d0e22))) (q (q (w 0x31760498ef698ab 0x2372638ca011281 0x5a40c84187830e 0x8442ce4ca780ce) (w 0x32ae13189448b3b 0x134a4b7c96f0879 0x19823a8c60b0ea2 0x1d3c2694cad9d16)) (q (w 0x172e75e85ca8e9f 0x69a658c40507d1 0x1d2659c74312e2 0x1d621c80c100ae) (w 0x14242028b3903dd 0x37407f4b3986b2 0x7cc632811f0292 0x290c06e84ae81ff)))) (q (q (q (w 0x5260b3800d024e 0x31f20f9c3d300e5 0x3fc0a481f30916 0x1a8470740ff86b2) (w 0x82c0798a268293 0x7c4038841707ae 0x25a459c80ff03de 0x34da07fce330292)) (q (w 0x7be284819501b6 0x1f7c46c8e1b107d 0x2c7c4ec89cf0d42 0x263c4b483590416) (w 0x10e42028dfc83e7 0x25a40f98009013e 0xc1c38041f386b2 0x1a84400835b110e))) (q (q (w 0x2b140f780d903e6 0x9dc07f8af504fe 0x25a41c0803f0292 0x164c2f985431c66) (w 0x3b6c3308aad0b22 0xd6471d8a0b0cca 0x19747198148807f 0xd645ac85910bb6)) (q (w 0x1764745814881b3 0xd6412680d90702 0x35fc512803f1c76 0xe042ec85f70cb6) (w 0x2ab41ac824d01b2 0xfe512803f1c76 0x17f42fd85911ce1 0x289471d8aad007e))))) (q (q (q (q (w 0x1a7c46d403f86b2 0xfe01f80ff8d42 0x12ac57a842d14a9 0x3a2c24d86810292) (w 0x198412a85cd15a2 0x3fc51283590c72 0xc9c632835c83df 0xb3c24d84af05e6)) (q (w 0x289431c82550cc2 0x5242ed867f06b2 0x18e43308255059e 0xd6401f80ff144a) (w 0x18e424d868283e7 0x359a380c359144a 0x237444385371b8a 0x15d435088d711b2))) (q (q (w 0x40433082ff0cba 0x12bc255838305e6 0x150465081f30e02 0x18e418e866103de) (w 0xd6401f80ff144a 0x84c10b8148807f 0x1a8446b41ef8432 0x19841678dcc83e7)) (q (w 0x1a8446c470184aa 0x2ce62c98d7c944f 0xd6457a82cf0291 0x32d6350888698fb) (w 0x1a145758af50291 0x16446df4cb786b2 0x38ec4ff8b591973 0x38cc19186669983)))) (q (q (q (w 0x333635088dc9993 0x31f65128b3918f9 0x33464648b091d75 0x38cc3418c7d0cc1) (w 0x3acc65b85db0292 0xd6401f8a2501fe 0xfc23080fe98fb 0x5247198cac99a7)) (q (w 0x334c1ac85fb052a 0x289401f80ff1d66 0x1d404c835c995b 0x3ae45c585f30636) (w 0x524606865d0cc2 0x176c2ec85cd0cf2 0x3646608c67195a 0x7bc6698c7d06b2))) (q (q (w 0x289401f80ff1d66 0xfc35088ae807f 0x11c4155875081b3 0x99412f85ca8ea3) (w 0x2e2e35088d28b97 0x26923a8c1630ea1 0xb1c0748149063e 0x28941ac8a150c22)) (q (w 0x89c154879e81d3 0x1e7e35087de863f 0x5224d2c0d90102 0x14dc3bd4c0d852a) (w 0x11b40a7833b0c32 0x1dbc559867f144e 0xa40f7875509ba 0x2d846668469081a)))))))) (q (q (q (q (q (q (q (w 0xd6407f803f006e 0x98c513477b944a 0xd6419d8b85066e 0x9cc19b4b6181fe) (w 0x91c1194c7d84ea 0xebc2b8839906b6 0x2840dd4cad876a 0xc1c29b84da8143)) (q (w 0x200465a8a2703e6 0x1f3c32e44db8d42 0x2ffa66bcbe119a7 0x19ec71d8bb91566) (w 0x31dc26d4cdb99ae 0xd6466d84db999e 0x40425583830c02 0x12bc0968c65007e))) (q (q (w 0x180426d835899b7 0x12bc08084ab0706 0x3abc2318a6a89b7 0x2ee45ff8edb15e6) (w 0x38ec632868509b6 0xd6401f8cd70c72 0x336e66d84af025a 0x4b466d84db1ce1)) (q (w 0x31942578e3b0c72 0xfc1ac8a2519ae 0x136e261846d01fe 0x254c2da800907d1) (w 0x173456889a705d6 0x18542a082c710e6 0x18b430885930b0e 0x7bc6668a0b143e)))) (q (q (q (w 0x2894163c03f06b2 0x11b407f84c309b6 0x9f42ee8ed089b7 0x1a1431c835315ea) (w 0xfc1ac867f15d6 0x17642e68b78934f 0x1374270816b134e 0x199a4d3c359007e)) (q (w 0x33761ac8e331d16 0xc7a66fc24d165d 0x346413181f30a6e 0xc7e666853d144e) (w 0x30c63038c31084d 0x2b142da8535077a 0x1a044d28619063e 0x337c0a4827d04ee))) (q (q (w 0x32d421f84650552 0x33341ad8433191a 0x27fc2c88cdd143e 0xd644e781ef134e) (w 0x3fc23684db144a 0x269c4ff85911b7e 0x136c51281ef139e 0x136e07f835908da)) (q (w 0x32e61ac8cb91449 0x9f43408619063d 0x323465a8cdf0292 0x287c65c8cdd06b6) (w 0x7bc4d389ff0b22 0x32e61ac8a2501fe 0x361c2da8e8904d1 0x139c0b98cb90b9a))))) (q (q (q (q (w 0x3fc0f789a713fe 0x30c265cc359144a 0x186415489a50a6a 0x9f413b8681158a) (w 0x119465a8cdf0292 0x361c66e835b087e 0x287c66685cd1356 0x7bc4d389ff0b22)) (q (w 0xef41ac8a2501fe 0x26944de4c319972 0x98c219843f08ca 0x3fc51289a713fe) (w 0x32e41de835903de 0x16446df8c31144e 0x3fc1ac89a713fe 0x2bfa4d3c1ef144a))) (q (q (w 0x19740f986190a6e 0x333451385b918f2 0xef45128a1f0a7a 0xe02618c3590b9a) (w 0x17640f78c311a5a 0x199a618c359144a 0x27fc31c86830afa 0x1cc0f78a250702)) (q (w 0x19745124cb986b2 0x7cc3d08cb499bf 0x18ec0a48c79179a 0x30c465c8cdf0c32) (w 0x289450f8ccd0a7a 0x289c2ec85db0b72 0x29da3d0c3590b9a 0x3fc2ec87a10b22)))) (q (q (q (w 0xd640f78a2509b6 0x13c16547a1934e 0xccc2b085a901a6 0x1ae44af878116c2) (w 0x98c1b487a50f46 0x14dc1368a730c0a 0x186451381490676 0x1d545758685199a)) (q (w 0x35342a181f319ee 0x164c2c38c5113fe 0x7bc51285750b22 0x17e2069c3591716) (w 0x1404165c68504fa 0xb2c1ac460586b2 0x29ce33d865c8597 0x323465a8e89063d))) (q (q (w 0x29cc340861906b6 0x181462882cb09aa 0xd645128a1f03de 0x27fc6788c8c8597) (w 0x3374165814903de 0x109a18fca2506b2 0x17dc21f8463134a 0x1cc3d183bd0e7e)) (q (w 0x186431c83530c12 0xaa418f867f0d0a 0xb2c0a48bcd196a 0x287c6668cdd03de) (w 0x136c4d387a101a6 0x34e1ac8a2501fe 0x19ec2fb8c8b1565 0x7bc24d865d18ea)))))) (q (q (q (q (q (w 0xb2e1ac8a25143e 0x18e413e84631d81 0x17e41ac867f0d0a 0x289407f82cb0bee) (w 0x2c2a165c0d303de 0x2f8c18fc67f0c72 0x1644069803f06b2 0x289407f82cb0b0e)) (q (w 0x126c00f8b0a86a7 0xb2c2c8858706a6 0x34c51280ff007e 0xd640748a0a8597) (w 0xe1c78b40e9944a 0x157c490891f09a6 0x18ac3b887470f52 0x168c57f877f0f06))) (q (q (w 0xae40748ccd0a6e 0x7cc2a0848d0c72 0x164c2c383810292 0xd6433485750b22) (w 0x289432481ef01fe 0x2bfa15cca27078a 0x33341e285371682 0xd4e1ac8a25143e)) (q (w 0x7cc18e87850ad9 0xae450f853d06a6 0x176c2ec85cd144e 0x3fc1ac82cb0b72) (w 0x273c0f78a2509b6 0x14f468c42b981a6 0x2ebc51342cb8b9a 0x118c4d2843f139e)))) (q (q (q (w 0xb1c30082cb17fe 0x289418e80d30572 0xd4e0f780ff06b2 0x2acc65880031959) (w 0x9f41a985b50d0a 0x2bcc126814904ee 0x18ec33282cb17fe 0xfc1ac8be10b0e)) (q (w 0xae4163860103de 0xd4e07f80d3144a 0x289415c8cdb058d 0x335a315c0ff01a6) (w 0xf1429b8aff0c32 0x18ac2dc85cd144e 0xae4163835303e6 0xd6451280d3139e))) (q (q (w 0x34e26d80ff007e 0x2e3a15cc49d0955 0x109a163c4271442 0x2344dc43539966) (w 0x18e42f844db81a6 0x1dfe719865c8c57 0xe023c1c5db0865 0x7bc28084fd1b82)) (q (w 0x1e161ac8a2501fe 0x4042368b7516dd 0x7cc29b84b30956 0x26e46c38af3144e) (w 0xd6450f8ccd01a6 0x1e7c32e8619075e 0x289407f859108ca 0x12cc179835c8f3f))))) (q (q (q (q (w 0xe043c283af0732 0x34c28084fd03de 0xe021ccc359144a 0x52431c85db0c0a) (w 0xe644fa8d1b0cba 0x3fc5128bcd06b2 0xef40a78c0a8c0b 0x3a323c2c4dd1c22)) (q (w 0x1dec65b47a18b9a 0x2bac0a4827d1446 0xe042a185d90d0a 0x1f3c0f984771a9a) (w 0x27d401f86050b0e 0x289407f8bcd0732 0x1e7c2ff460586b2 0x5242ed868504fa))) (q (q (w 0x2f3430285911a36 0xe641ac8a2501fe 0xe0c1de842a8bff 0x4040a784b309c6) (w 0x25c439f81a9034e 0x522302c7a50f46 0xb3c1ac8b7704aa 0x1dee1ac86830cc2)) (q (w 0xaa44218ce10c11 0x18142ff8cb505fe 0x186426d80d31372 0xe643bd862d199a) (w 0x289a2ffca2506b2 0x150c3d0846d0cda 0x3b6c2c887cf03e6 0x27d407f803f0cca)))) (q (q (q (w 0x136c06989b90c0a 0x1dec3168ccd0c32 0x17fc51283590732 0x18162ed8d288bff) (w 0x19b64dc81c91375 0x2c323bdc5931b3d 0x19b43bd81491c66 0x3fc2ff83bf0c0a)) (q (w 0xe641ac8a2501a6 0x2f5c698853c8733 0x10aa2ffc593143e 0x4241e281a91442) (w 0xe0c4e78cb5144e 0x18e41928c751376 0x136c69882550cca 0x83c0778bcd0732))) (q (q (w 0x3fc2c98a1f01a6 0x19b212ac359144a 0x289406980ff0ef6 0x30342fe425584aa) (w 0x319c2c884651992 0x95451280ff06b2 0x19b41df898f03de 0x18140a4477b81a6)) (q (w 0x181475c81488f3f 0xd641df866d0ef6 0x95451280d301fe 0x1b4c29b8c2c8cdb) (w 0xf144c18ccd0b72 0xd3c51384990d12 0x7cc0a48e3315d2 0x3fc1ac85870c0a))))))) (q (q (q (q (q (q (w 0x19b412a84db144a 0xe644e780d31372 0x1dec3bf879e8ef7 0x95451280ff06b2) (w 0x32bc49085ca8ef7 0xe1c3a885a30b52 0x302c29b8af10ee2 0x1b4c36a8ef50486)) (q (w 0x3a44e38161199a 0x2ba45138541078a 0xd6433482151c66 0x26e433684db0bce) (w 0x1dec1cc89cf01a6 0x3fc2c381f30aea 0xc7c5dc40e9944a 0x3a40a485db17c6))) (q (q (w 0xfc1ac85910b0e 0xe6412a8a2501fe 0x3a63508a3c807f 0xfc50f8d391815) (w 0x1dec0748359144a 0x26e433684db0732 0x343c51341f381a6 0x18e40f983bd078a)) (q (w 0x273c51283590cba 0x2a220f9c03f0732 0x26ec65a82ff0552 0x38cc6648d1b0cce) (w 0x287c66681f30292 0x136c5128359007e 0x34c4dc866d04aa 0x16d452a8700807f)))) (q (q (q (w 0x17342678681077a 0x90c3698a271436 0x164463380e9034e 0x289407f835919be) (w 0x26e40f7866d09b6 0x13a41cc89cf01a6 0x90c51341f3807e 0x319c1c080e912a6)) (q (w 0x7bc33684db01fe 0xe644e780d31372 0x52401f863909d2 0xd6451281f30c76) (w 0x322c63a40d384aa 0xfc33c86390732 0x34c1ac81f30c5a 0xfe06c80ff144a))) (q (q (w 0x1c7c3a588650a5d 0x10fc4578c7f06ce 0x176c61385dd1d5e 0x17fc18e803f1baa) (w 0x3b6c17f8be10c76 0x1764682886681a7 0x3514006800b000e 0x34c5568c2717fe)) (q (w 0xc742ff85570c76 0x2bc459140d397c2 0x386429b803f1282 0x2ce431d8d9d074e) (w 0x199432e85b90bb6 0x36650f89ab0bee 0x2bc42af87bd0b45 0x14dc26689410ee2))))) (q (q (q (q (w 0x367470c8a15074e 0x176c2e68d4510e6 0x15d42e0803f0b72 0x2632074c0d90b26) (w 0x157c1c1843b00ee 0x1a3426689fd0ee2 0xe9c29b8575007e 0x1e3c6a28873142a)) (q (w 0x1c6e68e19158a 0x17046a2800d0016 0xc9a07fc0d90b26 0x18e43308689152a) (w 0x10e41eb835b0702 0x263455141498136 0x1f343e586b713be 0xf5c4ec806500ee))) (q (q (w 0x18e41c0898f163e 0xa5401f8d490cc2 0x2a742a18ac504fe 0x2bd40a485fb04ee) (w 0x16442c980e901fe 0x3fc10585c101b2 0xd6c2028e0a8293 0x1a0434286390702)) (q (w 0x7be00485910b82 0x1a1431c88770701 0x277c71e80770d02 0x16442e0803f0f96) (w 0x36414a814903de 0x2bd454e8543158a 0x3a42fd80ff04ee 0x1dc3e440e992d2)))) (q (q (q (w 0xfc0778165154e 0x1c5c0a0836681ff 0x3fc0dc80750e22 0x319c24d84af0202) (w 0x85401f86831982 0x198418d82cf05fe 0x17641c085f30c76 0xee42e685c10b22)) (q (w 0x1d606c80e91d72 0x3a2a06cc9ff0d05 0x18ec330896900ea 0x272c19b407581d2) (w 0x1d6069807481d3 0x263c07fc03f0319 0x52603a84610676 0xd920b2cb1d1559))) (q (q (w 0x11844c781ef807e 0x14bc3b387210676 0xfc230898f087e 0x7cc46a816483e7) (w 0x52603a814905fe 0x59601f887b1041 0x7ce559862b1559 0x1d40a4845d1412)) (q (w 0x90e16786608293 0x9565af85571ce5 0x1d40a4831f89d2 0xcec0f189da8293) (w 0x235450487e309d2 0x199a193c03f13ea 0x2552054c5930152 0xfc7078c6703b2)))))) (q (q (q (q (q (w 0x1184193845d0486 0x19f433d80a9087e 0x76654b88dc8153 0x282c17f813d1505) (w 0x75c460815703b2 0x1f7c443882113fe 0x3bfc4aa413d807e 0x19ec0548351027a)) (q (w 0xc9c22e803f0676 0x2a621f846106b6 0x7ca09ec5cd1565 0x1184193845d0152) (w 0x52418f8255087e 0x774582407580ea 0x16bc2018bfc8153 0x19fc2c889fe83b3))) (q (q (w 0x164433f87250cba 0x37542ed88b30cba 0x1f6a0f9cbcd1b6e 0x27ba054c5dd0152) (w 0x16a41fb8c6f0442 0x250457882631646 0x95630382a50487 0x37540f986390151)) (q (w 0x1a12054cbcd1b6e 0x176c562895304f2 0x22dc29b8242863f 0x19942c88381063e) (w 0x19a405482ff061e 0x22d445988570bce 0x150c45d863904da 0x375401f81f30c5a)))) (q (q (q (w 0x34c03a8bcd1b6e 0x133453282548153 0x22dc45d853710ae 0x19942c88381063e) (w 0x19a405487fd0642 0x9b445a88b30bce 0x18645e68db71baa 0x7cc31685430c72)) (q (w 0x2a603a803f01a6 0x15e433382ff1609 0x22cc01f89ff0b22 0x39bc25841f380ea) (w 0x1dd42ba83830cca 0x1acc45a8de10ac2 0x255c23684cd0ee2 0x220c069803f0c32))) (q (q (w 0x90e03a88bb0152 0x22bc2bc843f12a9 0x158212ac5050866 0x90c32e85751bc2) (w 0x2a42668771116a 0x90e01f807501a6 0x90a054c0a90a41 0x150405488bb0a6e)) (q (w 0x34c03a88b50b3e 0x32c428281f28153 0x17342d7806315a2 0x1d405488b7158a) (w 0x32c412a838083e7 0x22cc01f84e9080a 0x118c63f81888487 0xcec13c8dd50d9a))))) (q (q (q (q (w 0x18ec31c82430d0a 0x2b142d7806303e6 0x22dc2e6803f1166 0x15e20f9c0750152) (w 0xcec1b18d450e06 0x2a7417f8e8b0b22 0x34c45058a1f0c5a 0x22dc2e681f30a86)) (q (w 0x1d438887170152 0x14ba054c03f01a6 0x29443e540d389d2 0x2c14528899083e7) (w 0x1a4445f42438f96 0xc9e2798a5884ab 0x16a21acc9e51281 0x17ea1c3c1f903fa))) (q (q (w 0xef4267439988c2 0x12c65a587ca8867 0x1a3226dc0270289 0x162c2fe44f3847a) (w 0x18ae07981908af3 0xa6a333c5670cb9 0x1992336c211042a 0x1f2a33cc65d1752)) (q (w 0x1124298467b8f02 0x19f627884ce8a63 0x178610a863b0bc1 0x1f322c2c2df0b09) (w 0xf1425846cd8e82 0x1b561e284d28963 0x2a2a380cc710ced 0xcdc024801704be)))) (q (q (q (w 0x1f3435b86db034e 0xb1a12fc9411392 0x1c5c5b442c780fe 0x19f60ab867c8e07) (w 0xd043a8c03f0311 0x1c061a187008ef7 0x5d626e817509c1 0x22e450183c5058d)) (q (w 0x21ea3bfc7e9120a 0x4bc3ac479f8386 0xfc4a047a18252 0x19ee33d85a88f47) (w 0x232a3d2c03f1609 0x2f2c34647a982c2 0x1f8e12d892c8f7b 0x210e10785db1495))) (q (q (w 0x2e92432c2a91289 0x27ba433c93902c2 0x224c1138877807e 0x286c4b88866923f) (w 0x212c01f87a30d1a 0x924466891f06b6 0x23fc21c83bd030e 0x42a48fc43b072a)) (q (w 0x88404182c1067e 0xa3c58281890452 0x16e42fb85750ac6 0x1dc4131867b0b4e) (w 0x254e3e589df099a 0x241c7a588671199 0x286c578897112a6 0x212c01f87a30d1a))))))))) (q (q (q (q (q (q (q (q (w 0x10e41de818706b6 0xe5447f85430706 0x10ec1cb87570192 0x244c6dc8914872f) (w 0x15cc6d383a705fe 0x17f414b8295160a 0x13343b885630aea 0xe5c4498227007e)) (q (w 0xe5447f8383030e 0x144448f43978876 0xe542a183971ac6 0x2c5448943978876) (w 0x16e42038add0702 0x28ac48a8c670d0a 0x2a446d38a510676 0x1446478803f0f96))) (q (q (w 0x10e41c58397121a 0x10ec1ca88ff030e 0x10e40c38510872f 0x10ec1ca88ff0716) (w 0x224c0c385728a23 0x61c6d3486786b6 0x98c4f7491f922a 0x26461138953920e)) (q (w 0x1a141f48d8713fd 0x2e140318277063e 0x17345628c9d0b5e 0x23c42a188ff1322) (w 0x106401f835b1126 0x247c43389130152 0xef439c81c49323 0x16d43f58e070e2e)))) (q (q (q (w 0x14f45ad846306ce 0x17e42fb82ff05a6 0x3b6c68c8be10596 0x10644c8831d0b0e) (w 0x23c446e891f0152 0x219c489803f030e 0x1a1413c85b0838b 0x2aac58a8e668597)) (q (w 0x2c1419d8a2b05fe 0x244c01f88f11522 0x24346d3891510ce 0x319a18ec187038a) (w 0x2c1451582ff1cca 0xfc478831d1522 0x369c48a88671226 0xc760c381c5121a))) (q (q (w 0x6541d382870d09 0x7942c78c67029e 0x20342b78cc50672 0xc1c10e82df0bc2) (w 0x27bc416833b0d72 0x2624548868d160a 0xc7429e890704c6 0xfc1ad889311e2)) (q (w 0x369c48a88671226 0xa1e0c381c5121a 0x18ec1c08595074d 0x1a0c5558b151a56) (w 0x2c1419d8a2b05fe 0x219c48988f11522 0x254c0c38da7122a 0x224c14388ff044e))))) (q (q (q (q (w 0xfc0e2890d06b6 0x16dc21988cc863b 0x1d1c12d832f0a0a 0x2a443e689ef1456) (w 0x89c4a9831d09d2 0x2454143854311fe 0xfc0e2890d1b4e 0x7160c3835b1126)) (q (w 0x7144258187137d 0xd0c48a8505119a 0x624274803f1456 0x13ca143c03f030e) (w 0x112446e431d807e 0xcec34285b90bda 0x1c440c489150f22 0xfc0c388bb1b4e))) (q (q (w 0x1dc18e432f850e 0x16e42f6843f0a22 0x24543c8833b0d0a 0x229c6d387110312) (w 0x212c0c3887511de 0xcbc143803f038a 0x58463588cc850f 0x71442588f1029e)) (q (w 0x24342308396863b 0x29e44c1432f850e 0x61c1978077072f 0xcbe01f81c51096) (w 0x1c6417f815101d9 0x2d445d8882d06ae 0x16e448a84e919ce 0x17dc4d583a71bea)))) (q (q (q (w 0x159c5b68e210eae 0xf7c2a18097071a 0x23c47a586bb16c6 0xfc0e2884b030e) (w 0x1a32076c24908c2 0x2baa1abc03f14ea 0xe9c416891519ce 0xa5c14a89891b4e)) (q (w 0x169c2dc83991916 0x1dc21c843b077a 0x98c4a08af106ae 0xcbc46680ed120e) (w 0xfc0c388f108c2 0xd5a076c287121a 0x39ac0d3432f80fa 0x43c1808305067e))) (q (q (w 0x1f24582818912e2 0x28ea087c03f0d1a 0xcf435543a78202 0x10ce0d18e61066a) (w 0x1b6c4358e571d55 0x1a3435c89f90866 0xcbc4834433807e 0x3b43f581c51096)) (q (w 0x16e41a18676865f 0x14144a58c8b122a 0x20b42718d5d09d2 0x23340a7815107be) (w 0x61c4788983034e 0x1b4401f81c51096 0x1f438c8a010e2e 0x212a288c1c51096)))))) (q (q (q (q (q (w 0x69a2cac1c500fa 0xc742ca85a794f2 0xfc0e2884b030e 0xc7607687eb065e) (w 0x2d6458185430785 0x17343428c6708ba 0xd9448a882d0676 0x61c4788b51177a)) (q (w 0x1dc01f81c51096 0x1fac1978511063a 0x3b6143890d01da 0x23bc453808d09e5) (w 0x714425818710ea 0x10ca0c3c8bb007e 0xcfc18280850112 0x1c5c1b28367021e))) (q (q (w 0x61a087c03f0e22 0x2edc1b240ed81da 0x7161ef8e84830f 0x1b92143c4031951) (w 0x2eac259431d81be 0x10ce0848b12865f 0x4f2279c1eb15c5 0x10aa288ce7f1b0e)) (q (w 0x1f440b4595811a 0x1d5e18382e68dcb 0x20fa3f5c935171d 0x203679988010392) (w 0x363a416ca3711ad 0x20a2425c3651382 0xfc3e6415582aa 0x21d624e848a90cf)))) (q (q (q (w 0x19821a5c34b06c9 0x299c41f489390ea 0x2d545108594914f 0x22bc42588ac9177) (w 0x5e446a484b917e 0x280c22688da82f3 0x298c1f1853c889b 0x1b6c41f48cd8e1e)) (q (w 0xc0348f7c91bb 0x23be4a681a880d3 0x23c64188c07109d 0x23fe46c83c506a5) (w 0x66c3ef81c70dc9 0xea61d48c3a920f 0xc6e18d86310cbd 0x199232fc07711dd))) (q (q (w 0x100c21d48ef8642 0x205c41f490d887a 0x95612a88b89227 0x180e5b586031b1d) (w 0x272450d8a01066a 0x13bc4c181610da6 0x2ab42a2857e922b 0x121c09484b4923f)) (q (w 0x14046724941872a 0xddc31c80d89297 0xddc23b8e1081b3 0x1d620c8074929b) (w 0xefa13dc55504f5 0x18b43084953945e 0x262634a8d128c23 0x9624c8c69f06c9))))) (q (q (q (q (w 0x79c6534259852e 0x3661bf80d8934b 0x392298c69d0a61 0x24ac2ad40e58d32) (w 0x1d9649587648ab7 0x283a4d3c69d17cd 0x83c03449b98d36 0xdfe1bf894c80d3)) (q (w 0x2cf22e0c5c11655 0x2824559494d9c76 0x194634e86509377 0x195a349c693160d) (w 0xddc6dd46578d32 0x27060e18bbc937f 0x1f1a4e7c2551e0d 0x1a7c62b46918d22))) (q (q (w 0x1a5e34b87948d3f 0xd2a3cac5d90d09 0x1a84582434b807e 0x1c4e71d87128f8f) (w 0x172a0d8c1eb0361 0x9cc61945cb83f2 0x95612a884a93b3 0x39234dc69b159d)) (q (w 0x1a5438040e58c92 0x1a7634e8b0e8d2b 0x54a125c1250495 0x1f40c341538d32) (w 0x1a0c2088a9c830f 0x1c0618488368d33 0x10e2425c96d1889 0x20824edc9231b46)))) (q (q (q (w 0x53c72449e582ae 0xb1a4fac4d30996 0x10644608df102c2 0x280e20183e6858f) (w 0x1dba163c2c70fbd 0x18523b7c05900ba 0x170c4c2437186e2 0x3c6c2fb45c38686)) (q (w 0x18842e781d90bf6 0x5dc029819883b3 0xa0c0c9417782fa 0x20f44da884e8507) (w 0x283e7b4883a930b 0x200236ac1610da9 0x20fc46088870866 0x289672082689443))) (q (q (w 0x23620bec05902f9 0xb1e41f88af058e 0x21ca513c8a712a9 0x285424c8be3050a) (w 0x6f40ca83be90e7 0x28de380884c9457 0x28f64488309121d 0x292e4228d591099)) (q (w 0x1ec252cc1d91595 0x1fcc42487d5061a 0x20fc4228837109a 0x230447f88ae8f63) (w 0x1a7448748ff907e 0x29d636089a294e7 0x29de24c828517c5 0x69a53cc3091311))))))) (q (q (q (q (q (q (w 0x4645e84a83983a 0x2a2e0f583729513 0x20fa513ca27107d 0x13bc45f4a959c6a) (w 0x212404688b89547 0x3ae08c80ea954f 0x64a559c6351619 0x2a8c456417782ee)) (q (w 0x16bc13d85b69547 0x2b3e1f08d5284f7 0x1f7a571ccbd0b69 0x75e77f882103ae) (w 0x2bfe29f8bd704f5 0x13463188bdd09a1 0x1bdc06f82050c2d 0x2efc1f284af09c2))) (q (q (w 0x512318c9670906 0x2132581c03903d2 0x3432583c7f3062e 0x15146bc4b0f825a) (w 0xe022a2c38b155a 0x185a3cacc670f2a 0xacc24389410a82 0x27ee01f89fa9283)) (q (w 0x183a58aca010f45 0xc8425984af0ad2 0x2afc4844569824a 0xb440a24abf911e) (w 0xd0440e4b1d8296 0x2ce61318a809657 0x1faa59ec05d082d 0x58444247eb839a)))) (q (q (q (w 0x2d2e325868a9683 0x70e42481c31055 0xa7235ac6b50bd9 0x275a14ec27f017e) (w 0x237a343c9690d0e 0x24d2539c8bd14e6 0x2c6c00f49358682 0x237c0f187ec96b7)) (q (w 0x2d863008bba96bf 0xc041828e7b0d55 0x8fc11d856096d3 0xb2e2ea82ca8477) (w 0x192c71d82cf0d15 0x3022325c4991416 0x39f25bac4791c5e 0x1d540ec4b8b8a0e))) (q (q (w 0x1c5c16f87ac83b3 0x98c388892713de 0xb7c4f74b8f8686 0x1c4438b87ad125a) (w 0x1fc40ed8800974b 0x7840e988209753 0x2a844474bb19752 0x2ede13189749543)) (q (w 0x219a5ddc03f0d19 0x29dc3254bbd8d6e 0x173462f8aca8c97 0x16bc4bc85b694ef) (w 0x4f609e89aa92f3 0x11a4014840b09b9 0x6ea234ce250906 0x65208dc0950236))))) (q (q (q (q (w 0x2403380fd05aa 0x2f2e0b084d281fb 0xf320f9c1f30bdd 0x15341fb82750a66) (w 0x14ce03e823c879b 0x2f363f4807d1091 0x7cc34b8b37125d 0x236a5e8c5c5007e)) (q (w 0x2f445ebc84903a2 0x1a66316869897a3 0x2382299c5330d19 0x9c54c4bdd9b4e) (w 0xc6618c8ee89533 0x6522d0caad0b41 0x1c603882890822 0x16d2097c12f1659))) (q (q (w 0x2c42144c3e30842 0x114a596c0e301be 0xe544eb80590f66 0x15fa229c3df14c6) (w 0x12ac5f6849d07ae 0x108403247b3949e 0x24c58f83d700d6 0x90e12189e697cf)) (q (w 0x6346b0864f0a29 0x2ffe7c085b08c9f 0x18524f8c9f11091 0x6ea3cbcd830f2e) (w 0x1f5a605c1690122 0x3a606ca390952 0x49c0958d9103be 0x335c317895c83bf)))) (q (q (q (w 0x120c5ae81b5164e 0xd320dac483147e 0xe0251fcd511a8a 0xe543434c1d921a) (w 0x2ab2618c01f185b 0x304e00f8c311826 0x18bc25783710cc1 0x30ce1c08c3188f2)) (q (w 0x397c1ea8b6d04d1 0x35f43324b6d88b2 0x28d45dc45938b26 0x315e0f38c0a946b) (w 0x307262fcda713a1 0x132a082c395020a 0x5fc41449c5938a 0x2fc423c810482ff))) (q (q (w 0x199e33384aa983b 0x1baa1b8c3710cc5 0x21b2375c4ab0ace 0x31ae0fc81fd1a6a) (w 0x14ba638c6230965 0x37ac73547638ec6 0x32a60e28f4a994f 0x32b601f83071609)) (q (w 0x254427584450e59 0x1d2c6008ba71ac2 0xc4c5824caf8f9a 0x2e9c20080ac960b) (w 0x1b144aa8951026e 0x12fc4d940ad8f9a 0x1e9209bc1e1062e 0xfc388440183ba)))))) (q (q (q (q (q (w 0x134a4d9c7170d8b 0x1d1c0ad86db01a2 0x28642134cb38f9a 0x139c27083bd09d2) (w 0x1d6c06984dc9433 0x69c1a986d1077a 0x4a069ca19029e 0x30641a480cd02be)) (q (w 0xd940d481a70156 0x25c43638a0106ce 0x14bc3b3875d0e42 0x25da009c07d09de) (w 0x272c60340ab87f6 0x32e0658ad0819b 0x21aa1a4cc15174d 0xfc36d818d065a))) (q (q (w 0x138c1de8b8086cb 0x1b1e517850508da 0x20222a2c3770a89 0x1b3454349778b5e) (w 0x272e19d8d3e8d9b 0x63601f8dd70319 0x28661a18be91311 0x1fe03f8b7f16dd)) (q (w 0x281a4f5c9eb01d9 0x10c25b7c4eb09da 0x12ac51a8d910372 0x3ccc5d48559095e) (w 0x11b40de81411002 0xcfc4fc44318832 0x27bc5408945043e 0x1324045806504b6)))) (q (q (q (w 0x1d042128429077a 0x2692045c04310ce 0x10fc04540fd81fa 0x200c3fd83831712) (w 0x6f41ad87f90d42 0x2004799809102d2 0x12ac5d4814100ce 0x311c3fb408b88da)) (q (w 0x22c6c884b50736 0x1fec3fa835b0ff2 0x3ccc5d486a11006 0x201c23681bd1002) (w 0x1fd4620408b8862 0x10c635088030ff6 0x10c225ac69901d9 0x32438681bb00ee))) (q (q (w 0x10c679981bd0fee 0x10c404a8d910375 0x3ccc0de835b0ff2 0xaa454f886a8863) (w 0xb44076848b165e 0x63c00f8c670a0e 0x19c08081951e92 0x2014218800918ae)) (q (w 0x3ccc1ad87f90d42 0xb4620c84c3037a 0x16e42e68bcf1015 0x134c1e288090d0a) (w 0x18a43c8874709d2 0x53c35087110f9a 0xaa41ac42d185a2 0x2f8c33f80ed0c32))))) (q (q (q (q (w 0x2f3c1b085b91bae 0x1c443c8868d0e42 0x127451a44318d42 0x19fc2fc83810b16) (w 0x20222c5cc8d0bf6 0x162c2dc85cd15da 0x10c440582971446 0x1e0420c87f9100a)) (q (w 0xd82218c6a10f96 0x319c03d8b65153e 0x1fe44028431003e 0x365c19d84190986) (w 0x1a343908351069e 0xb44799835b0d42 0x5044008ba90116 0x16d412d8ba480f7))) (q (q (w 0x1a541de88090b72 0x13bc3508b7316e2 0x1fe4045807b1022 0x1ee4008f3306b6) (w 0x2434045c06f1711 0x2abc40342d188b6 0x12ac218c383072a 0x1fe423c87730a6a)) (q (w 0xe2c5ce445b86b6 0x1fda2c5c96d0702 0x2e240338d911b52 0x1a5604c8b9d188a) (w 0x201c2a1853712ed 0x3b41ca8431085a 0x25d44b98808872b 0x10b66a78807176e)))) (q (q (q (w 0x150c1f18d911475 0xe5421e842d0a7a 0x7cc2f685750b72 0x1a5421f84611016) (w 0x1fe4402858b08b6 0x1c443c8868d13fa 0xb441ad87cb12be 0x148407643958132)) (q (w 0x1ec1ca87fc885b 0x6f40a08f331752 0x1fda03dc8010d42 0x12bc0dd8485012a) (w 0xaa449643959b22 0x1414076825b1022 0x2b5465f83e500ca 0x20245c788108863))) (q (q (w 0x14141bf80fc88b7 0x244033843108b6 0x1ec3ff816b072a 0x3ccc5d4835b0ff2) (w 0x20040de81410d42 0x140c27f895c872b 0x116e4c580ec8863 0x20fa28dc51b01d9)) (q (w 0x3b2290c84d13ce 0x8d4481468d9416 0xb5c330423580fa 0x185e30b80ec8d2b) (w 0x1a662fd8c8d1375 0x39d2350ce2501d9 0x26bc076470d94ca 0x1fd600f8be28f9b)))))))) (q (q (q (q (q (q (q (w 0x3b23fdca4f1d59 0x70c0c448039af6 0x30da0c4c03f12fe 0x1c443a986290f72) (w 0x2342d341c3807e 0x369c45f45a7807e 0x3a402c5a70e23 0xfc1b0497383c6)) (q (w 0x1f540ee89f086c3 0x7ca0eec7f3109e 0x9f462d41f3807e 0x3474482427f84fe) (w 0x5841a183348fe7 0xf846738f5c92ef 0xaa414587bc9317 0x3b2145c03f10ca))) (q (q (w 0x120c07647bd942e 0xade30082b68907 0x3b2157c2af01d9 0x18d407642b18562) (w 0x184e30980ec8c6b 0x3b230ac61501d9 0x180429e453f8a7e 0x183630680ec8a7b)) (q (w 0x122a1b3c03f06cd 0xfc296448b8c02 0x18b631680ec8a5b 0x1962319c63301d9) (w 0xfc32a4659807e 0x11e623c80ec8cab 0x3b2240c48101d9 0x121c07644898912)))) (q (q (q (w 0x17b601f85ec890f 0x19c22f4c03f0bd1 0xfc33b4671807e 0x17ae01f85ea8cef) (w 0x14ba339c03f0ce5 0xfc33a452f807e 0x18be31780ec8ceb 0xd8a159c2b301d9)) (q (w 0xfc2f74363807e 0x1f2601f87c88bdf 0x3b240fc03f103d 0x18042a149af9636) (w 0x27be3008b4c8a87 0x3b24f8c03f1ac1 0xfc4354a0b97de 0x285e5f580ec90d7))) (q (q (w 0x3162527cc9701d9 0x180463a4a9f8c02 0x2c6e60b80ec95db 0x3b25a6cca101d9) (w 0xfc47c4b659912 0x29605280ec91f3 0x1f2a266c03f0999 0xfc5b847cb807e)) (q (w 0x251601f894496e3 0x3b25bfcc0901d9 0xfc36d4b4f969e 0x2e963008d0a8db7) (w 0x31da5d4cc9b01d9 0x24640764be38c02 0x2c8659080ec9233 0x3b25f4c60119c9))))) (q (q (q (q (w 0x36d40764beb9b56 0x302601f8dea97df 0x1bb260acd1501d9 0x267407646ed807e) (w 0x254601f8950933b 0x2532561c03f1585 0x1804320494d8c02 0x267e300899e8c83)) (q (w 0x255a3bac03f0ee9 0x28540764957807e 0x305e62580ec942b 0x3b261bcd6501d9) (w 0xfc4aa46ef8dde 0x146601f851892ab 0x3b2620c6011a81 0x1dcc0764a9d953a))) (q (q (w 0x1f5e3eb80ec8ee7 0x1d4a623cd8101d9 0x389c0764753807e 0x2d765ae80ec9897) (w 0x249a62cce2301d9 0x12640764927807e 0x31d665280ec8933 0x3b2536c03f14d9)) (q (w 0xfc2e34c779bba 0x147e01f851e8b8f 0x2a021f9c03f07e5 0xfc7524a81807e) (w 0x123e01f848e9913 0x2a5a542c03f1509 0xfc24b4a97807e 0x190e3008642892f)))) (q (q (q (w 0x258a64bc6011ecd 0xfc6ef4963807e 0x41e01f81069937 0x3b2472c8e501d9) (w 0x14a40764ca19a76 0xf0e30083c28a53 0x252a589c03f1625 0x1e2c076494b8c02)) (q (w 0xd1e30083468f17 0x3b2010c03f0041 0xfc35e42418482 0x7e00f80ec8d7b) (w 0x45a379c03f0de5 0x11f40764117807e 0x259e4b380ec88fb 0x3b2364c6c901d9))) (q (q (w 0xfc314495d92ba 0x218643080ec8c53 0x752389c6010e25 0x18045c841d5807e) (w 0x300601f8c009723 0x2dea11ec03f0479 0xfc61f4b7b807e 0x2c2e3008b0a987f)) (q (w 0x3b2308c61101d9 0x18043224a1f943e 0x1e7e01f879e8c8b 0x21924e0c03f1381) (w 0xfc12f4865807e 0x10ce01f843284bf 0x3b243dc03f10f5 0xfc33d49ed93da)))))) (q (q (q (q (q (w 0x12c601f84b08cf7 0x2372624c03f1891 0xc6c07648dd807e 0x224e30088928637) (w 0xc9e076803f064d 0x23321acc03f06b1 0xfc3f548cd8c02 0x61e01f81868fd7)) (q (w 0x21d2506ca0d01d9 0xfc54146018c02 0x1a2e34580ec90eb 0x3b2541cb4b01d9) (w 0x2d6c07646318c62 0x2bfe57f80ec9697 0x3b2559cab301d9 0x21cc07644d189a2))) (q (q (w 0x2d6e01f8bc890e7 0x292a5e4c03f1955 0xfc1cb4a4b807e 0x289e01f8a26872f) (w 0x2882652ccbf01d9 0x25040764a21807e 0x1ad601f86b49283 0x3b249ac03f1269)) (q (w 0xfc55f45c38b86 0x304e60980ec957f 0x2c125c5cb8b01d9 0xfc0094b05807e) (w 0x14ce01f85328027 0x3b259cc03f1671 0xfc09b41b5836a 0x1e5e3cb80ec826f)))) (q (q (q (w 0x90a3b1c03f0ec5 0xfc3274243807e 0x32ae01f8cae8c9f 0x3b2606cc0d01d9) (w 0x3074076437186e2 0x192e32580ec983b 0x3b2618cc3101d9 0x32440764b7596ea)) (q (w 0x25e601f89789923 0x329a234c46901d9 0xfc5c74ca7807e 0x2b601f80ac971f) (w 0x34a375c6eb01d9 0xfc65940d3807e 0x35e01f80d6995f 0x1b320dbc1b701d9))) (q (q (w 0xfc50c46cd807e 0x286661980ec807f 0x3b2218c43101d9 0x3c0c07647f58fea) (w 0x160c139897481db 0xeac3918777040e 0x277c2f685ef07fe 0x23cc454887914a2)) (q (w 0x160e19f81ee84e7 0x1c8418283010d56 0x1dde2b486648e47 0x34d2619c3210496) (w 0x83c4b54cb38a6e 0x32d679e88e092d7 0x3a9a65bc30701fd 0x176431f4cb980be))))) (q (q (q (q (w 0x18fe10c86850d06 0x32f63e585371c9d 0x17b2339c3430ce5 0x32fe424883f12b6) (w 0x21144238a331645 0x332652885ec9983 0xa9458482c506b1 0x6aa162cbbb0d72)) (q (w 0x15dc63147058e0a 0x17b41d485ea98c7 0x33360f0807a8753 0xc1c66dc2a910d5) (w 0x337e405889119bb 0x221a672c2a91791 0x221a678c7f903c2 0x78c4434cf783b6))) (q (q (w 0x302c4c088529a0b 0x2a2e01e811f1516 0x6ec05f80670239 0x222c5458c669a17) (w 0x34143ec85e31517 0x6f46788cf71032 0x374431588529a1b 0x2ce0598091012a)) (q (w 0x38fc0a54d119932 0x34440b4811d1bfa 0x344644580f708c6 0x4746c4824d0285) (w 0x6644d2834f06a2 0x50e05980bd1a22 0x6ec6e881831605 0x2cc0a18067023a)))) (q (q (q (w 0x60c08e8b028167 0x2fc68580671ba2 0x3cc0a240b38166 0x24404a811d10a6) (w 0x3bac6c440b38166 0xe401d8dd11dba 0x34340de85e30166 0x33de67b88188287)) (q (w 0x1f620a1ccf10286 0x50e0a18d059a0a 0x3262685c27d06a9 0x4740a54d0d837a) (w 0x6f42f18d0d02d2 0x2544294d0d99ee 0x344e2f18d118122 0x53467b8d0d01e6))) (q (q (w 0x118c71f414d837a 0x214a686c0bd017e 0x51407981830236 0x33dc03381bd023a) (w 0x342c498411b8bc6 0x2440b480bd136e 0x50c0de85e3023a 0x53409d811b19ee)) (q (w 0x1ad47448dd2823b 0x6ec0b58343193e 0x362444885e31816 0x93421f896d08c6) (w 0x225c44580bd017e 0x46c0a682ff0286 0x4740a280f7163a 0x3cc6898cf7037a))))))) (q (q (q (q (q (w 0x33dc0de811d028a 0x214c1ed84168237 0x3dc07982850702 0x13bc0c88195110a) (w 0x225c0de888b09d2 0x64208eccf70286 0x34445ae80f3003e 0xcec4f185e3023e)) (q (w 0x33dc0a18897037a 0x214c02d80708277 0x63c07b80f30702 0x1c667b81bd1116) (w 0x4ee2f180990275 0x2254443811d00e2 0x644274813a80e3 0x1c46c480f51262))) (q (q (w 0x1c644a8cf7037a 0x1c402c82db10a5 0x2dc01d8039007a 0x1c608d80af016a) (w 0x22442dd83c50e15 0xa1452a85fb111e 0x36241918694823b 0x339c6588885023a)) (q (w 0x3cc44189310322 0x344404880991ba2 0x6f444580710bc6 0xf467b8143112e) (w 0x2dc03b803b0072 0x1c608d80af016a 0x326205bc2cf0651 0x33dc0de85e31ba2)))) (q (q (q (w 0x3414038811b0072 0x1f2208dccf100e3 0xd0c07f411d80ee 0x2bb209dc11b112e) (w 0x19ac4aa414d8706 0x316435085f68b77 0x178e10b89ff0bb6 0x259a335c27d1085)) (q (w 0x2bd455684630052 0x178c342827d191a 0xa62ed8b4f042e 0x34f22f1c08113f5) (w 0xbfc3d2469588ca 0x75c35ac6650d43 0x85c4ff85910d2a 0x1392385c5050bb6))) (q (q (w 0xaa454b8609029e 0x299430c8af50806 0xcec2c88c51099a 0x85c01485db0d0a) (w 0x9f42fc870b16ee 0x13962ed870b0d0a 0xa4272866b1881 0x3bc418483608cd7)) (q (w 0xaa435c83330e42 0x1394620833b1776 0xae41c0470b8052 0x1c2c2d885670196) (w 0x9e43358c8d0bf2 0x13944a58c4104fa 0xa62ed82170052 0x2b4a065c07713f5))))) (q (q (w 0x2ec4231811f037a 0x85c0eb83bf1bfe 0x85419483510bb6 0x10ea15cc2dd041e) (w 0x17dc1538c8b0372 0xa5455685c1131e 0x1a6400f8c130c66 0x85c62086850d02)) (w 0xae601482b90bb6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,20771215915287549316700694248943771665),(10,3033037474736217297268485768767508926985019406),(15,121510666289266),(16,9150620989089882620001),(17,8892371089404626256054),(20,1139543211574140983),(21,1171591),(26,1139531115805253786),(27,117112015798416),(31,14020966784797604806688),(34,309515236545801049819280826397),(52,53199119357152700186869899),(56,100065826226209),(57,1139531115805270173),(58,139104932995279),(61,83568990887960),(63,100955857835763100998164497),(69,515045021133498247701884706958),(78,1040455772629549190),(80,510079659085119510680716787846),(81,55012729447506277779521672),(82,1139527814250438770),(84,139104932995150),(85,2515288693821595278891962281033762),(86,8275470735617141511000922999955473),(89,42041297947469305047510936610424291382),(91,1116996623853338792),(92,71334740848004539675189385),(93,76473708761182573486997692),(101,9597411383),(102,1418651476888363022),(105,542281209391555010140188172302),(107,32988167667738),(108,1139547609620979900),(109,8117414157133615882380),(114,1035928528602734689),(116,157783945461786),(117,7748434236364347834515),(118,136901345615986),(119,9335174030106943537182),(120,1139544862318485692),(125,29058482190),(126,4462655047742924050855373231497355),(127,4026990624),(130,8523350638987691802726),(131,9150666050926625734753),(133,29922832695026112912244742),(135,30226060373197189734989855),(137,14462490561363849658374),(139,1441288232415461408),(141,12214255649),(142,78617229123606),(151,115462613950599),(155,66526963695641),(157,138550679371830),(158,76473450479742294387392700),(160,10201727009),(161,139100435169313),(164,9335174030109292347470),(166,119860995448903),(169,2454456318477612327340725481234461),(170,916146356987535491015058538524),(178,1441237649108434976),(184,255045873673483131460744527882),(186,8117553796209922244754),(187,544759510679432752772762730642),(188,15369224225),(190,981871590588432527),(191,104580717175511742178615378),(192,921139219441970303187357696050),(195,270233571908861969),(196,131951999811696),(198,1116992773347049504),(208,120410617757789),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,1288046537603203086),(214,5756041752418271895585),(215,981868287690743863),(216,5132046385739734056614862401945740),(217,129207784521866),(218,75264524642106118400893042),(219,121510330515570),(223,1288059732078338073),(224,86871888756769),(225,4612203982968177786906),(226,8670996659618042208395),(227,86871620321313),(234,508963937866530830),(235,10470162465),(236,72846451628441024945823924),(238,623994321178864289907238109214),(239,5866744738157469376545),(247,21475328032),(249,7584153680),(250,80273610948643),(253,1085496716705276043),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,194621209362531),(278,6125540270296067348021251699720226),(280,1044962120432017543),(281,100066833784966),(282,623991297609499745580444991505),(283,126456052375686),(285,1612345298024603689),(286,130869909619354619324129294),(288,120408805367922),(289,544997683829014560),(290,100067437764751),(292,1085487920612253835),(293,1121528264047124633),(298,623994323392716757737153200160),(300,8892371075658583056529),(303,145657469730896576173971670838614411132946),(308,11544125578),(309,15704883371),(311,1040451924338589843),(312,932325396946477086),(313,578521232267633675277685002300273474306088),(317,1058470170803470504),(319,544757696995631995089851752600),(321,76170444013849974603464852),(323,7564079388915934544008),(324,1062978718636040331),(325,517944195462381583),(334,72543223819644666194804872),(335,14832803990),(337,1878064273109434418),(339,15638012054),(342,11289920813158069854226),(343,100617462112370),(344,99517816004722),(345,100617327632498),(346,100067639189650),(347,98968060182643),(348,9335169526507382431777),(351,8412701699742960402574),(354,63229099917365),(355,579421832443497172223551733792),(357,1139539913509404845),(360,62569475050789542951002254),(365,1269907),(373,12416606354),(374,1040418382992457758),(379,14698045463),(385,126456051793959),(389,1085481323139809415),(396,55315034689386229911437448),(397,9187564043223428407410),(398,120960977133715),(399,9335137998015013953709),(403,1032495794575179479080858001434),(407,1504284744283185166),(419,69521278336081311319507059),(420,136129065463146919049809389030130734678022),(421,11807051246232075632672),(422,1121528813870399654),(425,24181431311140196295327758),(427,876558),(428,63779392602162),(432,21475328056),(433,175925887434784),(434,252231817850249238),(435,21475295264),(440,9187577554573878026354),(441,720662262310920328),(444,136351656443936),(446,1117005969499996192),(447,139102919499930),(451,199018785882147),(452,1468216364308684806),(455,8634058074443668545626),(458,10200817688),(459,50029926801422),(460,1085497266461343889),(467,15503843351),(468,7464223873909382567510261274869794),(470,12987016787981905813536),(472,1117012566569861152),(476,128103306305670),(479,10604478497),(481,9335169526511544582259),(483,127007620407462),(486,2211005499581924213504224828604426),(487,12175328513094859710474),(488,12175328519691929477130),(501,8634062630277010899082),(505,436899196801646618),(508,1504253408134668358),(510,1666466566462398514),(512,3758301201),(521,827016490425324027076103684110),(522,138554573168781),(527,1080990366620844071),(528,114363102224523),(530,1504246261309063238),(531,1504246261309063182),(532,1504246261309030414),(533,1504245711217672206),(534,1139547610090487922),(536,8523422704279586316402),(537,409857804808216601),(547,1121530463741853896),(550,131955220938833),(553,71032915325062643283583115),(557,124259512238194),(561,1085492868750647441),(564,986403231184846962),(565,131955691233424),(567,57491443542417847953778846112267059206),(569,1522266157712302098),(570,794653),(572,14295916658),(574,8634067138824910782578),(575,10268827783),(576,117112149532786),(577,14698569842),(579,14161174642),(580,120410684416114),(581,981901281160478835),(583,355817358729936913),(587,20605488388512722794080815482061471776),(588,1139547609687883890),(600,486447589735653418),(602,1139547608681250930),(608,297135835857880420980431011864),(613,1558296054712647754),(614,420),(615,1558296054712582170),(616,136904365744242),(617,1558295504352788506),(619,13893034119),(621,5903647235703502340231),(633,7416298266895443984529),(634,123315045737123898500644930),(635,9298240006267967209515),(637,2515266406971510306941989988876316),(647,10671095862),(648,9335137998015148032176),(650,563013731606028348),(651,13490380935),(652,29319845686869884500394006),(653,126035128894307208792604703),(654,1288079523354763281),(655,43432857034774),(656,9150296677684942733342),(659,1925349),(660,139102516559986),(661,8855419053355559501905),(662,1585320401323098144),(663,1585320401323032608),(664,12987016787981637378080),(665,3689646071011162185745),(668,194620672491619),(669,194621209395299),(670,15705333875),(671,129208120270962),(672,15705358563),(673,15436898419),(674,1085492868415037579),(685,1053963273782313099),(686,7859263322892843270280),(692,1121524415823536281),(693,124807925784691),(697,8120623136),(700,1085494517749383337),(702,103916265373852),(703,8892357580805170086086),(704,1612371136950886438),(705,21475205152),(706,59822521210098784730594229708680224808),(709,8412670174545703067793),(713,136905372598441),(714,1504245711217672223),(715,1117024664621465768),(716,1080992019109970070),(717,623996742093032377854448730280),(718,1117024664621220021),(720,5030634339535196795101708847538374),(723,43432857034778),(733,4612212999513684181024),(736,9150670557827942711496),(737,4612199482117329248270),(738,136350046027809),(739,517249969260297448407461202620828797698114),(740,307042076882487431396084695084),(741,2515296122368783587791313867784198),(744,9187564045425672847533),(747,1058470171004977307),(750,1121528812594897041),(752,9335174029561348718773),(753,56630150881297),(754,1135039063399170220),(756,1657386792527921232),(757,202317723697256),(758,202317723697232),(759,202317723664464),(760,1121530463809020113),(767,1139547611097522345),(768,1103501769634365555),(769,63145347823026137458639241922992300063),(770,1139543211641249949),(774,134705409843314),(775,9187428909396083916950),(776,1139547610090717298),(777,134155586650226),(778,134154512908402),(779,124258908258418),(784,129207784546474),(785,1049465170840576134),(786,8855491084563197567006),(787,297140974714950986839901093940),(788,50583642456090),(789,66496823744058005826723980),(790,139104933027954),(791,136905641074802),(792,129207382007922),(793,139104664330354),(794,139104664068210),(795,981896329801457810),(799,9335137989766931775669),(800,9150688572223633391731),(801,1117027409843110003),(802,1135041810433212531),(803,1135043461982617780),(805,139104932823154),(807,37783396411922746918273056),(808,4169432588351825379360),(809,626472622171585122908306514120),(810,1693419988130267192),(811,36574286124867380446691360),(812,1693419987324829752),(815,1589849285690908694),(819,1121530463137849554),(822,16107610289),(823,127007485673606),(824,1711436585663037532),(825,208915598835820),(826,1711436585662906428),(827,1711436585126035516),(828,1121523862779265176),(829,58830449360938),(830,1558298803491651613),(835,127007553347782),(837,76473745596093685287944306),(838,139104932528242),(839,10552519481748491984928),(840,563013732679901276),(841,37783211944482009621430304),(842,8892393620596902437009),(843,66528037625936),(845,9335043359741414146080),(846,508960090113040416),(847,508963937866678304),(848,1515552),(849,14351864145614343323654),(850,4169211879530732658710),(851,14499438098204019736582),(852,981870487184031777),(853,14315123789751604543522),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,16712007712),(859,3514655),(860,3547451),(861,1058466322915647630),(862,3579082724901046714385),(863,3186959),(864,113260302041103),(866,413),(867,61484137663792735386492122205717807131),(868,9335174026808475754610),(870,481935193277063238),(871,13872496542763753201720),(872,3383583),(874,12765628834200420999199),(876,1044936279223894046),(877,17594266632214),(878,14647165183078376472610),(879,14794739135668052885538),(880,3187043),(881,114363102445583),(882,171154380106678289),(883,14647165200672710262850),(884,7261726632732959085979889155498082),(885,1049465720864686194),(886,32988167667726),(887,134155586986098),(888,927828395126538267),(889,56628540162062),(891,98416425255046),(892,282280554095039643588122443799),(894,1080950782457413659),(895,85768349671451),(896,819742001720664094),(897,226507515756569),(898,16624574865262352122691598),(899,3547447),(900,3383611),(902,4694475664285441633123424192337446827991564322),(903,127008761307302),(904,138552290164768),(905,76171514195260714602004595),(906,80273610948675),(909,5132014178744612506526785484234889),(912,3547457),(913,130880535097076109283704864),(914,1035949424961503432),(915,7674777888648294695046),(916,80273610948709),(917,711649014735487006),(918,15052993570294320398402),(920,3187019),(921,127558852591799),(922,1035908187906162790),(923,127558852616375),(924,3383631),(927,3481935),(928,3514703),(931,3514715),(933,3514721),(934,3383643),(935,1292583126337929242),(936,491552),(937,4026941466),(938,1085496717980950733),(939,1396146123604959254),(940,1080944184179867760),(943,76171476932436709029068832),(945,4169432588352093814816),(946,990912328639283339),(948,1116972981198831736),(950,6510010393),(951,8412701700842337722507),(952,3449191),(953,15168348274),(954,517972787932479526),(955,1121523313157791897),(957,262173),(958,1896045683048497174),(959,39881586467469552325583787078661169178),(960,3481963),(961,9335174030109359808685),(962,344403642784541989143871934271339628847118),(965,74962293205176722878677106),(967,1053922586415644778),(969,7674638245172531699743),(970,76473450448206100000374941),(971,74961555222847426265235570),(972,616564261504849560192244039702),(974,120960977617043),(975,175925618794525),(976,1080964526017429616),(977,416),(978,458784),(980,1080983764852793371),(982,21475860536),(984,614090803521047510010643480606),(985,75264672261088106744578187),(986,563003285842886688),(987,4612122917624390877215),(989,7674566194725924208775),(990,1062978720179241074),(993,15200662114420499546144),(994,1121530461661241528),(995,6510018592),(996,17594266599438),(997,424),(998,1139547609016713330),(999,128108541395150),(1000,1396182411850997810),(1001,7637672709877644050571),(1003,1017928976721657970),(1009,11476639794),(1013,355817357991690257),(1017,9150666053128802877545),(1018,9335174027361251868786),(1019,684627416971264024),(1021,76473745650164370754699433),(1025,10067533938),(1026,1135020357942763546),(1030,10604445729),(1035,171154380106678286),(1039,252219173399347214),(1046,1053968764360220768),(1050,1414199008578387997),(1057,9335169526511208628397),(1061,1026937277165740167),(1065,819735405792378934),(1066,1288047087694618646),(1068,927821796849270862),(1070,981864992377716826),(1072,10671513714),(1074,63225609928730),(1075,428),(1077,30790016974870),(1079,563016481458978920),(1081,626472923923406661850783613042),(1082,29319698112917294823981070),(1083,344102),(1085,175925618802717),(1087,1135006073687965820),(1097,9187460449436949430387),(1107,1135026963468754974),(1117,2914918868503589281814),(1126,8523328098445674242163),(1134,711621519830368278),(1138,124257096065138),(1143,136904768413849),(1144,86447493973113646958772238),(1146,9298240006262598221958),(1148,66528238829624),(1151,4746623651377128618673754375143438),(1155,5608458769533153566742),(1158,113813212414094),(1161,5829603493749314469902),(1162,309519770017737200166794158094),(1164,14698463346),(1165,13429788191944845393964),(1166,12322934001327489499206),(1167,8892357580805170053259),(1168,196819561537571),(1169,113813011112078),(1170,1720391),(1171,7181140018),(1172,2629919),(1173,990912328639307915),(1174,8389017642),(1175,1117019159009239136),(1176,56825306493165181198278796),(1177,126454307012669),(1178,19260506141),(1179,1117024659184681049),(1180,1288079523354763286),(1181,86447346669378134168313878),(1182,770202407363797126),(1183,1058459725644046478),(1184,1053956124540297330),(1185,1058466873409265803),(1186,3355787290),(1187,3383599),(1188,1585320401054597151),(1189,9335169526510470668403),(1190,1135044010866090099),(1191,75264524642054434038972448),(1192,53332220182560),(1193,9335038905074752634913),(1194,53332488618016),(1195,63779392733266),(1196,121510666248348),(1197,8855148803293056737310),(1198,8523422703179605311602),(1199,3481959),(1200,1058472916629209118),(1201,66527433523256),(1202,1058466873409683663),(1203,120960977551474),(1204,13960339591),(1205,9298244509315087335593),(1206,1026937277300465809),(1207,8634058125027579117706),(1208,3547423),(1209,5387097863744826122273),(1210,166033168457770),(1211,1414199008578387999),(1212,8670987639217533353998),(1213,113260301500449),(1214,2482463),(1215,131951865233469),(1216,13490135175),(1217,1288079523354763278),(1218,76170370127759848178450462),(1219,100954604024655382099796042),(1220,175930249510944),(1221,68916852337807882366197899),(1222,20267753486),(1223,10604380193),(1224,175929444237344),(1225,827014676003959742973000204302),(1226,1396182408629731366),(1227,626472622171585122908642083016),(1228,13892837511),(1229,14027399318),(1230,1017933924523982962),(1231,121510196109427),(1232,72846267160992591470190726),(1233,189168778616193038),(1234,8117283551094550700171),(1235,1855545175393804320),(1236,2629947),(1237,1139543212648366288),(1238,94909310735715788762038298),(1239,120410080493682),(1240,3121505),(1241,321),(1242,563003285842821152),(1244,175929980952608),(1245,1139540462124204220),(1246,360331405865336846),(1247,126458669998286),(1248,17044376526862),(1249,101711335620639),(1250,1589821252104241226),(1251,10552519480644684996622),(1252,3416379),(1253,111230510555992018222112829),(1254,76169041899136147046129718),(1255,940910601039015841510602686524),(1256,1134987379708313724),(1257,80273610948704),(1258,1085494518957400233),(1259,127007553347786),(1260,13430670897469796474912),(1261,8744783628215493673102),(1262,810742502202261534),(1263,3481903),(1264,986375739971518560),(1265,563016481593065532),(1266,85768350162971),(1267,544988887132012576),(1268,1396217593001721878),(1269,1058472919313989746),(1270,1058473471284396146),(1271,1135044010866016371),(1272,53332488683552),(1273,111230326070596813047300186),(1274,856711332602670283501880361034),(1275,2547999),(1276,247607957162471252242194317318),(1277,6912663566),(1278,3547439),(1279,1139536064883155144),(1280,3416445),(1281,1053962173599563979),(1282,136351656443961),(1283,14315123807345938333762),(1284,16980418748),(1285,9298276030116244635762),(1286,15369388146),(1287,981897979068268571),(1288,14698070163),(1289,1139543212446843085),(1290,1139547610090455154),(1291,1121511768218574962),(1292,1121521665232666738),(1293,3416411),(1294,114363102470286),(1295,139104932921458),(1296,8043600158141165862944),(1297,1139543210634641553),(1298,819754100241825963),(1299,9298140884735168348190),(1300,16912711741),(1301,8117414156033902870561),(1302,13208413754460270542886),(1303,1139531116342124698),(1304,981872140075745370),(1305,8633787858466026315806),(1306,126457931768014),(1307,1116992773749678110),(1308,1040455772025569414),(1309,15503843478),(1310,1117024661197946937),(1311,75264524642111064458494120),(1312,544988887400448032),(1313,9334975834338937225364),(1314,1085495067505434797),(1315,14295416979),(1316,563012083009732650),(1317,931005871429635980159749652510),(1318,68727060914256),(1319,623996741871657937073956601970),(1320,3481969),(1321,138553096110173),(1323,1135039063399211180),(1324,626470506330030860124707995828),(1325,113813011087375),(1326,8855364983771751915550),(1327,1396179110161997862),(1328,1414199009651957786),(1329,127007486197902),(1330,3449203),(1331,9298140884736309698590),(1332,136351858475181),(1333,101716705247376),(1334,436899197002973213),(1335,9150566928848098377817),(1336,1035947773277192231),(1337,9150666037728257966112),(1338,62265509529822132948951066),(1339,76473450479738995382894798),(1340,1441220608355917856),(1341,113813010628743),(1342,7674750867052342616200),(1343,113812742193233),(1344,4026875930),(1345,9335174022960654942322),(1346,871584749913088801011032358944),(1347,12322906976431257542726),(1348,6789108968389117878408),(1349,5131996854233265222068037177450550),(1350,954879131560116373),(1351,3416435),(1352,7583793184),(1353,1117021357562339383),(1354,113260301647887),(1355,63225945579546),(1356,114363102060679),(1357,64078972100324597892792456),(1358,1139547610761625714),(1359,9335169523761758765171),(1360,8634112154473641828406),(1361,9298140911124588765262),(1362,1549697656571709014030),(1363,1080977170870697999),(1364,9335137983717805637662),(1365,1139539913106628796),(1366,1085492868750647503),(1367,1612345298024710199),(1368,981868288160776225),(1369,1139531664151781490),(1370,1414193508939915290),(1371,129207784136843),(1372,1058466322848465038),(1373,716155363678830688),(1374,129207784038539),(1375,11807033228536776048672),(1376,13577348635934461796369),(1377,21475074065),(1378,1139543212648317098),(1379,6789122481387425939603),(1380,990912328102027403),(1381,76473450479738995181469900),(1382,139104597278781),(1383,8412701699742826209419),(1384,1139544862318485724),(1386,1058466873409249419),(1387,1666395090623021111),(1388,111830102944390724457275474),(1389,9335079442422691348680),(1390,1657391190910009447),(1391,8892141388778314014750),(1392,936859236700323945),(1393,1062978718233239690),(1394,111834973357709642949214290),(1395,1896078671618916402),(1396,1139543212648267957),(1397,139104060407989),(1398,119860996128883),(1399,486447588594647066),(1400,3416427),(1401,1121528814205984944),(1402,1139543210836074669),(1403,10552519480644684996630),(1404,856730678146176996341057290266),(1405,10552519474047615229974),(1406,139102985756733),(1407,9187537021626939244658),(1408,10552519508132475691030),(1409,5866753748655930482823),(1410,2751725593),(1411,1116979579207491614),(1412,172630506700850),(1413,69521278363136448215449715),(1414,1139544860908757149),(1415,100615447625752),(1416,1058466323049865370),(1417,50029926801430),(1418,381),(1419,14020088508102268911676),(1420,13893181590),(1421,1121528813870293106),(1422,815239503753166984),(1423,114363102093451),(1424,12282126450),(1425,199018853261410),(1426,9298280541963685331113),(1427,120410617782426),(1428,136902688170168),(1429,113260167282749),(1430,1058466322848080019),(1431,136903292166328),(1432,1466515),(1433,1026942225236975816),(1434,8855364996965891448886),(1435,1035914782559707169),(1436,7181139994),(1437,129758144315435),(1438,71334740861516985543000203),(1439,86446830160570457639878687),(1440,981884777949028379),(1441,6789217058629136621704),(1442,16710967353),(1443,128653061865505),(1444,136901547139241),(1445,995408780903792754),(1446,139103389261938),(1447,1139540462795399282),(1448,21475860512),(1449,1558296054712582175),(1450,1288072926284996630),(1451,932353984919879819),(1452,1121528814205788361),(1453,508966136889966624),(1454,14698070130),(1455,136349106503713),(1456,1135044011469906035),(1457,1058466322915647686),(1458,1085496718316347506),(1459,819734300642762767),(1460,117276946786430853025415202),(1461,1558296054712647711),(1462,1085496716705767562),(1463,117269494288334069109948482),(1464,481935743771099215),(1465,563003285842837578),(1466,1017930623036211314),(1468,8634067138824709456076),(1469,61146921975063847792725458119500824610),(1470,127007485714570),(1471,124259109585010),(1472,916185041101089603360561643547),(1473,9003002016999626956948),(1474,1139543212648317117),(1475,13356005721448725102666),(1476,62871485144761566481203340),(1477,1139527816330846322),(1478,1121528813870252208),(1479,8389484599),(1480,9298280541963484291187),(1481,68916557171886655438127242),(1482,127007687565462),(1483,900821639964467334),(1484,1139539913509396685),(1485,1139539913509298381),(1486,936862535235395729),(1487,12987052816778052313120),(1488,66496823744058005491163275),(1489,3394610782210772688918),(1490,76171514199764864455123059),(1491,123314123386405014953541657),(1492,1062978720179503218),(1493,1504311682318065678),(1494,14094360755),(1495,481935193277063182),(1496,10470228001),(1497,13208413754460270772294),(1498,1612416766616289350),(1499,166033437286455),(1500,126457931743432),(1501,432),(1502,287),(1503,1720455),(1504,28723388447),(1505,114363102478471),(1506,932356186828890247),(1507,115462614106247),(1508,7181058074),(1509,1558295504352788511),(1510,1080950781652107279),(1511,1657386792527863887),(1512,9150666050924947570721),(1513,936862535235281035),(1514,14295687315),(1515,131951999451169),(1516,515036255462066339858967806088),(1517,1121523315976364201),(1518,16912220192),(1519,1040455772629557383),(1520,136905574195431),(1521,127008224387187),(1522,1414189112973738015),(1523,936862535705043083),(1524,9335169526510537777267),(1525,113812943560818),(1526,9187564041576040202424),(1527,120410416423026),(1528,15503868111),(1529,1139547611030405333),(1530,1504246261309030431),(1531,5829828728713110102049),(1532,9003002017000365203609),(1533,563012082808258592),(1534,8707921672962785788108),(1535,9298240006267967348906),(1536,12986944727088460570656),(1537,1441214006856777753),(1538,14295441555),(1539,1288047087694618638),(1540,175925417476121),(1541,5903674262249538723979),(1542,69823804830804306664931442),(1543,8892312527214696603738),(1544,9335151511563212128460),(1545,8892371100401084874866),(1546,990912325082046578),(1547,9298276030114096889970),(1548,14020966716625668972576),(1549,189168778616160270),(1550,8523328117137371709542),(1551,1657386792527921249),(1552,114852565094406983399596124),(1553,166030081343529),(1554,124836680667683413429583903),(1555,1121528813870252205),(1556,127558852591655),(1557,68722295570458),(1558,15503851727),(1559,127007687368839),(1560,16711852146),(1561,136905305284761),(1562,10671562823),(1563,14697947250),(1564,119857371365409),(1565,297137347494716231541116469282),(1566,9298240006267967611082),(1567,130869909619366164330332174),(1568,9335169526508390031475),(1569,581655),(1570,114363102011527),(1571,120407999996018),(1572,17044175241230),(1573,128107802738802),(1574,136905573720215),(1575,626472924366164552817562976456),(1576,76473745632148873740386504),(1577,62871558931738411075223692),(1578,309521583996802982460778889250),(1579,716158662482206859),(1581,544757697290793403921059741836),(1582,62871780292669494613074056),(1583,1134987379708313632),(1584,7383693401798483610300883088785451),(1585,108203325485551235583762470),(1586,14094164121),(1587,1139536064882999453),(1588,626470506366937860168507170961),(1589,1630431714076123171),(1590,13288783955),(1591,307042983687456028022492430370),(1592,1049465170840174726),(1593,9150666051479267508390),(1594,1139534962821079154),(1595,1058472919582457970),(1596,132506655146185),(1597,1666456664482406450),(1598,172630640795674),(1599,113259361976353),(1600,136904701657289),(1601,13289054361),(1602,15503794326),(1603,8707921672962785788105),(1604,175925551767584),(1607,13288857753),(1608,14295416946),(1609,127008761110663),(1610,15503401095),(1611,1103508916930207859),(1612,720663361889706126),(1613,1711436585126035485),(1614,1139543212648317100),(1615,981899631557959818),(1616,1017933924591100018),(1617,127558852616358),(1618,1058466319492538482),(1619,435578046347496529336510875421162837581830),(1620,1058471271926030543),(1621,1010189298781438891347935494169),(1622,3691249689),(1623,409868250168680467),(1624,995415378242396298),(1625,109412029908202684592807978),(1626,1135043455740772441),(1627,32989040082969),(1628,8117414163180929843339),(1629,1085494517883805879),(1630,517973337956999210),(1631,13577884589031882063902),(1632,109416420787265219813277726),(1633,16175112368),(1634,127008761258150),(1635,1135043461982617789),(1636,233653805088848),(1637,15503376519),(1638,83569394016289),(1639,1139543212648186057),(1640,777497074875149304400747839515),(1641,1121530463070601422),(1642,127558852821063),(1643,1121530463808798926),(1644,128653464518689),(1645,63225677144086),(1646,63225609789462),(1647,8855256894083368353814),(1648,679959),(1649,1121528814205984849),(1650,63229099696154),(1651,1026942225773822109),(1652,136904768422005),(1653,9298276032309361516649),(1654,15503450247),(1655,13288857735),(1657,1666395641519685651),(1658,1044962122311057576),(1660,1121523866068074649),(1661,129758144512172),(1662,136904768807138),(1663,1085496718383489169),(1664,1085496717980852429),(1665,72845418363038630533013646),(1667,15503646855),(1668,9003056044249485082654),(1669,138551150149809),(1670,4624914332128403415690150440697992),(1671,1139539913106604205),(1676,136905372786914),(1677,1139547610493149365),(1680,10671562835),(1681,1612416773058781222),(1683,9150404814659709632569),(1685,1139539913106366621),(1687,136904701305001),(1689,6752269527285920612497),(1690,13355924648408021327914),(1697,130306826453197),(1698,124806650757288),(1699,53199119357155448965939336),(1703,127558852821199),(1706,1058459725174284427),(1709,1103511116020621519),(1710,8412701696994047139994),(1713,1058470171206344843),(1715,1396179110161997846),(1717,13208413748962376736809),(1720,1058460275534078091),(1721,1121521114201645228),(1722,1058460275534569670),(1723,623997044324487280414646984908),(1724,132505044336841),(1730,113812742193227),(1734,1121528813870399695),(1735,14020088509750865256508),(1736,87421308977176),(1737,1630361895557480459),(1740,1288082821822521366),(1741,1121530459916132503),(1742,1053941280395296874),(1744,136904701190297),(1745,1067478470241165512),(1746,123616354679158742481960994),(1747,1024032),(1748,5903674262249538740366),(1751,119860660609139),(1752,121510733373638),(1753,14094557385),(1755,139104932520117),(1764,116009685147786),(1765,13892763783),(1766,1026919682631098536),(1768,6715331001493094449206),(1770,927840490828922958),(1771,136351656902713),(1772,819742553489719320),(1773,74960116147105199498666038),(1776,1035941176207327271),(1777,119857236664347),(1778,15089733908563597942790),(1780,9187564043226314096808),(1782,136901546647657),(1785,138553297944777),(1786,120960977551507),(1788,71032730812578762820239498),(1789,70427603630808318149271692),(1790,139102986313901),(1792,62871780391747587306209334),(1793,9298140877039728304144),(1796,128655074705451),(1799,98967590600800),(1800,9335079442422691332250),(1803,409850657982636046),(1804,1035926881885814886),(1805,481935190055444497),(1807,1117019163639873575),(1813,50180385245267462592221979176201240582),(1816,94018513068170),(1819,5111707026057354508643886771110033),(1822,1360215745762869262),(1823,131953811923116),(1825,72543223797119520225738892),(1827,8744693534779314937998),(1829,175929981067296),(1832,1058466873409659027),(1833,1058466322915647623),(1835,14351864145615215878150),(1838,1139539912234213546),(1840,117570471175457090184601610),(1844,767614100285683726121861111835),(1850,4125806661722910743014263376384913609589063714),(1851,1085497268072161446),(1852,14942159955973921456143),(1860,129206173704365),(1861,139104060121269),(1863,20605488376131206670254114306051637282),(1865,1085497268072161425),(1866,13429788193594314154028),(1867,1010270902270517682980094640147),(1868,1288079526508888095),(1869,6752323570481717518472),(1870,1116992773615460380),(1871,9298276025712023183453),(1879,1121528813870096557),(1880,9187527987483609186358),(1881,1121528812259319953),(1883,136905573703833),(1887,539779337260333621221463228444),(1897,166030349656078),(1901,136905372786872),(1902,76472675437228434505547921),(1904,66498483964537087903039633),(1905,39216688545572550453213172169052496012),(1907,66196547657538609962229900),(1908,55617266144289887205113992),(1910,8080601732130087682126),(1912,136355146301483),(1918,871582329921136333856434470944),(1919,85771571437601),(1924,1117005969499996217),(1925,1139540462795194525),(1926,1080962878159519856),(1931,14942272563556993163270),(1932,1026919682966642856),(1934,13208386729564038815799),(1937,74962256293718160368271494),(1938,94909975115782900881260664),(1939,131957099724843),(1940,86447494243330724112629774),(1947,981883686357368922),(1948,9150512885652569923662),(1951,9298086840441269624910),(1955,981897978128842767),(1956,465519862336850895076083253388),(1960,1040455772897853591),(1961,1135026961186545691),(1964,124806851911818),(1965,127007486197841),(1968,86447051521447660141928462),(1970,138554169589803),(1975,70126110207823587592159368),(1978,1040455771018895529),(1979,8670987639219748421766),(1981,100949475383920686996774982),(1982,435805674616520401644369838214),(1983,175929444204576),(1985,1035947771532460059),(1986,76472970792327787375550618),(1987,1414163271698866205),(1991,14698340499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5c5c2892719a1 0x1ae43fa85430552 0x176c0eb83991776 0xd44757833b0052) (w 0x1c92272c2b904fa 0xe64579868512b2 0xae427281d7052a 0x1a522fcc5db0052)) (q (w 0x319c30245918b22 0x16462ed82170b22 0x1a0430c8d2106b1 0x2a740f083950552) (w 0x13942c8898f0bb6 0x235a335c2b90bf2 0x319c05485e317c6 0x164433587df0c0a))) (q (q (w 0x139454e82170bf2 0xae601482b90bb6 0x319a272c20f1bd1 0x164630282170f06) (w 0x230446c814d0d99 0x2a742a18a7712aa 0x141c27483510bb6 0x327a0a6c0a90832)) (q (w 0x39dc74482330006 0x2bcc2728c670a7a 0x10642c8843f029a 0x85c10782dd0152) (w 0x176c54e82b90052 0x24020a6c60506a2 0xd446204591976e 0x1f44fd45e3829a)))) (q (q (q (w 0x19ae15c85728bf3 0x24045dd89fd176d 0x19ae0a6866b1212 0x176c34282171825) (w 0x178c014866b06a2 0x1a564af87ca8cd7 0x2ab42fb85750ac2 0x1fb470f86bd117a)) (q (w 0x14d42b9890111be 0x3c641de8ac50f7a 0x19ac2888e89052a 0x85c107821505ba) (w 0x13a45c5814d0572 0x176c1a885e30d0a 0x20741a080fe829b 0x1de42c281808bc7))) (q (q (w 0xc1436f86b10f4e 0x1d456545858602 0xd0454b431f863e 0x1a667c188270cd7) (w 0x230c562838f0b09 0xc240ab81f904b6 0xd0443d8ab50666 0xae413686690bce)) (q (w 0x1ae439082a90a86 0x133453287711776 0xe3e014814d0d32 0x55235ec5371051) (w 0x1a046208619063e 0x1af42c241558bb6 0x9e407f8ac50612 0x205441181550676))))) (q (q (q (q (w 0x1dc45328699071e 0x179c2a182a9099a 0x53415c826d0cd2 0x31ec27241558052) (w 0x176c3408c410c32 0x25545028164863f 0x181c30c867f09d2 0x29945dd87210a6a)) (q (w 0x3fa0b2c43f099a 0x5945628ef10612 0x3abc13c8af50666 0xb74154831f0676) (w 0x5540a682b90bb6 0x13345328bbb0d72 0x5964f288c082ab 0x1a3215cc2b90ea1))) (q (q (w 0x1d6c297431f85fe 0x85c329801e8667 0x256434084a10a1a 0x2a740a686850052) (w 0x5542ed82b90676 0x1a1401482171826 0x5542ed82b90676 0x22141cb88368053)) (q (w 0x55601e8372829b 0x263c0bc81bd18ce 0x1b406342b9901a 0xae41df438f852a) (w 0x274c0e7800e8573 0xe441138b3689cb 0xeec5dd870705ce 0x161674581010be6)))) (q (q (q (w 0x19c0a2812313a5 0x5f40c745db8316 0xa5c707834f01ea 0x14142ed87930362) (w 0x6f4406803d071e 0xe044c7846303a2 0xefc28385090572 0x9c426d80a68363)) (q (w 0x31c062818b00ce 0x50c51b8584814f 0x2b7c74d8b1d1686 0xf41c780ef014e) (w 0x6f44c7880d08c6 0x6c41c0883f0572 0x5e41df85070a12 0x89c6628844814f))) (q (q (w 0x2e242554143843a 0x302c080886a8317 0x9c60938aba8363 0x9c415cc48b095d) (w 0x1dc61f8bba89b7 0x59c2edc1bb0b0b 0x6c413884db0192 0x217c0de83070552)) (q (w 0x6c60f0889d11a6 0x5040d8835b0235 0x141c282880d072a 0xcec50441b19762) (w 0x116c0708b5c89b7 0x37c5ae4507933a 0x13840308c3710a6 0x20da2f9c48312ce)))))) (q (q (q (q (q (w 0x38040b9843f0a32 0x2c44596814f10a6 0x46c5f88541110e 0x17cc27485070906) (w 0x1a665ae8101186e 0x225c4d58efd110d 0x1b44500875b1936 0x16d442a85b90da6)) (q (w 0x329462388371032 0x136406f885302e6 0x30dc2f984e90236 0x1f3c4418b5d0202) (w 0x1a64283853f146a 0x1abc5d340df8906 0xeb425c85c689b3 0x1d6c3dc852f0a5a))) (q (q (w 0x49c45d88368b8f 0x26bc1de83e5040a 0x30dc283811b01be 0x2d7408089190706) (w 0x376a06fc6991106 0xeb441b8891036a 0x1efc4b8874b10aa 0x46c33a86930f82)) (q (w 0x220c5ae810109d2 0x20641a288870d32 0xe444ff889719ce 0x222c48c85070a82) (w 0x376c4f841b58be6 0xdc41508045106e 0x22240da86190c2a 0x120c08d888110a2)))) (q (q (q (w 0x20642b38b5d09d2 0x27fc44b888719ce 0x246428385410722 0x11606f85f31116) (w 0x133206fc5cf082d 0x1c1c5dd41b594ca 0x78c4e9434585d2 0xcfc73a4371801e)) (q (w 0x1a4e50d87a28be7 0xd821b1c30906c5 0xb9a34ccbbb0e42 0x2042357c885035e) (w 0x2c5a35ec8970eae 0x1cfc3e546d3962a 0x1c2e1ad888a8dbf 0x1bb23bcc6ef1189))) (q (q (w 0x5e44ee8783811a 0x98c5c7888b06b6 0x11844598cfb11d2 0x15442fb8cc30532) (w 0x21fc1a185550aa6 0x17de10c82170426 0x1d44154870b02f1 0x1c2e4748179924e)) (q (w 0x17dc10b8551193a 0x23a23c9c5f709b6 0xa8419d8c9d124e 0x15443c98a0d1412) (w 0x1d422fbc5f7042e 0x3dec46247938676 0x1d046a786ef1166 0x8741c1828d0dea))))) (q (q (q (q (w 0x155c2a8856f0ada 0x17dc47688d50aa6 0x81c78b88c48aa7 0x88411486890a0a) (w 0xcec19e833f104a 0x249c23a8bc910ee 0x23a413185531c32 0x151c2ab855119f6)) (q (w 0x235444f88630aaa 0x8641098a0d0542 0x136c0bc4547842e 0x15542a88cfb11d2) (w 0x24b20bcc547042e 0x149c38544db89ee 0x84c0bc887f0686 0x1de227bc2170432))) (q (q (w 0x155c2a886d309de 0xd0c2fb88ed11aa 0x864109817910fe 0x136a293c4f7042e) (w 0x149c4748a0d0542 0x21fc2fb855109ee 0x85c10c821302f2 0x84e22a85ec82f3)) (q (w 0x24c10bcbf713a5 0x369407d4219931e 0x2c144ad830f015a 0x15fc2008bbb0ea2) (w 0x20e4420807708ee 0x1f540f1805d1066 0xbfc44940ad82f2 0x1d8a07dc7d50802)))) (q (q (q (w 0x287c325857509d2 0x15fc424895b130a 0x2c3c05680fb08f2 0x78c395805d0952) (w 0x38c072884d0faa 0x1982056c179004e 0x5e422982f3192e 0x10fc5878137109a)) (q (w 0x9c395805d13ae 0x75207dc0e3015a 0x353c10e88490aea 0x14f2200c70f1b1a) (w 0x4dc426840101f6 0x1744eb843f161e 0x38c05680270e56 0xbcc34640fb80ee))) (q (q (w 0x213407d8483130a 0x275c587843f026e 0x1743ea81e3015a 0x2b607180270e56) (w 0x3ee2238d9b1199 0x2c1c3e344018126 0x100405680fa88a7 0x494406883f08a6)) (q (w 0x1cac1bb8479093a 0x14ba07dc0e309ae 0x204c2788401938a 0x15c030843f0322) (w 0x7c421e843b077a 0x1cac254846d015a 0x203441f80e309ae 0x20f424d849f024a))))))) (q (q (q (q (q (q (w 0x11845e941f188ee 0x135c39584a903e2 0x2f4a07dc0fb01c6 0x5e448f41f192da) (w 0x1a341778a1488a7 0x7c60bc81f089b7 0x136e083854109b5 0xed450f82431099)) (q (w 0x256c0ee84db185a 0xe04245884703e2 0x20fc1eb83e107c6 0x114c4248125101a) (w 0x38c26b872b01f6 0x10f20eec1790952 0x12a40ee883f015a 0x24c4b68436815b))) (q (q (w 0x3ec0ee80ad03e3 0x38c26b84a90e56 0x203408e40ad82f2 0x10f405681250202) (w 0x7760b0874e81f7 0x3c1f087dd15f6 0x1f43e44437877a 0x10de236843709b7)) (q (w 0x156446683c71839 0x3ec0e3843689ef 0x38c05684d7024a 0x77449c44378202) (w 0x13dc0108bdc83bb 0x126c17d8c111126 0x11844068479093a 0x135c071843b12da)))) (q (q (q (w 0x10dc04982f3024a 0x1841f183e107ae 0x1f2217dc17901f6 0x11dc4b685278dc6) (w 0x1fdc0e481dd10ba 0x3ec1de843705f6 0x11b408084d7024a 0x2b60bc80ad01c6)) (q (w 0x3ee02b80610321 0x2e820e4c17903e1 0x12a405641f183d6 0x1f9478e87e6815b) (w 0x8d43f742fb8fb2 0xef42004235912e 0xbc54c843d087e 0x1a2c2cb402f804e))) (q (q (w 0xf41dd89d1158a 0x8341de838116e6 0x80410482050416 0x35d409889d310ba) (w 0x212c6168bd3086a 0x2b4071846d12da 0xeee0bc84790952 0x18842cb842f1edd)) (q (w 0x824102878b0b6e 0x1b92200c1790402 0x20f43ee8a71039e 0x1b5c664841e885f) (w 0x1f9221bc1a9102e 0x10dc03881cf13f6 0x15dc0ea443780ee 0x2114424884d044e))))) (q (q (q (q (w 0x16e403b8437106e 0x16c21a85b5087e 0x11e420083e308a6 0x10de29f8a388803) (w 0xf8c1db8da30b69 0x5e404f8727127a 0x24bc18181d4876f 0x114c21f840111b6)) (q (w 0x40404f8727076e 0x10dc1dd847901c6 0x1dc05684a90246 0x263c40f8a26876f) (w 0x1f141da82ff143e 0x16d4306840d0702 0x24f41f18abd087e 0x1dc23c809f0e4e))) (q (q (w 0x12a408083b702f2 0x2c4a04fc1230776 0xf8c395885d09ca 0x404091809f087a) (w 0x27e1dd84a901c6 0x71c5108b13085d 0xc0c48343b78f62 0x10de277802e8803)) (q (w 0x289c200842f046a 0xeda11ac1c70202 0x11b40808235143e 0x10fc01689eb0776) (w 0x24341c083b5155a 0x25a423c84a9004e 0x38c056809f0262 0x299c017409f82f2)))) (q (q (q (w 0x207a11ac83f107a 0x22143ee81af00fa 0x1f4183881e835f 0x204444b87ef076f) (w 0x1f7c1db88008777 0x6bc1dd8437110e 0x25a42358ad1046a 0x11b40808131038e)) (q (w 0x126c0718601015a 0x6be254809f15da 0x28142978e4b1d3d 0xede0bc82ff17da) (w 0x22044438013112d 0x207c1db888910a2 0x10fc36887170eb6 0x4e03e87270352))) (q (q (w 0xf8c297865f0879 0x10fc00787df1c06 0x2bb41bd87270026 0xf8c08e843c8027) (w 0x149a009c01310ba 0x4e576801308d6 0xf8c21a843f1369 0x20fc41e884f0e56)) (q (w 0x11ac39340138026 0x48c4c7801315a2 0x18040568101035e 0x27c576849b01c6) (w 0x29fc2f440138952 0x16e42bb879100ee 0x16c43b486c50f92 0x8145688bf30eb2)))))) (q (q (q (q (q (w 0x27442778ba2835f 0x274c42e8e19035e 0x824105820d0cde 0x4040918e310e56) (w 0x126c071860108da 0x6be254809f15da 0x1b6c0a781971bc5 0x150c2d88bff082a)) (q (w 0x1c1c53886ae832f 0x23dc26c43b79776 0x13b440888ab10fa 0x221a1ddc9510f6e) (w 0x32bc26583bb12ea 0x1d1c4fe8047076e 0x219c5dd87c90db6 0x235a1dbc0110202))) (q (q (w 0xedc4638903086e 0x127c080819704b6 0x118421f8aed0936 0x10f41de8013188a) (w 0x4c411a84a9004e 0x27c07180ad035e 0x11c1dd419788da 0xbc3e486db195e)) (q (w 0x236a017c1010022 0xbe21f802f03e6 0x255c3c885bb0bd1 0x232c46088d10d8a) (w 0x15c429a8575005e 0x11b411a81970e1e 0x118421f8dc9013e 0x10f41de8013188a)))) (q (q (q (w 0x2b40d78131004e 0x19fa017c4a901c6 0x65e5f9870f0b56 0x65c11acdd70f49) (w 0x9c230843d005e 0x2b40d78131188a 0x2bb424d80e30c02 0x372400984a9013e)) (q (w 0xbc0918216805f 0x3554017880d01c6 0x32fa009c4a90026 0x1d844b88a510352) (w 0x704489852f0ece 0x8cc1078a570a0a 0xf1c27485b9043a 0x1dbc2a184e30b6a))) (q (q (w 0xf7c0e2805900b6 0x2d8c21f8ab900ee 0x8142db402f82f2 0x15fc4b6802f0402) (w 0x2ae41ef8b63004e 0x404009848308ee 0x5e425480ad01c6 0x274c5fb81a88027)) (q (w 0x40403b80270e56 0x17e4007402f81c6 0x27e39588530e6a 0x219c35b802f0879) (w 0x15d43cc41978952 0x7cc29b8227109a 0x21244ad88451582 0x20dc42387d5107e))))) (q (q (q (q (w 0x255c67487ec835f 0xbec29b8c630aea 0x13343b885f90fce 0x73c0d442fb844e) (w 0xede3f488db179a 0x1c1c11389e905f5 0x73c26d42fb9776 0x1f220e7c7e511ae)) (q (w 0xbec08d83bb96ce 0x1adc0d783b7039e 0x27436288670f22 0x15fc0cb80030392) (w 0x12a4056846d0202 0x4c241853d08ee 0x71c1dd419782f2 0x73c1db812305f6))) (q (q (w 0x38c2368101013e 0x372438788670d6e 0x4c29e819707c2 0x47204fc483015a) (w 0x2ab454c843b09ca 0x12a40718101013e 0x5e40cb83e108ee 0x1adc017843a813f)) (q (w 0x12a404f896d10ce 0x5e40cb83e108ee 0x1894608884e805f 0xc2c4ab85a30c32) (w 0x1e8c0138a3315e2 0xbc423872b108a 0xf841c08dc90e1e 0x65c1de84d507a6)))) (q (q (q (w 0x11b424184770a7a 0xbe0bc801301c6 0x27e5338691109d 0x285442687011495) (w 0x27c36287af0a82 0x28da08ec8471092 0xa8417282ff0d1a 0x40404f811d032f)) (q (w 0x2eec383883f108e 0x2124009802f106e 0x65c309409f815a 0x132a08ec8370202) (w 0x186408e8a671b0a 0x20fc254846d013e 0x219c3a38541107a 0xbc0568bbb0e0e))) (q (q (w 0xbfc684409f8026 0xb9c6318575023b 0x27c30082271e3a 0x38c08088490196) (w 0x1dc45dd8707108e 0x2b441b8845099a 0x47204fc013005e 0x3c7417385750c9a)) (q (w 0x18045198957044e 0x2eec383884708da 0x1caa08ec4cd0ee2 0x11e42298aad12d2) (w 0x404422809f023a 0xbc00984a901c6 0x27e0bc80ad106e 0x37245be83c70209)))))))) (q (q (q (q (q (q (q (w 0x47625486870ab2 0x1c1c269833105d1 0x219c5dd867b0e8e 0xef41da8d4f0a6a) (w 0x13dc5318105043a 0x11e42ac883d08da 0xa444ef87ca820b 0x15d40f94197843a)) (q (w 0x1dc0cb8571035f 0x2ab4424811d020a 0x20dc017810108f2 0x10fc0098847015a) (w 0x5e404f84a90d0e 0x1c3c016809c820b 0x2b404f81050a7a 0x27411b409f8026))) (q (q (w 0x4c29e80ad005a 0x6f407d83be820b 0x2bec0f88af6823b 0x3ec028843c832f) (w 0xa2c0d541cf8322 0x6f408d81cf1bc6 0x1645ab4197832e 0x4c443386b7032e)) (q (w 0x38c04f81010006 0x12a4576849b093e 0x2b9a0cbc0ad005e 0x14dc0d5c4cd0552) (w 0x214c0e7c78f0e6a 0x11b40cb83ed178a 0x12a4576837b01c6 0x14f4082870f005e)))) (q (q (q (w 0x7ba082c0ad0026 0x1adc57d41978676 0x404293423790ce 0x11e44b682368517) (w 0xbc080828b02f2 0x8de2548105013e 0x41423c896d131d 0xe02145c179046e)) (q (w 0x7241eb805718a6 0x11e4145898f0126 0xc09884a9020a 0x2b411b81bd01c6) (w 0x48c0e340ad82f2 0x1dc4b7413189ca 0x38c08081310f92 0x27c009802f0952))) (q (q (w 0x12a421d4013815a 0x41423c801312da 0x9c10c401382f2 0x4e11b80e30026) (w 0x32b44004027825a 0x1fda017c027110e 0x19843d98853060e 0xbfc6eb812b0952)) (q (w 0x9c00980e30f4a 0x1cd411386a4813f 0x1d643378d9110a6 0x4ac01380e30202) (w 0x224c34640ad8026 0x2dcc35e810581c6 0xb9c35782ff1bae 0x201a098c46d0202))))) (q (q (q (q (w 0x4c4113841f1806 0x375c08288968263 0x22143d28b7305fe 0x1334359846d0262) (w 0x41601386c50e2e 0x91c38b87c5022d 0x183460e82330d8a 0x30b427b809d0a7a)) (q (w 0x4ac01381050ab2 0xf8c00980ad0136 0xbc1de80ad07c2 0xbe009811f013e) (w 0x10f204fc2630de5 0x4c01784a90372 0x1334154877c805f 0xbc08d82270202))) (q (q (w 0x25b44b940ad804e 0x81437b802f16fe 0x5e405680e313a6 0x12a45ce81de815b) (w 0x38c4e9802f015a 0x27439a40ad8026 0x38c1028027015a 0x3ea056c0130256)) (q (w 0x117c2c58b33093e 0x10ec48681411762 0xbc0de84a9087a 0x5e400980ad0136) (w 0x139a009c013023e 0x12aa017c3e102de 0x28c30a40ad8026 0x128c09c80f50c8e)))) (q (q (q (w 0x7a051c195031e 0x378414840e38916 0x2eec3a089fd0852 0x140c071410590ce) (w 0x5e40ec411786f6 0x5e41c041319a02 0x7260bc89a0838f 0x2e4a0ecc17913fd)) (q (w 0x5e452741df82f2 0x360bc800c846f 0x1a005c1790015 0x5e46bb400782f2) (w 0xa2e0bc8ba4848f 0x313a17dc17918a1 0x5e4673433182f2 0xede0bc8c668703))) (q (q (w 0x2b6a15fc179057d 0x5e470843bb82f2 0x10560bc8aac8803 0x3732217c17918d1) (w 0x5e46ae443782f2 0x11ae0bc899688a7 0x194a251c1790afd 0x5e47c244a982f2)) (q (w 0x13660bc895c89ab 0x1e12231c17908c5 0x5e45f644db82f2 0x13de0bc8f1889cb) (w 0x712293c17912d9 0x5e44ed41c582f2 0x15460bc868a8a8f 0x21ca2a9c1791505)))))) (q (q (q (q (q (w 0x5e43ca455582f2 0x15be0bc8ace8aaf 0x4f22bfc17914b1 0x5e451f413d82f2) (w 0x16860bc85a08b2f 0x28622d5c1791951 0x5e421845bb82f2 0x14460bc85108863)) (q (w 0x262a2c5c1790b15 0x5e42a245ed82f2 0x17de0bc871a8a8b 0x166a0bcc1791a19) (w 0x98c33d459b92d6 0x18961b7836b0bf3 0x191e5f880131475 0x19361b6836f15ad))) (q (q (w 0x2f2a2cac6df0b29 0x1652329c36d06d6 0x22642cac36b06d2 0x4c410a8cfa8cbf) (w 0x2d943b981c70b9e 0x19be31288a30a7e 0x6d633781b50c99 0x193625781010a31)) (q (w 0xda411386950ac9 0x6d4337c8a106de 0x1a1e0808b5c836b 0x1f2c39f891d1139) (w 0x6d4452836b06d2 0x2264323866e836b 0x2fbc1dd41b5836a 0x194a337c48307be)))) (q (q (q (w 0x1ce4199468b8d26 0x206c48e844903b6 0xda42748505113a 0xd0406b468d86d6) (w 0x5bc1df881b04c6 0x1a4e451814f02e6 0x9ea34ac4fd0661 0x32845ed871507ca)) (q (w 0x120c50b8c2f0a7e 0x206a352c1b51102 0x4b465288391b32 0x227425787150202) (w 0x6d44408f8f0906 0x2e1c30888aa8d5f 0xdbc35788a30a82 0x2bc43a189710906))) (q (q (w 0xdac44e891d0e76 0x1abe61b8369114a 0x2e1c455868d0c95 0xdbc35786a51146) (w 0x227448e873b15e2 0x1a961b488a506d6 0x156c357cb210e29 0x228c5c388ab0d1a)) (q (w 0x2284617873b15e2 0x1dc435288a91766 0xdac44e891d0e7a 0x22041b788a506d2) (w 0x31da346c483036a 0x328438a8c4707ca 0x2284617868d0a7e 0x1dc435288a91766))))) (q (q (q (q (w 0xdac1b4891d0e7a 0x22740da888106de 0x1932346c483114a 0x1aba326c4e9087e) (w 0x20e40e8864d163e 0x2c445e3814f06b6 0x6d444083df12ca 0x1a3444c8483113a)) (q (w 0xf8434989ae8d4b 0x1a944a0812f0e2a 0x2204241868d1132 0x193441c468d836a) (w 0x3bfc0a7835b163e 0xf84495856f135e 0x6d444085450492 0x1a36241868d113a))) (q (q (w 0x7445ae81011175 0x22741b583691072 0x2d721b4c68d1132 0x6d44408369025a) (w 0x30dc7c7871486d3 0xda61b481b51102 0x22041ad868b1071 0xda61b4889b036a)) (q (w 0x1a2e0da835b1101 0xdbc151c2a30f45 0x3e1a1b7c36906da 0x16ac44d468d8682) (w 0x165432988a31132 0x150c3d18a1b0c4a 0x1656345883906d2 0xdb41b583a703b9)))) (q (q (q (w 0x2274345883903a2 0x1a8417e41dd8b2a 0xda403b8ab90ad6 0x2274345883903a2) (w 0x22921b4c1b51102 0x264427f838d0946 0x53c19684e308a6 0xda460381a71036)) (q (w 0x2eec35b82a10e42 0x20e40e88bc106de 0xf7c2ca889d0d16 0x14621b4c1dd1136) (w 0x25940a784e91eb6 0xda408080271622 0x2204345883903a2 0xf7c2ca889d036a))) (q (q (w 0x226c2d581dd1136 0x77c270402783ba 0x9c32f41b587b2 0x228a013c68b1072) (w 0x71a013c0270c4a 0xabc67a41dd8722 0xad21b4c53f0422 0x27b41b4827b045e)) (q (w 0x57c0d3422f8a7e 0x7c3254085810a 0xda623185fa82bf 0x1e921b5c5b90961) (w 0x24a41b341cd839a 0x764342436d834e 0x7bc10e833b1cee 0x11dc0e3436f8522))))))) (q (q (q (q (q (q (w 0x71c23b83ba871b 0x14665a681c68947 0x31122b5c4870401 0xa7c285459588c2) (w 0x12fe25f89f0853f 0x3a60b080e90349 0x274094c12904dd 0x74c43d426f800a)) (q (w 0x189664281c68bf7 0xf742578ccb0ad5 0x189431085d31752 0x8da2b5c53f169a) (w 0x14fc004848716ea 0x224453c890e8ca7 0x1674117465f9222 0x844791459d856a))) (q (q (w 0xdd4203859d182e 0x14fc3eb84790c4a 0x1892203cccb0ca6 0x173c203459d9922) (w 0x25e43d444078b3a 0x3042268a750d82 0x8bc7ba82571456 0x2af460b800b06aa)) (q (w 0x271a060c9610a7e 0x954046829312fa 0xb645158cb91452 0x184c10e8619198e) (w 0x30410882af18e6 0x173c203835b12c2 0x10346b180551696 0x17c03182671752)))) (q (q (q (w 0xdec66586530402 0x14fc2ce862104b6 0xf742688afe80ab 0x15ac02a853f0b3a) (w 0x8cc1078a2480ab 0x1bac30b89ed0562 0x154100848711ca 0x14fc2ce86211996)) (q (w 0x28f407f405596ba 0x18e36287171322 0x223434b8449110d 0x124c13940c1912a) (w 0x28145398449075a 0xb040608573060a 0x219c3a587cb0f4a 0x243a060c37d00c6))) (q (q (w 0x8be448820f8ae6 0x79c6d440c18182 0x32ac58286b084ab 0x15042834267804e) (w 0xabe53b8ae884e7 0x27ba158c3f1038d 0x39845b74037806e 0x27c435b8445010a)) (q (w 0xb66013886712a2 0x148c5b783a30d99 0xabc2bf4407804e 0xb944fb81a4855f) (w 0xb961538ca2834b 0x7c286840b17cd 0xb41cd89ea8a47 0x1b7c5fa402d9996))))) (q (q (q (q (w 0x1b4438b834a8ad7 0x3fa1a5c849034e 0x1e84257457f92fe 0x236c49b86568b3b) (w 0x243c18684e9121e 0x72c46d46259016 0x171c46d41cb9092 0x18943e686c51222)) (q (w 0x22e41f5859f0396 0x12840e3839f17d6 0x38440586150c32 0x245ae81270232) (w 0x13842748b2711d6 0x2244013848905b6 0x14f413740e18482 0x72e16d80e11622))) (q (q (w 0x23f429b8f270cf5 0x38416d8b11120a 0xb6c27383bd0396 0x9061ab89048397) (w 0x72a137c6fd0695 0xe0427041cb890a 0xfae08c84ae8697 0x1672312c5371209)) (q (w 0xd2a2cec4850012 0xbfc186890f165e 0x4240df886b1056 0x219c35b88491016) (w 0x6220dfc8910552 0x16740df80eb01e6 0x121459880e105b6 0x6ec03b8c3e837f)))) (q (q (q (w 0x284216dc027037a 0x337a0dfc1bf022a 0x3840df859d05ee 0x7a404c81ba81c3) (w 0x7944bf81ee837f 0x1b1438b85db037a 0x45447588710192 0x4561ad80271122)) (q (w 0x45608a80e718c9 0x32b20f4c12700a9 0x59c09381bb037a 0xd6c44881151016) (w 0x20ac0e9857e85ef 0x202c1ad8891060e 0x30241334115822a 0x4542c282f683a7))) (q (q (w 0x21c4064835b1122 0x200a08ac02711d6 0x9c29942678232 0x1ea415481a485ef) (w 0xf146308d348697 0x21403c84568a67 0x2dbc3738e610e8a 0x203cc02709d6)) (q (w 0x9c3564001804e 0x13ee01384fa88af 0x1cb22bfc027140d 0x9c3514585804e) (w 0x194e01386a68bb7 0x3792313c0270c4d 0x9c0b84657804e 0x1a2e0138e2a82e3)))))) (q (q (q (q (q (w 0x39e227ac02709e9 0x9c7304693804e 0x1a8e01389f88d2f 0x1722352c0271cad) (w 0x9c0a945c9804e 0x1a9e0138f1682a7 0x8f224bc027092d 0x9c5d3423d804e)) (q (w 0x1abe0138c548d5b 0x30922e5c0270b95 0x9c12f46bd804e 0x43e013810e84bf) (w 0x329a260c0270981 0x9c5b746d3804e 0xd2601383488dbf 0x9fa013c0270b8d))) (q (q (w 0x66c53a427f842a 0x1b8e1558bc88b8f 0x69c372ced303dd 0x1adc39089fd0dcf) (w 0x26ba375c8671776 0xf8449146ef87c2 0x2c7a379c6ef00b2 0xd6c00481750816)) (q (w 0x1bd6377816f0906 0x1bd40e38bad036d 0x240b781750de6 0x5d61ad86ef0906) (w 0x1bbe42381870fcd 0x263c2b78a290ea1 0xf846bc82490136 0x20fc37f88dc8de7)))) (q (q (q (w 0x6860d089548deb 0x4040d0812d0de9 0x17b40eb8477095e 0x10e421f841508ee) (w 0x1bcc1f08d790492 0x6865488848825b 0x2a443f445ed82e6 0x61e2f6814f030e)) (q (w 0x5cc0968a910311 0x17b60b983bf1452 0x682379c35b077d 0x27043f441a19452) (w 0x26c0d08a911056 0x1bcc09680770126 0x544540412d9452 0xafe1f082be8343))) (q (q (w 0x10d2096c5ed025a 0x15bc1c584359336 0x4b41f0802f0026 0x76426a8434805f) (w 0x139c271837f0026 0x762096c02f07c2 0x61a21ac99f1b66 0x105429389bb0676)) (q (w 0xefc58f89230a8e 0xf8421a84dd08ee 0x5bc017835b02ea 0x51a017c12d00b2) (w 0x4b624f855d172e 0x242c4478a791211 0x2eec4fe8e3c82eb 0xbc3238543038a))))) (q (q (q (q (w 0xf844d782bf00ee 0xafe3688332830f 0x1f7c181807d0e09 0x290441f43338c9a) (w 0x17c40e0875f0666 0x40410a8a570492 0x13a425782a1056a 0x120c6ad84fd036e)) (q (w 0x151c21f804512ce 0x7142da86bb0a86 0x53c01783e10012 0x5cc02c816f00be) (w 0xbc13981b7830e 0xcec21a86848383 0x2c8c19b88970b72 0x2a844478e09135a))) (q (q (w 0x2eec35c816f029e 0xbc0c387a315e2 0x19ac414402f836e 0x53c0e0802f19ca) (w 0x298c0c381b702de 0xbe1f0818700b2 0x8140178e511eed 0x13820c3cdf5005e)) (q (w 0x74447041b78906 0xe4c4e841c1909e 0x71607b80dd038e 0xa3a10ac39b0461) (w 0xa245b642318102 0x114a124c4590b9e 0xcf45bd427382de 0x1e943a88791047e)))) (q (q (q (w 0x364a11fc6c503e6 0xb8436d42898792 0x191c2a043338ea6 0xf862ed86aa8793) (w 0x10d672983df030d 0x212227ec53f0fad 0xc840a3454783a2 0x1124069456f824a)) (q (w 0x260a2f8c08d0bdb 0x284215fc4ef057e 0xaa4448464d824e 0x13061d584c08cd7) (w 0x1f0c17f85750db1 0x1aee36287a503e6 0x14c416083ab1875 0x1c5c3ad81ef06ce))) (q (q (w 0x19c44d8852e8db3 0x42608481a48ce3 0x69676d82d317c1 0x426154830d0211) (w 0xc3655a89a906c5 0x18fe1a783b70c7d 0x12fe25f84e90d35 0x110421383f512a9)) (q (w 0x31e234dc8670e82 0xa5c2bc46f38a7a 0x69c044846e8af3 0x16e4277867088df) (w 0x17fc579843f112e 0x19e430c824d0b26 0x22447588be11db6 0x19c608184568b27))))))))) (q (q (q (q (q (q (q (q (w 0x2f3c25c84bd0b91 0x1d9c3cd85310a5e 0x1bd6224808d047a 0x104e209852b0851) (w 0x1b6c0d3807908dd 0xe8c2ed86de80f3 0x131c21284270036 0x44a0adc08502b6)) (q (w 0x12dc2bf41138ca6 0x1adc042869705b2 0x112403c442590ce 0x1d1c35b8441088a) (w 0xe458e407990ce 0x11b431444418246 0x176c2a786aa88df 0xaa412e82610c0e))) (q (q (w 0x98435144c783f2 0x1ae419a8a8104ba 0x1a4c10343359776 0x1bfe34b8c488d47) (w 0x185a380c1610385 0x1574257446f88de 0x2ce446c47059536 0x1c5629288f88e17)) (q (w 0x1bfa181c30310ed 0x87c11286ab0d4a 0xa3c148826104ba 0x114a12ecbbb13fa) (w 0xd5c46c46ff87b6 0x11be102846e86af 0x945df855d0915 0x75c0b580050966)))) (q (q (q (w 0x6f4095802b0376 0xbac77482b48e37 0x1fcc54389f285d7 0x155c55585b9089a) (w 0x2d7c60b86550d0a 0x19560e381d718fe 0x2043148e030fbd 0x291422647279e8e)) (q (w 0x1c3938429087e 0x195425a83250cb6 0x1d040e386190c1a 0x1b143d7879110ce) (w 0xc9617f846d18fe 0x10fc22683bd01bd 0x150439384290856 0x61419286130d06))) (q (q (w 0x2c740a581450306 0x1d041758bbf08da 0xe0c1cd802510ce 0x75c0a78005037a) (w 0x32440e3801f18fe 0x78c46b40df9302 0x37c25942eb8fca 0xd6c0eb816b0e36)) (q (w 0x4ac0158dcb0376 0x33c34540df837a 0x1524793857b057a 0x158c17182e703fa) (w 0xb9e113856512ea 0x22d446386cd11f5 0x1c1c3b8869905ce 0x3a245dd84cd13fa))))) (q (q (q (q (w 0xa1c53485dd087e 0x71c0bc80bf017a 0xe0c0c182ff02d6 0x2c0c0a587050aba) (w 0x440028c650966 0x37c01c89810376 0xac1ad811b1b96 0x44206fc1bd0256)) (q (w 0x2f2000c0010d96 0x37a062c0c5081e 0x33945a340df99da 0x53c1ad811b01be) (w 0x6f4095802b0376 0x5e606f81408223 0x12cc64f808b07d1 0x5e45d8816b0117))) (q (q (w 0x6ec6e581110366 0xc0de85430056 0x44667680df0256 0x2ec40b580030115) (w 0x2546e581bb01be 0x2d1a045c1bd0256 0x316c2da833b1672 0x31413f866d04d2)) (q (w 0x119c1bd806f081a 0x2efa0c1cbb1037a 0x118c0c1427f88f2 0x9fc0e3806f017e) (w 0x22c67780250726 0x53c5d8816b003e 0x6f404a81bb1b96 0x44406f812b0006)))) (q (q (q (w 0xe4c53e402582f2 0x1bc03681c7000e 0x263c0de87ba80db 0x22e012880d004a) (w 0x1b206fc0251019 0x11040a5814501ee 0x37c091898f0072 0xefc01281bd0116)) (q (w 0x2cdc46b406d804a 0x37e012898e8117 0x9406f80391019 0x4462da8cd881bf) (w 0x10fc34281c1149a 0x9f427b840d050e 0x11040a5824d000e 0xac4c081c7018a))) (q (q (w 0x51407b846317ae 0xefc40680df0246 0x940de898f00da 0x26045df81c7022e) (w 0x51407b8527000a 0x203406f81bd0246 0x1b4012898f077e 0x12140b684de804b)) (q (w 0xac56482168057 0x972015c3bf004a 0x67433a8cdb0586 0x1b143a987b9033e) (w 0x234c41f83430552 0x1624651406d90be 0x1dc12289fb0116 0x6f423180bf018e)))))) (q (q (q (q (q (w 0xefc012821700ce 0xb744c7880d007a 0x17bc1c18ae081bf 0x48e05f80770852) (w 0x27ec1488c290115 0x1920bccbbb13fa 0x19c0bc80770fc6 0xed41d7898f077e)) (q (w 0x37c2a384490246 0x1b1443387910e82 0x19c0de82a900da 0xf41df8025042e) (w 0x1b64bd898f101a 0x1dc2da810706ad 0x31c13b8281071e 0x2c1c88321017e))) (q (q (w 0x34cc259814b1336 0x1b408d81250632 0x19c27f84e9037a 0x263c4068381007a) (w 0x5bc015802f1696 0x1b61df8025042e 0x46407984f30701 0xefc406802b00da)) (q (w 0x254c0e0402b931e 0x1b61df848502da 0x85c0b780350381 0xefc012802b00da) (w 0xaa40a183448057 0x4944de811b011a 0x9340a582630202 0xf405f80bd087e)))) (q (q (q (w 0x336429e81c70016 0x3d407b897b1dba 0xf9402e83db036e 0x19c08e802f02de) (w 0x1b40e082170a0a 0xefc4068025037a 0xd601583bd131e 0x7c40ca80f51a15)) (q (w 0xebc6d8806d80ce 0x71c01e80bf017a 0x19c02e83db1dce 0x263c1df880d037a) (w 0x5541c040df8cd2 0x64c16482828247 0x3cc24280eb0246 0x940de80df042e))) (q (q (w 0x19a44c783bf101a 0x5bc0b6821681bf 0xefc015803501be 0x30d4215402b804a) (w 0x6cc66281ce806b 0x1d0401a83bd08a6 0x1dc23681ff10ce 0x6fc0dd84af10b2)) (q (w 0x46c00783951b22 0xd6c0f181e10a0e 0x193401289d3040a 0x166a01ac02b037a) (w 0x113455e8a6914d6 0xecc21485430296 0x27bc3a083830722 0x114c1538867191e))))) (q (q (q (q (w 0x17423b8c7f00e6 0x6ec2578c5700ee 0xbc08f835b16ba 0x40466e40df837a) (w 0x3ae1ca814118ae 0x13fc28184d90a81 0x3ac0db8507194a 0xd406f835b0236)) (q (w 0x6b44e940358056 0x75c08f81bb0122 0x193401280351762 0x278201ac02b037a) (w 0xd40b9816b035a 0xae012802b0c9a 0x5ec0738c651761 0x2a5c40140358056))) (q (q (w 0x274c41081650682 0x37e5d8811f004a 0x76c40a882305b5 0x37c0d680c91776) (w 0x9401a835b0236 0xd65d8811f0056 0x14d426384710c15 0x297c55b821f044a)) (q (w 0x76c19e835f1052 0x2eec266870714ca 0x33941548a9710ca 0x149c21c40df829e) (w 0x1d1c33b8af881d7 0x219c5148a530f72 0x390c2e785d90d8a 0x71c20b85b91c8e)))) (q (q (q (w 0x20a2091c0bf007a 0xcec0a1cb3908ea 0x28a40a141558d0a 0x71c20685b502aa) (w 0x148c07581231336 0xac35480df1922 0x1840a7835b0236 0x2440dd805f00a6)) (q (w 0x2ec408f81d7006a 0x16d438540df837a 0x48c4cd81c7081a 0xac0758a970a46) (w 0x1840a7835b0236 0x2440dd805f00a6 0x2ec408f81d7006a 0x37c4108341037a))) (q (q (w 0x18454b8c9080c3 0x53c06f88210682 0x2441ad81bb0236 0x2ec40eb811f006a) (w 0x9544e94035837a 0x96c181406184e2 0x19c1f1806514c6 0x9404c806102d2)) (q (w 0x2ee206fc03506b6 0x336c3b984790a7e 0x40408f807b060e 0xddc1ad811b18ae) (w 0x291c4e941239182 0x94091814384e2 0x37e01a802b01be 0xc1c66d83c90ee5))))))) (q (q (q (q (q (q (w 0x315c080811f00f6 0x46c012809900c2 0x37c01588c106b6 0x9dc0344061806a) (w 0x19c08f806504d6 0x1960b48c570122 0x37c03083e70286 0xd40158025037a)) (q (w 0x58c16d406186f6 0x1ca40fa878f19ca 0x12bc23d847910ba 0x1ee01580251776) (w 0x8143c78ce50ee5 0x9403d814f02ce 0x1ee01a835b0236 0x37e08f8ccd1461))) (q (q (w 0x15d43ac8791183d 0xd1c32e8de90d8a 0x8342d983290b72 0x11ec24e82050402) (w 0x5140a38c650076 0x940de8c9101ee 0x37c1bd83e906b6 0x50e6668ab08247)) (q (w 0xac06f807b0246 0x50a03dc061006a 0x1ec62b8123823e 0x1ee03080350056) (w 0x48e030802b0245 0xaa438382ff05c5 0x1dcc5dd80f7028e 0x21741028227199a)))) (q (q (q (w 0x315c51d82550e6a 0x18403d80990246 0x46c0158025037a 0x1e3a030c03506b6) (w 0x21dc2c58263127e 0x28ec12a8735044e 0xd6c08d802518ae 0x2f9c2c5407b8132)) (q (w 0xac03d80df0a4e 0x30c127804080f7 0x5a407e4041817e 0x37cc205804081fb) (w 0x3f400f81b10a16 0x47c06f809100ce 0x50a020c025037a 0x59c31540df8056))) (q (q (w 0x186438a846e8247 0x154430987691a4e 0x53c19d8355152e 0x46c0de81910332) (w 0x814015885d06b6 0x98c1b54143804a 0x18841f7878f082e 0x2174102820110b2)) (q (w 0xac01281bd0246 0x5560378c5700f6 0xaa41a189270f1d 0x81410089d10b66) (w 0x5ce16d8bba82cb 0xaa4493886d11ce 0x5ee19d8ae302f3 0x3240b380f31262))))) (q (q (q (q (w 0x7c284841102ca 0x9406f81551962 0x10462b835b0236 0x1bc015806100f6) (w 0x5ec06d40df806a 0x36e0de80c902ce 0x21742458c651999 0x46c015802501b6)) (q (w 0x1a1206dcc5706b6 0x1dc4e881bb030a 0x50c6ce8baf171e 0x80c10582090b66) (w 0x8141008859041a 0xac01281bd10ba 0x218462b835b0236 0x102c201840d01b6))) (q (q (w 0x10403780df087e 0xd4015806100f6 0x133429a8ae681b7 0x64c19d81790366) (w 0x11b424380dd0552 0x6f40648167095e 0xac1f4835b0236 0xac15c40df98ae)) (q (w 0x15543d681c48287 0xbfc19486c50e2e 0x8241d9814b09e6 0x323c25781c7041a) (w 0x21741028ccd0286 0xac01281bd01be 0x10462b807b06b6 0xd4015806100f6)))) (q (q (q (w 0x17dc1b940df81b6 0x142c0d8814302ce 0x10406d80df003e 0xd401581bd00f6) (w 0x59c0b9404180c2 0x9462b89d30192 0x234c42f835b0236 0x7a03dc0350082)) (q (w 0xb442c540db99b6 0xe5407e830701b6 0x40408f82710372 0x46c030804100f6) (w 0xd401581bd06b6 0x1860b487d28083 0x1ee4fd864705d5 0x1dc03d835b00e1))) (q (q (w 0x944e981670376 0x6f40a0811f00c2 0x6ec03b807a81b7 0xd6c08d897302ce) (w 0x940de806101b6 0x28203dc141023e 0xdc401281bd02ce 0x2860a0811f004a)) (q (w 0xedc14f811718c9 0x241a384b30722 0x9403d801f0142 0x104a03dc141023e) (w 0xe0c43383570e82 0xd542e985d90966 0xb5403b8c7f050a 0x6ec0288191032a)))))) (q (q (q (q (q (w 0xac03d8141023e 0x6f402080a102d2 0x1d0419740db806a 0x10fc03b8c7f10ce) (w 0x14402e80db082e 0x47c0de81690376 0xd403d80a10282 0xbaa06dc0410056)) (q (w 0x71c647839113f6 0x1440c880f701b6 0xd6c0dd811b00ee 0x47c0de80a102d2) (w 0xd4020807b0282 0x4b40e340518056 0x6f464784af0716 0x10e2050c11f004a))) (q (q (w 0x103c4eb82eb0196 0x2841b881230812 0x144030835b0236 0x1040a0811f00f6) (w 0xac01281bd006a 0x1061a189e2806b 0x51c0a2803b016d 0x2a5c1af8cda80a3)) (q (w 0x1b5445384ca80c3 0x2a1c1e2873b1436 0x103c315848a80f7 0x85a050c37b0816) (w 0xa7c5ea80f703e2 0x940de80a1038e 0x2034092898f077e 0x278c2b588a68143)))) (q (q (q (w 0xdec2338b910b8a 0x15405080e70916 0x19a41a1807b19b2 0x25ec0158c39087e) (w 0xebc012839d0706 0x11b401a880d024a 0xdec568846680f7 0x17da050c48b0c02)) (q (w 0x15205bc37301ce 0xd3c00540a18142 0x286c4fa80db86a2 0x336454383c50e76) (w 0x2dc10b80670142 0x34cc03d81c1076e 0xefc21f81bd08da 0x25ec0158c39131e))) (q (q (w 0xebc012839d0706 0x12bc01a880d024a 0x1ee01a880d024a 0x1ee03d803506b9) (w 0xd72050c4790955 0x1ec01a880d1906 0x2fe4009805080f7 0x18640e083b70d12)) (q (w 0x17a436786af0b72 0x1e443d785250976 0x28dc2bb86c512c6 0x263c0de85c5020e) (w 0x21041df880d01ee 0x22c2a381d11066 0x145430c844680a3 0x1445f981c10686))))) (q (q (q (q (w 0x1463238c39004a 0x11e406fc62f0c29 0x2a5c2b78070822f 0xd0c4bb82a1022e) (w 0x3dc0de8bf30382 0x1e8c4e48161077e 0x20fc5e8880d0c8e 0x117c293864700a2)) (q (w 0xac4c78c3908c2 0x14603d843f006a 0xdcc07380af0321 0xef421c821901e6) (w 0x5845b584d309d2 0x394257883f08da 0x940de835d024a 0x30e41df8051131e))) (q (q (w 0x219c3a380350056 0xd440680350b8a 0x1ee01a880c80e3 0xf7410b8e31158d) (w 0x16e42d78bfd0b62 0x15dc36782ff10de 0x150c03d8025037a 0xac36287af077e)) (q (w 0x171430d80710116 0x321c2e040af806a 0x4b630d86728247 0x144057812317ad) (w 0x70409685b90a86 0x171403886c50f72 0x32ca057c0350056 0x1e8c5788cd904c6)))) (q (q (q (w 0x1c44bd808b015e 0x2be01a802b1872 0x1874091c6b10b09 0xaa46b586070c3e) (w 0xe0c1c28c830236 0x14dc2de85bf1766 0x13343b885771242 0x2dc256412d8a9a)) (q (w 0xdd410b8e31073a 0x16bc5fe85b107ba 0x263c1df8025037a 0xf1409685a2816f) (w 0x16e456e412d8a6e 0x150c0968cd9016e 0x1b143c885c51872 0x22c3d18a8f15e2))) (q (q (w 0x1c403d80af12f6 0xd45eb802b006a 0x2a7c1bb85c0816f 0x14dc1e285a30b72) (w 0x29c5f48acb19b2 0x1e8c5788c390a86 0x2bc05b897b0116 0x1c402880350056)) (q (w 0x2c76e806c814f 0x2fc58e824d02fa 0xe741d9814b018e 0x7c02881bd0966) (w 0x99c10b80670056 0xefc012807100f6 0x2be01a898f014e 0x19c09c80cb017d)))))))) (q (q (q (q (q (w 0x24bc20e85e8816f 0x31242dc85cf11b6 0x71c453841709de 0x134c31483c519b2) (w 0x1d1c61c846d08f2 0x704362879110ce 0xec01e80db1772 0x3ec0a7817d017e)) (q (w 0x46c05b81910332 0x19c0578101024a 0x263c4bd808b042e 0xefc0288025037a) (w 0x99c015801f006a 0x1c6038807b014e 0x111c5eb86190d21 0x2c1db8d030382))) (q (q (w 0x317466c803b007a 0x20340de80931ae2 0x1ee274898f077e 0x3b403d8267042d) (w 0x24e4068025003e 0x51c2ee83230019 0x29e08c80f3180a 0x2f9c123863d1d6d)) (q (w 0x29c10b8d7100f6 0x36bc1db87131d66 0x20344c783bf004a 0x46a03dc093037a) (w 0x40409282ff19b6 0xdcc31183470cca 0x1c944df803d15da 0xefc012809300f6)))) (q (q (q (w 0x1ee0de880d131e 0xbfc44987cf0cc9 0x404092811b19b6 0x2c2a049c025068e) (w 0x3cc60284af09e6 0x263c1df80930232 0x39c7704093901a 0x3cc60284af038e)) (q (w 0x2ed432e40a78232 0x12bc25986010706 0xb5c06d8d0a815f 0x4fc09c866102ee) (w 0x14dc2668771015e 0x31740618cd90076 0x85c10c80671ae2 0x940498daf014e))) (q (q (w 0x2034045898f077e 0x14403881bd00f6 0x71a049c02b006a 0x18dc14080f70172) (w 0x342c036800b0332 0x3174061803b007a 0x6f410b821900ce 0x2be4c783bf101a)) (q (w 0x7c4685817d0185 0x46a05cc06702ee 0x2de0de8125016e 0x31c05f817d00d9) (w 0x12cc1ce83b300db 0x2bc03380b9016e 0x192c0768267042e 0xac012807b0126))))) (q (q (q (q (w 0x2034045898f077e 0x1c401a81bd00a2 0x1b6033806c80e3 0x3413c8b710221) (w 0x11b4073818f059e 0xdcc25781470076 0x30e40798119037a 0x191c01a897b0056)) (q (w 0x71c0378411080a 0x1ee2748071180a 0x29a045ca970235 0x4640de84f300f6) (w 0xefc01a898f01e6 0x15a4045407b806a 0x278c2e2408b929a 0x13a461c81610116))) (q (q (w 0x2f8c1db81c10686 0x1c40158647003e 0x2532045c035077e 0xa2c2a38a5d035e) (w 0x22c41f89e30b8a 0xedc0e084e90686 0xac323801f17c6 0x22e01a83bf00e2)) (q (w 0x122a049c3210eed 0x4040cc84af01ee 0x6f454b80610676 0x1b409c84ae80c3) (w 0x65407b80db0916 0x46c030814f03e2 0xac0de8da10126 0x1ec10b806700a2)))) (q (q (w 0x22c4c783bf004a 0x2057c03500e2 0x5840b181f7003a 0xc2403089951ace) (w 0x10c099811b0552 0x9403d821700ce 0x1c1c045898f077e 0xd40158c391776)) (w 0x3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,819739252942069793),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,14161666199),(10,3033037474736217297268485768767508926985019406),(15,121510666289266),(16,9150620989089882620001),(17,8892371089404626256054),(18,1105953),(19,560806112226162714636802317919660936527897),(20,139104395567159),(21,1794081),(22,129208119517298),(23,14698537099),(26,1302561),(27,76171514159220371703857267),(31,14020966784797604806688),(32,68727597850716),(34,120408737988662),(40,1712161),(42,129208119640178),(49,1117024661197520928),(50,70729613652724947470131339),(52,53199119357152700186869899),(54,2810193379723430964206436290248392908674785416),(56,1884193),(57,1139531115805270173),(58,139104932995279),(60,156546506101198065766588267816342144671770),(61,10268860449),(63,100955857835763100998164497),(66,10551947481160811274251),(69,14832312353),(73,136904701304985),(78,1040455772629549190),(79,58830784749582),(80,14295810162),(81,23021416366234767522261577509791220694040582389874),(82,1139527814250438770),(83,66498299497096350740406417),(84,139104932995150),(85,2515288693821595278891962281033762),(86,13893157015),(87,136899466256417),(89,42041297947469305047510936610424291382),(92,23021104166694346864432270225284445091002563305611),(93,76473708761182573486997692),(96,9150666050928169631776),(98,7563957791725995540616),(102,1418651476888363022),(105,542281209391555010140188172302),(107,32988167667738),(108,1139547609620979900),(109,1139514620849135755),(111,1121513419297931378),(112,131956093378672),(113,8154442781860782784658),(114,1035928528602734689),(116,3357577660484672544790),(117,954876934013198478),(119,9335174030106943537182),(120,1139544862318485692),(126,544757696257681158551547027595),(127,4026990624),(130,8486430115490559475726),(131,9150666050926625734753),(132,36574249042195059503743001),(133,29922832695026112912244742),(135,3689704629351324319775),(137,16321753051493542756696070),(138,131952066846832),(139,136903493304434),(141,12214255649),(142,8117481710027910766625),(145,247613398103517349159771635746),(148,1040451924338860179),(151,115462613950599),(152,1085496717980836020),(155,66526963695641),(157,138550679371830),(158,9335137998015416565948),(164,9335174030109292347470),(166,8043600158134588669966),(169,299616249814161661050187145245),(173,30512035821975053840924863109280808301809214152731),(175,1139547609553813618),(184,31133529438102815655477258),(186,96723363845204846253522976),(187,544759510679432752772762730642),(190,981871590588432527),(191,104580717175511742178615378),(192,921139219441970303187357696050),(195,8670960626971927199878),(196,131951999811696),(197,63476280095962207840485516),(198,1116992773347049504),(203,21476384800),(208,32988167659549),(210,136905372786869),(211,1288047087694594062),(212,1288047087694561294),(213,63228495937591),(215,15637291088),(217,129207784521866),(218,581898317464809291229072408714),(219,120960977158258),(225,4612203982968177786906),(227,14228750536),(228,8892366588004559020166),(229,1080984320984899696),(230,3758350353),(233,6490618690496200400602834961432601),(234,508963937866530830),(236,139103053766856),(238,127007821758663),(239,7785453852792479875210),(244,1058472916696588402),(247,21475328032),(249,7584153680),(250,80273610948643),(253,1085496716705276043),(255,91819019944070),(257,98416089710726),(258,124804368777350),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(263,1117024656499859488),(265,1657386792527863825),(266,127558852468871),(267,711649014735487009),(269,194621209362531),(278,6125540270296067348021251699720226),(279,1117024661197946912),(280,166031557738513),(281,100066833784966),(282,136351656902688),(283,76171477279255118197964914),(285,1612345298024603689),(286,15975330746489054158862),(287,36271944012010680888868896),(288,131957099724814),(289,544997683829014560),(290,100067437764751),(291,76171514199766512648708300),(292,132506923425997),(293,1121528264047124633),(298,5866771763054372855950),(300,8892371075658583056529),(303,17780452833152137192924103201905655826),(308,11544125578),(311,76171181784531529139224590),(313,986399382491603083),(317,1058470170803470504),(324,1630361895557521419),(325,9298280541963484373107),(334,72543223819644666194804872),(337,63228495937586),(339,15638012054),(342,11289920813158069854226),(343,9335137998015014060238),(344,14228717645),(345,100617327632498),(346,100067639189650),(347,98968060182643),(351,37782510941179010066145294),(354,63229099917365),(355,579421832443497172223551733792),(357,1139539913509404845),(364,16617317566374689056132723329823137815),(370,127007083249814),(374,1040418382992457758),(379,450378656582459409),(381,9335174027361318961352),(389,1085481323139809415),(390,4464630012783899181082),(396,55315034689386229911437448),(397,9187564043223428407410),(398,120960977133715),(399,139104931954745),(403,1032495794575179479080858001434),(408,76473745650166570851860680),(409,2213866024262623813658),(410,3689619060958806884358),(419,69521278336081311319507059),(420,16617317561419300461217300369379508230),(421,4868318081494278964372113889419286),(422,1121528813870399654),(425,24181431311140196295327758),(427,15704260622),(428,63779392602162),(432,21475328056),(433,1441218405239021600),(434,252231817850249238),(435,21475295264),(436,1085497266796888209),(438,252219173399379982),(439,6491118865425713389594503136149518),(444,136351656443936),(446,1117005969499996192),(447,139102919499930),(448,121510733349021),(451,199018785882147),(452,1468216364308684806),(454,120410684883144),(459,50029926801422),(460,1085497266461343889),(467,15503843351),(468,7464223873909382567510261274869794),(470,12987016787981905813536),(472,1117012566569861152),(475,139103053611165),(476,128103306305670),(477,1139531116342493384),(479,10604478497),(481,9335169526511544582259),(483,127007620407462),(486,2211005499581924213504224828604426),(487,12175328513094859710474),(488,12175328519691929477130),(496,247603725516224686323537100806),(501,14094114963),(505,436899196801646618),(508,1504253408134668358),(510,1666466566462398514),(512,1139531116342476954),(515,960673812940915499691307376719),(522,132505379938511),(527,1080990366620844071),(528,114363102224523),(530,1349331213576606419231832020547063060069867543),(531,1504246261309063182),(532,1504246261309030414),(534,1139547610090487922),(535,76473450484245341574242449),(536,1040453024655581298),(537,409857804808216601),(538,1058466873409667279),(539,98967590625448),(550,131955220938833),(553,986399382491603098),(555,1823976541990764550),(557,124259512238194),(561,132505379938449),(564,986403231184846962),(565,76473708761179823500034248),(569,1522266157712302098),(570,794653),(572,14295916658),(574,8634067138824910782578),(575,10268827783),(576,117112149532786),(577,14698569842),(579,14161174642),(580,120410684416114),(581,981901281160478835),(583,355817358729936913),(587,2515318406800869481699318296150048),(588,1139547609687883890),(593,1139531115939840200),(596,76473708761179823164465352),(600,486447589735653418),(602,1139547608681250930),(607,76469022639588679136575513),(608,36271648855103250889277464),(614,420),(615,1558296054712582170),(616,136904365744242),(618,9335038906177552965786),(619,13893034119),(620,1040451924674576498),(621,42041298039091981039655947453574930446),(626,1121528812528042168),(634,15053106169082507141192),(637,307039356319764441765379637276),(638,8671010161618347769970),(643,124259512270962),(647,10671095862),(648,1139543212648005808),(651,13490380935),(652,1139534964230520946),(653,126035128894307208792604703),(654,1288079523354763281),(655,43432857034774),(656,9150296677684942733342),(659,116562259992721),(660,139102516559986),(661,8855419053355559501905),(662,1585320401323098144),(663,1585320401323032608),(664,12987016787981637378080),(665,7383693401798483610300884095459404),(668,194620672491619),(669,194621209395299),(670,15705333875),(671,129208120270962),(672,15705358563),(673,15436898419),(674,132505044328587),(681,1139547607003398258),(683,9335137985368885264541),(685,1053963273782313099),(697,8120623136),(700,1085494517749325969),(702,103916265373852),(703,1747451636638908488),(704,1612371136950886438),(705,21475205152),(706,1837523629186318408),(712,11142950439680048193591),(713,41376907056080067693552795543545495584),(714,132505043869831),(715,9187564043223227007144),(716,1080992019109970070),(718,1080984319374286960),(720,614091105900292572029103235270),(723,43432857034778),(725,129207784661199),(733,136902889504882),(736,9150670557827942711496),(737,4612199482117329248270),(738,136350046027809),(739,7600707099806568538138),(740,37480722275694266527842348),(741,307042983687595652805013159942),(744,9187564045425672847533),(747,1058470171004977307),(749,1751918947952836614),(752,9335174029561348718773),(753,927827290380238880),(754,1135039063399170220),(756,1657386792527921232),(757,202317723697256),(758,542281209981927381692559122446),(759,202317723664464),(760,66196436765371994835517471),(761,4125806661722910743014263376425447106149679138),(764,7181451338),(765,175925618778137),(767,1139547611097522345),(768,1103501769634365555),(769,63145347823026137458639241922992300063),(770,1139543211641249949),(774,134705409843314),(775,9187428909396083916950),(776,1139547610090717298),(779,124258908258418),(786,8855491060922825105507),(787,36272091640008665385730100),(788,50583642456090),(790,139104933027954),(791,136905641074802),(792,129207382007922),(793,139104664330354),(794,139104664068210),(799,1139543210299138205),(800,9150688572223633391731),(801,1117027409843110003),(802,1135041810433212531),(803,1892559),(805,139104932823154),(806,14698143891),(807,37783396411922746918273056),(808,4169432588351825379360),(809,1769933346462318598),(811,1841990941372801030),(812,1693419987324829752),(815,96723363845208144788455456),(819,1121530463137849554),(821,1080963973845483571),(822,16107610289),(823,1139539913039536242),(824,122404993754203550075928582),(828,1121523862779265176),(829,58830449360938),(830,1558298803491651613),(835,14697775127),(838,172626681258013),(839,10552519481748491984928),(841,1823976542863245327),(842,626472924366164547869290889416),(843,14351814606019314769930),(845,436892599731879950),(846,508960090113040416),(847,508963937866678304),(848,1515552),(849,247603725516224686324409581583),(850,1751918948825391110),(851,1824007879146037254),(853,14315123789751604543522),(854,15052993577442018426905),(856,15089887040847405711394),(857,3449143),(858,16712007712),(859,3514655),(860,3547451),(861,5829680087381794095134),(862,15238852620564675428383),(863,3186959),(864,113260302041103),(866,413),(867,61484137663792735386492122205717807131),(868,9335174026808475754610),(872,3383583),(873,53171148181307814053027016863780118534),(874,12765628834200420999199),(876,68457675951881792599830447051896012832),(877,17594266632214),(878,14647165183078376472610),(879,14315123814493904920648),(880,3187043),(881,63229099458579),(882,1441317909162057742),(883,11807276451493889433614),(884,7261726632732959085979889155498082),(885,2147737614),(886,32988167667726),(887,70727990267159723423039514),(888,927828395126538267),(889,1085496168560533619),(890,168798831488408975128838621949752999403545),(891,98416425255046),(892,282280554095039643588122443799),(894,1080950782457413659),(895,8080597252170094690443),(896,4612203982968177786911),(897,226507515756569),(899,3547447),(900,3383611),(902,4694475664285441633123424192337446827991564322),(903,127008761307302),(904,138552290164768),(912,3547457),(913,130880535097076109283704864),(914,1035949424961503432),(916,80273610948709),(917,711649014735487006),(920,3187019),(921,127558852591799),(922,1035908187906162790),(923,127558852616375),(924,3383631),(927,3481935),(928,3514703),(931,3514715),(933,3514721),(934,3383643),(936,491552),(937,4026941466),(938,1085496717980950733),(939,1396146123604959254),(940,1080944184179867760),(945,4169432588352093814816),(946,990912328639283339),(948,1116972981198831736),(950,6510010393),(952,3449191),(953,15168348274),(954,517972787932479526),(957,262173),(959,39881586467469552325583787078661169178),(960,3481963),(961,355817358729936927),(965,74962293205176722878677106),(967,1053922586415644778),(969,1548320),(971,74961555222847426265235570),(972,616564261504849560192244039702),(974,120960977617043),(975,175925618794525),(977,416),(978,458784),(980,1080983764852793371),(986,563003285842886688),(993,15200662114420499546144),(995,6510018592),(997,424),(999,128108541395150),(1000,1396182411850997810),(1013,355817357991690257),(1021,76473745650164370754699433),(1025,10067533938),(1026,1135020357942763546),(1030,10604445729),(1046,1053968764360220768),(1050,1414199008578387997),(1057,9335169526511208628397),(1065,819735405792378934),(1068,927821796849270862),(1070,981864992377716826),(1074,63225609928730),(1075,428),(1077,30790016974870),(1082,29319698112917294823981070),(1083,344102),(1097,9187460449436949430387),(1107,1135026963468754974),(1143,136904768413849),(1144,86447493973113646958772238),(1146,9298240006262598221958),(1151,4746623651377128618673754375143438),(1162,309519770017737200166794158094),(1165,13429788191944845393964),(1168,196819561537571),(1170,1720391),(1171,7181140018),(1174,8389017642),(1177,126454307012669),(1178,19260506141),(1180,1288079523354763286),(1181,86447346669378134168313878),(1183,1058459725644046478),(1184,1053956124540297330),(1185,1058466873409265803),(1186,3355787290),(1187,3383599),(1188,1585320401054597151),(1189,9335169526510470668403),(1191,75264524642054434038972448),(1192,53332220182560),(1194,53332488618016),(1199,3481959),(1200,1058472916629209118),(1208,3547423),(1210,166033168457770),(1211,1414199008578387999),(1213,113260301500449),(1215,131951865233469),(1216,13490135175),(1219,100954604024655382099796042),(1220,175930249510944),(1222,20267753486),(1223,10604380193),(1224,175929444237344),(1225,827014676003959742973000204302),(1226,1396182408629731366),(1228,13892837511),(1229,14027399318),(1233,189168778616193038),(1234,8117283551094550700171),(1235,1855545175393804320),(1237,1139543212648366288),(1239,120410080493682),(1241,321),(1242,563003285842821152),(1244,175929980952608),(1249,101711335620639),(1252,3416379),(1253,111230510555992018222112829),(1254,76169041899136147046129718),(1255,940910601039015841510602686524),(1256,1134987379708313724),(1257,80273610948704),(1258,1085494518957400233),(1260,13430670897469796474912),(1262,810742502202261534),(1265,563016481593065532),(1267,544988887132012576),(1270,1058473471284396146),(1271,1135044010866016371),(1272,53332488683552),(1277,6912663566),(1278,3547439),(1280,3416445),(1281,1053962173599563979),(1282,136351656443961),(1285,9298276030116244635762),(1287,981897979068268571),(1289,1139543212446843085),(1290,1139547610090455154),(1294,114363102470286),(1295,139104932921458),(1297,1139543210634641553),(1300,16912711741),(1301,8117414156033902870561),(1302,13208413754460270542886),(1303,1139531116342124698),(1305,8633787858466026315806),(1310,1117024661197946937),(1312,544988887400448032),(1313,9334975834338937225364),(1316,563012083009732650),(1320,3481969),(1325,113813011087375),(1327,1396179110161997862),(1328,1414199009651957786),(1330,3449203),(1333,101716705247376),(1334,436899197002973213),(1335,9150566928848098377817),(1336,1035947773277192231),(1340,1441220608355917856),(1341,113813010628743),(1346,871584749913088801011032358944),(1348,6789108968389117878408),(1349,5131996854233265222068037177450550),(1350,954879131560116373),(1351,3416435),(1352,7583793184),(1353,1117021357562339383),(1354,113260301647887),(1355,63225945579546),(1360,8634112154473641828406),(1361,9298140911124588765262),(1362,1549697656571709014030),(1363,1080977170870697999),(1364,9335137983717805637662),(1367,1612345298024710199),(1369,1139531664151781490),(1371,129207784136843),(1375,11807033228536776048672),(1377,21475074065),(1378,1139543212648317098),(1382,139104597278781),(1384,1139544862318485724),(1386,1058466873409249419),(1388,111830102944390724457275474),(1390,1657391190910009447),(1391,8892141388778314014750),(1393,1062978718233239690),(1394,111834973357709642949214290),(1397,139104060407989),(1398,119860996128883),(1399,486447588594647066),(1400,3416427),(1403,10552519480644684996630),(1406,139102985756733),(1408,10552519508132475691030),(1410,2751725593),(1411,1116979579207491614),(1412,172630506700850),(1414,1139544860908757149),(1416,1058466323049865370),(1417,50029926801430),(1420,13893181590),(1421,1121528813870293106),(1423,114363102093451),(1424,12282126450),(1426,9298280541963685331113),(1428,136902688170168),(1429,113260167282749),(1434,8855364996965891448886),(1436,7181139994),(1437,129758144315435),(1438,71334740861516985543000203),(1439,86446830160570457639878687),(1440,981884777949028379),(1442,16710967353),(1444,136901547139241),(1446,139103389261938),(1447,1139540462795399282),(1448,21475860512),(1449,1558296054712582175),(1450,1288072926284996630),(1452,1121528814205788361),(1453,508966136889966624),(1454,14698070130),(1456,1135044011469906035),(1460,117276946786430853025415202),(1468,8634067138824709456076),(1472,916185041101089603360561643547),(1473,9003002016999626956948),(1474,1139543212648317117),(1477,1139527816330846322),(1478,1121528813870252208),(1479,8389484599),(1480,9298280541963484291187),(1482,127007687565462),(1484,1139539913509396685),(1485,1139539913509298381),(1487,12987052816778052313120),(1493,1504311682318065678),(1494,14094360755),(1495,481935193277063182),(1497,13208413754460270772294),(1499,166033437286455),(1500,126457931743432),(1501,432),(1502,287),(1503,1720455),(1505,114363102478471),(1508,7181058074),(1514,14295687315),(1516,515036255462066339858967806088),(1517,1121523315976364201),(1518,16912220192),(1519,1040455772629557383),(1520,136905574195431),(1521,127008224387187),(1522,1414189112973738015),(1523,936862535705043083),(1527,120410416423026),(1529,1139547611030405333),(1530,1504246261309030431),(1533,563012082808258592),(1534,8707921672962785788108),(1536,12986944727088460570656),(1539,1288047087694618638),(1540,175925417476121),(1542,69823804830804306664931442),(1543,8892312527214696603738),(1544,9335151511563212128460),(1546,990912325082046578),(1548,14020966716625668972576),(1549,189168778616160270),(1552,114852565094406983399596124),(1553,166030081343529),(1555,1121528813870252205),(1557,68722295570458),(1559,127007687368839),(1560,16711852146),(1561,136905305284761),(1563,14697947250),(1564,119857371365409),(1566,9298240006267967611082),(1568,9335169526508390031475),(1569,581655),(1573,128107802738802),(1574,136905573720215),(1579,716158662482206859),(1583,1134987379708313632),(1585,108203325485551235583762470),(1586,14094164121),(1589,1630431714076123171),(1590,13288783955),(1591,307042983687456028022492430370),(1592,1049465170840174726),(1594,1139534962821079154),(1595,1058472919582457970),(1596,132506655146185),(1598,172630640795674),(1600,136904701657289),(1601,13289054361),(1602,15503794326),(1604,175925551767584),(1608,14295416946),(1609,127008761110663),(1610,15503401095),(1612,720663361889706126),(1614,1139543212648317100),(1616,1017933924591100018),(1618,1058466319492538482),(1623,409868250168680467),(1624,995415378242396298),(1625,109412029908202684592807978),(1626,1135043455740772441),(1627,32989040082969),(1629,1085494517883805879),(1630,517973337956999210),(1632,109416420787265219813277726),(1637,15503376519),(1639,1139543212648186057),(1641,1121530463070601422),(1642,127558852821063),(1643,1121530463808798926),(1644,128653464518689),(1645,63225677144086),(1648,679959),(1649,1121528814205984849),(1650,63229099696154),(1653,9298276032309361516649),(1654,15503450247),(1657,1666395641519685651),(1660,1121523866068074649),(1661,129758144512172),(1662,136904768807138),(1663,1085496718383489169),(1667,15503646855),(1669,138551150149809),(1671,1139539913106604205),(1676,136905372786914),(1677,1139547610493149365),(1681,1612416773058781222),(1683,9150404814659709632569),(1685,1139539913106366621),(1687,136904701305001),(1689,6752269527285920612497),(1697,130306826453197),(1698,124806650757288),(1699,53199119357155448965939336),(1717,13208413748962376736809),(1721,1121521114201645228),(1724,132505044336841),(1735,14020088509750865256508),(1736,87421308977176),(1744,136904701190297),(1747,1024032),(1751,119860660609139),(1755,139104932520117),(1765,13892763783),(1768,6715331001493094449206),(1770,927840490828922958),(1771,136351656902713),(1772,819742553489719320),(1773,74960116147105199498666038),(1777,119857236664347),(1780,9187564043226314096808),(1782,136901546647657),(1788,71032730812578762820239498),(1789,70427603630808318149271692),(1790,139102986313901),(1793,9298140877039728304144),(1796,128655074705451),(1799,98967590600800),(1803,409850657982636046),(1805,481935190055444497),(1807,1117019163639873575),(1819,5111707026057354508643886771110033),(1822,1360215745762869262),(1823,131953811923116),(1829,175929981067296),(1838,1139539912234213546),(1844,767614100285683726121861111835),(1850,4125806661722910743014263376384913609589063714),(1863,20605488376131206670254114306051637282),(1865,1085497268072161425),(1866,13429788193594314154028),(1867,1010270902270517682980094640147),(1868,1288079526508888095),(1870,1116992773615460380),(1871,9298276025712023183453),(1879,1121528813870096557),(1887,539779337260333621221463228444),(1901,136905372786872),(1904,66498483964537087903039633),(1905,39216688545572550453213172169052496012),(1910,8080601732130087682126),(1912,136355146301483),(1924,1117005969499996217),(1925,1139540462795194525),(1926,1080962878159519856),(1938,94909975115782900881260664),(1939,131957099724843),(1940,86447494243330724112629774),(1947,981883686357368922),(1948,9150512885652569923662),(1951,9298086840441269624910),(1956,465519862336850895076083253388),(1960,1040455772897853591),(1961,1135026961186545691),(1964,124806851911818),(1968,86447051521447660141928462),(1970,138554169589803),(1982,435805674616520401644369838214),(1983,175929444204576),(1991,14698340499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400002 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc16780db0171 0x12bc24580f7028e 0xac0de81251a66 0x85c4c783bf00a2) (w 0x22c012803500f6 0x2bc00085c4803b 0x282000c01d006a 0x16e4577401d9706)) (q (w 0x51c00e81c7082e 0x2c1e282d7059e 0xec01e827d19b2 0xcec05f80c318ee) (w 0x5dc0a7817d00be 0x1440de8191023a 0x191c4bd802b1872 0x1ec10b806700e2))) (q (q (w 0xd44c783bf004a 0x2eba00ec0010116 0x336412083570892 0x16c06d8c77052e) (w 0x2fc036807700ba 0x1440de8139018e 0x191c4bd802b1872 0x1ec10b806700e2)) (q (w 0x4045898f004a 0x601a83bf003a 0xec063824d0295 0xa1459e80c280b7) (w 0x16c06d800b1a16 0x42598391038e 0x19c0388051037a 0x263c012807b042e)))) (q (q (q (w 0x7407b80f50116 0x3b8a000c035077e 0xf400581c70502 0x5f405f80c30076) (w 0x3d407b80011456 0x85c033808b003a 0x940de83bf131e 0x1ec02880350056)) (q (w 0x10a2000c035101a 0x112434e823f0746 0x7643387410ae6 0x74a012c76d1b21) (w 0x31c2015c6c50e2e 0xbfc69386651bd2 0x285444984ae806b 0x1e944e8876905fe))) (q (q (w 0x40b58da70ae6 0xee101820510a6 0x27ec00e80350eb1 0x81442980010f4a) (w 0x824106885903ea 0xec0dd80770416 0xd6c42981e7004a 0x4043ab8d90803b)) (q (w 0xd669184b2804b 0x1e9417f8d270cca 0x13343838771004a 0x82410582271776) (w 0x7404e8735041a 0x442989d3040a 0x41b3401d86b6 0x15d467f40259366))))) (q (q (q (q (w 0x14d42da856107d2 0xa464e85cd04d2 0xbfc332403b844e 0x1fec12880c4807b) (w 0x30401e859904ae 0xd2028c2ff0002 0xd62668771044e 0xd45db8665157d)) (q (w 0x156400080510076 0x27f4362871705fe 0x9426687711776 0x6ec0b5835b1b96) (w 0x7404a81e70256 0xd0c3328916806b 0x16042a58575066a 0xc142668771006a))) (q (q (w 0x89c01282ff0612 0x4ac0dd814f0022 0x9600e809503ce 0x306422284950c4d) (w 0x1ed46c781c30c9e 0xfcc1a184ef136a 0x1b1438b87a31402 0xee0008750806b)) (q (w 0x1fe401c8a8b0165 0x225c01d833f0056 0x220c4288889006a 0x40128885110e) (w 0x5ac0a78dcb06b6 0x2540f3812b0376 0x7c57e4025803a 0x98c2588b391206)))) (q (q (q (w 0x231c47d803519ca 0x467688d7116a 0x79c0dd814f02d6 0xae09580951b96) (w 0x1a1424c85cd0181 0x1c11c83350676 0x400f8ab31a56 0x37e40d940078022)) (q (w 0x1c432854304b6 0x238c46380351206 0x332c00088d7116a 0x5ac012835b0056) (w 0x372c0f381bb029e 0x1e00e812b012a 0xd6c0038ced1119 0x3b82003c01d004a))) (q (q (w 0x64200ec3e91962 0xa9c0e3806f0822 0x9623183690bfa 0x27f400e81b31c79) (w 0x12bc2a180dd1776 0x79c326835b1006 0x95404c807702ce 0xb941db401d824e)) (q (w 0xcec10e81931c6e 0x2eec4fe8a910522 0x79c3268001022a 0x49c12a807702ce) (w 0x632015c0dd08f6 0xcec167828b1512 0x6440c7800d076e 0x2c414b829505ca)))))) (q (q (q (q (q (w 0xac01280b5048a 0x4243847b01ba 0x9540b381e706b6 0x12bc003801d024e) (w 0x19e2003c007024e 0x361dc866504a6 0x2fc14b85f50cf1 0x4ea00ec00d017a)) (q (w 0x1fe444a8ddb097e 0x47c6eb8001110e 0x960038c5706b6 0x47c6eb810119b5) (w 0x940038c5706b6 0x269424f80fc804b 0x120c071402b83ce 0x4c015849b004a))) (q (q (w 0x1c62b811f0012 0x280c1c081b6804b 0x241ad84fd00ca 0x315c08f818b02d2) (w 0xae0f3809100ce 0x4041db8cdb0275 0x1c62b811f1bae 0x1a41aa403586b6)) (q (w 0xee04881e71a16 0xec5688a0300c9 0x13840ca84a501f2 0x2ee40158035134a) (w 0x62c232846308c2 0x5a404881e7004a 0x1c62b811f00ce 0xc1ad81e7003a)))) (q (q (q (w 0x315c08f80670122 0xcec031401d800e 0x5a403380011e92 0x315c08f81e70012) (w 0x19b47be402586b6 0x38fc5a4402b8422 0x2f4685827d01b6 0xac7a48025001a)) (q (w 0x5a4033811f003a 0xc004809118ae 0x1e0f3835b000e 0x2eea004ca9511fd) (w 0x3384314400d847a 0x3004212401d8db6 0x96362875b1626 0x13b40ad84250db5))) (q (q (w 0x12ec52086b70e82 0x22dc34e844910ce 0x241400088e710da 0x29b420d867c8057) (w 0x1c5c16e8abe806b 0x6c3ba403b8d8a 0x13c33d40198032 0x16340ec401b809a)) (q (w 0x32da026c64b143e 0x14fc157404f8686 0x16e0b088c080a3 0xa4a02ec59d0eb1) (w 0x213a02fc1f903ee 0xd3c07840619b4e 0x2a4c44740658c6a 0x133a033c67b0f4a))))) (q (q (q (q (w 0x17ea034c955083a 0x40402a406d862e 0x1904108829880df 0x310428880f1085e) (w 0x1ee0cb80718b9a 0x242416c8697080d 0x1adc04288f3112a 0x14cc473408b90ce)) (q (w 0xe5a048c7870a92 0x2660008095811a 0x26461c86e50b4d 0x2eec39089fd011a) (w 0x32bc2ed40998336 0x2224447857f078a 0x27643386b7010a 0x27401286970121))) (q (q (w 0x1a404584eb173e 0x214635874b1802 0x1adc0d380890db6 0x369c468406990ce) (w 0xaac18b8112810b 0xedc3218ad08123 0x22c40a9881d0c7e 0x1b6c08088bd10ae)) (q (w 0xe5c3608e93115e 0x2862e6819b141e 0x26405083a71625 0x2be18a87a48143) (w 0xa9419f8693040e 0x1ae45f28b390556 0x22f445b8bbb072e 0x66c4588857141e)))) (q (q (q (w 0x28605086470132 0x191c058c0990e21 0x29e445f40a18142 0x14a2059c8bd1106) (w 0x3a205ac479175a 0x12ac080860d159a 0x284c0e340b78966 0x2de05b83910ace)) (q (w 0x37540e382951445 0x2dc63a89d518f2 0x98c00f80b508c6 0x14445b8e1b0fb6) (w 0x1bea028c0990142 0xe4401140b78d26 0x4045c585571336 0x178c07f83650676))) (q (q (w 0x28402888831e12 0x191c05886470132 0x8c32388ac8047 0x90a011c0010132) (w 0xf3c65740518892 0x8b4089873104c6 0xc5419f89fd0d56 0x20c04383170622)) (q (w 0x2a445898bbb07e6 0x22f404cc00d0f4a 0x25445c88b110ae 0x2860b082dd0ab2) (w 0x58405085a7115d 0x232c02888c08143 0x8c05088ad119e 0x21e408788948143))))))) (q (q (q (q (q (q (w 0x12ec16c40b191e6 0x127c0bb4025804a 0x12bc5f180a70916 0x941a540a783d6) (w 0x224443888eb147a 0x2c402880230162 0x9478487c6804b 0x9605083790142)) (q (w 0xec2053c33b014d 0x32012c0a1004a 0x2862d3851f0346 0x264438b86d11d31) (w 0x2f622a87c28173 0x1722012c6470049 0x1e6c29683a909d6 0x21d411e84510ece))) (q (q (w 0x960008024817f 0x30e3d485a71171 0x1b642f740c58046 0x25445e40c78892) (w 0x283c04c88ae8197 0x32c04a88b110ae 0x26616e85590336 0x23042958243119d)) (q (w 0x1bc04540998132 0x1b54015406f90f2 0x12bc635846d013a 0x124c0378b9f00aa) (w 0x58434e83f3075a 0x2c4c08083970112 0x219c3a386c50eb6 0x2643d18af106f2)))) (q (q (q (w 0xdf40118025018a 0x9601180c50132 0x12cc75f838307f1 0x12dc08083430682) (w 0xd9407f87410976 0xc24433869d12aa 0x233c46088850a56 0x8c04c8025115a)) (q (w 0x17aa011c647018a 0x8b2012c54b0a9a 0x4011402b84c6 0x66c36086ea8047) (w 0x22604686ea80df 0x764045c7930d09 0x1c4204cc5cd1d26 0x27f439086e5011a))) (q (q (w 0x316402809d9776 0x1be011806f0132 0x225a04cc19b06b9 0x169a065cda70ae6) (w 0x169c45e409d813a 0x2b540da845281b7 0x38e3c880c681bb 0x138468384850ed1)) (q (w 0x2340d340e995aa 0x38c36880e9029e 0xcfc1a0882f0a0a 0x3a648788790ab2) (w 0x172427d815118f9 0x14c41d5849307fe 0x29443a585ef075a 0x1c5c38e871f0e12))))) (q (q (q (q (w 0x130c074899116b6 0x112447986690b3e 0x341c3ac40e9921e 0x66c37e850515aa) (w 0x169c037802301c2 0x1bc01180e900a2 0x1dac29c82a281d3 0x11b43ac80110cae)) (q (w 0x1bf4517850515aa 0x21c42cf819b029e 0x32543ac40ed81c2 0x25fc405850515aa) (w 0x2244076830d0212 0x2c401180e10cd6 0x3a405880510ab2 0x187467940b180de))) (q (q (w 0x176c2c286db01a2 0x2a3c35586b10d4a 0x11440438083067e 0x1e8c1888315089e) (w 0x1e94121800d1522 0x22c442b88bd01a3 0x1bc05880e99172 0x3b66d389168163)) (q (w 0x1bc07480b10139 0x234c42f80a080df 0x2c62b98886813b 0x1bc04ec09d115d) (w 0x2e645a684d880df 0x8da074c0230a7e 0x3a429f84830ee6 0x38a037c06f0046)))) (q (q (q (w 0x312a071c7170b06 0xbe437b89ed156e 0x14fc02a802d08b6 0x4323806e81d3) (w 0x14f463c81d880df 0x22fc04688f081e3 0x1adc35c8f2513c6 0x28a40cd88671776)) (q (w 0x13a4037802301e2 0x1bf41d6882081e3 0x3ce0cd85a702a2 0x1d6c0798b2b0ea1) (w 0x3c627480f10d8a 0x2a12079c06f0de5 0x1d6c1c88bdd1906 0x308447040f58d8a))) (q (q (w 0x197c0ba83ad11be 0x1c5c3ad87b90166 0xe0407980f50d8a 0x1bc01180f10a0a) (w 0x10447040b389d2 0x17141df81d10a0a 0x8c0cd84e90166 0x2de463c838c8083)) (q (w 0xe32059c53d1296 0x3c60b784e10dfe 0x8c02080b30189 0xaa4346404180de) (w 0xa3a059c895105e 0x3bc404680e3128e 0x21e445e88df121e 0x215c06888b881e7)))))) (q (q (q (q (q (w 0x3d604480d19162 0x217c4698a950019 0x15640cd80f301ea 0x106000804100de) (w 0xbc387812903fd 0x191c02040f797be 0x23449284da8083 0x3e62418cbb03b2)) (q (w 0x245c1a18ef10f05 0x8c02088bd01f2 0x3cc037819b0b8a 0x1bc0cd85c50ab2) (w 0x3dc7ac8b9481e7 0x8c079802f0906 0xccc3cf40f38082 0x1b1438b81510682))) (q (q (w 0x23cc43c810e81ef 0x22540cd85c5117a 0x282a079c64701e6 0x11f460a855b040a) (w 0x30bc07c843101f7 0x4943f840fd8906 0x3fc0a8831716ba 0x8c07c8a290b4e)) (q (w 0x2ce2079c0f30082 0x22dc37881099656 0x3ce037819b01e6 0x4942748f390a59) (w 0x1b145ae81b70eb6 0x1bc07980fd1dda 0x1040118483185e 0x2a540668a6081e7)))) (q (q (q (w 0x3360cd882102a2 0x15c4080821d1549 0x98c2c48391095e 0x33407d8381152a) (w 0x236445780f911c2 0x66c2418c2f01e6 0x336020802300de 0x3ce4158935180d)) (q (w 0x3e604680d30892 0x1bc4595826301ad 0x3e60cd80f9116e 0x156c101820508b5) (w 0x3f62418505182a 0x8c2418c2f01f2 0xd0c45f411180de 0x25c45008b55139e))) (q (q (w 0x49454287670eba 0x3ec27484af0202 0x4442418c2f01f2 0x334020802300de) (w 0x98c3438c1a819b 0x33446c819b152a 0x4020806f0046 0x7dc14640238132)) (q (w 0x8e32380228083 0x23cc43c80a11179 0x23240bf88d8819b 0x4262d3810881f7) (w 0x378c257846d01f6 0x1d1c35b8af70202 0x1adc59f40fb90ce 0x39c1a3411190ce))))) (q (q (q (q (w 0x270c17e40e78042 0x2c3434182b70676 0x145c01886010e4a 0x12cc25780e7000a) (w 0x230436a88ae800b 0x1d1c257846d000a 0x444580810110ce 0x150c15788670d6e)) (q (w 0x2d0403440058046 0x1444288871106 0x1e8c3a38af101f6 0x8c2a182af10ce) (w 0x682002c5e70cd2 0x150c1e140e78682 0x1bc408440fb8046 0x3ec044819b116e))) (q (q (w 0x14dc5728cbc8213 0x22445b88b504c6 0x2de423684cd14ca 0x252c07d81090a0a) (w 0x1a2002c023000a 0x1a6433874702c2 0x231c464808d013d 0xdf434782dd00d2)) (q (w 0x2bc443386b705ba 0x1a6011819b0f46 0x8ac144810d07c1 0xd9419e833f0446) (w 0x3a741b189950a6e 0x209c41488151046 0x1b1438b82dd0166 0x2eec35c84cd0d66)))) (q (q (q (w 0x240204fc0f70552 0x3fc1b18a930a6e 0x182430c86830676 0x1c5c5bc846d0c16) (w 0x3fe2668a650d8a 0x3fc282809f1039 0x1a44a582a901ee 0x1407d87a315e2)) (q (w 0x162f386690046 0xef4034cd790945 0x168c65785ca813f 0x2c4c1cb80170cf6) (w 0x157c1a484c081ff 0x10541c18951091a 0xf2c21c843d087e 0x1dc457880ff077a))) (q (q (w 0x1e8c1f98077002e 0xe5c5898537099a 0x233c480890902c2 0x179c01188f310f2) (w 0x12a41f68a7a8213 0x1baa088c0030616 0x394088811580ee 0x1433480230212)) (q (w 0xffc07f411d81f6 0x1f7a093c5a316a6 0xef421c84611c36 0x1d1c03b8af1024e) (w 0x236443383970f46 0x49e2f3882d1182 0x279c2af84c515b1 0x10f421f83831482)))))))) (q (q (q (q (q (q (q (w 0x2bc407f83bd0872 0x1e8c1f9877114ca 0x2a840a68077099a 0x22344428b41111e) (w 0x66c0938109023a 0x142f386690046 0xaa45f240ff81f6 0x42208ecbbb0d72)) (q (w 0x3ec00286690ae6 0x339446c410981fe 0x3ec07f810900b6 0x2424778867a81ff) (w 0x24044848537013e 0x1f9a084c94b0046 0x21b407282f70b2a 0x392093c88f11ce))) (q (q (w 0x11b45c0412989ae 0x4040948aa1095a 0x135421d80770352 0x1adc0a7837f082a) (w 0x4b62668a6510ce 0x1a3403682ab0225 0x19fc575864280db 0x16e403688190a0a)) (q (w 0x2a8433d85a304ca 0x69c08080170252 0x1b1438b812d0db6 0x2eec35c88670d6e) (w 0x252c04f8127070e 0x8c3d18af10ae6 0x1407d80ff0212 0x1a41de85f880db)))) (q (q (q (w 0x544363882080d3 0x1a446c409f829e 0x3fc4a5806d105a 0x16011800501f6) (w 0x66c50780510f51 0x1442d380d080a3 0x302028c005019a 0x1a3c457406985ba)) (q (w 0x219c35b819b00a2 0x30626b810680db 0x1242ed87231efd 0x30444a8865021a) (w 0x24ec0b08397002e 0x23cc43c88cf121e 0x1b1438b8bbb0336 0x3a3a068c8670d6e))) (q (q (w 0x1e9456e833d067e 0x2d0444883f300c6 0x22344448851110a 0x15cc01186c50f22) (w 0x34601180d10252 0x16e432082cd05f9 0x87419d89cb05fe 0x28b454887a515ba)) (q (w 0x1b143c884b30706 0x40405884cd0ee2 0x237c46b88db1626 0x8c03680d11182) (w 0x1b62cf80050cd2 0x332068c4ed0b09 0x3d407dc5430b56 0x16ac011800500da))))) (q (q (q (q (w 0x3fe011806d0a86 0x141421a4109813a 0x17a4073843f1042 0x16bc2db85b904b6) (w 0x15dc3c8810907be 0x3fc46b88db0d8a 0x14011854301f6 0x14060406d80da)) (q (w 0x2252028c0510046 0x39e4678909023a 0x1e945f280830121 0x22140a68b130032) (w 0x66c447888d10a2 0x1440738bbb0d72 0x39c2b9802300da 0x5c200cc06d00a2))) (q (q (w 0x20c2df833d0556 0x318c56e8a9117ca 0x237c46b88db072e 0x6446088d911a6) (w 0x13343b886c50f22 0x140368bbb0d72 0x3d406640198046 0x8ec1e64051800a)) (q (w 0x19ec2d28083067a 0x3429b8a910f4a 0x2404484890f1de2 0x13343b888f310f2) (w 0x31f40578c6e8123 0x138c236814f058a 0x16941de83f709ba 0x3c9c29b85050cf6)))) (q (q (q (w 0x21c447e89050312 0x2bc45dd86b90cd2 0x21a401540af8f46 0x2512015c8fb11c6) (w 0x1a942ed89d90556 0x153435886ab0f1a 0xac2bb8add1242 0x1bac4d383150106)) (q (w 0x2a443d2833d067e 0x41c0088091015e 0x1b143c8871705ba 0x2eec4fe84cd0ee2) (w 0x8c0cd87a315e2 0x3042048c4190986 0x186423684dd07a6 0xaa428286070c16))) (q (q (w 0x242444a80b30a6e 0x1ae42668a651202 0x15cc44640af9776 0xd940808dca8167) (w 0x72c51e88910eb2 0x20c1e640e7805e 0x2b74110867b067a 0x318c7048063001a)) (q (w 0x1e4444788891542 0x15dc49086c50832 0x8c26687710166 0x3d418487c681eb) (w 0x14404880af01ce 0x130c011800500da 0x310c36d40518032 0x235c46d809f1766)))))) (q (q (q (q (q (w 0x14441688d911be 0x1dc45328af10032 0x1403684cd0f46 0x3a6445740058046) (w 0x6643386b71182 0x1c02028c0050189 0x16ac48b88cf1d3e 0x32a036c9170686)) (q (w 0x8c2a1806d0252 0x146028800517ba 0x1d34500860312ed 0xd0c38b87190e12) (w 0x22fc2308bc280db 0x19ec3f783bd0112 0x23dc0728f6505ee 0x240c485853710fa))) (q (q (w 0x4743a484728123 0xcfc08684910d62 0x21ac3058607067a 0xaa418483631ad6) (w 0x1dc45328091112e 0x2eec29b84cd0e42 0x245c47b887d1216 0x8c00280511206)) (q (w 0x27e0b888768123 0x32d2048cda70121 0x48401940af9906 0x22fc40880970072) (w 0x2bc32c869d062e 0xce675891701ca 0x21ac305810118d9 0xcc44b82a90612)))) (q (q (q (w 0x2ecc3f7821d0706 0x244429b80bd18c6 0x1ebc48189171216 0x133453287710d8a) (w 0x1401180911b4e 0x160028bdd00a2 0xcac2d28e950cf5 0x1ac43c687ab0302)) (q (w 0x1334532833d067e 0x5c02584568067 0xcac36d81a70cf6 0x1eac0c082ab065a) (w 0xcf419f86b1040e 0x133453288670d6e 0x17bc13a80aa8097 0x15dc188831515ba))) (q (q (w 0x33c152825e80a3 0x2b8a048c6db0ea6 0x288c288839907d2 0xc17b87dd181e) (w 0x392c0328b4101ca 0x230c42d8de30b9a 0x1f72032c6c50e2e 0x39408882f7012e)) (q (w 0x283c46788c310b6 0x2d040cd80650112 0x1960b088cf0ae6 0x15fc64889810561) (w 0x12dc25d8a6f024a 0x1a9403288cb092e 0x216c7a980e50022 0x231c2b98b411186))))) (q (q (q (q (w 0x1e92008c161119e 0x1e442cf8a9100a2 0x4402d40658d8a 0x392008c0050046) (w 0x14140db4097986e 0x5440a78917105e 0x25c72580448157 0x208204bc6c50e2e)) (q (w 0x25c057c483145e 0x5440a780050046 0xfac652878a812f 0x282c65a8c370a82) (w 0x6dc27484ff13e2 0x20c4470814f0906 0x440558151012e 0x207204bc023000a))) (q (q (w 0x13a441583ad17de 0x120c0db8a2f0802 0x53c0a886c50eb6 0x2bc04b80050022) (w 0x14008814f02a2 0x1e5c02b80a2815f 0x46408389d103d6 0x120c0db8b5d135e)) (q (w 0x2f465a8c370fde 0x244447b8903092e 0x25c057883111c2 0x440a880ab0d8a) (w 0x460a780050046 0x2b44342860d1709 0x28740e340578b9a 0x105458f40978a4e)))) (q (q (q (w 0x135c05a80210f16 0xe2c23540219642 0x15045a684150b42 0x28c01088de8147) (w 0x30446f402181b6 0x732010c021019a 0x96c3f6894505c2 0xe2c0e38e5d127e)) (q (w 0x25d2055c1010966 0x43c45e80ab1de2 0x1dc417880f014a 0xe5c07b843313fa) (w 0x8444a8bbb0db6 0x21e44808917119e 0x44002802311e6 0x2b8c00181c88043))) (q (q (w 0x17040e384030956 0x2b443428ccf0c66 0xe00f85cd00ae 0xcf419f80cf013d) (w 0x98c59c8bc90106 0x22d445b88b1034e 0x219c36d85a70d6e 0x71a001c00300af)) (q (w 0x135c05a878b0a8a 0xc05182491642 0xe01180050132 0x28e1c58c91038d) (w 0x22d4458885700a1 0x2a9c2d389911efe 0x1b143c887170336 0x15c2cf8bbd034e))))))) (q (q (q (q (q (q (w 0x4401080030046 0x8c010812900a3 0x217c469806480af 0x1be2032c8db11ae) (w 0xcf419f80a5862a 0x234c54887a51792 0x19446d82dd11b2 0x1401186db00ae)) (q (w 0x15e00880210006 0x19649f8c91012d 0x1462055c1010fca 0x2ac5d985351736) (w 0xe0c1c5822f017a 0x13343b886c50966 0x219c35b81a700ee 0x2512055c6db0202))) (q (q (w 0x222419e833f014a 0x15cc0318e090f4a 0x8400180050156 0x8c02b86db00a2) (w 0x8402b80b10022 0x238409488048007 0xc01180110042 0xe01080030196)) (q (w 0x862e68ccf0b81 0x116a011c6870db5 0xbc241812f0406 0x8a028c5411942) (w 0xe0018011000a 0x18c2002c4690041 0xa008c3ad09d2 0x2dc0d340039b4e)))) (q (q (q (w 0x28c2594023855a 0x16241800480af 0x71a051c935034d 0x146c38c40a59632) (w 0xe00080028157 0x309c5c68a6b1db5 0x2c62c386b4815f 0x6942cb40b58006)) (q (w 0x346205bcc270af2 0x161c50f40bd8a7a 0x31658d84628183 0x1b0434f87a906d9) (w 0x11340cd866105fe 0x32e0018575016a 0x16c420282cb086d 0x2bb42e985670b5e))) (q (q (w 0x32c31d8639038e 0x32e001858f0b1a 0x53c6f18a8d1485 0x30cc179836d095e) (w 0x33f41ae86c11ae6 0x2d40cd8be3038e 0x18e431d866505fe 0x32e00180cb0cba)) (q (w 0x6bc3d4877f1195 0x66c06582c70d6a 0x32e00180b5089a 0x17e4fe805f0479) (w 0x1f7c47083430fd5 0x380a066c8af00b6 0x1adc3a08aa300fe 0x32c066886712aa))))) (q (q (q (q (w 0x1e203fc0b5089a 0x1ea445c887111d6 0x13a405340798a56 0x2a5c080881d0ffa) (w 0x2c4c07b8433003a 0x66c03c8449141e 0x1ab405f401d8a56 0xdb4189830f0d62)) (q (w 0xa741db81ec80f3 0x1e403b8bd91bfa 0x283c6ea87fd04da 0x112422788b110ae) (w 0x19a42ac86490336 0x14ac2c7858d087e 0x30c001859f016a 0x37f203cc07f016a))) (q (q (w 0x1dc5958bd9076e 0x22dc13189a301ae 0x66c2248a0f1baa 0xee403c858d087e) (w 0x36dc049858f1a0e 0x2d403f801d166a 0x1e605a80c30006 0x17ac36e878913b1)) (q (w 0x1e6c189830f0e2e 0x268c11e836d0da2 0x20041368a950d1e 0x66c6db80931c1e) (w 0x234c42f858f0aea 0x29e46d805b115e 0x29c05fc10f110d 0x234c45788db0886)))) (q (q (q (w 0x2d4001807910be 0x176c36f852c80f3 0x1d2c49c81030692 0x1c7c04180870da2) (w 0x283c3fe836d0e2e 0x11447bf88b110ae 0x14ac061819b0892 0xdb2053c0030126)) (q (w 0x66c053805b152a 0xfc433282ff016a 0x197431c8be3038e 0x2cd203cc00300f2) (w 0x2fc457401d803a 0x1e400e885f11a6 0x313200ec07f016a 0xe0c57684b30c72))) (q (q (w 0x3a6436b873f0852 0x98c60d4079811a 0x194434f86f5026a 0x3cdc3ff88cb04da) (w 0x23403c885b1186 0x24c6db8d2f0cd2 0x1d8c35880d080f3 0x12f425c8313061e)) (q (w 0x3754328869f04da 0x22c445c88570ffa 0x36dc6978079115a 0x3dfc7b040798126) (w 0x2fd43a1872112e2 0xd244a4407f811a 0x21c368874b1602 0xdb438b871f0106)))))) (q (q (q (q (q (w 0x215c50787fd1efe 0xe0c1f8807f1172 0xbfc31c8aed038e 0x152c2ba86650cba) (w 0x24c5f1819b00f2 0xef459d8e1680f3 0x383c00483530baa 0x2a5445788c100b6)) (q (w 0x66c6978db700f2 0xc05a801d0132 0xd0c04689148013 0x264200ec4491222) (w 0x22fc551834300da 0x14ac00e805b9172 0x236c1a180b8803b 0x1b645788c111c2))) (q (q (w 0x232c488808d057d 0x1b4443e80e280f3 0x15643248e99136a 0x2fec1d284f480ff) (w 0x1d2c29786bd17ea 0x264438b871f0e72 0x216c46188d10686 0x22b203cc07900fe)) (q (w 0x1b400e807900b6 0x2605a80030012 0x66c4888aa70b85 0xd0c0558990803b) (w 0x14ac00e8449117e 0x16e04a88be803b 0x1b400e8085136a 0xc05a800902be)))) (q (q (q (w 0x8ec01980908013 0x14dc3b88af10f4a 0x215c45b84cd0f46 0xc32488b51162) (w 0x19a415781610b4e 0x70a00ec5430bce 0x58402d834309de 0x57c402401d803a)) (q (w 0xc004801d02c2 0x16e0198750803b 0x232429b87a50476 0x179c32488d1055e) (w 0x1dc42a188c310b6 0x2bc46d388c7099a 0x7400480030f46 0x5740ac817080db))) (q (q (w 0x1b40af808480f3 0x1a8a00ec01d0006 0x30240818b05067e 0x1c5c61987fd1322) (w 0x215c3628b13072e 0xc04a88b11172 0x284456401d803a 0x6400e885b1186)) (q (w 0x2e4427040198132 0x1914257401d8516 0xe0c399406d97c2 0xdba03fc74317ea) (w 0x10fc03f872113fa 0x2f404685cd1356 0x2dc05740858b0e 0x69c4b8807f087e))))) (q (q (q (q (w 0x161c00e814f011a 0x2160018019010a 0x161c00e82151dd9 0x69417a806c8123) (w 0x1b629e834d1db6 0x22fc4a780911e7d 0xbfc76d40918152 0x21404840939312)) (q (w 0xa6a042c0030032 0xf9468740919bfa 0x36dc3ac8f0d012b 0x3512050c0e11a0e) (w 0x3e3c6db8205012a 0x16342c781d91a0e 0xbcc17281d8812b 0x34bc33280a105e2))) (q (q (w 0x25c437340a78892 0x29c03f872113fa 0x1fe0018019011a 0x9ec00581df0bd9) (w 0x36dc5cc82cb0142 0x16342c7809503b2 0xc00c808d00fe 0x1ac0f68dfa8017)) (q (w 0x324c048875901e2 0x113422480e103b2 0x14f45ed8c33087e 0x66c2c681d90662) (w 0x3df42e3406b8006 0x1bf40f6805900a6 0x1d641ed80f109c6 0x183a029c19b1e4e)))) (q (q (q (w 0x75417f821d1ea2 0x324c04880530d3e 0xc0ec833117b6 0x1ac0698019090a) (w 0x23461985750b1a 0x214005853d0032 0x28c41540538006 0x14c67e40598dfa)) (q (w 0x214001800b0a7a 0x14e1c0826e8017 0x9bc0788d0700b9 0x2342c6819b00a6) (w 0x1ae61e84e280a7 0x17bc47b805f0f35 0x112403fc08d17f6 0xc2ba80530123))) (q (q (w 0x1b4430c802680a7 0x40417a8b550cc6 0xe041c88c850ae2 0x2b54013c59f09d2) (w 0x23bc046880b04de 0x38447589110eb2 0x8540cd8449088a 0x9cc1cf80268143)) (q (w 0x234405826f15aa 0x24443ac83e511de 0x8540cd80e111d6 0x1cc42bf40278006) (w 0xe8c1fa83d10926 0x2fd421389490a5e 0x23d43a187670086 0x17b42a5848500be))))))))) (q (q (q (q (q (q (q (q (w 0x284013808d00fe 0xc2618053042a 0x642cf800b010a 0x66c1c08058804f) (w 0x3c4649805c8087 0x163429e804301e6 0x214013808d0006 0x2c2ba80910032)) (q (w 0x24441a186ec8087 0x2fd2029c08d1e4e 0x152c02f874319aa 0x234029844900fe) (w 0x2c01380430a7a 0x36dc6ea400b810a 0x163c04a81d90596 0x35cc33240278b1a))) (q (q (w 0x9ea021c3e51a1e 0x21641f2804317b6 0x9c10a8d1b1f1e 0x10c39b81d88087) (w 0x3752013c711004e 0x10e2f086850bbe 0xcc4021833b1521 0x14f45ed88b903b2)) (q (w 0x9c388853d1902 0x6400180850016 0x350c67180d28017 0x120c65d85bb011a) (w 0x120c21880f8804f 0x17c402e404381d2 0x30bc01380430ab6 0x2c00180e90906)))) (q (q (q (w 0x13438840278032 0x64001800b004e 0x327413b85108017 0x1c4200ccb85158a) (w 0x1b6a013c0030152 0xcfc36982070ce2 0x21c0418313067a 0x343d28a910ffa)) (q (w 0x215c45880030496 0x9c45c86c50e2e 0x335a005c00b0112 0x334a006c4830c5a) (w 0x1e92013c4830c5a 0x2c04e4043863e 0x199427287ce8017 0x166005809880a7))) (q (q (w 0x1e6202fc92d1205 0x12ac080821d08da 0x16341c88c850ae2 0x19840c2857c80ff) (w 0xdfc23b84a70baa 0x71c17d863901b2 0x2e64640808583b2 0x297c5a285608113)) (q (w 0x1acc0fb81fd10d2 0x812046c4cd0ee2 0x2efc250831d0eca 0x24623b8667095e) (w 0x2444f7858d038d 0x21b4524887c8123 0x77204ac1f903fa 0x26625784b308ee))))) (q (q (q (q (w 0x4e00986f70c2d 0x225a04ec61906b1 0x223c4488e091492 0x121c15a40a19542) (w 0x8a051c611142a 0x1b6c35b80cf057a 0x8e4338bc91672 0x71c1c580ad0149)) (q (w 0xb142648338814b 0x29e5dd86b9054a 0x81c0b886a70dc5 0x16a42df83cb014e) (w 0x21444448aa1197a 0x8a411087a315e2 0x12143ce40a7911a 0x14d44928aae8153))) (q (q (w 0x13343b885070906 0x2cc38387d08157 0x415482dd1776 0x23c2dc8212815b) (w 0x12412d86bf0b62 0x25d41748b69002e 0x10647bf822713f6 0x1b143c887170552)) (q (w 0x45dd870713fa 0x21e4479890f1202 0x150c00180ad11be 0x1a600080688093) (w 0x1262a183c30092 0x23a056c0010ae5 0x1e2400b89d90426 0x2da436e82e90d7e)))) (q (q (q (w 0x1c1c19f832b04c2 0x1c5c3c889a713fa 0x27ec43b83050602 0x1e943628bbb00c6) (w 0x21e420c800305ba 0x387c000890f11e6 0xb7405688df1202 0x118c010401780d2)) (q (w 0x17345a780050906 0x1d4419d80ba800b 0x15842ba89ab08ba 0x8648084cd0ee2) (w 0x1734002801f0115 0xb742b98e1f0042 0x5c00c85350092 0x407640058002))) (q (q (w 0x15a002c005015a 0xff43e7401787aa 0x7a010c6650cc2 0xd72013c64b004e) (w 0x2fcc0e3404985ba 0x16ac02bcb9b1b5e 0x1402180050a86 0x8617f802080d3)) (q (w 0x22e2a785490c0d 0x246c3c4808d0db9 0x17ac2a6827507f6 0x19a401e857503e6) (w 0x1e9416086c50f22 0x1b1438b8a911912 0x19ac0108a5e807b 0x1c1c16e803d083e)))))) (q (q (q (q (q (w 0x9c2668a651776 0x86002859f00d2 0x39d201ec22714bd 0xcfc52f833d043e) (w 0xd8401e88690552 0x860008020807b 0x11b42b18ded06b1 0x40425984af0706)) (q (w 0x1dc45dd870705d2 0x2361138069899a 0x1e946d382ff1206 0x14010808f8552) (w 0x1a617f8068815b 0x1fba056c0010159 0x22fa032c10100ca 0x1d6c47089110022))) (q (q (w 0xe0c52d40118d8a 0x1dc44818aaf13f6 0x14d45a880af899a 0x1c5c01085ab07be) (w 0x369c00840b58d8a 0x460568021016a 0x14ec0808017015d 0x2da419586e105d2)) (q (w 0x89c14687a51522 0x21f447b89031222 0x2eec38389fd0b3e 0x1c70140179b4e) (w 0x27ec1d688310102 0x240c48888bf08ea 0x5c6d386c50eb6 0x2b40108bdd0022)))) (q (q (q (w 0xfa008c0010092 0x1b143dc871709de 0x4403a808e802f 0x30c40524021800a) (w 0x1400880210492 0x1c5c3dc803e8043 0x4010403f8e12 0x369c3b688108043)) (q (w 0x2b600b883c814b 0x150c00c808f0009 0x2aa057c0010022 0x319440340ab85ba) (w 0x120c0558903009e 0x14a027c2dd06ba 0x14e26881310d42 0x1c4c3842313f5))) (q (q (w 0x14d455780351062 0x22fc48188d100a6 0x1dc443387470e82 0xd746d38027099a) (w 0x4416e8027009e 0x460028021015e 0x9c0088b5111c1 0x2bc01086c50e2e)) (q (w 0x191c002c001000a 0x861a789dc8023 0xc14180833f0e19 0x1e946d38a91099a) (w 0x15cc43c88f3121e 0xaa400285590b3e 0x11d441740278002 0x1b1438b807b006b))))) (q (q (q (q (w 0x13c5a88916809f 0x1b1438b857311be 0x9e0008027000a 0xb402a81e91819) (w 0x1bc4b0802d8a7e 0x9e01382dd000a 0x199431c856715d9 0x1fc042404f8cc2)) (q (w 0x2b8a029c005004e 0x14041ec86851286 0x14d402940558ba6 0x15400280270112) (w 0x1c3f440538092 0x18e4350866080ab 0xb2a037c5d3038e 0x33ec2d78bfd080a))) (q (q (w 0x145f1864700de 0x13a037c053004e 0x9c00287a505fe 0x13e000805300de) (w 0x14e02785e519f5 0x740548ab703fd 0xd342b680310516 0x13c01380530b0e)) (q (w 0x175c035401d800a 0x13c00e875507b2 0x53c23684e6803b 0x299415488650c16) (w 0x14d412d85ad099a 0x13c048801c8063 0x16d2029c005004e 0x14c1ec801d0062)))) (q (q (q (w 0x350c23681aa8063 0x14c00e85350062 0x322418085f2803b 0x2444018c7a51522) (w 0x369c154808b10fa 0x192400285590b3e 0x29943628717009e 0x4029c027099a)) (q (w 0x47c5c884ae80d7 0x2442780a500df 0x13c013800511c2 0x26008806b003a) (w 0x2436287170125 0x40358027000a 0x174414a80368013 0x440298587184e))) (q (q (w 0x240278005004e 0x4402c40098002 0x14004859f05da 0xb740028009005a) (w 0xddc34a40058002 0x4631288fc8013 0x23ec01e822700d1 0x22c38386c50e2e)) (q (w 0x2eec2668a650552 0x15cc4848649000a 0x3c2c538401d800a 0x81c11285b90d4e) (w 0x1e94644828d0752 0x2edc47e80b31266 0x10419d833d067e 0x741318ce5124e))))))) (q (q (q (q (q (q (w 0x1c5c16e82a90116 0x2eec4fe86c50f22 0x433484cd14ca 0xb740478174803b) (w 0x7400286c50e2e 0x98c5db805e804f 0x4013402d8552 0x2eec4fe801d005a)) (q (w 0x9e0fc8040803b 0x31c10e870f06f9 0x3dfc2b9828d140a 0x1b143c887170ab2) (w 0xcfc5dd89fd004e 0x83c13182dd00c6 0x1c5c29e82dd157e 0xc4482402d8d8a))) (q (q (w 0xaa404586c50e2e 0x27f401384cd14ca 0x27434040319776 0x11c2dc85db01aa) (w 0x263435583a9044a 0x1c5c6448f7f051a 0x299404586c50f22 0x2eec4fe8027099a)) (q (w 0xcf419d8ce504c6 0xde1548927067e 0x191c45c823100a9 0x249c1a080371056) (w 0xb4324803104c6 0xaa45dd89fd0ab2 0x124002801d0cd2 0xde6d3890a8063)))) (q (q (q (w 0x31c01ec647117d 0x15645ee802d0c92 0x1b144888791003a 0x24b40138927067e) (w 0xc401b82a904c6 0x40028bbb13fa 0x28c16485e0803b 0x7400282dd142a)) (q (w 0x15cc2c8803a805b 0xc60028bbb13fa 0x1a9c1e6403b8002 0x86c5e480670036) (w 0x81c3b5822505be 0x1ac4071828d0752 0x237c7788301067e 0x2a4455f8c8911e6))) (q (q (w 0x27f401385730f4a 0x1b145dd87170f22 0x156400e800505ba 0x416e822f0076) (w 0x134323815e8037 0x140168541003a 0x2edc481401d8036 0x27f46d3802d9216)) (q (w 0xee002801d1776 0x2546d380e30079 0x6c324801d0d8a 0x6e01d8559000a) (w 0x6c4888b8f1209 0x745ee8005003a 0x191c784401b8002 0x1c3f687a50462))))) (q (q (q (q (w 0x12416e8bbb13fa 0xc400285731de2 0x42b988df006a 0xc62ff8de8803b) (w 0x302006c00d02bd 0x232018c0310a7a 0x42c01940358552 0x39a419f822510d2)) (q (w 0x2f24493815902ba 0x192401a88fb04c6 0x2bc45dd870713fa 0x2994154808b0f46) (w 0xbfc01a403b899a 0x79403b8c98806b 0x249c0a78933131a 0xd447d88071792))) (q (q (w 0xc1c182803b01de 0xaa43d282ff0602 0xa433485e7000a 0x7400d8bbb13fa) (w 0x1416e8541085a 0x1416e8031003a 0xa6000801d0036 0xa45dd89fd0059)) (q (w 0x2322002cda7000a 0x12014c8d9002e 0x2c400d40058002 0x16000801d000a) (w 0x6e10281ff0699 0x760028da7112d 0x71a004c37b0011 0x37a016cb6117aa)))) (q (q (q (w 0x4a442640318902 0xc41f8005106e 0x6ec0f28234806b 0x7ba01dc0051ba2) (w 0x1401d88190682 0x376201dc6c50e2e 0xec36288950e06 0x5c201dc005006a)) (q (w 0x324147829104c2 0x7bc429833d067e 0x27f401d80770136 0xd43628bbb0e2e) (w 0x2664002888d1112 0x401a835b006a 0x16ac02b80358c8e 0x2f54449403b8a86))) (q (q (w 0x40449f8097095e 0x1e9436d87ef05fe 0x3ca47a9807700fa 0xd744338da70d6e) (w 0x1842a185ab006a 0x10c01a403b8076 0x14343648552807b 0x108457140418c96)) (q (w 0xf5420585d3096a 0x192c61880411cba 0xd41ae8db70cde 0x96c06b40418076) (w 0x28a42898d430b6a 0xc4588814f02da 0x61c47a82b30912 0xd426b802f07be)))))) (q (q (q (q (q (w 0x24e403b80648063 0x1adc79488d10a3a 0xc403088671b4e 0x191c01d804106ba) (w 0x2ca40e340318002 0x149c075843b07a6 0x98c064809e8077 0xec3f3800f0fc2)) (q (w 0x1dc03e80830056 0x27f419e833f05fe 0x2eec54887a50dd6 0xbc26b805d000a) (w 0xd4018800906ba 0x16e478588128013 0x2bc419d8cc10682 0xc43d18a910012))) (q (q (w 0xbc1ae84d700ba 0x23dc7b2809e8013 0x369c01580c90106 0xb0462f86eb067e) (w 0x2eec54887a513fa 0xc40048061000a 0xbc1ae84d700ba 0x7cc1d083888013)) (q (w 0x5c4103857b0ac6 0x194c39784cd0ee2 0x9404180870d26 0x2022007c6c50f22) (w 0x2f2436d81030496 0x9601a82ab02b2 0xb0419f800f0055 0x1454887a50dd6)))) (q (q (q (w 0x3e5dd89fd0832 0x1e94611804b066d 0x3c9c48280110f52 0x9c012800f11d6) (w 0x1e8c5dd89c913fa 0xc41ae80350c92 0x46334800f8012 0xf2c3588e9702e1)) (q (w 0xb0419f8221151e 0x1d4443b87a30cf6 0x20f442382630f4a 0x20cc42088451466) (w 0xd432486690022 0x3a004c0090062 0x2600480611b4e 0x21dc19e833f00f1))) (q (q (w 0x1ca454882630046 0x1743c7873503ea 0x135c002802f1942 0x8c01b400f8a82) (w 0x9c6d3803d1ea6 0x145dd89fd001e 0x3e004803106ba 0x3c6d38043109d)) (q (w 0x2632380350012 0x98c29b8c230095 0x22007cbbb13fa 0xb44e840098002) (w 0x1fbc03b81fb127e 0x23dc46882f7072e 0x16ac1ae84d710fa 0xd42a1800900ea))))) (q (q (q (q (w 0x52400440119b4e 0x2ce2011c419006a 0xb2007c7a5001e 0x2d444e8402588b2) (w 0x1ba2012c4d7004a 0x13343b88537022a 0x9c6d38902804f 0x1b1438b8037004a)) (q (w 0x4401a800906ba 0x242a012c02f0046 0x3c48140278052 0x192443e88f71ea6) (w 0x940138da7006a 0x191c01a80230022 0x81400984b2801f 0x16ec59085450716))) (q (q (w 0xd4004835d09ae 0x3c00480118492 0x11e417784ae8027 0x91c3178661022e) (w 0x386c5f387ee804b 0x9e46889d11216 0x2f9c3ee807d0dd9 0x1164464885d04c6)) (q (w 0x1e3c5f386ee8053 0xac1318c2a8057 0xa2015c34308b2 0x9c1a1802b02c2) (w 0x1444a0802508b2 0xd7426b80230026 0x191c0078009006a 0x16ac056884e801f)))) (q (q (q (w 0xd400485430032 0x24008800f107e 0x18424283ba8023 0x2d6426b802f0e56) (w 0x8c00b884e8027 0x16e41de8013107a 0xd745198cbd0cf6 0x211441f80350012)) (q (w 0x3c008884704c6 0x10e403b86ec8027 0x9420a872b07ae 0x2c2415081171282) (w 0x1444538343007e 0x98c0098023109e 0xd7426b8011108e 0x191c00780350012))) (q (q (w 0x15c00e40098002 0xd6c2a185ab006a 0x1cc442400f8012 0x19ec40c80a7077a) (w 0x3824447877b10ee 0x144488aa10142 0xd6c00440118012 0x3e00780110027)) (q (w 0x3c01e80130039 0x1d401a400f8c8e 0x5e00b88848023 0x5a00ec897005e) (w 0x266400e88530c9a 0x144438011112e 0x4c01a800f0012 0x16441b40098002)))))))) (q (q (q (q (w 0x13ea007c009000a 0x112435d40118926 0x2c424883f1076 0x7ca005c00f0012) (w 0x90c44a87a5168a 0x144488009166a 0x143a007c00b06b6 0x4007800b000a)) (q (w 0x210c69989dc8017 0xc6456f8da7109e 0x20dc07280390242 0x2134005883f000a) (w 0x31e431f400f8006 0x1c4620853d13ba 0x2c002883704b2 0xd4401040138006))) (q (q (w 0x9646d3884f0026 0x140018837001e 0xc03040138016 0x2acc30289dc802f) (w 0x258400b80fd003e 0x3c12c80090026 0x2c0028003106e 0x277423f8d468027)) (q (w 0x48401c831915be 0x2c00782590026 0x3e0018005106e 0xc009cb070f49) (w 0x7ac009400f801e 0x48a007c003001e 0xc5419f84bb096e 0x1a6c3a885210622)))) (q (q (q (w 0x2104419884d0f4a 0x1b0441d883f0896 0x3c00180090faa 0x3c3bd8812801f) (w 0x162001c0010006 0xaec637400f8012 0x16a401983c1124e 0x330413187a50476)) (q (w 0x6413688471466 0x2c2f3866901de 0x20ec42088330c92 0x257c3d18af1108a) (w 0x342a180090f96 0x3c0048da7109e 0x309a009c00b0006 0x5e00580ef1552))) (q (w 0x8547c78ad50035 0x13e445388130b0e 0xa2c427883f129e 0x4c005801700da) (w 0x3c00288370006 0x2f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,33),(1,2031774),(2,55),(3,10671595665),(4,207),(5,240),(6,1139547611097317490),(7,262175),(8,307039356319764444514158706716),(9,15436333088),(10,3033037474736217297268485768767508926985019406),(11,10604142624),(12,139104396075234),(31,1418770780208726048),(34,120408737988662),(45,492749472769627473792103531762763895685152),(55,76171514199764859824054387),(56,626472622171607642554435346547),(57,1139531115805270173),(76,127008291520662),(96,1139547611097522290),(98,9187564043225172942962),(110,71032509456153477731557530),(130,8486430115490559475726),(141,12214255649),(155,66526963695641),(158,9335137998015416565948),(247,21475328032),(280,166031557738513),(281,100066833784966),(325,9298280541963484373107),(374,1040418382992457758),(397,9187564043223428407410),(403,1032495794575179479080858001434),(481,9335169526511544582259),(483,127007620407462),(570,794653),(583,355817358729936913),(670,15705333875),(673,15436898419),(713,41376907056080067693552795543545495584),(715,9187564043223227007144),(765,175925618778137),(767,1139547611097522345),(828,1121523862779265176),(845,436892599731879950),(866,413),(927,3481935),(960,3481963),(997,424),(1050,1414199008578387997),(1189,9335169526510470668403),(1225,827014676003959742973000204302),(1244,175929980952608),(1254,76169041899136147046129718),(1267,544988887132012576),(1278,3547439),(1312,544988887400448032),(1360,8634112154473641828406),(1377,21475074065),(1391,8892141388778314014750),(1410,2751725593),(1426,9298280541963685331113),(1448,21475860512),(1456,1135044011469906035),(1478,1121528813870252208),(1487,12987052816778052313120),(1493,1504311682318065678),(1501,432),(1520,136905574195431),(1555,1121528813870252205),(1625,109412029908202684592807978),(1654,15503450247),(1660,1121523866068074649),(1744,136904701190297),(1747,1024032),(1768,6715331001493094449206),(1771,136351656902713),(1796,128655074705451),(1879,1121528813870096557),(1901,136905372786872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2400002 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x1f5456f80c51719 0x3044278343091e 0x5c176831b04c6 0x4c00788371076) (w 0xc0058009000a 0x11d440c40038002 0xef44428073001f 0x223c70485a91966)) (q (w 0x369c44b83c31542 0x220c44687cb0f02 0x150c0058005110e 0x4e001835b0012) (w 0x1fe200bc11f0131 0x5c40c8dd70bf6 0x369c44b894b000e 0x2c00286c50e2e))) (q (q (w 0xc1ad80130006 0x29045cf8010802f 0x1a6c6d38ac313ce 0x20422587170eb6) (w 0x220c44a87d90d8a 0x240028889110e 0xc261801706b6 0xcec03889928023)) (q (w 0x1f640f780810896 0x20646d38897000e 0x1f2c23a87170e7e 0x221c44188850d8a) (w 0x4c0018009000a 0xc1ad80110016 0x112c5d540118002 0x47c3ec84b30102)))) (q (q (q (w 0x244418887000e 0x1f2c39f8003000a 0x2a8402d888e8027 0x2c146d388970032) (w 0x1f2c3c080130ff2 0x432485e70a86 0x2c008888910a2 0x4f40374013800a)) (q (w 0x14f46138eaf078e 0x368467c85970466 0x3b6c5f082d30b0e 0x37459240178016) (w 0x17fc1268b610516 0x5c2c98679110a 0x4c2ac85871db6 0x42f380091ba2))) (q (q (w 0x2c0088003110e 0x112c0824011800a 0x12cc3ec83830102 0x221c0038ced0256) (w 0x4400280091106 0x3c001835b0006 0xd6c0028887000a 0x544f340118006)) (q (w 0x8c419e8291026e 0x7bc04089b90896 0x1c5c44a88890fb2 0x2eec4fe86c50d86) (w 0x221c0048883000e 0x221c0078003000a 0x3e001835b000a 0x4e00280110089))))) (q (q (w 0x2732000c001001d 0xc005800d000e 0x2444180010022 0x140098885110e) (w 0xc9c38c8b50800f 0x225c01f88350542 0x40058009001a 0x13c408d83410022)) (w 0x4c4428157110e 0xd6c00280071032 0x6 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h23 h24 h29 h32 h55 h59 h61 h95 h96 h97 h107 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400002 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3931 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1923 34),Z2912⟩,⟨⟨(R u23 Z310 23),Z4036,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u82 Z1115 82),Z2100,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,(R u32 Z1395 32),Z2363,Z3575⟩,⟨Z695,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2665,Z3806⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3952 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u23 Z924 23),Z1967,Z2971⟩,⟨⟨(R Z349 u87 87),Z4091,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1235,(R u98 Z2160 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z546,Z1430,(R Z2404 u43 43),Z3619⟩,⟨Z729,(R u34 Z1800 34),Z2706,Z3837⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3973,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z986 18),Z2013,Z3013⟩,⟨⟨Z402,(R Z4124 u112 112),Z402,Z402⟩,(R u18 Z1299 18),(R Z2247 u43 43),Z3384⟩,⟨Z605,(R u32 (R u29 Z1503 29) 32),(R Z2537 u97 97),Z3686⟩,⟨Z779,Z1855,Z2762,Z3879⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4000 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u29 (R u23 Z1037 23) 29),Z2047,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4140 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1344,(R (R Z2325 u111 111) u125 125),Z3493⟩,⟨(R u29 Z634 29),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3761⟩,⟨(R u32 Z796 32),Z1893,Z2802,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3935,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z901 82),(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z318,Z4042,Z318,Z318⟩,Z1126,Z2109,(R Z3229 u128 128)⟩,⟨⟨Z518,Z4160,Z518,Z518⟩,(R u32 Z1401 32),Z2375,Z3589⟩,⟨Z707,(R Z1768 u43 43),Z2679,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3956,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z936 23),(R Z1983 u55 55),Z2990⟩,⟨⟨(R Z377 u24 24),Z4099,(R Z377 u24 24),(R Z377 u24 24)⟩,(R u29 Z1248 29),(R u107 Z2211 107),Z3320⟩,⟨(R u107 Z554 107),(R Z1442 u96 96),Z2453,Z3635⟩,⟨(R Z749 u31 31),(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3977,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z999 82),Z2019,Z3071⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,(R u82 Z1319 82),Z2294,Z3424⟩,⟨(R Z615 u108 108),(R u32 Z1515 32),(R u34 (R u18 Z2551 18) 34),Z3706⟩,⟨(R u32 Z783 32),Z1868,Z2778,Z3883⟩⟩,⟨⟨⟨Z276,Z4005,Z276,Z276⟩,(R (R Z1070 u87 87) u93 93),(R Z2059 u112 112),Z3177⟩,⟨⟨(R u65 Z452 65),Z4144,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1367 u31 31) u59 59),Z2329,Z3500⟩,⟨Z646,(R u34 (R u1 Z1663 1) 34),Z2630,Z3765⟩,⟨Z808,(R Z1900 u97 97),(R Z2880 u55 55),Z3914⟩⟩⟩,⟨⟨⟨⟨Z88,Z3939,Z88,Z88⟩,(R u82 Z907 82),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z328,Z4046,Z328,Z328⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R u34 Z2125 34),(R u63 Z3266 63)⟩,⟨⟨(R Z534 u43 43),Z4164,(R Z534 u43 43),(R Z534 u43 43)⟩,(R u32 Z1407 32),(R Z2379 u112 112),Z3595⟩,⟨Z719,(R u107 Z1780 107),Z2690,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,Z963,Z1991,Z2995⟩,⟨⟨Z382,Z4106,Z382,Z382⟩,Z1271,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3328⟩,⟨Z559,(R u29 Z1464 29),Z2460,Z3661⟩,⟨(R u95 Z758 95),(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3983,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1009 82),Z2028,Z3091⟩,⟨⟨(R u1 Z421 1),Z4132,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1328 82),(R Z2301 u61 61),Z3460⟩,⟨(R u29 Z621 29),Z1546,(R u98 (R u82 Z2577 82) 98),Z3737⟩,⟨(R u32 Z787 32),Z1877,Z2783,Z3895⟩⟩,⟨⟨⟨Z293,Z4009,Z293,Z293⟩,(R u18 Z1082 18),Z2083,(R Z3198 u61 61)⟩,⟨⟨Z472,Z4148,Z472,Z472⟩,(R u95 Z1372 95),Z2333,Z3539⟩,⟨Z657,(R u34 Z1719 34),(R (R Z2645 u119 119) u123 123),Z3787⟩,⟨(R (R Z828 u96 96) u112 112),Z1905,Z2897,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3944,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z914 82),Z1958,Z2965⟩,⟨⟨Z335,Z4079,Z335,Z335⟩,(R (R Z1229 u87 87) u96 96),(R u34 Z2137 34),(R u63 Z3270 63)⟩,⟨(R u107 Z542 107),Z1423,(R u63 Z2392 63),Z3615⟩,⟨Z723,Z1791,Z2696,Z3831⟩⟩,⟨⟨⟨Z172,Z3967,Z172,Z172⟩,Z970,(R (R Z2008 u111 111) u119 119),Z3003⟩,⟨⟨Z391,Z4110,Z391,Z391⟩,Z1288,Z2236,Z3339⟩,⟨Z593,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2511,Z3680⟩,⟨(R u95 Z767 95),(R u98 Z1841 98),Z2753,Z3873⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3994,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1021,Z2040,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z434 65),(R Z4136 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1334 82),Z2311,Z3465⟩,⟨(R u29 Z630 29),(R (R Z1550 u93 93) u96 96),Z2594,Z3757⟩,⟨Z792,Z1886,Z2793,Z3901⟩⟩,⟨⟨⟨Z302,Z4013,Z302,Z302⟩,(R u82 Z1107 82),(R u107 Z2093 107),Z3220⟩,⟨⟨Z504,Z4152,Z504,Z504⟩,Z1381,Z2345,Z3553⟩,⟨(R Z668 u93 93),(R u98 Z1737 98),Z2653,Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3932,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),Z2922⟩,⟨⟨(R u23 Z314 23),Z4038,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1119 82),(R u107 Z2102 107),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z513,Z4157,Z513,Z513⟩,Z1397,Z2364,Z3577⟩,⟨Z702,Z1746,Z2671,Z3808⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3953,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,Z1971,Z2977⟩,⟨⟨(R Z350 u87 87),Z4093,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u29 Z1236 29),(R u98 Z2161 98),Z3317⟩,⟨(R u107 Z547 107),Z1436,Z2446,Z3620⟩,⟨Z735,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨Z194,Z3974,Z194,Z194⟩,(R Z995 u24 24),Z2014,Z3015⟩,⟨⟨Z403,Z4125,Z403,Z403⟩,(R u18 Z1303 18),Z2276,Z3392⟩,⟨Z612,(R u32 (R u29 Z1504 29) 32),(R Z2538 u97 97),Z3688⟩,⟨(R u32 Z780 32),Z1860,Z2767,Z3880⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4002,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 (R u23 Z1038 23) 29),Z2053,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u65 Z447 65),Z4141,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3495⟩,⟨(R u29 Z637 29),(R u32 (R Z1629 u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3762⟩,⟨(R u32 Z797 32),Z1894,Z2804,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3936,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z902 82),(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u23 Z319 23),Z4043,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u23 Z1141 23),(R Z2115 u97 97),(R u63 Z3235 63)⟩,⟨⟨Z520,Z4161,Z520,Z520⟩,Z1402,(R Z2376 u112 112),Z3591⟩,⟨Z715,(R u107 Z1777 107),Z2680,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3957,(R u65 Z127 65),(R u65 Z127 65)⟩,Z937,(R Z1984 u55 55),Z2991⟩,⟨⟨(R Z378 u24 24),Z4101,(R Z378 u24 24),(R Z378 u24 24)⟩,(R u29 Z1254 29),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3323⟩,⟨(R u107 Z556 107),(R u29 Z1452 29),Z2456,Z3639⟩,⟨(R Z750 u31 31),(R u34 Z1813 34),Z2732,Z3849⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3978,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1000 82),Z2020,Z3085⟩,⟨⟨(R u1 Z408 1),Z4129,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1322 82),(R Z2297 u61 61),Z3427⟩,⟨(R Z616 u108 108),(R u32 Z1516 32),(R u34 (R u18 Z2557 18) 34),Z3726⟩,⟨Z784,Z1872,Z2779,Z3884⟩⟩,⟨⟨⟨Z277,Z4006,Z277,Z277⟩,(R (R Z1071 u87 87) u93 93),(R Z2063 u112 112),Z3194⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,(R u95 Z1368 95),Z2330,Z3512⟩,⟨Z648,(R u34 (R u1 Z1666 1) 34),Z2636,Z3774⟩,⟨Z814,(R Z1901 u97 97),(R (R Z2881 u24 24) u55 55),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3940,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z909 82),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z330,Z4047,Z330,Z330⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2128 34),(R u63 Z3267 63)⟩,⟨⟨(R Z536 u43 43),Z4165,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u32 Z1411 32),(R Z2381 u112 112),Z3596⟩,⟨Z720,(R u107 Z1781 107),Z2691,Z3827⟩⟩,⟨⟨⟨Z139,Z3961,Z139,Z139⟩,(R Z964 u87 87),Z1997,Z2997⟩,⟨⟨Z383,Z4107,Z383,Z383⟩,Z1277,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3333⟩,⟨Z565,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2461,Z3665⟩,⟨Z761,(R u98 Z1829 98),(R Z2749 u119 119),Z3861⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3984,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1010 82),Z2029,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z423 1),(R Z4133 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1329 82),(R Z2302 u61 61),Z3462⟩,⟨Z622,(R (R Z1547 u93 93) u96 96),(R u98 (R u82 Z2583 82) 98),Z3739⟩,⟨(R u32 Z789 32),Z1880,Z2787,Z3896⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4010,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1083 18),(R Z2086 u43 43),(R Z3199 u61 61)⟩,⟨⟨Z486,Z4149,Z486,Z486⟩,(R u95 Z1373 95),Z2339,Z3540⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),Z3789⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1906 34),Z2898,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3947,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R Z916 u66 66) 82),Z1959,Z2966⟩,⟨⟨Z341,Z4083,Z341,Z341⟩,(R (R Z1230 u87 87) u96 96),(R u98 Z2148 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z543,Z1424,(R u63 Z2396 63),Z3616⟩,⟨Z724,(R u107 Z1792 107),Z2697,Z3832⟩⟩,⟨⟨⟨Z184,Z3969,Z184,Z184⟩,(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),Z3004⟩,⟨⟨Z398,Z4111,Z398,Z398⟩,(R u18 Z1290 18),Z2240,Z3341⟩,⟨Z594,Z1500,Z2512,Z3682⟩,⟨(R Z772 u111 111),(R Z1850 u108 108),Z2755,Z3874⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3997,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1023,Z2041,Z3112⟩,⟨⟨(R u65 Z437 65),(R Z4137 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1337,Z2320,Z3467⟩,⟨Z631,(R u127 (R u95 Z1598 95) 127),Z2597,Z3758⟩,⟨(R u32 Z793 32),Z1887,Z2794,Z3906⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4014,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u82 Z1109 82),(R u107 Z2094 107),Z3222⟩,⟨⟨(R Z506 u66 66),Z4153,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u95 Z1384 95),Z2354,Z3560⟩,⟨(R Z669 u93 93),(R u98 Z1739 98),Z2654,Z3801⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z315,Z4040,Z315,Z315⟩,(R u82 Z1120 82),(R u107 Z2103 107),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z515,Z4158,Z515,Z515⟩,(R u32 Z1399 32),Z2365,Z3578⟩,⟨Z703,Z1752,Z2673,Z3809⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z934 23),(R Z1979 u55 55),Z2978⟩,⟨⟨(R Z351 u87 87),Z4095,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u29 Z1242 29),(R u98 Z2163 98),Z3318⟩,⟨(R u107 Z548 107),Z1440,Z2448,Z3632⟩,⟨(R Z747 u31 31),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3975,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z997 82),Z2016,Z3016⟩,⟨⟨Z404,Z4126,Z404,Z404⟩,(R u18 Z1306 18),Z2281,Z3397⟩,⟨(R Z613 u108 108),(R u29 Z1510 29),(R Z2539 u97 97),Z3691⟩,⟨Z781,Z1866,Z2768,Z3881⟩⟩,⟨⟨⟨Z244,Z4003,Z244,Z244⟩,(R u29 Z1043 29),Z2056,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4142,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1364 u31 31) u59 59),(R Z2327 u125 125),Z3496⟩,⟨(R u29 Z638 29),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨Z804,Z1898,Z2805,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z903 82),(R u98 Z1943 98),Z2946⟩,⟨⟨(R u23 Z320 23),Z4044,(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2117,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z524,Z4162,Z524,Z524⟩,Z1404,(R Z2377 u112 112),Z3593⟩,⟨Z716,Z1778,Z2681,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3958,(R u65 Z128 65),(R u65 Z128 65)⟩,Z941,Z1985,Z2992⟩,⟨⟨(R Z379 u24 24),Z4104,(R Z379 u24 24),(R Z379 u24 24)⟩,Z1259,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3325⟩,⟨(R u107 Z557 107),(R u29 Z1453 29),Z2458,Z3641⟩,⟨(R u95 Z753 95),(R u34 Z1814 34),Z2745,Z3854⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3979,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1007 82),Z2021,Z3086⟩,⟨⟨(R u1 Z417 1),Z4130,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),(R Z2299 u61 61),Z3452⟩,⟨(R Z617 u108 108),Z1520,(R u34 (R u18 Z2560 18) 34),Z3733⟩,⟨(R u32 Z785 32),Z1874,Z2781,Z3885⟩⟩,⟨⟨⟨Z287,Z4007,Z287,Z287⟩,Z1076,Z2064,Z3195⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,Z1369,Z2331,Z3536⟩,⟨Z651,(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3784⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1903 u97 97),(R (R Z2883 u24 24) u55 55),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3941,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z910 82),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z331,Z4048,Z331,Z331⟩,Z1224,(R u34 Z2131 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z539,Z4166,Z539,Z539⟩,(R u32 Z1412 32),(R u63 Z2385 63),Z3613⟩,⟨Z721,(R u107 Z1789 107),Z2693,Z3829⟩⟩,⟨⟨⟨Z158,Z3962,Z158,Z158⟩,(R Z966 u87 87),(R (R Z2005 u111 111) u119 119),Z2998⟩,⟨⟨Z385,Z4108,Z385,Z385⟩,(R Z1282 u93 93),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3335⟩,⟨Z575,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2488,Z3668⟩,⟨(R u95 Z762 95),(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3991,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1011 82),Z2031,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z424 1),(R Z4134 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1331 82),Z2307,Z3463⟩,⟨Z625,(R (R Z1548 u93 93) u96 96),(R u98 (R u82 Z2586 82) 98),Z3745⟩,⟨Z790,Z1881,Z2788,Z3897⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4011,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),(R Z2088 u43 43),(R Z3200 u61 61)⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,Z1375,Z2341,Z3542⟩,⟨(R Z665 u93 93),(R u98 Z1735 98),Z2647,Z3792⟩,⟨Z830,(R u34 Z1910 34),Z2904,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,Z917,Z1962,Z2968⟩,⟨⟨Z344,(R Z4085 u112 112),Z344,Z344⟩,(R (R Z1232 u87 87) u96 96),(R u98 Z2151 98),(R u63 Z3272 63)⟩,⟨Z544,Z1428,(R u63 Z2398 63),Z3617⟩,⟨Z725,(R Z1795 u97 97),Z2699,Z3833⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,(R u18 Z984 18),(R (R Z2010 u111 111) u119 119),Z3007⟩,⟨⟨Z400,Z4112,Z400,Z400⟩,(R u18 Z1293 18),Z2241,Z3357⟩,⟨Z597,(R u32 (R u29 Z1501 29) 32),Z2513,Z3683⟩,⟨Z777,Z1852,Z2756,Z3875⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3998,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 (R u23 Z1025 23) 29),Z2043,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4138 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1341,(R (R Z2323 u111 111) u125 125),Z3488⟩,⟨(R u29 Z632 29),(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),Z2610,Z3759⟩,⟨(R u32 Z794 32),Z1888,Z2795,Z3908⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4015,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1113 82),Z2096,Z3223⟩,⟨⟨(R Z509 u66 66),Z4154,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1391 u123 123),Z2361,Z3572⟩,⟨(R Z670 u93 93),(R u98 Z1740 98),Z2655,Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u23 Z317 23),(R Z4041 u112 112),(R u23 Z317 23),(R u23 Z317 23)⟩,(R u82 Z1121 82),(R u107 Z2106 107),(R Z3228 u125 125)⟩,⟨⟨Z517,Z4159,Z517,Z517⟩,(R u32 Z1400 32),Z2374,Z3579⟩,⟨Z704,Z1765,Z2678,Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3955,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z935 23),(R Z1982 u55 55),Z2989⟩,⟨⟨(R Z352 u87 87),Z4097,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u29 Z1247 29),(R Z2166 u108 108),Z3319⟩,⟨(R u107 Z551 107),(R Z1441 u96 96),Z2450,Z3633⟩,⟨(R Z748 u31 31),(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3976,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z998 82),Z2017,Z3017⟩,⟨⟨Z405,Z4127,Z405,Z405⟩,(R u82 Z1316 82),Z2285,Z3399⟩,⟨(R Z614 u108 108),(R u32 Z1513 32),Z2541,Z3697⟩,⟨Z782,Z1867,Z2776,Z3882⟩⟩,⟨⟨⟨Z275,Z4004,Z275,Z275⟩,Z1059,(R Z2058 u112 112),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4143,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3498⟩,⟨Z645,(R u32 (R (R Z1631 u24 24) u31 31) 32),Z2623,Z3764⟩,⟨Z805,(R Z1899 u97 97),Z2859,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3938,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z906 82),(R u98 Z1944 98),Z2948⟩,⟨⟨Z322,Z4045,Z322,Z322⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R u34 Z2119 34),(R u63 Z3265 63)⟩,⟨⟨Z529,Z4163,Z529,Z529⟩,(R u32 Z1406 32),(R Z2378 u112 112),Z3594⟩,⟨Z718,Z1779,Z2682,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,Z952,Z1988,Z2994⟩,⟨⟨Z380,(R Z4105 u112 112),Z380,Z380⟩,Z1265,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3327⟩,⟨(R u107 Z558 107),(R u29 Z1455 29),Z2459,Z3644⟩,⟨(R u95 Z756 95),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3858⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3980,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1008 82),Z2025,Z3087⟩,⟨⟨(R u1 Z420 1),Z4131,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1325 82),(R Z2300 u61 61),Z3456⟩,⟨Z618,Z1545,(R u34 (R u18 Z2561 18) 34),Z3735⟩,⟨Z786,Z1875,Z2782,Z3886⟩⟩,⟨⟨⟨Z288,Z4008,Z288,Z288⟩,(R u18 Z1081 18),Z2070,Z3196⟩,⟨⟨Z460,Z4147,Z460,Z460⟩,Z1370,Z2332,Z3538⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3786⟩,⟨(R (R Z827 u96 96) u112 112),(R Z1904 u97 97),(R (R Z2884 u24 24) u55 55),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3942,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z912 82),Z1955,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z333,Z4049,Z333,Z333⟩,Z1227,(R u34 Z2134 34),(R u63 Z3269 63)⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,(R u32 Z1413 32),(R u63 Z2390 63),Z3614⟩,⟨Z722,(R u107 Z1790 107),Z2695,Z3830⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3964,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z969 u87 87),(R Z2006 u111 111),Z3001⟩,⟨⟨Z386,Z4109,Z386,Z386⟩,(R Z1286 u93 93),Z2235,Z3337⟩,⟨Z585,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2499,Z3670⟩,⟨(R u95 Z764 95),(R u98 Z1838 98),(R (R Z2752 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3993,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1012 82),Z2034,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z426 1),(R Z4135 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),Z2309,Z3464⟩,⟨(R u29 Z628 29),(R (R Z1549 u93 93) u96 96),(R u98 (R u82 Z2587 82) 98),Z3756⟩,⟨(R u32 Z791 32),Z1882,Z2789,Z3899⟩⟩,⟨⟨⟨Z300,Z4012,Z300,Z300⟩,(R u82 Z1103 82),(R u107 Z2091 107),(R Z3201 u61 61)⟩,⟨⟨Z498,Z4151,Z498,Z498⟩,(R u95 Z1379 95),Z2343,Z3543⟩,⟨(R Z667 u93 93),(R u98 Z1736 98),Z2652,Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3951,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z922 23),Z1965,Z2969⟩,⟨⟨(R Z347 u87 87),Z4088,(R Z347 u87 87),(R Z347 u87 87)⟩,(R (R Z1233 u87 87) u96 96),(R u98 Z2152 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u107 Z545 107),Z1429,(R u63 Z2402 63),Z3618⟩,⟨Z726,Z1799,Z2700,Z3835⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3972 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z985 18),Z2011,Z3010⟩,⟨⟨Z401,Z4113,Z401,Z401⟩,(R u18 Z1297 18),Z2242,Z3382⟩,⟨Z599,(R u32 (R u29 Z1502 29) 32),Z2525,Z3684⟩,⟨Z778,Z1854,Z2757,Z3878⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3999 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u29 Z1032 29),Z2044,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4139 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1343,(R Z2324 u111 111),Z3491⟩,⟨Z633,(R u32 Z1618 32),(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨Z795,Z1892,Z2799,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z309,Z4016,Z309,Z309⟩,(R u82 Z1114 82),Z2097,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4155,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1394,Z2362,Z3574⟩,⟨Z694,(R u98 Z1742 98),Z2656,Z3805⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),(R Z2911 u128 128),Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
