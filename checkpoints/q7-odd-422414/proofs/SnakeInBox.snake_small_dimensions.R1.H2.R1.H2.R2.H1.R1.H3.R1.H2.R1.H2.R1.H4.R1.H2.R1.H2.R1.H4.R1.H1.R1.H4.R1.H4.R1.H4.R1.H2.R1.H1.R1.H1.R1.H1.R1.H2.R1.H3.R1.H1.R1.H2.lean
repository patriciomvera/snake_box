import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2380077 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416622741) (lf 136904768684216) (lf 141838208024582)) (node (lf 792721505079378060) (lf 1745097) (lf 3457359) (lf 792721505079378060)) (node (lf 157232310435854) (lf 6241820755) (lf 131951865233436) (lf 157232310435854)) (node (lf 7315267629) (lf 15503769766) (lf 7315267629) (lf 7315267629))) (node (node (lf 13355835527) (lf 100617260679318) (lf 3187075) (lf 13355835527)) (node (lf 1220629) (lf 1035941177416278150) (lf 3391851) (lf 1220629)) (node (lf 106113677893777) (lf 1540278906820018198) (lf 136352327729216) (lf 106113677893777)) (node (lf 96768768688294) (lf 1117024664621220008) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 10403045515) (lf 136901614297257) (lf 3359007) (lf 10403045515)) (node (lf 100615582834823) (lf 1679437) (lf 3449251) (lf 100615582834823)) (node (lf 56628003266567) (lf 8120901705) (lf 56628003266567) (lf 56628003266567)) (node (lf 106114751783081) (lf 13577380161132188991536) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 5301723147) (lf 12953559197) (lf 3326259) (lf 5301723147)) (node (lf 1946378259) (lf 647185) (lf 117657408552976) (lf 1946378259)) (node (lf 15637749927) (lf 761941) (lf 15637749927) (lf 15637749927)) (node (lf 3691421747) (lf 16712114389) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 9799024774) (lf 1499191) (lf 1941725) (lf 9799024774)) (node (lf 1812127763) (lf 56630687899719) (lf 3490135) (lf 1812127763)) (node (lf 270365) (lf 6241820693) (lf 1490998) (lf 270365)) (node (lf 12685025453) (lf 66527500754985) (lf 12685025453) (lf 12685025453))) (node (node (lf 9740205152083120300038) (lf 35737953558553) (lf 3293443) (lf 9740205152083120300038)) (node (lf 954862087250813074) (lf 729161) (lf 3342701) (lf 954862087250813074)) (node (lf 105563922038928) (lf 118761685926086) (lf 136353267253326) (lf 105563922038928)) (node (lf 1450033) (lf 199018181902378) (lf 1450033) (lf 1450033))) (node (node (lf 13624369291) (lf 136901614280857) (lf 3522847) (lf 13624369291)) (node (lf 963853893275631750) (lf 14832738507) (lf 3359103) (lf 963853893275631750)) (node (lf 100617059360903) (lf 119311441764505) (lf 100617059360903) (lf 100617059360903)) (node (lf 132503030849681) (lf 16175169712) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 81605370723237347941498886) (lf 11806492703664571351072) (lf 3350935) (lf 81605370723237347941498886)) (node (lf 221195) (lf 598033) (lf 85772107743256) (lf 221195)) (node (lf 15637881001) (lf 14832738461) (lf 15637881001) (lf 15637881001)) (node (lf 100617462112403) (lf 66527500640313) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 2617368583) (lf 1396146674501828630) (lf 3129472) (lf 2617368583)) (node (lf 12013707411) (lf 12027736546106405347334) (lf 3318163) (lf 12013707411)) (node (lf 4362346513) (lf 14832836821) (lf 1753174) (lf 4362346513)) (node (lf 15906218125) (lf 132506789404873) (lf 15906218125) (lf 15906218125))) (node (node (lf 900812294652502150) (lf 66524816023577) (lf 3482023) (lf 900812294652502150)) (node (lf 5838675991) (lf 13490512009) (lf 3391859) (lf 5838675991)) (node (lf 1417385) (lf 1777753) (lf 136355548954736) (lf 1417385)) (node (lf 62126769446959) (lf 16175177933) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 112710479126669) (lf 7084382990303170461848) (lf 3326245) (lf 112710479126669)) (node (lf 119307817394327) (lf 1504245711217672206) (lf 3473791) (lf 119307817394327)) (node (lf 1035923583082487942) (lf 1117012018828214424) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 106114751733905) (lf 203417436569682) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 113811198713999) (lf 106115288670369) (lf 3178821) (lf 113811198713999)) (node (lf 6936696433977169445004) (lf 696403) (lf 117657945423896) (lf 6936696433977169445004)) (node (lf 3154468875) (lf 1892455) (lf 3154468875) (lf 3154468875)) (node (lf 4094074931) (lf 13872528070709319761976) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 4765048839) (lf 101167352135846) (lf 1056881) (lf 4765048839)) (node (lf 14161207443) (lf 127008023109831) (lf 3424615) (lf 14161207443)) (node (lf 2214830097) (lf 1761367) (lf 113262583201856) (lf 2214830097)) (node (lf 1360113478899384334) (lf 136905372803273) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 2885902347) (lf 106115288719529) (lf 3227913) (lf 2885902347)) (node (lf 5838659591) (lf 647243) (lf 3309941) (lf 5838659591)) (node (lf 1368103) (lf 5973401625) (lf 1368103) (lf 1368103)) (node (lf 91882494649641645356941328) (lf 131957301805228) (lf 91882494649641645356941328) (lf 91882494649641645356941328))) (node (node (lf 3154255887) (lf 106115557138589) (lf 3457327) (lf 3154255887)) (node (lf 7969714099905612644488) (lf 113813011087502) (lf 85771570872336) (lf 7969714099905612644488)) (node (lf 7046897705) (lf 190221686292506) (lf 7046897705) (lf 7046897705)) (node (lf 7084346957107568115856) (lf 2007157) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 927837190347636870) (lf 106115489988768) (lf 3342661) (lf 927837190347636870)) (node (lf 8117414157133615890572) (lf 118211795902611) (lf 1277980) (lf 8117414157133615890572)) (node (lf 3288703019) (lf 1612345298024710182) (lf 3288703019) (lf 3288703019)) (node (lf 12685058227) (lf 136904835801273) (lf 12685058227) (lf 12685058227))))) (node (node (node (node (lf 1138823) (lf 16443187381) (lf 2007277) (lf 1138823)) (node (lf 792721505079378056) (lf 1745101) (lf 3490127) (lf 792721505079378056)) (node (lf 1318945) (lf 7852433491) (lf 136349911810076) (lf 1318945)) (node (lf 7315365933) (lf 1908841) (lf 7315365933) (lf 7315365933))) (node (node (lf 11208417415) (lf 1515577) (lf 3195139) (lf 11208417415)) (node (lf 10182981059645553156114) (lf 1035945575462789254) (lf 3457387) (lf 10182981059645553156114)) (node (lf 106113677861009) (lf 119311441748167) (lf 117661569302606) (lf 106113677861009)) (node (lf 96768768688270) (lf 199018853187658) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 11476787339) (lf 136901614297241) (lf 3440927) (lf 11476787339)) (node (lf 118209782161559) (lf 630859) (lf 3187075) (lf 118209782161559)) (node (lf 100617059377319) (lf 5973286937) (lf 100617059377319) (lf 100617059377319)) (node (lf 132503030849705) (lf 132507057856689) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 3154239495) (lf 12685058205) (lf 3424567) (lf 3154239495)) (node (lf 1946378251) (lf 7583948817) (lf 126453501706256) (lf 1946378251)) (node (lf 12416589993) (lf 761933) (lf 12416589993) (lf 12416589993)) (node (lf 3557187603) (lf 16712114357) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 1105927) (lf 31339772796967) (lf 1941693) (lf 1105927)) (node (lf 3422740499) (lf 56630687948871) (lf 3391835) (lf 3422740499)) (node (lf 2214797329) (lf 14564368595) (lf 105565330604086) (lf 2214797329)) (node (lf 11879686285) (lf 66528037642281) (lf 11879686285) (lf 11879686285))) (node (node (lf 92919001391241) (lf 66524816023607) (lf 3326211) (lf 92919001391241)) (node (lf 1237015) (lf 598025) (lf 3285391) (lf 1237015)) (node (lf 434217) (lf 118761685926038) (lf 131955757547606) (lf 434217)) (node (lf 35737416622125) (lf 1941613) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 13624500363) (lf 106115288604825) (lf 3178789) (lf 13624500363)) (node (lf 1253401) (lf 15906480331) (lf 3383707) (lf 1253401)) (node (lf 127005875364007) (lf 136903762043081) (lf 127005875364007) (lf 127005875364007)) (node (lf 106114751766673) (lf 16175136944) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 96216999387275) (lf 11806492703664571285536) (lf 3375425) (lf 96216999387275)) (node (lf 10403070090) (lf 925713) (lf 1245208) (lf 10403070090)) (node (lf 15637749897) (lf 729121) (lf 15637749897) (lf 15637749897)) (node (lf 12081062034) (lf 13872528070710125199448) (lf 12081062034) (lf 12081062034)))) (node (node (node (lf 4764852231) (lf 1396146124410372118) (lf 8658034801) (lf 4764852231)) (node (lf 14161191059) (lf 118211393167559) (lf 3375457) (lf 14161191059)) (node (lf 270353) (lf 16443449557) (lf 1884262) (lf 270353)) (node (lf 1433647) (lf 132506789404841) (lf 1433647) (lf 1433647))) (node (node (lf 1138699) (lf 106115288719541) (lf 3514795) (lf 1138699)) (node (lf 3691175955) (lf 15638143177) (lf 3424627) (lf 3691175955)) (node (lf 1482921) (lf 5973401685) (lf 1482921) (lf 1482921)) (node (lf 62126769446957) (lf 16175177901) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 112711552966797) (lf 1548349) (lf 3162411) (lf 112711552966797)) (node (lf 119307817394325) (lf 13893189830) (lf 3506559) (lf 119307817394325)) (node (lf 1035927981128999046) (lf 6241804315) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 132504104607913) (lf 203417436569650) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 113811198697611) (lf 869298094524989600) (lf 3195205) (lf 113811198697611)) (node (lf 8117414157133615939732) (lf 5704933395) (lf 126454038577176) (lf 8117414157133615939732)) (node (lf 1342097980676988938) (lf 1612345848116297798) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 7852171315) (lf 136905641238745) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 13355786375) (lf 101167352135830) (lf 8657969217) (lf 13355786375)) (node (lf 12013756563) (lf 118211393151111) (lf 3457383) (lf 12013756563)) (node (lf 4362346521) (lf 1540279456911474758) (lf 117660629778496) (lf 4362346521)) (node (lf 1360112928808026126) (lf 136905372803241) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 5033385995) (lf 106115288719513) (lf 3244303) (lf 5033385995)) (node (lf 5838921751) (lf 614411) (lf 3252619) (lf 5838921751)) (node (lf 56628003282983) (lf 66526426882073) (lf 56628003282983) (lf 56628003282983)) (node (lf 106114751783085) (lf 1974385) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 5301739535) (lf 12953559221) (lf 3522863) (lf 5301739535)) (node (lf 7969822190145161576596) (lf 647245) (lf 1179664) (lf 7969822190145161576596)) (node (lf 11879653543) (lf 190221686226970) (lf 11879653543) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 8121131093) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 97317584773263) (lf 106115221553312) (lf 3162439) (lf 97317584773263)) (node (lf 1812127759) (lf 117661972979858) (lf 105563585773596) (lf 1812127759)) (node (lf 4094009387) (lf 128108608413863) (lf 4094009387) (lf 4094009387)) (node (lf 12148170901) (lf 136905574121688) (lf 12148170901) (lf 12148170901))))) (node (node (node (node (lf 1204359) (lf 16443220149) (lf 2007261) (lf 1204359)) (node (lf 1204243) (lf 14228750536) (lf 3244369) (lf 1204243)) (node (lf 2214830105) (lf 7852466261) (lf 1425454) (lf 2214830105)) (node (lf 11879686315) (lf 66528037642343) (lf 11879686315) (lf 11879686315))) (node (node (lf 13355901063) (lf 35737953558581) (lf 3227907) (lf 13355901063)) (node (lf 86321931657363) (lf 598087) (lf 3178861) (lf 86321931657363)) (node (lf 88521156264080) (lf 119311441748119) (lf 126457662455886) (lf 88521156264080)) (node (lf 96768768655502) (lf 199018853187626) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 13624270987) (lf 106115288703129) (lf 3473695) (lf 13624270987)) (node (lf 118209782145171) (lf 7315497035) (lf 3219847) (lf 118209782145171)) (node (lf 127005338443943) (lf 8120901657) (lf 127005338443943) (lf 127005338443943)) (node (lf 106114751783057) (lf 16175169768) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 5301723143) (lf 12684992669) (lf 3522871) (lf 5301723143)) (node (lf 237595) (lf 925773) (lf 131951059927056) (lf 237595)) (node (lf 15637815465) (lf 761885) (lf 15637815465) (lf 15637815465)) (node (lf 3691405331) (lf 136355885252788) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 1006706695) (lf 30239992635415) (lf 16443613373) (lf 1006706695)) (node (lf 5570224147) (lf 56630151012359) (lf 3490139) (lf 5570224147)) (node (lf 4362346521) (lf 14832804051) (lf 1572928) (lf 4362346521)) (node (lf 15906250925) (lf 13282196226605859799080) (lf 15906250925) (lf 15906250925))) (node (node (lf 110511187435657) (lf 66524816023605) (lf 3350935) (lf 110511187435657)) (node (lf 1677910023) (lf 14564270279) (lf 3375473) (lf 1677910023)) (node (lf 434221) (lf 118761685827734) (lf 136353804124246) (lf 434221)) (node (lf 35737416622121) (lf 7584194605) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 86321394720907) (lf 136902151184553) (lf 3260709) (lf 86321394720907)) (node (lf 84628054252200188107210772) (lf 1062970472097464460) (lf 3408255) (lf 84628054252200188107210772)) (node (lf 127005875298439) (lf 119311441666201) (lf 127005875298439) (lf 127005875298439)) (node (lf 132504104607917) (lf 132506990739632) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 113809185431691) (lf 11806492703664302850080) (lf 3522881) (lf 113809185431691)) (node (lf 1286173) (lf 12396716463577138528272) (lf 105563317338136) (lf 1286173)) (node (lf 1400875) (lf 1585337443753328672) (lf 1400875) (lf 1400875)) (node (lf 12215279762) (lf 13872528070710125199416) (lf 12215279762) (lf 12215279762)))) (node (node (node (lf 2617434119) (lf 101717107859607) (lf 1056889) (lf 2617434119)) (node (lf 10403111059) (lf 113812943986823) (lf 3490145) (lf 10403111059)) (node (lf 532513) (lf 14564368533) (lf 1966192) (lf 532513)) (node (lf 1360113478899417126) (lf 136904835915977) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 1812062219) (lf 101717107974297) (lf 3547567) (lf 1812062219)) (node (lf 5838659603) (lf 14564270217) (lf 3473779) (lf 5838659603)) (node (lf 1482925) (lf 5973401673) (lf 1482925) (lf 1482925)) (node (lf 62126769446953) (lf 132507057627309) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 918828891648401546) (lf 35738221977629) (lf 3309867) (lf 918828891648401546)) (node (lf 119309428007049) (lf 13893189774) (lf 3539327) (lf 119309428007049)) (node (lf 3825541159) (lf 5570650139) (lf 3825541159) (lf 3825541159)) (node (lf 132503030800529) (lf 203417436438578) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 113811198697607) (lf 106115490054320) (lf 3227973) (lf 113811198697607)) (node (lf 8117414157133615939724) (lf 712787) (lf 131951596797976) (lf 8117414157133615939724)) (node (lf 11544125578) (lf 1612345848116297766) (lf 11544125578) (lf 11544125578)) (node (lf 4094107701) (lf 136905641238713) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 10134610055) (lf 828762948696850582) (lf 1056833) (lf 10134610055)) (node (lf 14161240211) (lf 127008023044231) (lf 3506535) (lf 14161240211)) (node (lf 88521223381137) (lf 1540279456911474710) (lf 126456722931776) (lf 88521223381137)) (node (lf 97318524510351) (lf 1080992019110232232) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 10403029131) (lf 136902151184567) (lf 3227925) (lf 10403029131)) (node (lf 100615582834835) (lf 113813212455051) (lf 3375481) (lf 100615582834835)) (node (lf 56628540153895) (lf 8120901717) (lf 56628540153895) (lf 56628540153895)) (node (lf 97318524526737) (lf 62129722695729) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 43433863553039) (lf 106115557073053) (lf 3178801) (lf 43433863553039)) (node (lf 7969822186296669536392) (lf 647241) (lf 105562780467216) (lf 7969822186296669536392)) (node (lf 12416524455) (lf 190221015138330) (lf 12416524455) (lf 12416524455)) (node (lf 8855301943827363070096) (lf 8121131061) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 720655664502898824) (lf 178126521466952) (lf 3211591) (lf 720655664502898824)) (node (lf 157232310468630) (lf 14228807826) (lf 113260167282716) (lf 157232310468630)) (node (lf 7315234859) (lf 15571148998) (lf 7315234859) (lf 7315234859)) (node (lf 16443154611) (lf 136905574121656) (lf 16443154611) (lf 16443154611))))) (node (node (node (node (lf 1204363) (lf 9002857885867424759956) (lf 2007229) (lf 1204363)) (node (lf 1812111379) (lf 1630279) (lf 3424599) (lf 1812111379)) (node (lf 4362346525) (lf 7852499029) (lf 105564793733166) (lf 4362346525)) (node (lf 15906218155) (lf 62129454243881) (lf 15906218155) (lf 15906218155))) (node (node (lf 13356032135) (lf 35737953558569) (lf 3260675) (lf 13356032135)) (node (lf 954848893111279762) (lf 7047028807) (lf 3244397) (lf 954848893111279762)) (node (lf 105563922071704) (lf 119311441649815) (lf 131955220676686) (lf 105563922071704)) (node (lf 96218677297294) (lf 199018852991018) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11476885643) (lf 136902151184565) (lf 3490079) (lf 11476885643)) (node (lf 118209782145159) (lf 761933) (lf 3416479) (lf 118209782145159)) (node (lf 127005875314855) (lf 136903762043093) (lf 127005875314855) (lf 127005875314855)) (node (lf 132504104607919) (lf 132506990739632) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 5301985295) (lf 1581121) (lf 3277117) (lf 5301985295)) (node (lf 221203) (lf 925769) (lf 136349106503696) (lf 221203)) (node (lf 12416524425) (lf 14832803997) (lf 12416524425) (lf 12416524425)) (node (lf 1378131176279400466) (lf 2039929) (lf 1378131176279400466) (lf 1378131176279400466)))) (node (node (node (lf 1543626759) (lf 1396146674501828646) (lf 134156258083004) (lf 1543626759)) (node (lf 10403094675) (lf 12027664488512367419398) (lf 3539291) (lf 10403094675)) (node (lf 270361) (lf 16443416787) (lf 1687630) (lf 270361)) (node (lf 12684992653) (lf 136905372803303) (lf 12684992653) (lf 12684992653))) (node (node (lf 900812294115631238) (lf 66524816023593) (lf 3449251) (lf 900812294115631238)) (node (lf 3691192343) (lf 15638012103) (lf 3482023) (lf 3691192343)) (node (lf 160532187676712) (lf 118211594469526) (lf 131956831289446) (lf 160532187676712)) (node (lf 35737416622097) (lf 1639371844329504812) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 95118293082253) (lf 136902151184537) (lf 3309861) (lf 95118293082253)) (node (lf 84628054252200188107210760) (lf 1695823) (lf 3441023) (lf 84628054252200188107210760)) (node (lf 819750800968704134) (lf 136903762043033) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 132503030833297) (lf 7852417075) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 113809185431687) (lf 106115557171377) (lf 3547567) (lf 113809185431687)) (node (lf 51129237069845) (lf 1728595) (lf 113259898847256) (lf 51129237069845)) (node (lf 3154485291) (lf 843875) (lf 3154485291) (lf 3154485291)) (node (lf 1482805) (lf 13872528070710125068344) (lf 1482805) (lf 1482805)))) (node (node (node (lf 4764917767) (lf 100617327796375) (lf 8658034753) (lf 4764917767)) (node (lf 12013723795) (lf 127008023060679) (lf 3514795) (lf 12013723795)) (node (lf 2214830105) (lf 9003002018649834406036) (lf 2031736) (lf 2214830105)) (node (lf 1360113478899417102) (lf 136904835915945) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 5033287691) (lf 136901614297269) (lf 3383707) (lf 5033287691)) (node (lf 3691175943) (lf 15638012041) (lf 3277173) (lf 3691175943)) (node (lf 12081004712) (lf 8120901719) (lf 12081004712) (lf 12081004712)) (node (lf 62126769446929) (lf 15906480301) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1171471) (lf 1423171020843745308) (lf 3440943) (lf 1171471)) (node (lf 6789122479188201341064) (lf 13893157006) (lf 83572547584016) (lf 6789122479188201341064)) (node (lf 7046832169) (lf 190221686292554) (lf 7046832169) (lf 7046832169)) (node (lf 132504104607889) (lf 203416228479026) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 783705509597364358) (lf 106115490054304) (lf 3293509) (lf 783705509597364358)) (node (lf 8117414155484147122316) (lf 679955) (lf 136349643374616) (lf 8117414155484147122316)) (node (lf 1417261) (lf 1612345848116068390) (lf 1417261) (lf 1417261)) (node (lf 12416622771) (lf 136905641107641) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 11208351879) (lf 101167352037526) (lf 3162371) (lf 11208351879)) (node (lf 14161436819) (lf 963883583378350214) (lf 3342697) (lf 14161436819)) (node (lf 106113677893785) (lf 1540279456911376406) (lf 131954281152576) (lf 106113677893785)) (node (lf 97318524477583) (lf 1117020816129196200) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 13624254603) (lf 101717107875993) (lf 3490073) (lf 13624254603)) (node (lf 118207768879251) (lf 13691871370) (lf 3424633) (lf 118207768879251)) (node (lf 56628540203047) (lf 5973385241) (lf 56628540203047) (lf 56628540203047)) (node (lf 132503030849709) (lf 7584161841) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 3154239499) (lf 12953559213) (lf 3277107) (lf 3154239499)) (node (lf 1269787) (lf 925775) (lf 113259361976336) (lf 1269787)) (node (lf 11342766217) (lf 1810525) (lf 11342766217) (lf 11342766217)) (node (lf 1466419) (lf 1675405039931916340) (lf 1466419) (lf 1466419))) (node (node (lf 792713258540826760) (lf 1679561) (lf 3342663) (lf 792713258540826760)) (node (lf 157232310468622) (lf 5973385299) (lf 126454307012636) (lf 157232310468622)) (node (lf 4094042157) (lf 15571148966) (lf 4094042157) (lf 4094042157)) (node (lf 12685090997) (lf 136905573990584) (lf 12685090997) (lf 12685090997))))))
set_option maxRecDepth 65536 in
private def p2380077 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1102299c2df0a51 0x132c23544418996 0x14c41a284f48a6b 0x11b621a846c8a6f) (w 0xb5a25fc4c1097d 0xe141f54539803a 0x14f622084928a77 0x10de21b84c90821)) (q (w 0x124c265c4cb0991 0x1244227453f8822 0x11de13e812f08ee 0xde424dc4310935) (w 0x138e02c84e28a83 0x1044265c4cb0979 0x86a29dc53b0a87 0xa6416945458446))) (q (q (w 0x15260b083a08a8f 0x11222a5c04105a9 0x1bc16b4449886a 0x153e09f81948a9b) (w 0x14022a8c1b104d9 0x134c208455386ca 0x155e22384330aab 0x156602b828705ad)) (q (w 0xe7a2adc0ab0435 0x4022aec2af06f6 0x10f22afc10f015e 0x52c1bf443d8976) (w 0x141c285851d071e 0x1002285c5210a3e 0x125c24a4561869e 0x12062578480892b)))) (q (q (q (w 0x118a241c4970905 0x1074286442f885e 0x133e267841088c7 0x110c243c4c1090d) (w 0x12bc2684563863e 0x6642b2c41108b2 0x10d621a845a8acf 0x116e12f81bb04f1)) (q (w 0x111a2b4c14b0441 0xd3c1ff44338866 0x15ae238827c888f 0x10b6097842d08a1) (w 0x122a228c1c704e9 0xa6416b448b898e 0x97c0e682788adb 0xb4c02280768adf))) (q (q (w 0x1114080457185ae 0x402218c4590862 0x52c0d344458ac6 0x9ac29a84c888b3) (w 0xe141bb44c98822 0x10c621881988a6b 0x158e1b4826501ed 0xd261a482f90655)) (q (w 0x402269c49709a5 0xe0c1e545738aae 0x12ce26084b28aeb 0x7622bbc3ab078d) (w 0x12f41f841d982c6 0x15ee175852a8af3 0x112c2bec4c3083d 0x5c42bfc12f0002))))) (q (q (q (q (w 0x131c258417182de 0x108420f80008963 0x108601382d6883f 0x137a2c0c18502e9) (w 0xbac293458385d6 0x15e61c285788b0b 0x149a2bdc57b09c1 0xc4c1f245278b06)) (q (w 0x128e25784a28b07 0xf2a250c4c70941 0x130424c44af8352 0x8c013832e8933) (w 0x131e18882848983 0xe7a0eec13503b9 0xe7e1e283c902ca 0x8822c3c29b065d))) (q (q (w 0x5a41ce458983be 0xe9a2c5c3fb07fe 0x5740a843a78946 0x11c22c6c2210436) (w 0x11c613e80010afa 0x15f613d818904ed 0xdb22c7c2ad053d 0x86a29ec0fd0a7a)) (q (w 0x132c1f7459183d2 0x14fc1b643ef8822 0x14fe24584cc8997 0xc21f5c3d907d5) (w 0x59c00dc01b0562 0x164e1c783ca82cf 0x15d22cac11f04ed 0x8c413683f10352)))) (q (q (q (w 0xae4072835a8463 0x166614c832e8b2f 0x3f22a5c0490a95 0x16c2b9459b8aae) (w 0x51c1c9837e8b3b 0x11e416e827c8b3f 0x168e1af84ca8b43 0x12222d2c15b02a1)) (q (w 0xc7c269c41109a6 0x133626684108b4f 0x169a23cc47904f9 0x125c24445a98176) (w 0x119623784648913 0x11be208821109aa 0x16ae16a802105a5 0xa8a2d6c1d304e9))) (q (q (w 0x5422d7c2d30b56 0x16c610c821b0046 0x10022d9c0bb01f9 0x16d61cb837f02ba) (w 0xe5c2dbc14706fd 0x11d623a827c8b73 0xdf41bf8027053d 0xdf42a483808b77)) (q (w 0x16f61c783fa8a93 0x10422dfc1610739 0x125c24644d189a2 0x104429f8358891b) (w 0x170614c83288a7f 0xffa2e1c38f0789 0x2fc1a445c5847a 0x158e02985628693)))))) (q (q (q (q (q (w 0x2214c4290001 0x108c000442b8856 0x109621280008847 0x4ba000c4270001) (w 0x113409744278896 0x4be227812e8897 0x104213ec47304f9 0x125c21f441189aa)) (q (w 0x1136261847a887f 0x108a227c4c308a5 0x131413e4423898a 0x10e625d843884fb) (w 0x11d2212c4bb0849 0x12ac00044538976 0x112e255844a8003 0x1182214c4910851))) (q (q (w 0x11a4215446188d2 0x11a60b0855c8857 0x11ce00280990b19 0xe7a23ac43708d5) (w 0x11415f447b8762 0x125e16b82d30923 0x12ae05c80b50855 0xbea25dc25d04f1)) (q (w 0x11d413642fb8132 0x13160ad82188987 0x127226ac46d04d1 0xa2c1b98357091a) (w 0x93409b43578572 0xa8c16b449d848e 0x16bc15f80450006 0x171e00f80088abb)))) (q (q (q (w 0xc7a022c0450011 0x6240ed431f8ab2 0xa422acc27b04ee 0x11ca23fc42b08fe) (w 0x8ec2ca4473813e 0x3d404780a88b2b 0x5f41d740a981f2 0xda414245c98746)) (q (w 0x10b4254436786ce 0xca404c82fc86d3 0xa5c1be44a9865a 0x17360eb83ca8b97) (w 0xdfa2e7c2870659 0xcb22e8c381055e 0xa2c18d429d853a 0xa0414b84a88517))) (q (q (w 0x15de1c185768ba7 0x53a2eac23d04e9 0x175e1bf837d004e 0x88410f81f703d5) (w 0xa5c1a5832c8bb3 0x176e1cc8284852f 0x17761a583470509 0x16ea1cac3950b95)) (q (w 0x9ea2ddc37d055a 0x8dc1fe45cb849e 0x113c0b945df87c6 0x12cc1e84427884e) (w 0x11540b945e1899e 0xbd414544558852 0x5941ce428b89a6 0xb4c15685ae89a7))))) (q (q (q (q (w 0x17961b783728bc7 0x14e614d85390659 0x179e14083e10b15 0x17a61cd838f02a1) (w 0x151c29c804505ad 0x5c14840458532 0xcb2148c31d0636 0x170414c80450132)) (q (w 0xa0414984a8808b 0x6423e828e8133 0x4da00cc37504fa 0xa4e12f827d84b6) (w 0x6ce0d981b50859 0x6d61c4813d06e9 0x9da1c4c0bb0201 0x8f413b45eb8242))) (q (q (w 0x131e16484c68bdb 0xf122f7c0c50655 0x17c61c785470596 0xa642a3849105ad) (w 0x150e2a183f08923 0x166a22fc45f03cd 0xc2c17e45f38156 0x27404a85988beb)) (q (w 0xdf415985488bef 0xaee15d842a8bf3 0x9b20a7c15b029d 0x12fc23583f1077e) (w 0xb5a1f8c4cf086e 0xbd418e4295852a 0xc6e17a831a8bf7 0x125a2bcc4370af1)))) (q (q (q (w 0x11e22fec27f055a 0x79e0f981e708c2 0x12741fe83c304e9 0x7ce20183b30816) (w 0x103a230c3e307fd 0x93420045ff87c6 0x180e1f983c48c03 0x10a2302c2e508f1)) (q (w 0x53a303c0e701d2 0x69a0a7c01f033e 0x11120cfc1a50b02 0x5141bf44458162) (w 0xbee18582fa8b03 0x18260e8824b04f5 0x182e12c824504ed 0x155225dc1cb0975))) (q (q (w 0x23c07c460d883a 0x5140d0460f81ea 0x184607280fe828b 0x1532309c30f07c9) (w 0x6fc1e4454d8536 0x185e04b80088c2b 0xcbc19582ad0541 0x5ee0bd857e8c33)) (q (w 0xcb230dc14b043d 0xa6e14d85870616 0x36230ec2990701 0x7ac10d461f8562) (w 0x17640a8813302ba 0x50409d857e82bb 0x50621a81948277 0x17620cac32305ad))))))) (q (q (q (q (q (q (w 0x173a2bfc15d003e 0x841c045cf8662 0xd44195401f803e 0x18861c7837e8043) (w 0xafa2c4c1390b11 0xabc15146238592 0x189615682a2855f 0x1392313c2df0a31)) (q (w 0x15940cd462985c2 0x18ae03385728acb 0xc722b3c13f0acd 0x44c26e462d8176) (w 0xb7c291462f822a 0x6ec09b46318a56 0x1042e346338382 0x14622e3c1a30342))) (q (q (w 0xa7a31ac4dd05c6 0xecc30a429f8ba2 0x161617085848c2b 0x18de28a82eb09b5) (w 0x139231cc36509f1 0xbf4010463b85be 0x137a010c27f0506 0x69226fc5850c76)) (q (w 0x16fa00ec01d0046 0x8e1fe83ff0566 0x6c41e0c3850781 0x16fe1c783c68b0b) (w 0xf2a31dc39b0795 0xacc1d0463d8386 0x3aa1fcc3f902d2 0xb2424b463f8092)))) (q (q (q (w 0x103a320c5af0546 0x862321c36704ca 0x8a42614645847a 0x134208dc11b083a) (w 0x10022a0c36f0a82 0xce427b4647847a 0xd1427844f7866e 0x7f404f81ea89e3)) (q (w 0x13dc278852c8c93 0x13bc19c852289e3 0x148e0fe821889ef 0x12d625a849b06e9) (w 0x6ee0dd825f04e9 0x7aa296c0430341 0x192e10f8219012e 0x692326c3b9081d))) (q (q (w 0xafc16a452d8a5a 0x74409b464f84fe 0x11e402f842a8ca3 0xbee19282fa8ca7) (w 0x1822192c11f0c15 0x104c2c246098246 0x14ee209853a8b0b 0x262118c4170461)) (q (w 0x10ec03440998696 0x60c23b4069884a 0x10ee1b78374884b 0x182e119825b04e9) (w 0x684296818702e9 0x19561198274830f 0x195e0f5800502a1 0xf22150c2a10659))))) (q (q (q (q (w 0x52c0114659830e 0x193e32782a28cb7 0x87a32ec04b05a9 0x11c2e3465f8cb6) (w 0xdfc2e883a0808f 0x171e0ad864a8743 0xd7214fc29f0701 0xae41d445d18572)) (q (w 0x198e1d983c88cc3 0xc2332c30f0655 0xd1c2e242b7856e 0x19a6061821a8ccf) (w 0xe82064c0250191 0x112c233466b8296 0xfb61c283ec88cf 0x38607180e10855))) (q (q (w 0x38e1f0831107fd 0x86a1abc2f506ad 0x10c32e466d818a 0x19760e983ca8087) (w 0xb421c9c3930795 0xff2337c5550906 0x17428746718786 0x66402b84db05aa)) (q (w 0x126421d851280bb 0x144a02ec05d08ae 0x17602e8509027e 0x29a0f4c1e90431) (w 0x1412069c20701a6 0x17a40f4405d80ba 0x4920f4c005026e 0xd5a060c21f0182)))) (q (q (q (w 0x144c287851106de 0x75c2d580c10982 0x1740f482fd0012 0xe3c1c1835f0352) (w 0xff41cc8367098e 0x16b40eb81cd01c6 0x9d413b840f07fe 0x344092405d88a2)) (q (w 0x7b406940c182ba 0xc00381370182 0xe641c7836700ba 0x103c07183fd07fe) (w 0x9d40eb81cd04ee 0x9d433884510b5a 0x3061c785d680bb 0x16b402e83e3026d))) (q (q (w 0x4da02ec275039a 0xa4c02e40d384be 0xff420683cc81c7 0x38c0e9805d0736) (w 0x38e1d9813680bb 0xf2202ec49d00b9 0x1760f9805d039a 0x13ac20a83450995)) (q (w 0x7a4122813683d3 0x45c26b41e98a2e 0x91408bc4f90232 0x46631c81e9026e) (w 0x3e4079803d00a9 0x154100813680ab 0x58c13881d70232 0xf141d983b10796)))))) (q (q (q (q (q (w 0x102c1e3411980ba 0xf120f6c26f03d3 0x4660f681190812 0x46608c81e904e9) (w 0x10c20f4c25b04ed 0x144c0578059027e 0x10420f6c4eb09b6 0xdfc28941418282)) (q (w 0x39c0b781390276 0x3fc0cb819901d2 0x15542088433086a 0x10540f780590226) (w 0x141428b84db026e 0x74c0eb81cd038e 0x46602e81190352 0x10c209dc3970c01))) (q (q (w 0x8ac26141d380ce 0x9be0e5827883e7 0x1812078c04d01e1 0x128c1d242718366) (w 0xe5e05b841e86af 0xe32181c30307bd 0xe361ba8379054e 0xf5a1cbc0b3072d)) (q (w 0x10a2181c3d30606 0x176a1d2c06300be 0xed61e483cb076a 0x185a1e3c04f0101) (w 0x186c10c852d003a 0xdbc1eb401d8296 0x14b40ba81a0879b 0x102e257826c82eb)))) (q (q (q (w 0xf8c1ce82b307fd 0x5a42db440d8bbe 0xda61b483ae88a3 0x170a22bc1b10991) (w 0x127c1c644af8766 0x7fc10c44c1885a 0x50c32544c783f2 0x16ae13781368a5b)) (q (w 0x7c412bc46704ad 0x16b60ea863a88cf 0xffa29ec0e50a79 0x194a124c3e30492) (w 0xbdc17f82c300c6 0x11241ac835b0c22 0x1044265848b0552 0xaa60728365099a))) (q (q (w 0xc7217fc3650a79 0x132c2cd848906a6 0x112430843538aaa 0x51e0a3864a86b3) (w 0x1842200c38f0801 0x73c1e3453d8866 0x122c161835a878f 0x3d2161c363099a)) (q (w 0xf841ff404f809e 0x13e132804e8917 0xd9a0eac1d50725 0x16de06d80d7056a) (w 0x145222bc41b08ad 0x4da2ebc50f05be 0x176e132826384c6 0x170a0c4c1890cc5))))) (q (q (q (q (w 0x42427d45c38762 0x165e1b285968bd3 0x13e20c2c185026d 0x4fc21d46018b2e) (w 0x4241ac848e8c0b 0x93c2b043598b2e 0x14541f68516891f 0x44c26c43ed8a26)) (q (w 0x19c28745618212 0x185e30884f88b2f 0x13b2329c1cd04e9 0xd4a338c115021e) (w 0x140a1a9c3390162 0x75c092467385fe 0x198a33ac27704ea 0x19de09b81cd839a))) (q (q (w 0xb7c27783450a51 0xd1428b44ef8a6e 0x19e611b84608a53 0x135a294c52909d5) (w 0x192a33dc113021e 0x121c18f44c7898e 0x2c418fc4cf0ae6 0x17ae13085ea8cfb)) (q (w 0x43c33fc62b0a1d 0xc7a341c0b10d03 0x1a0c0588339021e 0xcbc01386188673) (w 0xd2c1ce4027843e 0x171611e85c507fa 0x97413a818b01ed 0x1fc0c7827484bb)))) (q (q (q (w 0x974092418f8396 0xca41f9837c84bb 0x151c16583c88653 0x1b416b43f38922) (w 0x1a162fc832c8d07 0xcb225dc1210975 0xc60188167056a 0x59e080805909b5)) (q (w 0x1952040c04d0101 0x15640ed812504b2 0x155c0b341db826a 0x6c0c7813684b3) (w 0x1c04f8079065e 0x1a1200dc21b03d6 0x174c2a440798532 0x14c20c7c2990bf2))) (q (q (w 0xe407f42b58a66 0x104421984350336 0x572298c05f0aaa 0x10862ec857f0842) (w 0x19720a3c133028d 0x8541d0453382c2 0x152611c8146842b 0xa642e0830f0951)) (q (w 0x17e612f86528aff 0xdb41af83eb081d 0x110c22084bf0926 0x9d42f583c302ce) (w 0x9f408c83830cea 0x152402e85f90a2e 0xfae119867684fb 0x9f62a480ab04fa)))))))) (q (q (q (q (q (q (q (w 0x19d41e18367081d 0x4dc12d865503fa 0x4641c885f90436 0x9f62a4827d07d6) (w 0x96c32a81d702cd 0x75e055809703d6 0x64c2d885330431 0xa409580a28433)) (q (w 0xbb42428439087a 0xaac18480ef010e 0x86411180cf019a 0x15cc02c806303ae) (w 0xeec055862b0b36 0x1554219843f058e 0x103c1e181188053 0x28e12d865503fa))) (q (q (w 0x7ac002853302a1 0x28e10d821f0146 0x28c11982390ced 0x9f4265835f0052) (w 0xa6065810f0326 0x32c014805d0a51 0xb7c17f84fc8053 0x165c08040a38aa6)) (q (w 0x46617f84fe81df 0xcac19782ad06a1 0x75e11e84ee8257 0x122a10cc0ab0d01) (w 0x29a13ec2fd05f6 0x96c0ed82070bd6 0x6a406985d4814f 0x29c2b680570862)))) (q (q (q (w 0x9f42e08329068e 0x31430e8139042e 0x64c05585110532 0x63c28840a7828e) (w 0x8e410a40a7814e 0x32c10c80a7047a 0x29e0148339021e 0x110424980a306d9)) (q (w 0x28e26f80ef0bd6 0x27c324866705f9 0x158c0e5812481a7 0x26c04885d50bda) (w 0xff40f58137080e 0xcbc2ee837b0bbe 0x86c0a380d30656 0x32c3188125843e))) (q (q (w 0x76e05380290672 0x96c1dc830d081d 0x7ac01082fd026a 0x1932010c09f0c92) (w 0x1562103c13504b6 0x4dc00d809b04ba 0xc54188820703d6 0xcac09582830626)) (q (w 0x87c0a6821b028e 0x64c10d81db0042 0xa431880a70196 0xfe41be401b8672) (w 0x155c30b41db8646 0x137c25d807f00ae 0x6362078191031a 0xbf4186813704be))))) (q (q (q (q (w 0xedc2d1840e840f 0x97c10382f9050a 0x76c2e98613026e 0xe840a680310466) (w 0x6320edc239047a 0xcac09585830622 0xc409b825f03b6 0x8f411983a1029a)) (q (w 0x32c318801b0472 0x29c0148339021e 0xc609285108037 0xc403cc0790a21) (w 0x49411e8078824b 0xce406580a70036 0x74c27b401b8052 0xdec2ea84a90352))) (q (q (w 0x192c20380ab0272 0xffc1f183e10062 0x32c27783310c8e 0xc606581d7021e) (w 0x1e61ff857f0a21 0x1e4053c18f09e1 0x8f405340798662 0x32c00d803100f2)) (q (w 0x9a00dc0290672 0x28c055821b01a6 0x86c01080268063 0x9e018867f0156) (w 0x150c03383850a49 0x12ec15a86170aa6 0x1554265843309be 0x8cc11e8239026e)))) (q (q (q (w 0x9e31880270446 0x5442d8800503d5 0xffc1f1864b02c2 0x13bc11e80318c8e) (w 0x32c0c980270662 0x6c0148339021e 0x17141f181ea804f 0x101c2ea40798b62)) (q (w 0x4cc325802302b6 0x15ca03cc0c500f2 0x11e421580ad00c6 0x154c17383d50602) (w 0x133426585310962 0x5440ad85d504c2 0xb040f58587010a 0x17741ec83e30c92))) (q (q (w 0x87c0ef81390046 0xc428880790436 0x13e2011c193021e 0x14ec183847901c2) (w 0x19cc2a9811905ce 0x166c2b985eb00c6 0x1e626582c704b2 0x56c13a82610c71)) (q (w 0x87c010858702a2 0x132c03c80ab0436 0x32c01181930a22 0xc42944021821e) (w 0x64c06580210662 0x160c33283e48043 0xc609080f28047 0x19cc2a985790231)))))) (q (q (q (q (q (w 0x98401840798996 0x37c05080790063 0x10fc2cd80cd04b2 0x43c265835f0aaa) (w 0x24407b863880f3 0x140c8858d0136 0xd7c2078421026e 0x1e405580230526)) (q (w 0x64c08785110996 0x8f411c82330446 0x8411e85290042 0xce4065801b004e) (w 0xc9c2c7401b8052 0xc7c26f4021804a 0x9605e85908047 0x9e2d886570c95))) (q (q (w 0x165400dc01b09d5 0x96c328402984c2 0x158413b827b0afa 0xaa427c40798206) (w 0x8ec01480790052 0xcdc2bd401b8036 0x1e60b582b68053 0xf02048c41b0aa1)) (q (w 0x105c0f940a18826 0x29e0e783b48147 0x1362056c1090551 0x132c2a982eb06ca) (w 0x34e11981e88197 0x1442070c3ad025d 0x422f4109866e 0x8e05880228003)))) (q (q (q (w 0x466270867d09ad 0x14b2092c16102e9 0x164308412b8266 0x4aa097c4f909b6) (w 0x6c282414d8472 0x58626285b08037 0x13c4175811909bd 0x14ac01184f48233)) (q (w 0x8e08184f10232 0x8c12d81c504e9 0x6c0dd812b026e 0x32c01485168047) (w 0x40c0118123023e 0x145c2bc85128047 0x88c11d84f10a2a 0x42428b40238046))) (q (q (w 0x32e0a681368053 0x8c084c45b01a6 0xf6c23b40238036 0x150c1f7838b07ba) (w 0x4dc0bb81bb0446 0x46626582c705ce 0x139c09083650a05 0x47e08184cb05d6)) (q (w 0x46430581c50c6d 0x6c081811f029a 0x42600d81090a2a 0xbbc09c84b507ad) (w 0x19a4195821f03be 0xdbc1c280c30476 0x14d208cc51309d6 0x46208fc2870272))))) (q (q (q (q (w 0x8c0848331068a 0xf5c2c483788233 0xcac19682ef050e 0x46608c851682d7) (w 0x87c14381390a81 0x14dc061823b065a 0x42408c83310a5e 0x4e421d40238046)) (q (w 0x46609c819e8213 0x18540bac60b0195 0x8e011801b038e 0x19aa0c6c25f04dd) (w 0x536011801b029a 0x71c3058663026d 0x8c0a685490036 0x5361b7816a8047))) (q (q (w 0x64616a804b0345 0x20c03f804d024d 0x5460af8150824f 0x57e038864f05ad) (w 0x17620a6c0c30299 0x2020e9c221013e 0x8b4212408180d6 0x2442c282e5045e)) (q (w 0x10dc22b846b095a 0x75e1b3804e8123 0x3ca0edc0230a19 0xb41b3804f04c6) (w 0xf6c29d404f8056 0x2461738091067a 0x35e052811d01ad 0x76c28980910a09)))) (q (q (q (w 0x1442048c1db022a 0x3ce19883370656 0x1fe2d2815100fd 0x282048c0910a29) (w 0x6cc21684c90306 0x8bc116830708f2 0x10dc25685790a76 0xb9417385130143)) (q (w 0x30c294411d8996 0x14d409c85d882a3 0x54419682870a26 0x47419883370a22) (w 0x14342678499000e 0xb9c050411d8046 0x14d2050c4cb05ca 0x1c416b82870232))) (q (q (w 0xb7c175851909ba 0x74a08cc4cf0932 0x314079832d023e 0xcc419b85110012) (w 0x133c24c81190142 0x47404880230a26 0x46608a85e88143 0x7e40fd810301e2)) (q (w 0xcdc2fd40f183d6 0x88c078855b023b 0x18bc28883370af2 0x15e208fc5550912) (w 0x4e411183770b9e 0xe1407885d90436 0x4da0c1c4cf0932 0xcb40d9c34d03ae))))))) (q (q (q (q (q (q (w 0x4e40a18377050e 0x30c08c862f0206 0xdac2bc41d78ce2 0x47c061818283b7) (w 0x147208fc62f0ce2 0x2408f8183822a 0x88c02780d6823f 0x29428883370af2)) (q (w 0x940eb821e83d3 0x3ca012c671017a 0x8d42bc81d703a6 0x12640f480250446) (w 0x4643178385099e 0x8c0818671017a 0x244011811f0306 0x2ac08e40258142))) (q (q (w 0x24628885550912 0x7e40fd85b701f1 0x1c081821b03d6 0x88c04881190ce2) (w 0x24628883370af2 0xbbc08a85d10a31 0xddc143832f05b2 0x30c111821f0272)) (q (w 0x126404881db0ce2 0xe142aa84cf091a 0x12401e80410306 0x15142bc403d81be) (w 0x25404e80f30306 0x9401e80090136 0x9628a80a10046 0x145a01ec09b0b19)))) (q (q (q (w 0xc2c1504025804a 0x11c2024c2fd0502 0xc6c05c80b50512 0x53427640918bf6) (w 0xbd41e640a18a3a 0x47e2a0851c81f3 0x53608f84750815 0x1c2fd80ab02b9)) (q (w 0x144419b85550912 0x143411884ea8307 0x11ac26784bf0186 0x8c0ae81d7886e) (w 0x5720edc007004a 0x1c0c181db02a2 0x126024861882bb 0xd842aa84890121))) (q (q (w 0x144c01984cb06c6 0x13fa0c1c511066e 0x7ac0fd80f70a82 0x9b412982230436) (w 0xa1c0d4811f0992 0xb5416b81a3007e 0x176403980430272 0xd7c1b281d70092)) (q (w 0x11ac0c180070996 0x6a40c8403f886e 0x12641bb83e904da 0x1cc21b846b099e) (w 0x176414381390a26 0x54419680a10092 0x12cc01f8331068a 0x60c00384cf0932))))) (q (q (q (q (w 0xfe0ae8023004a 0x79a021c47b0509 0xc6c1eb85e1054a 0x12cc2aa848905ea) (w 0x24042836f099e 0xb2c1cf40858a26 0x28624b82d304fe 0x132c1b083630109)) (q (w 0x144419b80858412 0xd3402140f7807e 0x5ac11884eb0692 0x11ac25e84990966) (w 0x144c1b78437099e 0x8c00480c50a1a 0x10e01f80f7004a 0x4e423482230299))) (q (q (w 0x27c0e982870cda 0x10c19880f3065a 0x8c07b8009018a 0x12201fc025007e) (w 0xae429240438a96 0xb5417a809106ba 0x18fc06f851106c2 0xfc07580410066)) (q (w 0xb1c2aa848d0912 0x75c02440918996 0x10431f802505aa 0x244011803f01d6) (w 0x37c2f980428083 0x10407583370a22 0xa2c28c4041807e 0x1c04240918a3a)))) (q (q (q (w 0x10404a809d01e6 0x47a042c511007e 0x88c09c84690816 0x11ac143866d0442) (w 0x8c04d8025086e 0x2740428095065e 0x15201fc03f0082 0x45428d40418252)) (q (w 0x21608a809080ab 0xa8a048c33700a9 0x1b4050807d0562 0x18bc08c804d010a) (w 0xcdc01f80250206 0x27e00480230a22 0x28415182ad0c3d 0x2f40528337010a))) (q (q (w 0x27c338811900aa 0xfc08180250046 0x8d4078821c80ab 0x1f403f802b026e) (w 0x124026806d078e 0x46431781030012 0x6ca015c6710186 0x35c06c8235047e)) (q (w 0x12605280c3009e 0x18bc08c80550056 0x40c01280230ce2 0x23c06c402b807e) (w 0x2415182ad0562 0x214055854b0142 0x40c288811d066e 0x13626784870ce2)))))) (q (q (q (q (q (w 0x19c406180430011 0x19c402680c3007a 0xfc01280230056 0xf61b786608057) (w 0x72408c81030101 0x212021c0230c5e 0x124288809102be 0x19c4004862f0206)) (q (w 0xfc01580430232 0x22021c023004a 0x1c40414047808e 0x19b4195861901aa) (w 0xb415140498392 0x21403882d70106 0x72433881030a22 0x27407980490c5e))) (q (q (w 0x724023809b012a 0x8c02186710c5e 0x94015803f0206 0x52403a819e8057) (w 0xa6c17e8586805b 0x11440a3403f800a 0xb2c0a783c88087 0x151c30e856d0922)) (q (w 0x151c1648490808f 0x13600182be8093 0x18ea027c38f0b75 0x3041c7837f02b6) (w 0x13ec08284ec80ab 0x1f608684e880eb 0x19a203fc13f0ac9 0x41c03e40818486)))) (q (q (q (w 0x454286407580ea 0x20e29e855480fb 0x1112042c1ed0a11 0x42c26e408f8216) (w 0x16bc00186228123 0x16c08040958c82 0xcfc1a184788137 0x8dc29183fe813f)) (q (w 0xc2404384708143 0x540aa817a810f 0x6640cb80890072 0x112421a810101fe) (w 0xf842de401583ea 0x9b400a826a8113 0x52c1c0401588da 0x356244831a814b))) (q (q (w 0xb3206bc2f506b9 0x157206fc2bd080a 0x164c1e583b10732 0x25420740f18792) (w 0xe641c783c307ea 0x1342f1409581e2 0x13624b85dd0c4a 0x29a079c2b905a1)) (q (w 0x29e1d9864307c2 0x16d407bc4af026d 0xfea082c5bd07c6 0x38a083c3c50806) (w 0x4da071c1070736 0x130a086c1070736 0x46623182230c5e 0x37e1f080df0509))))) (q (q (q (q (w 0xffa08ec05901fd 0x73c0d480df0232 0x43400483c90316 0x37e083839901c6) (w 0x12641b982870ae1 0x37c28e836f099e 0x73c083838308c6 0x38c1e4810d037e)) (q (w 0x11cc2f7809481bf 0x4661e485a50c96 0x40c08fc4c30a19 0x2fc195809301b2) (w 0xe6c1118251012a 0x2fe23183c90352 0x158c06e81170109 0x216195809d0126))) (q (q (w 0x27628985670a11 0x214055862f02cd 0xf8414282d7055e 0xe6c01780bf07fe) (w 0x15c2aa84330732 0x37c08c8505013a 0x62408381cf037e 0x38c1e481a9021a)) (q (w 0x1794271408588c6 0x27402b82d7050e 0x118c28284cf0932 0x73c0d481070706) (w 0x38c08683c9037e 0x62404a8160813b 0x7ac1e48539037e 0x4340428005013a)))) (q (q (q (w 0x15ca002c10701c6 0x104097408580ae 0x1b603680418cf6 0x10cc03681270081) (w 0x141417c80090aaa 0x102432c80f1062e 0x7fc100813508c6 0xe641d882850786)) (q (w 0xffc11b839b02a6 0x14124807907c6 0x118c08f4041820e 0x103c0d4836700ea) (w 0x25429c80410792 0xffc0ff82230492 0x41c1cc800507c6 0x42c2b94005820a))) (q (q (w 0x1b624483208083 0x104203ac1b10985 0xe9c268407989aa 0x27625184d0812b) (w 0xe3203ac41b00e9 0xae404a40bf8416 0x3662ab80fe812b 0x37e199833508f1)) (q (w 0x130a071c57d08c5 0x7c22c40f18352 0x41623184cc803f 0x143204ec09d0751) (w 0xb42083c5170456 0x6fc09b410d80ce 0xffc18782fc822f 0x105428b41198bea))))))))) (q (q (q (q (q (q (q (q (w 0x7f40dd8136823f 0x87c10d865f0286 0x6ea093c023047a 0x149a097c023047a) (w 0x81432a8135838a 0x8f40a1865b026e 0x9d2097c12f0046 0x8f40978135098e)) (q (w 0x101c32d412f8046 0x8c11e8275098e 0xe0430e80c8826b 0x177c06882b3073a) (w 0x192c04b85ed0142 0x8c11e8645098e 0x196c1f18632812f 0x704011823d012e))) (q (q (w 0x6c093812f026a 0x97c0e585d4812f 0x34620c85148193 0x47c0114097812e) (w 0x25c093c05d0047 0x4be1cd863c812f 0x9ca037c06f0529 0x4d609181d10496)) (q (w 0xd4a015c4150055 0x10741f84143821e 0xae1f3802a828f 0x2b20a4c2370819) (w 0x6ec01340ad882a 0x8c11e85c6804f 0x34c09b814d8266 0x86010838081a7)))) (q (q (q (w 0x34e13d80e301a5 0x25a071c1c502e9 0x38c282405b80b6 0x16c27280c900ce) (w 0x32a02dc023012e 0x326011823d0376 0x106402d8359012d 0x8c11e80d280b7)) (q (w 0x140409086288197 0x16c04b80cb0832 0x1184010814880b7 0x87c04b82cf0266) (w 0x4da010c023047a 0x8f40a68149004e 0x8409b40278046 0x6a010c1bb0296))) (q (q (w 0x25e30580c900b6 0x534011823d0041 0x16c00d8097004e 0x48c017401b824e) (w 0x512010c0dd01b6 0x6e2011c58102ca 0x41c284402785c2 0x16e02b855e805f)) (q (w 0x103a04bc1c3022d 0xdca064c3b10c06 0x5541ba40198032 0xdbc28940cb82b2) (w 0x21e155808681a7 0x36e0d780590029 0x1042016c0030059 0x31c01f40db81b6))))) (q (q (q (q (w 0x37609981dc818f 0x38e1bf81690741 0x27c26583610b41 0x2341ae409f85b6) (w 0x155424680e70b36 0x41e0988124811b 0x11ea08bc1f70ad1 0x42c080412184fe)) (q (w 0x52c1e480e2824b 0x49e00d8507003a 0x29414380f30a31 0x492079c01b0a0e) (w 0x187426e851b0162 0x112424080f300e2 0x90c276841109a2 0x15c0a58463024e))) (q (q (w 0x61c00d8507003a 0x6c283814b033a 0x49600d862681e7 0x146c2d383310141) (w 0xf9c28581250c3a 0xa1c1b884630412 0x6c283814b014a 0x42c04d40a18156)) (q (w 0x1044061844909da 0x137416a8519053e 0x2ac05083a10392 0xc003804b0bb2) (w 0x3cc0d2819f030a 0x141c0a584630086 0x1c404840438036 0x30c33d404b8ae6)))) (q (q (q (w 0x1cc28c829f0b3a 0x2ac00f845908c6 0x8c1d081c909ba 0x141c0a580430342) (w 0xcec04740918036 0x31405e851b09da 0x72426e80910012 0x29414385210742)) (q (w 0x7c011814b0342 0x141c021845900ae 0x12c276408f8036 0x118c06280bd053e) (w 0x2ac02b814b0036 0x1cc03586348097 0xf9c285804b0012 0x7c1b88209011e))) (q (q (w 0x6c283804308b2 0x146c05880408013 0x13b417185190c3a 0x147c07184dd0486) (w 0x7dc09b8097037a 0x15c004861b0ad2 0x10c22c81a10046 0x6c283814b08c6)) (q (w 0x78c17983d68013 0x1294253841f08a6 0x55c1de83af06d2 0xa9c01b80130302) (w 0x10d421d819b0282 0x12c4268849b0822 0xdbc04e82c5099a 0xd841b1856a803f)))))) (q (q (q (q (q (w 0x47c02e80d08047 0x1924195404188c6 0x12e20383fc8087 0x36202ec0410109) (w 0x172a035c04100ce 0x1041b64073838a 0x23e0208268810b 0x132a048c0410ae5)) (q (w 0x10423740978082 0x2f602085a88143 0x1042062c041086d 0x10426740d18082) (w 0x38e02084cc81b3 0x1342079c0410aa9 0x1042cd410b8082 0x4960208540823f))) (q (q (w 0x19ba093c0410bc1 0x1042b341418082 0x536020862a828b 0x50a0a7c0410585) (w 0x1041f641438082 0x54e020854282a3 0x1fa012c0410049 0x10429f407f8082)) (q (w 0x56020801482ab 0x20a0acc0410985 0x10404e40838082 0x2560208094813b) (w 0x3c203cc04100f1 0x10406d40f18082 0x27e020809e81b7 0x7a046c0410119)))) (q (q (q (w 0xd3c021401f8082 0x90c22380810186 0x42c1b783568083 0x20604a850e8087) (w 0x3d204ac1250a25 0x10ea061c60f01d6 0x59408340eb870a 0x41e099814881eb)) (q (w 0xc6c085c48901e5 0x14441988381050e 0xacc07a839c8293 0xbd4069812681eb) (w 0x1814284415b87b2 0x36424c815d8a26 0xe7428281330c96 0xff41c182b301ea))) (q (q (w 0x3d6288814902b6 0x122417a862d0a11 0x4ce288833101e6 0xf5c1b780b109e5) (w 0xc74055822103be 0x12cc099824305ea 0xcc407980d90912 0x3d41fc837f0a22)) (q (w 0x3d617382708163 0x1452099c3b70c85 0x103c0c3850500ea 0x25c0d4825306be) (w 0x88c198815900f2 0xd3c133867107ee 0x4cc09b41498162 0x25c12682470c72))))) (q (q (q (q (w 0xd2c198850d050a 0x2c40a483f7068e 0x19ec0c6849c8267 0xd3c09981030ce2) (w 0x134c02541338162 0x40c338827704f6 0x25a025c34f0696 0x41c32541498c72)) (q (w 0x46c1df801882b7 0x143428482df05ce 0x145428980d309d6 0x25c16380d90932) (w 0xc64198809706c2 0x56c058804b069e 0x17ac26d40198266 0xcc428a814905d6))) (q (q (w 0x2c4099804b0032 0x6430e85d68033 0x42c2fd40198162 0x3fc01b80d68097) (w 0xa94011841f01d2 0x12c05a80b9012e 0xde079848d0866 0x18ba029c0530151)) (q (w 0x15bc1d983c9039e 0x6fc06040a98206 0x1432058c1310b7e 0x198c0d485170146) (w 0x2e607883c8816b 0x2d60e680a90169 0x12dc24f80bf0605 0x894113844b085a)))) (q (q (q (w 0x126425980b9017f 0x143428980d301b2 0xeec05a83e70162 0x2a41d981770412) (w 0x6b426040a9839a 0x4dc19284ea8163 0x98413c827702c6 0x136a05ac10f0206)) (q (w 0x2d608980b50976 0x4da05cc2f50521 0x6fc20085bd0406 0x8ac04740d78386) (w 0x1b603680f2811f 0x143202ec05d05ad 0x13aa03ac51500ea 0x21c06740f1821e))) (q (q (w 0x112043c2c7019a 0x562066c5f10bba 0x3a407f410b8222 0x6dc085406180c2) (w 0xa6405e85108217 0xe41cb40bd850e 0x4c23f411180d6 0x1b419a803501ce)) (q (w 0xbd40258091023e 0x2dc0658210806b 0xe8c0be8455084e 0xdbc1e78355013a) (w 0x126421780e30942 0x1b607380e901b2 0x8a039c12300e5 0x10cc16e8061072e))))))) (q (q (q (q (q (q (w 0x63a065c0f3012e 0x1982071c045069e 0x1662089c2b90b92 0x136a08dc0450bea) (w 0x14140798433023a 0x4261c18108823b 0x196206bc0d70b25 0x1442091c14b0392)) (q (w 0x3a404341318ada 0x3f42af8085001a 0x10fc2198495019e 0x10a006c0af021e) (w 0x45c30d401f803e 0xbdc15d8478810b 0x5540a7835b001e 0x12340728083023e))) (q (q (w 0xcf404b400f81e6 0xcf42b540838ad6 0x10cc03083970196 0x54068408781e6) (w 0x396211847c819f 0x3c408181350b55 0x182409b40fd84be 0x96c07ec0f101fa)) (q (w 0x3c407e824504ee 0x2d42b040f18206 0x15d40a940b581e2 0x3f605a807c81e3) (w 0x6940d381630309 0x43e03885048207 0xcba067c1b1019d 0x47a08bc32d032a)))) (q (q (q (w 0x4c092413381ce 0xec04e40118022 0xdc06a40138072 0x113401140378c1a) (w 0x122418d82a50172 0x141201cc0f3012e 0xbd41e8403b825e 0x1a617580688173)) (q (w 0xd40a784ab01bd 0x4241e540398072 0x142405d803481ab 0x40c30d40df8a22) (w 0x136a042c14b010a 0x212084c2e10246 0x47c07f80ab00ae 0x11c2091c0f30866))) (q (q (w 0x3c4048833d00ca 0x56416e81a9010e 0x142416d802f0a2e 0x10cc030850d01ce) (w 0xb74043412f81e6 0x21e16d85170a12 0x1f4084812f023e 0x5c400b81408213)) (q (w 0x4dc04082b903de 0xf241c983ab0766 0x540d481ad059e 0x1ac077850d01ce) (w 0x19c0798433059e 0x1f406881090a0a 0xc6a00bc50f002b 0x144407984890052))))) (q (q (q (q (w 0x52c052861d050e 0x14403d80c280cf 0xfcc02482d70d06 0xda024c2990922) (w 0x124014c5110052 0x36c27c84db0bb6 0x167c2868517015a 0x5e00b80670a0a)) (q (w 0x143c1b8804701bd 0x4c200ac015002e 0x45400a401780ae 0xde2eb80158a1a) (w 0xdc40488035002d 0x1c40424017859e 0x2ac07d80cf0a0a 0x5e17584db002e))) (q (q (w 0x17c2b680390a21 0x48c07f850500ae 0xdc40798433002e 0x192a00bc515059e) (w 0x88c0a5801d01ba 0x136c06d810b0a0a 0x5400b401d8a2a 0x5428a4017806e)) (q (w 0x145c0178146802b 0x37c0228331008f 0x5c01b82cf06e2 0x562868115002a) (w 0x143a00bc0b70201 0x107c25240378c02 0xac089808d0016 0x34c16d82b900c2)))) (q (q (q (w 0x10cc28785170a12 0x5408284a101e6 0x123401b400b8776 0x5e4233403781e6) (w 0x23c01e81b50142 0x144c06980870146 0x8242878517005e 0x36424c80c508d6)) (q (w 0x3b400a81050942 0x7c41e94037806e 0x2a01ec25707ba 0x48415f400b806e) (w 0x136c2a6806f0b5e 0xc016850501b6 0x13e2001c5170056 0xf2007c639001e))) (q (q (w 0xcf41a0800f01da 0x23c0d4817f01e2 0x142401780a3036a 0x34c289800b0006) (w 0x126428b80d108da 0xe00a80d90966 0x54419e83dd01e9 0x142401780470146)) (q (w 0x3e00185d68017 0xc01280c70051 0x1452007c00f002a 0x31425e85170016) (w 0x143400a8003001e 0x764200400381fa 0x224142400b81ae 0xc1ca85c30bba)))))) (q (q (q (q (q (w 0x13c0058592801f 0x2e001800f095e 0x4dc0e485df0181 0xe3c257859303aa) (w 0x40a005c0030016 0x175a007c6790296 0x19400b400b8016 0x5cc146810c802b)) (q (w 0x5f4252844f083e 0xb6c03083a30226 0x10cc241809d0942 0x3cc15c8105011a) (w 0xeec289850f01a6 0x4aa005c5d70016 0x1cc27540178482 0x141421584db013e))) (q (q (w 0x1840a681330136 0x462012c0f30866 0xcac14e80210126 0xcc414b824f0276) (w 0x2bc065851109d6 0x5401280ab0176 0x8607984330a1e 0x4cc20f80230105)) (q (w 0xb6c00a8061010e 0x8428b850f05ba 0x5600d80f30866 0x54010c01b0a11) (w 0xd841748470802b 0x2cc03884db01d2 0x3fc04b82c7016e 0x15b402b80f30866)))) (q (q (q (w 0x2ec28880450662 0xc403b4023802a 0x185c04b835f0046 0x1c2fb80930866) (w 0xcc408d803f01e6 0x15b402b80450b32 0x5405580bb0a22 0x144419b804a800f)) (q (w 0x24402b85170ada 0x13aa003c007002a 0x2bc2888045069e 0x15b406f40238176) (w 0x6c011809100ae 0x1c00a82cf06e2 0x10a003c0fd0042 0xa1c08b40158aee))) (q (q (w 0x10ec153828e8043 0x272011c513012a 0x1b41aa812d08aa 0x8c10683d307ae) (w 0x108c23e85d7059e 0x144c05d80b70166 0x36425984990a12 0x1a2011c0d30026)) (q (w 0x442eb82cf0266 0x34c00980230122 0x1454003801b0a26 0x8404a40238326) (w 0x10c21480e08043 0x18cc0b6803303de 0x4f40d281a7033e 0x144c2eb80210272))))) (q (q (q (q (w 0x2cc05b80ab0a2a 0x14242d98511023e 0x10cc01180ff00ae 0x86003801b01e6) (w 0x2dc05980e5051d 0x7840b840238176 0x244109806303ca 0x13aa012c0d9085e)) (q (w 0x2ec0578511091e 0xe1c28b801f004a 0x57404a80eb0706 0x142409f80d90932) (w 0x141400385130036 0x7e05a85150042 0x173401180130239 0xe0c0c980d3059e))) (q (q (w 0x142409f8095054e 0x36424c815d0a26 0x9a009c0070036 0x5bc088815708ba) (w 0x143c2cb807f028a 0x144c133815d0026 0x7c1dd80d90932 0x4e00d8509000e)) (q (w 0x14140e380d50cb1 0x36424c85130026 0x136a009c007003e 0x57402c83830b9a) (w 0x10ea00dc0070036 0x68c09c816d002a 0x6c28281c7034a 0x144c009809100ae)))) (q (q (q (w 0x7c00380d90932 0x52c282400781fa 0x5632d85048027 0x141200dc19300a9) (w 0x5c282401f8206 0x3e0078504802f 0x2a001c0070005 0x179c1424021800e)) (q (w 0x2e2011c0990bba 0x82012c0d90966 0x32013c00700fa 0xcc41a784eb0452) (w 0x562006c0070a1a 0x82c0f082f101ea 0xf6409283d3024e 0x34254858b050e))) (q (q (w 0x3cc01180990506 0x34c28980d90966 0x3628a80070a1a 0x4430384b907bd) (w 0x16cc0f0862d060a 0x3e417a80250712 0x344224800d0a22 0x36425980f30912)) (q (w 0xc069851307ce 0x1432006c0fd004e 0x16c2754011800e 0x3401080e30ada) (w 0xd2012c0d10892 0xdc401080bb059e 0x3f40128511001a 0x103c1d8804c801b)))))))) (q (q (q (q (w 0xec09b85db07c6 0x14198809706be 0x3400180a9000e 0x78412b40258042) (w 0x2f405d805c804f 0x1406683310a22 0x1c001800d0016 0xcc40a4400b804a)) (q (w 0x340038021000a 0x9a005c0030016 0x564107817f035a 0x96068846500f2) (w 0x9e0b781ab0a9d 0x56401282550161 0xeec06980bf00f2 0x126409f83e7001a))) (q (q (w 0x10d401380d90966 0x1434289800301a2 0x824005801b000e 0x2e07e8003001a) (w 0x7c325400d8a12 0xb5c14380950272 0x9941b380528037 0x15c08786170252)) (q (w 0x8c02082830036 0x5c09b80070132 0x6e001800d020e 0xf6412180150c95) (w 0xbd40a183d109d6 0x41c069801b0a22 0x12cc0688449001a 0x7200ac00301b2)))) (q (q (q (w 0x192c007810f000e 0x4c00180190cf2 0x3f400a800d0012 0x176c1b380c88013) (w 0xcc400b8149009a 0xc00380050bfa 0xa007c009001a 0x3c00980090c42)) (q (w 0xc0a004c0fd001a 0x17c1d280010972 0x22c1eb400180c6 0x7d4000813305ee) (w 0x41422b80cf0962 0x1c28a80d300ea 0x2400183e70016 0x3ec01a40018022))) (q (q (w 0x17c2b685110072 0xb3c28a80cf00ae 0x4008800906e2 0x17fc09b400181fa) (w 0x13405385db0762 0x136c2d685fd0292 0x143404b80db06be 0x1c00283310012)) (w 0x3da002c0030002 0x341c785df0b72 0x3f40018001000a 0xfd0042))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2380077 : (runProg 5 (evenMask 217) (s2380077,get4 s2380077 0) p2380077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h29 h31 h40 h55 h59 h61 h62 h79 h95 h112 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u45 := (R (R (R Z4055 u29 29) u93 93) u109 109)
  have u48 := (R (R (R Z4056 u29 29) u93 93) u112 112)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u53 := (R (R (R Z4060 u29 29) u93 93) u117 117)
  have u57 := (R (R (R Z4062 u29 29) u93 93) u121 121)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2380077 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1328 82),(R (R Z3122 u123 123) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z403 u104 104),(R u98 Z1736 98),Z3684,(R Z403 u104 104)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z2122 34),Z3957,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u18 Z1089 18),(R (R (R Z2646 u113 113) u119 119) u123 123),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),Z3318,(R u65 Z127 65)⟩,⟨Z459,(R Z1795 u97 97),Z3803,Z459⟩,⟨Z817,(R (R Z2196 u47 47) u59 59),Z4077,Z817⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2699 u114 114),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1429,Z3460,(R u65 Z231 65)⟩,⟨Z546,Z1905,Z3861,Z546⟩,⟨Z936,(R u48 Z2240 48),Z936,Z936⟩,⟨Z1213,(R Z2881 u55 55),Z1213,Z1213⟩⟩,⟨⟨(R u15 Z315 15),(R u126 Z1542 126),Z3561,(R u15 Z315 15)⟩,⟨(R u15 Z619 15),(R u48 (R u40 Z2020 40) 48),Z3907,(R u15 Z619 15)⟩,⟨(R u82 Z1000 82),(R u48 (R u45 Z2330 45) 48),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u57 Z1239 57),(R u126 Z3003 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1341,(R u126 (R u125 Z3211 125) 126),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z417 1),Z1754,Z3722,(R u1 Z417 1)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u34 Z2135 34),(R (R Z4034 u29 29) u93 93),(R u48 (R u15 Z781 15) 48)⟩,⟨(R u82 Z1113 82),Z2656,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R Z164 u2 2),Z1400,Z3325,(R Z164 u2 2)⟩,⟨(R Z509 u66 66),(R u40 (R u34 Z1810 34) 40),Z3817,(R Z509 u66 66)⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z2217 u111 111) u123 123),Z4112,(R (R Z828 u79 79) u112 112)⟩,⟨Z1182,(R (R (R u53 Z2726 53) u55 55) u61 61),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z238 65),Z1436,Z3467,(R u65 Z238 65)⟩,⟨(R Z560 u79 79),(R u98 Z1936 98),Z3880,(R Z560 u79 79)⟩,⟨Z960,Z2253,Z960,Z960⟩,⟨Z1218,(R (R (R Z2909 u104 104) u119 119) u128 128),Z1218,Z1218⟩⟩,⟨⟨Z323,(R Z1629 u31 31),Z3613,Z323⟩,⟨(R u45 (R u15 Z633 15) 45),(R u48 (R u40 Z2029 40) 48),Z3918,(R u45 (R u15 Z633 15) 45)⟩,⟨(R u82 Z1011 82),(R u126 Z2375 126),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1264,Z3091,Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1364 u31 31) u59 59),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u1 Z100 1)⟩,⟨(R u65 Z440 65),(R Z1769 u33 33),Z3756,(R u65 Z440 65)⟩,⟨(R u15 Z785 15),(R u98 Z2154 98),(R (R Z4054 u29 29) u93 93),(R u15 Z785 15)⟩,⟨(R u82 Z1121 82),Z2679,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1413,Z3335,(R Z191 u66 66)⟩,⟨(R u15 Z519 15),(R u98 Z1829 98),Z3835,(R u15 Z519 15)⟩,⟨(R u82 Z906 82),Z2223,Z4163,(R u82 Z906 82)⟩,⟨Z1191,(R u126 Z2793 126),Z1191,Z1191⟩⟩,⟨⟨Z288,Z1441,Z3496,Z288⟩,⟨Z598,(R (R Z1984 u47 47) u55 55),Z3884,Z598⟩,⟨(R Z966 u81 81),(R Z2275 u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1225,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1225,Z1225⟩⟩,⟨⟨Z336,Z1649,Z3632,Z336⟩,⟨Z718,(R u57 (R u45 Z2070 45) 57),Z3929,Z718⟩,⟨(R u53 Z1039 53),Z2594,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u18 Z1293 18),(R Z3096 u59 59),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1389 u95 95) u123 123),(R u63 (R u48 Z3272 48) 63),(R u1 Z104 1)⟩,⟨(R u65 Z447 65),Z1789,Z3787,(R u65 Z447 65)⟩,⟨(R u48 Z792 48),Z2170,Z4067,(R u48 Z792 48)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2690,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1425,Z3353,(R u1 Z211 1)⟩,⟨(R u15 Z530 15),(R u53 (R u45 Z1866 45) 53),Z3848,(R u15 Z530 15)⟩,⟨Z917,(R u48 Z2230 48),Z917,Z917⟩,⟨Z1208,(R (R Z2802 u114 114) u117 117),Z1208,Z1208⟩⟩,⟨⟨(R u15 Z308 15),Z1538,Z3540,(R u15 Z308 15)⟩,⟨Z613,(R (R Z2010 u111 111) u119 119),Z3896,Z613⟩,⟨(R u18 Z985 18),(R (R (R u45 Z2299 45) u47 47) u61 61),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1229,Z2965,Z1229,Z1229⟩⟩,⟨⟨(R Z352 u79 79),(R (R Z1656 u95 95) u128 128),Z3641,(R Z352 u79 79)⟩,⟨Z723,Z2094,(R (R Z3945 u29 29) u93 93),Z723⟩,⟨(R u18 Z1077 18),(R (R Z2620 u55 55) u59 59),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u82 Z1319 82),Z3117,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1329 82),(R u126 (R u125 Z3208 125) 126),(R u65 Z24 65)⟩,⟨(R Z404 u104 104),(R u98 Z1739 98),Z3686,(R Z404 u104 104)⟩,⟨Z777,(R u34 Z2125 34),Z3959,Z777⟩,⟨(R u18 Z1094 18),Z2647,(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1394,Z3319,(R u65 Z128 65)⟩,⟨(R Z484 u2 2),(R Z1796 u97 97),Z3806,(R Z484 u2 2)⟩,⟨Z820,Z2198,Z4103,Z820⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1430,Z3463,(R u65 Z232 65)⟩,⟨Z548,(R u40 (R u34 Z1906 34) 40),Z3866,Z548⟩,⟨Z948,(R u48 Z2241 48),Z948,Z948⟩,⟨Z1215,Z2898,Z1215,Z1215⟩⟩,⟨⟨(R u15 Z317 15),(R u126 Z1545 126),Z3575,(R u15 Z317 15)⟩,⟨(R u15 Z620 15),(R u40 Z2021 40),Z3912,(R u15 Z620 15)⟩,⟨(R u82 Z1007 82),(R u48 (R u45 Z2331 45) 48),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u57 Z1245 57),(R u126 Z3004 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z88,Z1343,(R u126 (R u125 Z3212 125) 126),Z88⟩,⟨(R u1 Z420 1),Z1763,Z3735,(R u1 Z420 1)⟩,⟨(R u15 Z782 15),(R u98 Z2145 98),Z4035,(R u15 Z782 15)⟩,⟨(R u82 Z1114 82),Z2665,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨Z184,Z1401,Z3327,Z184⟩,⟨Z512,(R u40 (R u34 Z1812 34) 40),Z3823,Z512⟩,⟨(R u18 Z891 18),(R (R Z2219 u111 111) u123 123),Z4120,(R u18 Z891 18)⟩,⟨Z1184,Z2753,Z1184,Z1184⟩⟩,⟨⟨(R u65 Z239 65),Z1437,Z3488,(R u65 Z239 65)⟩,⟨Z565,(R u98 Z1937 98),Z3881,Z565⟩,⟨Z961,Z2257,Z961,Z961⟩,⟨Z1222,(R (R (R Z2910 u104 104) u119 119) u128 128),Z1222,Z1222⟩⟩,⟨⟨Z329,(R Z1630 u31 31),Z3614,Z329⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u48 (R u40 Z2031 40) 48),(R (R Z3924 u29 29) u93 93),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z1012 82),(R u48 (R u40 Z2453 40) 48),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R Z3092 u59 59),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1367 u31 31) u59 59),(R u63 Z3269 63),(R u1 Z101 1)⟩,⟨(R u65 Z441 65),Z1777,Z3758,(R u65 Z441 65)⟩,⟨(R u48 (R u15 Z786 15) 48),(R u98 Z2157 98),(R (R Z4059 u29 29) u93 93),(R u48 (R u15 Z786 15) 48)⟩,⟨Z1129,Z2680,Z1129,Z1129⟩⟩,⟨⟨Z194,Z1421,Z3337,Z194⟩,⟨(R u15 Z524 15),(R u98 Z1839 98),Z3837,(R u15 Z524 15)⟩,⟨(R u82 Z907 82),(R u48 Z2224 48),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1197,(R u126 Z2794 126),Z1197,Z1197⟩⟩,⟨⟨Z293,Z1500,Z3517,Z293⟩,⟨Z604,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3885,Z604⟩,⟨(R Z967 u81 81),(R u45 Z2283 45),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1226,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1226,Z1226⟩⟩,⟨⟨Z342,(R Z1653 u95 95),Z3633,Z342⟩,⟨Z720,(R u57 Z2074 57),Z3934,Z720⟩,⟨(R (R Z1044 u17 17) u29 29),(R (R Z2615 u55 55) u59 59),(R (R Z1044 u17 17) u29 29),(R (R Z1044 u17 17) u29 29)⟩,⟨(R u18 Z1297 18),Z3111,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1390 u95 95) u123 123),(R u63 Z3273 63),(R u65 Z118 65)⟩,⟨(R u65 Z449 65),Z1790,Z3789,(R u65 Z449 65)⟩,⟨(R u48 Z796 48),(R (R Z2191 u47 47) u59 59),Z4068,(R u48 Z796 48)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2691,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),Z1426,Z3385,(R u1 Z212 1)⟩,⟨(R u15 Z531 15),(R u53 (R u45 Z1872 45) 53),Z3854,(R u15 Z531 15)⟩,⟨Z924,Z2233,Z924,Z924⟩,⟨Z1210,Z2859,Z1210,Z1210⟩⟩,⟨⟨(R u15 Z309 15),(R u126 Z1539 126),Z3543,(R u15 Z309 15)⟩,⟨Z614,(R u48 (R u40 Z2013 40) 48),(R (R Z3902 u29 29) u93 93),Z614⟩,⟨(R u82 Z997 82),(R (R (R u45 Z2300 45) u47 47) u61 61),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1231,(R u57 Z2968 57),Z1231,Z1231⟩⟩,⟨⟨Z387,(R (R Z1657 u95 95) u128 128),Z3642,Z387⟩,⟨(R u15 Z735 15),(R (R Z2112 u97 97) u109 109),Z3946,(R u15 Z735 15)⟩,⟨(R u18 Z1081 18),Z2630,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u82 Z1322 82),(R (R Z3118 u123 123) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1332 82),(R u126 (R u125 Z3209 125) 126),(R u65 Z25 65)⟩,⟨Z406,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3691,Z406⟩,⟨(R u15 Z778 15),(R u34 Z2131 34),(R (R Z4018 u29 29) u93 93),(R u15 Z778 15)⟩,⟨(R u82 Z1103 82),Z2652,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1395,Z3321,(R u65 Z129 65)⟩,⟨Z486,(R u40 (R u34 Z1800 34) 40),Z3810,Z486⟩,⟨(R (R Z825 u79 79) u112 112),Z2200,Z4108,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1432,Z3464,(R u65 Z233 65)⟩,⟨Z554,(R u34 Z1911 34),Z3868,Z554⟩,⟨Z950,(R u48 Z2242 48),Z950,Z950⟩,⟨Z1216,(R (R (R Z2906 u104 104) u119 119) u128 128),Z1216,Z1216⟩⟩,⟨⟨(R u15 Z318 15),(R u126 Z1546 126),Z3579,(R u15 Z318 15)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u48 (R u40 Z2025 40) 48),Z3914,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u82 Z1009 82),(R u48 (R u45 Z2333 45) 48),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u57 Z1251 57),(R (R Z3015 u114 114) u121 121),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1355,(R u126 Z3221 126),(R u1 Z89 1)⟩,⟨(R u1 Z421 1),Z1765,Z3739,(R u1 Z421 1)⟩,⟨(R u15 Z783 15),(R u98 Z2148 98),(R (R Z4050 u29 29) u93 93),(R u15 Z783 15)⟩,⟨(R u82 Z1115 82),(R Z2673 u50 50),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z185,Z1407,Z3328,Z185⟩,⟨(R u15 Z517 15),(R u98 Z1827 98),Z3826,(R u15 Z517 15)⟩,⟨(R u18 Z894 18),(R (R Z2221 u111 111) u123 123),Z4122,(R u18 Z894 18)⟩,⟨Z1187,(R u53 Z2757 53),Z1187,Z1187⟩⟩,⟨⟨Z275,Z1438,Z3493,Z275⟩,⟨Z588,(R Z1955 u104 104),Z3882,Z588⟩,⟨Z963,Z2258,Z963,Z963⟩,⟨Z1223,(R (R Z2911 u104 104) u128 128),Z1223,Z1223⟩⟩,⟨⟨Z330,(R Z1631 u31 31),Z3619,Z330⟩,⟨Z671,(R u40 Z2034 40),Z3925,Z671⟩,⟨Z1023,(R u48 (R Z2458 u47 47) 48),Z1023,Z1023⟩,⟨(R (R (R Z1287 u81 81) u93 93) u121 121),(R Z3093 u59 59),(R (R (R Z1287 u81 81) u93 93) u121 121),(R (R (R Z1287 u81 81) u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1375,(R u63 (R u48 Z3270 48) 63),(R u1 Z102 1)⟩,⟨(R u65 Z443 65),Z1779,Z3762,(R u65 Z443 65)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 Z2158 98),(R (R Z4061 u29 29) u93 93),(R u48 (R u15 Z787 15) 48)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2681,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1423,Z3339,(R u1 Z205 1)⟩,⟨(R u15 Z525 15),(R u98 Z1840 98),Z3839,(R u15 Z525 15)⟩,⟨(R u82 Z910 82),(R u48 Z2228 48),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1200,Z2795,Z1200,Z1200⟩⟩,⟨⟨(R Z296 u66 66),Z1512,Z3524,(R Z296 u66 66)⟩,⟨Z611,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3886,Z611⟩,⟨(R u18 Z972 18),(R u45 Z2294 45),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1227,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1227,Z1227⟩⟩,⟨⟨Z345,(R (R Z1654 u95 95) u128 128),Z3635,Z345⟩,⟨Z721,(R u57 (R u45 Z2076 45) 57),Z3936,Z721⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R Z2616 u55 55) u59 59),(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R u18 Z1299 18),Z3112,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1391 u123 123),(R u63 (R u48 Z3274 48) 63),(R u65 Z125 65)⟩,⟨(R u65 Z450 65),Z1792,Z3791,(R u65 Z450 65)⟩,⟨Z814,(R (R Z2193 u47 47) u59 59),Z4073,Z814⟩,⟨Z1158,(R Z2696 u114 114),Z1158,Z1158⟩⟩,⟨⟨(R u65 Z225 65),Z1427,Z3415,(R u65 Z225 65)⟩,⟨Z541,Z1882,Z3858,Z541⟩,⟨Z926,(R u48 Z2235 48),Z926,Z926⟩,⟨Z1211,Z2872,Z1211,Z1211⟩⟩,⟨⟨Z310,Z1540,Z3545,Z310⟩,⟨Z615,(R u48 (R u40 Z2016 40) 48),Z3903,Z615⟩,⟨(R u82 Z998 82),(R (R (R u45 Z2302 45) u47 47) u61 61),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1234,(R u57 Z2969 57),Z1234,Z1234⟩⟩,⟨⟨(R Z401 u104 104),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3644,(R Z401 u104 104)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3949,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u18 Z1083 18),(R (R (R Z2641 u113 113) u119 119) u123 123),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u82 Z1323 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1337,(R u126 (R u125 Z3210 125) 126),(R u65 Z28 65)⟩,⟨(R u1 Z411 1),Z1746,Z3719,(R u1 Z411 1)⟩,⟨(R u15 Z780 15),(R u34 Z2134 34),Z4019,(R u15 Z780 15)⟩,⟨(R u82 Z1109 82),Z2654,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1399,Z3323,(R u65 Z130 65)⟩,⟨(R Z507 u66 66),(R u34 Z1802 34),Z3813,(R Z507 u66 66)⟩,⟨(R (R Z826 u79 79) u112 112),Z2205,Z4110,(R (R Z826 u79 79) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1433,Z3465,(R u65 Z237 65)⟩,⟨Z558,(R u40 (R u34 Z1916 34) 40),Z3875,Z558⟩,⟨Z952,Z2252,Z952,Z952⟩,⟨Z1217,(R (R Z2907 u119 119) u128 128),Z1217,Z1217⟩⟩,⟨⟨(R u15 Z320 15),Z1606,Z3602,(R u15 Z320 15)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u48 (R u40 Z2028 40) 48),Z3916,(R u45 (R u15 Z631 15) 45)⟩,⟨(R u82 Z1010 82),(R u126 Z2374 126),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R Z1256 u17 17) u29 29),Z3071,(R (R Z1256 u17 17) u29 29),(R (R Z1256 u17 17) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1363 u31 31) u59 59),(R (R u126 Z3229 126) u128 128),(R u1 Z99 1)⟩,⟨(R u65 Z437 65),(R Z1768 u33 33),Z3741,(R u65 Z437 65)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u98 Z2151 98),(R (R Z4053 u29 29) u93 93),(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1119 82),Z2678,(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1412,Z3333,(R Z190 u66 66)⟩,⟨(R u15 Z518 15),(R u98 Z1828 98),Z3830,(R u15 Z518 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2222 u111 111) u123 123),Z4154,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1190,(R (R Z2779 u50 50) u62 62),Z1190,Z1190⟩⟩,⟨⟨Z287,Z1439,Z3495,Z287⟩,⟨Z590,Z1958,Z3883,Z590⟩,⟨(R Z964 u81 81),Z2259,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1224,(R u57 Z2922 57),Z1224,Z1224⟩⟩,⟨⟨Z333,Z1643,Z3620,Z333⟩,⟨Z678,Z2064,Z3928,Z678⟩,⟨(R u53 Z1027 53),(R u57 (R u53 Z2499 53) 57),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1288,(R Z3094 u59 59),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1381,(R u63 Z3271 63),(R u1 Z103 1)⟩,⟨(R u65 Z446 65),Z1780,Z3763,(R u65 Z446 65)⟩,⟨(R u48 Z790 48),Z2166,(R (R Z4063 u29 29) u93 93),(R u48 Z790 48)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2682,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1424,Z3341,(R u1 Z207 1)⟩,⟨(R u15 Z529 15),(R u98 Z1841 98),Z3847,(R u15 Z529 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2229 48),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1202,(R u126 Z2799 126),Z1202,Z1202⟩⟩,⟨⟨Z300,(R (R Z1525 u29 29) u62 62),Z3539,Z300⟩,⟨Z612,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3895,Z612⟩,⟨(R u18 Z983 18),(R (R (R u45 Z2297 45) u47 47) u61 61),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1228,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1228,Z1228⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1655 u95 95) u128 128),Z3639,(R Z347 u79 79)⟩,⟨Z722,(R u57 (R u45 Z2083 45) 57),Z3938,Z722⟩,⟨Z1076,(R (R Z2619 u55 55) u59 59),Z1076,Z1076⟩,⟨(R u82 Z1316 82),Z3113,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),Z3317,(R u65 Z126 65)⟩,⟨(R u65 Z452 65),(R Z1794 u97 97),Z3800,(R u65 Z452 65)⟩,⟨Z815,(R (R Z2195 u47 47) u59 59),Z4075,Z815⟩,⟨Z1161,(R Z2697 u114 114),Z1161,Z1161⟩⟩,⟨⟨(R u65 Z227 65),Z1428,Z3437,(R u65 Z227 65)⟩,⟨Z542,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3860,Z542⟩,⟨Z935,(R u48 Z2236 48),Z935,Z935⟩,⟨Z1212,(R u40 Z2878 40),Z1212,Z1212⟩⟩,⟨⟨(R u15 Z314 15),(R u126 Z1541 126),Z3559,(R u15 Z314 15)⟩,⟨Z618,(R u48 (R u40 Z2019 40) 48),Z3906,Z618⟩,⟨(R u82 Z999 82),Z2329,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1235,(R (R Z2991 u50 50) u62 62),Z1235,Z1235⟩⟩,⟨⟨(R Z402 u104 104),(R u98 Z1735 98),Z3651,(R Z402 u104 104)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 Z2119 34),Z3955,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u18 Z1087 18),(R (R (R Z2642 u113 113) u119 119) u123 123),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u82 Z1325 82),(R (R Z3120 u123 123) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2380077 ok2380077)
