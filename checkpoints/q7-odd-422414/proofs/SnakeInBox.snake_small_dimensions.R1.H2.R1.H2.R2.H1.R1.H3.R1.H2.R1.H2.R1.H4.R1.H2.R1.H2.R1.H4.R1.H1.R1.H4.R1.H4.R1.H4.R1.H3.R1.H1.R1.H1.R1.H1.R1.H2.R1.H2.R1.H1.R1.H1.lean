import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2577889 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1966181) (lf 90119) (lf 90119)) (lf 31339772796951) (lf 1794139) (lf 3440975)) (node (lf 47830836371463) (lf 1135011022027194524) (lf 1908965) (lf 3416479)) (node (lf 811043) (lf 58829979639883) (lf 68727597867123) (lf 102265185058846)) (node (lf 7315267629) (lf 102158438002440724053245970) (lf 3359007) (lf 13087752250))) (node (node (node (lf 9887797121271134789642) (lf 138555109113976) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1515577) (lf 53332555817037) (lf 3391835)) (node (lf 1269787) (lf 1597507) (lf 1908841) (lf 9664225296)) (node (lf 56628540153895) (lf 6241787981) (lf 1693419988130267224) (lf 12483584058)) (node (lf 792729753094504590) (lf 7852499029) (lf 3244331) (lf 14631329882))) (node (node (lf 81605370723237347941498886) (lf 1116994424494424216) (lf 121510733389981) (lf 3408231)) (node (lf 120409073901723) (lf 1745097) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 7046832169) (lf 113813078204559) (lf 2072817) (lf 15704342563)) (node (lf 132503030849681) (lf 119311441748167) (lf 3506487) (lf 126457662455886))) (node (node (lf 3422773267) (lf 846779546229620890) (lf 1585320401457348696) (lf 3391859)) (node (lf 87421577519247) (lf 1035945575462789314) (lf 16175145137) (lf 13087506460)) (node (lf 90068884478223274941366282) (lf 123709085573321) (lf 3482023) (lf 133052584837166)) (node (lf 837769598330101922) (lf 48934106505241) (lf 3547567) (lf 14630559834)))) (node (node (node (node (lf 1006706695) (lf 128658296356966) (lf 1006706695) (lf 1006706695)) (lf 11437260579666835947542) (lf 12765570287955625000986) (lf 3260753)) (node (lf 100615985504407) (lf 516127) (lf 57731273482279) (lf 3408255)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 68727597867093) (lf 119857371365406)) (node (lf 15906218155) (lf 133605361361107) (lf 3490079) (lf 123157785346106))) (node (node (lf 17043571204103) (lf 8120639543) (lf 68725718605901) (lf 3539291)) (node (lf 50031738724379) (lf 811075) (lf 13282196222757233557544) (lf 119856431841296)) (node (lf 88859811084653856798556166) (lf 14027432139) (lf 16712114393) (lf 13825064995)) (node (lf 96768768655502) (lf 14832804051) (lf 3440943) (lf 15435874371))) (node (node (lf 113811198828687) (lf 33539064422427) (lf 6510338135) (lf 3309929)) (node (lf 10478164998020038606868) (lf 47834058006599) (lf 129207784521898) (lf 123155503644696)) (node (lf 15637749927) (lf 113813011087502) (lf 1974497) (lf 16241279011)) (node (lf 63225878454323) (lf 972895731106496662) (lf 3391803) (lf 136353267253326))) (node (node (lf 10182981059645553156114) (lf 4094124077) (lf 63229100089443) (lf 3309941)) (node (lf 15100797085) (lf 5973352521) (lf 63228563054643) (lf 123155772080156)) (node (lf 129205167038635) (lf 132505178595473) (lf 3178765) (lf 12214362166)) (node (lf 4094074931) (lf 66526963769417) (lf 3260741) (lf 136354072559706)))) (node (node (node (node (lf 4764852231) (lf 138553901154406) (lf 4764852231) (lf 4764852231)) (lf 101717107957911) (lf 120410684874907) (lf 3342675)) (node (lf 100066162573463) (lf 4228309023) (lf 1612345848116068390) (lf 3539327)) (node (lf 1417379) (lf 129207314784459) (lf 112434676557187076642734132) (lf 128653464518686)) (node (lf 26941189349391) (lf 1089990970819895490) (lf 3227941) (lf 16107651130))) (node (node (lf 43433863553039) (lf 8120639541) (lf 68725987057693) (lf 3408225)) (node (lf 50029859659787) (lf 1859779) (lf 136904835915945) (lf 133050571571216)) (node (lf 127005875314855) (lf 1695823) (lf 68727329235005) (lf 14630469667)) (node (lf 3288719401) (lf 1761367) (lf 3211569) (lf 1966275))) (node (node (lf 44533509398543) (lf 11584834534455803985946) (lf 6376087631) (lf 3506539)) (node (lf 17044242358287) (lf 98530627489893313900199942) (lf 13429720636300764741676) (lf 136349643374616)) (node (lf 1400875) (lf 53331750412305) (lf 3195139) (lf 16912449571)) (node (lf 63225610002451) (lf 118211594469526) (lf 3277117) (lf 14362124374))) (node (node (lf 17044108140551) (lf 68723570860061) (lf 8634112179769926238370) (lf 3424633)) (node (lf 10537345169) (lf 7047028745) (lf 1666395090623021106) (lf 16107405340)) (node (lf 1053944578930204834) (lf 63227757764691) (lf 3277077) (lf 119858981978166)) (node (lf 7852204085) (lf 123709622509781) (lf 3211591) (lf 128657893703776)))) (node (node (node (node (lf 2885804043) (lf 138554169589866) (lf 2885804043) (lf 2885804043)) (lf 101167352135830) (lf 120960977551514) (lf 3473751)) (node (lf 1253401) (lf 175926021685304) (lf 127558852821158) (lf 9663963152)) (node (lf 1482925) (lf 1053962173263995074) (lf 9298276040562678857908) (lf 11678277678)) (node (lf 11142112670088899641358) (lf 7852433491) (lf 3162407) (lf 13826023502))) (node (node (lf 25840603750407) (lf 94300641405253634983526424) (lf 123709890977949) (lf 3539297)) (node (lf 85232590957988797898440714) (lf 1646787) (lf 58830516477995) (lf 86871619387416)) (node (lf 3288670247) (lf 12322848423588720623686) (lf 1711436585126035516) (lf 1335397)) (node (lf 11215841098488869093392) (lf 103366625961301253300994070) (lf 3326259) (lf 16913031292))) (node (node (lf 3422724115) (lf 846779546229620890) (lf 6375989279) (lf 3342701)) (node (lf 86441664369572064459407374) (lf 127008023060679) (lf 139104127639757) (lf 95667980976156)) (node (lf 32438747488267) (lf 12396644407632368042000) (lf 3293443) (lf 123156980039726)) (node (lf 92487031319405306755432466) (lf 53332287348809) (lf 3440961) (lf 133055269191766))) (node (node (lf 47832447000599) (lf 95509714816837451367415836) (lf 860261) (lf 3187075)) (node (lf 1335331) (lf 14564335817) (lf 134156727763122) (lf 10603487262)) (node (lf 3020251149) (lf 50033618214931) (lf 3522841) (lf 128655075131446)) (node (lf 16443154611) (lf 136903762043081) (lf 3293515) (lf 138553498501216))))) (node (node (node (node (node (lf 155655) (lf 16241279077) (lf 155655) (lf 155655)) (lf 31339772698647) (lf 51133398212635) (lf 3457359)) (node (lf 47832447049751) (lf 516155) (lf 1941733) (lf 3539325)) (node (lf 1368227) (lf 50033081278475) (lf 66528306159701) (lf 13087522846)) (node (lf 7315365933) (lf 102158438020455122562727954) (lf 3408159) (lf 113262180548666))) (node (node (lf 1171471) (lf 3825655861) (lf 68725987057755) (lf 3440987)) (node (lf 32437673631771) (lf 581699) (lf 66527500755017) (lf 13087408144)) (node (lf 56628540203047) (lf 7315529805) (lf 1693419988130267192) (lf 1597475)) (node (lf 96768768688294) (lf 6241820693) (lf 3309867) (lf 15033983072))) (node (node (lf 96217938927759) (lf 1531963) (lf 139103053766813) (lf 3424615)) (node (lf 102265185861787) (lf 1745101) (lf 129758144512202) (lf 13087473688)) (node (lf 7046897705) (lf 114363102478534) (lf 2072801) (lf 15704809578)) (node (lf 1466419) (lf 119311441649815) (lf 3522871) (lf 128656685744206))) (node (node (lf 5570256915) (lf 102816283967642) (lf 1585320401457348688) (lf 3424627)) (node (lf 87421510402190) (lf 5436416071) (lf 1085497268139327664) (lf 113260167282716)) (node (lf 90068884532266470469812234) (lf 132505178595529) (lf 3514795) (lf 136351119769646)) (node (lf 1089971177462849698) (lf 66526426882073) (lf 3178821) (lf 126458467762266)))) (node (node (node (node (lf 2617319431) (lf 16108011622) (lf 2617319431) (lf 2617319431)) (lf 11437260579666835849238) (lf 12765570287955624935450) (lf 3162451)) (node (lf 118208171548823) (lf 4228341807) (lf 56631493189671) (lf 3441023)) (node (lf 434217) (lf 99740291233316286277107722) (lf 68727597867061) (lf 123155906297886)) (node (lf 12685025453) (lf 133605361377491) (lf 3522847) (lf 12483076154))) (node (node (lf 43431850270727) (lf 66524279136297) (lf 68725718605853) (lf 3244381)) (node (lf 32437673615379) (lf 1630403) (lf 136905372803303) (lf 123154966773776)) (node (lf 88859811120682653817520134) (lf 14832738507) (lf 16712016089) (lf 13825761358)) (node (lf 96218677297294) (lf 16443416787) (lf 3457327) (lf 15436636262))) (node (node (lf 95668115996815) (lf 32439015923739) (lf 6510338127) (lf 3342697)) (node (lf 10478164998020038606860) (lf 56630687948871) (lf 1941613) (lf 126454038577176)) (node (lf 12416589993) (lf 1712209) (lf 138555110064352) (lf 16241680498)) (node (lf 63225475784723) (lf 118761685926038) (lf 3473723) (lf 138552290541646))) (node (node (lf 1237015) (lf 4094124061) (lf 106993846205060452603936802) (lf 3342709)) (node (lf 10671562897) (lf 7047094345) (lf 1666395641519816786) (lf 10469810204)) (node (lf 129205167055019) (lf 132506252353681) (lf 3244303) (lf 13087719478)) (node (lf 7852171315) (lf 53332287234073) (lf 3293509) (lf 138553095848026)))) (node (node (node (node (lf 2617434119) (lf 16108044394) (lf 2617434119) (lf 2617434119)) (lf 101717107859607) (lf 120960977617098) (lf 3359063)) (node (lf 117658348617879) (lf 4228243487) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 1482915) (lf 129207314800843) (lf 139104933028083) (lf 16107421726)) (node (lf 26941189316623) (lf 1089990970954113218) (lf 3260709) (lf 133053390143546))) (node (node (lf 25840603750411) (lf 3825541145) (lf 105180088500219139439820828) (lf 3440993)) (node (lf 50031738740763) (lf 696397) (lf 9150666052578913616040) (lf 136349106503696)) (node (lf 127005875364007) (lf 44535523139599) (lf 1711436585663037532) (lf 14631067738)) (node (lf 3288719377) (lf 48934106587207) (lf 3162419) (lf 16241279043))) (node (node (lf 10035389090457605750796) (lf 11584834533905444192282) (lf 6376087583) (lf 3178861)) (node (lf 10551960982613777399830) (lf 98531217785703672605851654) (lf 13429788191944442740780) (lf 138548666662936)) (node (lf 32438747504683) (lf 53331750395921) (lf 3227907) (lf 16912769148)) (node (lf 63225878437907) (lf 1777753) (lf 3350935) (lf 126458199326806))) (node (node (lf 30238650343447) (lf 8389107765) (lf 8929260084949279064226) (lf 3449251)) (node (lf 15100780697) (lf 14027399367) (lf 133605898215603) (lf 133051376877596)) (node (lf 1053944579064422562) (lf 63228026200147) (lf 3211543) (lf 123157516910646)) (node (lf 7852236853) (lf 136903762043093) (lf 3342663) (lf 16107962464)))) (node (node (node (node (lf 5033287691) (lf 16644964472) (lf 5033287691) (lf 5033287691)) (lf 828762948696850582) (lf 120410617757850) (lf 3490135)) (node (lf 10330573028832560988180) (lf 175926021685296) (lf 1044962122311188646) (lf 10939924496)) (node (lf 1026919682631073954) (lf 5436448843) (lf 2039929) (lf 12214255651)) (node (lf 11142112669538808283150) (lf 6241853525) (lf 3211559) (lf 14362001475))) (node (node (lf 43432789794823) (lf 101717107974297) (lf 139103053766869) (lf 3162467)) (node (lf 102815008792731) (lf 1679555) (lf 1630362445917470794) (lf 10939990040)) (node (lf 3825541159) (lf 12322848423588720623630) (lf 778303) (lf 1876131)) (node (lf 132503030849709) (lf 12617996333166656897046) (lf 3359031) (lf 119860592590926))) (node (node (lf 1812127763) (lf 103366643826858) (lf 1843297) (lf 3285391)) (node (lf 10671579287) (lf 127008023109831) (lf 9298226494919463764140) (lf 100066027552796)) (node (lf 58827831894059) (lf 123709085573325) (lf 3326211) (lf 126455514972206)) (node (lf 102816619602099) (lf 66526963769431) (lf 3473729) (lf 136353804124246))) (node (node (lf 30238650327059) (lf 103916399665309) (lf 893029) (lf 3219847)) (node (lf 319523) (lf 15638143177) (lf 1099011914909499570) (lf 10940039198)) (node (lf 7315234859) (lf 63227757748243) (lf 3244315) (lf 16107618358)) (node (lf 12685090997) (lf 119311441666201) (lf 3342667) (lf 15435874405))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981413) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239992635415) (lf 50033349713947) (lf 3490127)) (node (lf 47832446984199) (lf 516151) (lf 2007269) (lf 3359103)) (node (lf 1400995) (lf 58829174300683) (lf 66528306159669) (lf 113260301500446)) (node (lf 11879686315) (lf 120410953392339) (lf 3440927) (lf 117660227125306))) (node (node (lf 17043571204107) (lf 3825655849) (lf 53332555816989) (lf 3473755)) (node (lf 50029859676187) (lf 614467) (lf 66527500754985) (lf 113259361976336)) (node (lf 56628003266567) (lf 5436448781) (lf 1693419988130136120) (lf 1335363)) (node (lf 792729753094504590) (lf 7852433429) (lf 3326251) (lf 1597541))) (node (node (lf 113810124972175) (lf 33539064487979) (lf 9298167940976408625308) (lf 3457383)) (node (lf 1286173) (lf 1026937276964864194) (lf 129758144512170) (lf 117657945423896)) (node (lf 11879653543) (lf 114363102478478) (lf 2040049) (lf 1966115)) (node (lf 32439284441139) (lf 118211661586583) (lf 3211577) (lf 16107814990))) (node (node (lf 5570453523) (lf 1548349) (lf 1585320401457315920) (lf 3506547)) (node (lf 10671595673) (lf 5973286983) (lf 1990771) (lf 117658213859356)) (node (lf 102816082665643) (lf 114912858284177) (lf 3547567) (lf 138550143057966)) (node (lf 1089973376486105250) (lf 66526963769429) (lf 3195205) (lf 128657491050586)))) (node (node (node (node (lf 1543626759) (lf 133056342933606) (lf 1543626759) (lf 1543626759)) (lf 11437260579116744491030) (lf 12765570287405265141786) (lf 3277139)) (node (lf 118209782161559) (lf 4228341791) (lf 1612345848116297798) (lf 3473791)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 112434528969722038816768052) (lf 10604027934)) (node (lf 1433647) (lf 981902380739748034) (lf 3178789) (lf 126456320278586))) (node (node (lf 25840603766799) (lf 66524279136281) (lf 68725987057749) (lf 3318163)) (node (lf 50029859659795) (lf 1663171) (lf 132506789404873) (lf 9664503824)) (node (lf 100617059377319) (lf 15906480331) (lf 2072701) (lf 14362001443)) (node (lf 1450033) (lf 14832836821) (lf 3506479) (lf 15705071722))) (node (node (lf 113260302041231) (lf 11584834534455804051498) (lf 6510338079) (lf 3391851)) (node (lf 14832607389) (lf 47834057990151) (lf 68726792478797) (lf 16107372568)) (node (lf 15637815465) (lf 53331750412365) (lf 3162371) (lf 16643981347)) (node (lf 32439284424723) (lf 972895731106496662) (lf 3506491) (lf 119861129461846))) (node (node (lf 17044108140563) (lf 8389107771) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 15100797081) (lf 5436416009) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 837765199746654370) (lf 1728595) (lf 3457297) (lf 113261912113206)) (node (lf 4094107701) (lf 66526963769369) (lf 3342661) (lf 15033213024)))) (node (node (node (node (lf 4764917767) (lf 133056611369066) (lf 4764917767) (lf 4764917767)) (lf 100617327796375) (lf 990912328639266970) (lf 3408215)) (node (lf 117659959230615) (lf 4228358201) (lf 128108608413863) (lf 85771570872336)) (node (lf 1417385) (lf 981897982156300482) (lf 136905641320629) (lf 136350046027806)) (node (lf 11142112670088899674150) (lf 5973385299) (lf 3309861) (lf 136351925076026))) (node (node (lf 43432789794827) (lf 8120639529) (lf 105181121517887267174711324) (lf 3490145)) (node (lf 50031738707987) (lf 827477) (lf 1925227) (lf 138548129792016)) (node (lf 819750800968704162) (lf 44535523106831) (lf 1711436585663037500) (lf 15033172003)) (node (lf 3288702993) (lf 48934106587159) (lf 3277107) (lf 16241942642))) (node (node (lf 1543675923) (lf 103916399583387) (lf 6376054863) (lf 3244397)) (node (lf 10551960982613777399822) (lf 118211393167559) (lf 139104396091627) (lf 86871887822876)) (node (lf 58827026571307) (lf 53331750363153) (lf 3260675) (lf 13087653934)) (node (lf 92484965266054652776169490) (lf 53332287348821) (lf 3375425) (lf 128657222615126))) (node (node (lf 47830836387863) (lf 8389107757) (lf 8929278099347788546210) (lf 3506553)) (node (lf 15100780689) (lf 14564270279) (lf 134156727894226) (lf 136349911810076)) (node (lf 3288703019) (lf 63227623530515) (lf 3375385) (lf 12214640694)) (node (lf 12416622771) (lf 119311441764505) (lf 3162443) (lf 133055940280416)))) (node (node (node (node (lf 2885902347) (lf 16913399932) (lf 2885902347) (lf 2885902347)) (lf 101167352037526) (lf 1810525) (lf 3539287)) (node (lf 10330573028832560988168) (lf 175926021652528) (lf 127558852591782) (lf 100065222246416)) (node (lf 1368103) (lf 6241755211) (lf 66528306077753) (lf 12215148598)) (node (lf 97318524477583) (lf 7852466261) (lf 3309863) (lf 14362894422))) (node (node (lf 43433863536647) (lf 101717107875993) (lf 121510733455517) (lf 3309923)) (node (lf 120407194837147) (lf 1745091) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 7046766631) (lf 12322848423588720590862) (lf 25636356158) (lf 15435874339)) (node (lf 97318524493969) (lf 12617996333166656798742) (lf 3408183) (lf 123159127523406))) (node (node (lf 3422740499) (lf 103366643826842) (lf 53332555800657) (lf 3482023)) (node (lf 10671579279) (lf 963883583378350274) (lf 9298240007367613317292) (lf 102265050841116)) (node (lf 58827026554891) (lf 132505178595533) (lf 3350935) (lf 128654538260526)) (node (lf 133603213615283) (lf 53332287348761) (lf 3506497) (lf 138552827412566))) (node (node (lf 47830836371475) (lf 139100906021037) (lf 958565) (lf 3375485)) (node (lf 352291) (lf 1663051) (lf 133605831098546) (lf 95668115193886)) (node (lf 4094042157) (lf 63228026183699) (lf 3490077) (lf 136351656640566)) (node (lf 16443187381) (lf 136903762043033) (lf 3359055) (lf 15436914790))))) (node (node (node (node (node (lf 1589410) (lf 16912449637) (lf 1589410) (lf 1589410)) (lf 11437260579666835947558) (lf 12765570287955625001034) (lf 3211601)) (node (lf 84023517546404981246148614) (lf 516143) (lf 1892455) (lf 3383707)) (node (lf 1466531) (lf 58829979607051) (lf 68727329415221) (lf 117658348077086)) (node (lf 12684992683) (lf 133605092925651) (lf 3473695) (lf 119859250413626))) (node (node (lf 43431850270731) (lf 3825655833) (lf 68725718605909) (lf 3490139)) (node (lf 50029725442067) (lf 680003) (lf 13282128667113555558440) (lf 117657408552976)) (node (lf 56628540137479) (lf 7315628109) (lf 1693419987324829752) (lf 1597603)) (node (lf 96768768688270) (lf 14564368595) (lf 3408175) (lf 1876163))) (node (node (lf 113811198713999) (lf 33539064487963) (lf 6510338139) (lf 3211625)) (node (lf 51131384569877) (lf 1630279) (lf 129758144315562) (lf 119856968712216)) (node (lf 12416524455) (lf 114363102445710) (lf 2040033) (lf 1966243)) (node (lf 63225610018867) (lf 118761685926086) (lf 3359035) (lf 133054732320846))) (node (node (lf 15944596496403) (lf 4094124085) (lf 1859683) (lf 3277173)) (node (lf 10671595665) (lf 7047028807) (lf 64329148424243) (lf 119857237147676)) (node (lf 129204361732267) (lf 132506252353743) (lf 3383707) (lf 102266795671606)) (node (lf 3825639475) (lf 53332287332377) (lf 3227973) (lf 16107913306)))) (node (node (node (node (lf 2617368583) (lf 136354877866086) (lf 2617368583) (lf 2617368583)) (lf 101717107957927) (lf 121510733373595) (lf 3293523)) (node (lf 118209782210711) (lf 4228309039) (lf 1612345848116297766) (lf 3506559)) (node (lf 1384611) (lf 129206509478091) (lf 112434676543674628493180980) (lf 126454441230366)) (node (lf 26941189349415) (lf 1089988771796639938) (lf 3195173) (lf 128655343566906))) (node (node (lf 43432789811215) (lf 3825639449) (lf 68725987057741) (lf 3375457)) (node (lf 32437673615371) (lf 1728707) (lf 132506789404841) (lf 16107307024)) (node (lf 127005338443943) (lf 14832771277) (lf 68727329366109) (lf 14362632278)) (node (lf 3288719405) (lf 16443449557) (lf 3522863) (lf 1966147))) (node (node (lf 1187857) (lf 11584834534455804051482) (lf 6376087639) (lf 3457387)) (node (lf 1302559) (lf 56630151012359) (lf 68726792478765) (lf 133051108442136)) (node (lf 15637881001) (lf 53331750412361) (lf 3187075) (lf 16644333688)) (node (lf 63225878470707) (lf 118761685827734) (lf 3522875) (lf 123159664394326))) (node (node (lf 47830433718291) (lf 68723570860077) (lf 133606435250403) (lf 3375481)) (node (lf 15100797073) (lf 7047159881) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 1053937981860438178) (lf 50033618231379) (lf 3178773) (lf 117659958689846)) (node (lf 3825639445) (lf 66526426767385) (lf 3162439) (lf 126458870415456)))) (node (node (node (node (lf 1812062219) (lf 136355146301546) (lf 1812062219) (lf 1812062219)) (lf 101167352135846) (lf 120960977617050) (lf 3424599)) (node (lf 117659959279767) (lf 4094107697) (lf 127558852821190) (lf 86871082516496)) (node (lf 1482921) (lf 1053955576194228418) (lf 139104664576213) (lf 138549069316126)) (node (lf 11142112670088899674126) (lf 6241820755) (lf 3326245) (lf 138550948364346))) (node (node (lf 43433863536651) (lf 8120639513) (lf 139103322218715) (lf 3514795)) (node (lf 85231410240267290920763402) (lf 11953940565911115726914) (lf 59930565173323) (lf 85772107743256)) (node (lf 1035927981128999074) (lf 43435743043599) (lf 1711436585662906428) (lf 15033720928)) (node (lf 3288670225) (lf 12617996333166656897094) (lf 3309875) (lf 16644595832))) (node (node (lf 1812111379) (lf 102816351084699) (lf 6376054815) (lf 3309933)) (node (lf 10551960982613777367054) (lf 127007486189767) (lf 132507057873101) (lf 10940022812)) (node (lf 58827831877675) (lf 12396576851988690042896) (lf 3285391) (lf 117659421818926)) (node (lf 92487031301390908245950482) (lf 66526426882133) (lf 3408193) (lf 16107880534))) (node (node (lf 47830433718279) (lf 8389107741) (lf 827491) (lf 3539321)) (node (lf 15100747921) (lf 15638012103) (lf 134156727894194) (lf 138548935098396)) (node (lf 4094009387) (lf 63228026216531) (lf 3490073) (lf 126456051843126)) (node (lf 12685058227) (lf 123709622509721) (lf 3244363) (lf 136354475212896)))) (node (node (node (node (lf 5033385995) (lf 138554706460786) (lf 5033385995) (lf 5033385995)) (lf 100617260679318) (lf 53332555817045) (lf 3359067)) (node (lf 12416393367) (lf 175925887434800) (lf 127008761233574) (lf 102264245534736)) (node (lf 56628003282983) (lf 7315497035) (lf 66528305946681) (lf 12482723875)) (node (lf 96218744414351) (lf 5973385237) (lf 3162411) (lf 14630469699))) (node (node (lf 43433863667727) (lf 136901614297241) (lf 139103053766861) (lf 3342691)) (node (lf 120409073885339) (lf 1679561) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 3825606697) (lf 12322848423038629232654) (lf 2072825) (lf 15436374118)) (node (lf 132503030849705) (lf 12617996332616565440534) (lf 3424567) (lf 13825253454))) (node (node (lf 5570224147) (lf 103366643761306) (lf 12986944728738600517712) (lf 3359091)) (node (lf 10671546511) (lf 1035941177416278210) (lf 16175177961) (lf 10469531676)) (node (lf 90067113590792198824411146) (lf 114912858316945) (lf 3449251) (lf 16107552814)) (node (lf 133603213631667) (lf 66526426882121) (lf 3522881) (lf 123159932829786))) (node (node (lf 30238650327047) (lf 139100906021021) (lf 1876195) (lf 3391869)) (node (lf 417827) (lf 50033081294923) (lf 2007157) (lf 100066161770526)) (node (lf 3288702989) (lf 102157552558725185994768402) (lf 3522845) (lf 138550679928886)) (node (lf 1499191) (lf 9150593986187708924056) (lf 3408207) (lf 15704342629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb12411c38b078d 0xbcc1a242f985f2 0x1a1c2c048258692 0x16a2413c5d50b03) (w 0x1a1c2ea45a98ce6 0x1fcc1f686cc9053 0x2cc069482b9036 0x15942ef482d8512)) (q (w 0xa742b185dc8bbf 0x19cc338482f8b12 0x148c419c5d91063 0x20de0598788906b) (w 0x1fca41cc46f092d 0xfec162483b8a86 0x20fe3398632907b 0x149423286718ce2))) (q (q (w 0x210e22684649083 0x14f2422c5810c5d 0x16242b188478d1e 0x14f2425c0d71093) (w 0x213e2b3884d8d0a 0x1a1c33748518cde 0x215611b852490a7 0x1a12421c8451085)) (q (w 0x215e29e862f0d0e 0x1a1c2e3485988ca 0x17ac316859490b7 0x217e15b885d821a) (w 0x1912430c8510a49 0x218e24986458ac2 0x16ea421c84301a5 0xc4c209485390a6)))) (q (q (q (w 0x219e110821890cb 0x104a434c1490965 0xca417c486b8716 0x662437c34710db) (w 0xd941624871850e 0xa0c426435f86be 0x15942c543658ace 0x21360b581aa8b17)) (q (w 0x206a439c1230329 0x19742c348758a82 0x9ac37848778b56 0x21ee2a0879090f3) (w 0x21f614182850ecd 0xd2243fc0b301a9 0x56c0cb486f90de 0x220e08380069103))) (q (q (w 0x16342d9c6790b65 0x38a442c10d03ae 0x8a41034887811e 0x222e0fe85189113) (w 0x2236148807301ad 0x1752447c1f503c1 0xa64126889190b6 0x16ac0cc489384da)) (q (w 0x19b42f348958ac2 0x10ce21982b70c56 0x1fe244bc1330931 0x135426148998a82) (w 0xa6c41380d69137 0x1a04318489d8512 0x3b435b489f8cfe 0x1e7439780069143))))) (q (q (q (q (w 0x1dac38e80068e5f 0x1d4c3dc80068e3b 0x228e141829a8ea7 0x177431ac6370c69) (w 0x180e32e8602914b 0x16fa302c6370c09 0x1a042eb455f8abe 0x1a1c30f48a78cfe)) (q (w 0x1722455c62f1153 0x22be2c188ad8d02 0x1c863c08721000d 0x1cce3d08733000d) (w 0x1a458c721017e 0xd0a459c7370f46 0x1a2c29e48b585b6 0x20f61fa883c8d17))) (q (q (w 0x176a2b0c5610b55 0x11243974895912a 0x11e429148b79166 0x22ee1ad82c49173) (w 0xb1439dc73b000d 0xab41578412917b 0x230634385ba917f 0x1752419c8330a49)) (q (w 0x19cc30b48c39182 0x231e1de8585118b 0x1612309c6870c25 0x213c2ea48c98abe) (w 0x1a32466c8a31197 0x16ae29e85ab0cba 0x15942d748cf8332 0x234646286008b5f)))) (q (q (q (w 0xb12469c133043d 0xf6c3be443f887e 0x19fa46ac7730ede 0x158c2c448d78d02) (w 0x159c2e3824e8ac7 0x8a43fb45898baa 0x19ec2c745c78ee6 0x69a2e2c10d0b8a)) (q (w 0x155c2da48d98092 0xada2abc59303b2 0x15742cb48db8bc6 0x7bc42e455d821a) (w 0x215c23141ef856e 0x22cc22387328b2f 0x40c083821e90bb 0x237e060873291bb))) (q (q (w 0x238615582af07a1 0x38a471c2850e39 0x225414d48e58092 0x17f634385fc912b) (w 0x1a0431048e78c5e 0x186230ac61511d3 0x16a42df46198c8a 0xb8615582e08b53)) (q (w 0x6aa2dfc1330939 0x9ac37b48eb8266 0x20a434248ed84da 0x9dc342c53d0536) (w 0xa2414386fc9053 0xaac158849e8dfb 0xa2441780d691df 0x20142e2823891e3)))))) (q (q (q (q (q (w 0x1c643aa80068473 0x1c6646e80068b8b 0x1cac003475591c2 0x11a4388472b8f32) (w 0x23ce23487f091bb 0x1cde39b844d0df5 0x23d623f848509e9 0x1d8a347c6370d1d)) (q (w 0x1f7a3abc75707b6 0x1d8e37487f90856 0x23de138815b04a1 0x106a47cc1b30539) (w 0x198a47dc2fd06da 0x1a1c32f46638ce6 0xaac15783c88cbf 0x14dc45382988793))) (q (q (w 0x198434085bc8d0f 0x23f61a58346914f 0x97226dc48309b5 0xa6247fc1f503f6) (w 0x162414c49018baa 0x16a62d4819a8b13 0x974131818702dd 0x241633c854c9207)) (q (w 0x241e08680050b1a 0x1492484c15502ba 0xfb4292490b8a06 0x243e2808714921b) (w 0x66a488c6810cc1 0x1a04320491382b6 0x190627884930cc2 0x12330c90f0e2d)))) (q (q (q (w 0x13ba2a6c54f0a9a 0x159c480454f8a02 0x5c22ddc20b0b76 0x8a43684171830a) (w 0xd8c1624901844e 0x2456091819a921f 0x14da2b2c5650b9d 0x8b448645cf8a02)) (q (w 0x245e03580e2921b 0x11ca48cc1230925 0xa72239c10908fe 0x1354262491b8452) (w 0x247e0b581a6923b 0x10fa490c2290f6d 0x14ec48a443b8876 0x22cc2268702887f))) (q (q (w 0x193a39bc737000e 0x62c0d349158cba 0x5140d3418b830e 0x24960e7824e9247) (w 0x1caa326c6810c99 0x932493c8b30896 0x30413149298aca 0xab4157841a9257)) (q (w 0x182e33c860a925b 0x19e42fa492f8bc6 0x24c628087ca8beb 0x1712499c7b7000d) (w 0xc4c20d49358092 0x98c0828902926f 0x24e60d986ae9207 0xb1249dc11d0415))))) (q (q (q (q (w 0xf441e582d507e2 0x24f616a83ce87e3 0x190a49fc38b0835 0xb6c1a446438ce6) (w 0x25061d682c48ce7 0x105a4a1c2f50795 0x245425f49458656 0xd861b088ba928f)) (q (w 0xd0a45dc0490691 0x1aec003494986ce 0x19f429c46bb8d86 0x24142f145678ace) (w 0x241a2f1c2b7000a 0x1a0e2c1c5039a 0x77c10f410f821e 0x24160ef8262839b))) (q (q (w 0xf2a238c47f08e1 0x250c1e8494b8716 0x155e2ab810c9287 0x13f24a2c9450835) (w 0x1a042c1494d83be 0x93c45780d4929f 0x21824a8c28d04da 0x215c23049538a02)) (q (w 0x2556474868890af 0x108c4abc53d080e 0xc0c2f14959888e 0x11bc27a42ff85fe) (w 0x104e18b841292b7 0x257610488c901ad 0xa624afc2770531 0x159c30f48339066)))) (q (q (q (w 0x253c3104567880e 0xde41b785e28c3f 0xc04052840a86df 0x193c32e86248c43) (w 0x1192327c4c1080e 0xbc1a880d5108a 0xa3405180d2929f 0xb141c2831492c3)) (q (w 0xb6c1e84963855a 0x259e211840a92cb 0x1182491c9230355 0x25a620488ab9156) (w 0xc242ad85d30bf5 0x136426145fb800a 0x25ae022834689b3 0x25b623288e70671))) (q (q (w 0x822424c84901a5 0x20fc23048c99192 0x231c06946178c2e 0x126241fc2910106) (w 0x1192257c131095e 0x2cc42448c7869e 0x14f4347861a92df 0x11824b8c3bd0d1f)) (q (w 0x25ce33f86810c62 0x14f24bac4230a66 0x10c442b49778d12 0x25ee211885692f3) (w 0x14f433f86810d11 0xada344c5330cff 0x1a3429e45ed8bda 0x186e31b861a8d1b))))))) (q (q (q (q (q (q (w 0x25c6041829112e1 0x14f412985650d21 0x18e42ef895e92fb 0x170e2f085c292ff) (w 0x260629e82090d22 0xf1a4c1c0f70095 0x20c069498585be 0x17ac3168668930f)) (q (w 0xeea287c2b70a1e 0x12624c4c633118a 0x111c4ba498b8262 0x179e2f382b692eb) (w 0x125a455c8ab080d 0x21a424f498d85ba 0x1a044bb4869892e 0x1a0612885c98b92))) (q (q (w 0x94a4bdc44712f5 0x2cc205498f8166 0xf4404683fe9323 0x17ac15b4993878e) (w 0x13f40fc85188bd7 0x8dc14c499589ea 0x124c09e84a8932f 0x24bc15b413d891a)) (q (w 0x189e31b8626925f 0x93a4ccc0830411 0x25fc23045c98b92 0x1d7e2a0875e92ff) (w 0x255629e89550811 0xf1a4cdc2cb0671 0xbc06a499d85b6 0x11ce1588472933f)))) (q (q (q (w 0x792238c10908e1 0x40c09a41e5820e 0xe36157838c826b 0xb7223ac10908e9) (w 0x41c0f142dd8556 0xe46157839083c7 0x5ba0b6c10502d9 0xab418a416f820a)) (q (w 0xe3e157838e862b 0x4da1c9c2af0725 0xaac16f41378206 0x78608381e085bf) (w 0x1462445c4851115 0x4140b94485890a 0xc66156831882e7 0x21b218bc2ad062d))) (q (q (w 0x12042594519855a 0x120e24184dc8967 0x5c2083c107111d 0x3f40b04171820a) (w 0x129e23c84a682c3 0xc22185c2a50615 0x3f40b14309854a 0x12a623c84a882c7)) (q (w 0x143226ec47d0a21 0x3fc0ec450d88fa 0x75e07f81d683b3 0x134a0eac0ff03a9) (w 0x11ec26844d388f6 0xe0e153838289a3 0xe021bfc2a706fd 0x3f40af4381854e))))) (q (q (q (q (w 0x4ae07d812a82bf 0xb4a094c0fb0251 0xa8c16842d38546 0x11ae080846a85a3) (w 0x2232236c10108d9 0x114c4164511889a 0x21b62238966905b 0x24ca444c2851111)) (q (w 0xa444c3474f8e9e 0x223e226887e911b 0x8e2442c0ff1109 0x41400342398e9a) (w 0x17ee15285fa820b 0xfc2449c2891125 0x3f448443f191c2 0x24ce148895c9213))) (q (q (w 0x25b217fc2a505fd 0x11644a7495d8896 0xdbe153836e929f 0x25a2421c44d1085) (w 0x4440034967888e 0x15662ac80048223 0x122adc55b0009 0x154c00245518aa2)) (q (w 0x162aa80048aa7 0x4322aac58d0219 0x1644086458d8b1e 0x16462c9810c8b1f) (w 0xada086c5950219 0x17a415b45938bca 0x14f6348853c856f 0x15da2b6c65d0ad9)))) (q (q (q (w 0x18dc2be45778c6e 0x15e62f085788afb 0x18ea2bfc5e10afd 0x19e42f745958cf2) (w 0x166633c85988bc3 0x15422cfc6790b3d 0x19ec2c645518cf6 0x164e33d85928b1b)) (q (w 0x163a2a9c66d0aa5 0x19b42f3458f8cda 0x179e32d86088bcb 0x1642002c65b0009) (w 0x196c15b45918cb6 0x17a631685f8856f 0x15622f7c62d0c1d 0x18b42f545598c5a))) (q (q (w 0x16962e985a48bd7 0x156a2dcc5d30b71 0x40c003455b8ba6 0x44e08980068207) (w 0x1a084c109000d 0x1c9400340f981f2 0x17e639c80068ba7 0x1a304c6fb000d)) (q (w 0x1d2c003460f8e7e 0x18de3a380068c5b 0x1a31dc6d7000d 0x1a6c003465b8e86) (w 0x46e393811a800f 0x11b2235c2a908d5 0x11dc235446d8552 0x11b623b846c88d7)))))) (q (q (q (q (q (w 0x11c232ec7a70e75 0x11fc23a44718562 0x426158810888eb 0x174a07cc72301f1) (w 0x1e942fc42a18542 0x46e3d3811a8ba7 0x183a2fcc7030c11 0x1ed431646098f56)) (q (w 0x18b63d886368c1f 0x196a31bc6e10c75 0x1a8c003463b8f5a 0x196e22b888c800f) (w 0x23da336c28d111d 0x115c4b8428b8516 0xefc068833e8cf3 0x23a44628603081a))) (q (q (w 0x19ee4bb868b0d1a 0x17fa348c3011335 0x84408345ff91d2 0x8461358298820f) (w 0x217a34dc30112ad 0x16da36bc4a3094a 0x234419f46fb8ab2 0x13dc1d584fc8e47)) (q (w 0x1c9630a840c8757 0x35c040807d0ab5 0x1ce613a855c8e4f 0x219a39dc8cb0539) (w 0xdb420b473f8386 0x17fe2ff84068e87 0x14ca3a3c8cb0531 0x235c20384eb096e)))) (q (q (q (w 0x1d2e2738536896f 0xeea3d2c06b079d 0x17ac32b47a780f2 0x219e0c1865789a2) (w 0x1634323c647094d 0x156c2f982d2911b 0x223e05084188be7 0xf2a465c0a10cb5)) (q (w 0x9b434248d186da 0x294215840891ef 0x24be497838092af 0x19624b4c143094d) (w 0x195426846598aba 0xb64256849689a3 0x25c623784c292db 0x145e28b838709e9))) (q (q (w 0x12724c3c08d079d 0x17c1c1499b85b2 0x14921c1c3b7077a 0x7524b4c52112d2) (w 0x18ac21a49a18402 0x1941bf44358bca 0x130a315c4ed09d6 0x12ea4d1c4d70622)) (q (w 0x192a4d2c327063a 0x25cc29b49a78aba 0x127c17b849892e7 0x98c13e816e9353) (w 0x26264c4846084fb 0x78a4d5c43108c1 0x78e131825f03ee 0xa724d6c8350531))))) (q (q (q (q (w 0x19fc29b49af8baa 0x26ce16583b69363 0x23424dac51f0a6d 0xc5c20c49b780d6) (w 0x26ee1c784129373 0xb124dec1df042d 0x5824dfc441087a 0x7922d0c58f0b42)) (q (w 0x270610f821d03ea 0xefa28cc3a70a31 0xb121bdc37b00fa 0xbe21fcc3f907e6) (w 0xa6217cc3ad065e 0x9b445149c384da 0x136618884d8938b 0x271e345866309d5))) (q (q (w 0x1a3c4d9c3771365 0x272603583d08d1f 0x223a197c32f0589 0x77c12e488f883a) (w 0x2736060825e9397 0x13d24e7c2730531 0xb6c24b49d1871a 0x21961d3886493a7)) (q (w 0x16c24eac18902d9 0xc220dcc1b90b1a 0x1e9a184c8db0bea 0x26fc20c45b187ba) (w 0x141c0e384ec8beb 0xedc00a82d28f4f 0xeb443249d78776 0x19c6338846090cb)))) (q (q (q (w 0x123a4ecc5930be1 0x35a4edc4a50242 0x79c44249dd8106 0x17ac334850c93bf) (w 0x278e187834293c3 0x22d2487c35d121d 0x20c41649e58632 0x27a626584e293cf)) (q (w 0x13c24f5c5b503a9 0xf6c23249ed8386 0x27c649a80e293df 0x27ce24b82fb10d1) (w 0xeea4fac61b0cc9 0xddc1db49f786ee 0x27ee280883293f3 0xefa4fec88304b9))) (q (q (w 0x17b24ffc4070c2a 0x149a500c1d50b72 0x1cc499485190a2 0x194630286509267) (w 0x1dea501c43112e5 0xe7c0f74a058a82 0x32409f817f064a 0x15143bd40cb8196)) (q (w 0x7be2a4877a82ff 0x25fa192c26b1199 0x8dc3be439f8862 0x5fe0bf877c919b) (w 0x228a4bfc16b04c5 0xa0c47b4a0784d6 0x282623784c891ef 0x215a505c4110691)))))))) (q (q (q (q (q (q (q (w 0x2bc2ad4a0d87da 0x8c44e74a0f8156 0xa640f88536939f 0x6c42aa41f184e6) (w 0x2c42ac4a11835e 0x6c40864a13815a 0x30420d4a15835e 0x97c0fb8262942f)) (q (w 0xebc1d384f49433 0x4dc0d543af88de 0x5c40d54a1b9246 0x1241a341718352) (w 0x287e1948318943b 0x1c8e16587231365 0x1c961bb87251365 0x1324262832d0629))) (q (q (w 0x288614488469367 0x352511c149026d 0x13b2512c0a508a6 0xd8c1a14a27839e) (w 0x197c337885486c7 0x10641d4832e90ab 0x782179c2f30836 0xcbe27e84f503f2)) (q (w 0x22ec50fca1f068d 0xd1c28c83ce9453 0x28ae26785348a33 0xb7a44cc26d1131) (w 0x28b61e883cb05ea 0xe2c27a81f909f9 0x28be0bb890683f3 0xe2c0fc81e109f9)))) (q (q (q (w 0x7e6047875483c3 0x1cba518c1330439 0x24042dd4a33811e 0x40c0d545bb8a76) (w 0xab445d4a35820a 0x12451a48bb8556 0x1cdc4938a379176 0x127c0a481349473)) (q (w 0xda43554135892e 0x28f60d987f31477 0x275626489d50985 0x42451fc1e10c1d) (w 0x127a521c8b71483 0xbcc1a24a4585b6 0xb6416242f38692 0x292616d8134948f))) (q (q (w 0x292e31d83130991 0x172c322849308d2 0x42429d826b049e 0xf422e5c123039e) (w 0x172c3044a0b9416 0x183c50582c705b6 0x4143aa871d03c2 0x171431b81090e42)) (q (w 0x238405080c1017a 0x49408f890683c3 0x36c0f0885c823f 0x13ba0f0c7371472) (w 0x16bc0ca45cb9222 0x29360e782069417 0x11fc24089d30ff9 0xb6c084813488ff))))) (q (q (q (q (w 0x19cc28c89648ffb 0xf04437451985b6 0x48c2e243c1874e 0x1c843a9826d0b76) (w 0x18b413185410a8a 0x1ff444181050c12 0x24b4071806b0116 0x28e40f088870e3a)) (q (w 0xf3a0f0c85d0e6e 0x1b2217bc2fb05ee 0x78449345bb81d6 0x130447d84f083c3) (w 0x10fc2d3864d1222 0xf3a21fc15b08d2 0x73c21f45a785b2 0x18243908a431496))) (q (q (w 0x24d438e8a4904c6 0x1d544418109020a 0x238406e80231472 0x1cdc0f0892701be) (w 0x9b414d41e190ba 0x144c27a443f8366 0x9f613e825c8a27 0xe3a39bc883042d)) (q (w 0x78445b47fd8752 0x217628087ea83c3 0x19e05380670191 0x221e262832d0991) (w 0x22de018803f0d2d 0x22dc382802d0d49 0x23ee165833c916f 0x212a2d5c5ab0335)))) (q (q (q (w 0x48c4674927807e 0x28e604183ba919f 0x1b8a521c2770dd1 0x292e3c187050146) (w 0x1e4438980a30de1 0x24a6494853c949f 0x15642d14a5184da 0x40c0d14a5382be)) (q (w 0x259a52bc10514ab 0xeac4454a5987b6 0xa242fc488b89ee 0x19c6338852494b7) (w 0x127a52ec9a905b9 0xddc52c4a5f858e 0x2986431862494b3 0x97a43dc87b0f2d))) (q (q (w 0x1822531c1650316 0xb1c16584a10b7e 0x17f4418833d0a4e 0xf6c232862f0c66) (w 0x3b439788b306a2 0x1cac3a780070eaa 0x38c0118043126a 0xa1c52d82210a76)) (q (w 0xa1c2e2423f847e 0x27c471823f0b7f 0x8fe1a887c4813f 0x299621184250ded) (w 0x83c12d82830f21 0x69c0d5818b0376 0x296c04f80dd11c6 0x1c6204fc2870b8a)))))) (q (q (q (q (q (w 0x8f411d809f0236 0x27e52d88e30112 0x1c8206ec11b0209 0x5942e2418b8506) (w 0xa1c06e818b0e33 0x27c471823d0476 0x8ee2a48790813f 0xc0419c423d8f12)) (q (w 0x29a6021800694cf 0x29ae20d8945062d 0x412536c2850d39 0x238a537c0c1125a) (w 0x23840824a718eaa 0x29d60fc88e294e7 0x17fe29d85ff067d 0x299437384310fd5))) (q (q (w 0x24c649887c694cb 0x29de35a85010d61 0x27da53cc53b0ce1 0x11a43bb46178c2e) (w 0x26ce0b589b294f7 0x1dfa53ec2850ee1 0x29943b14a7f850a 0x79c02e89a08ec7)) (q (w 0x2996180840a9343 0x12f2540c0bf082d 0x108c3844a8382b6 0xbec17a8838950b) (w 0x12c6258849885f7 0x1c2a41cc88b0431 0x16cc2aa4a878a92 0x2a2e18983449513)))) (q (q (q (w 0x218e23488630d19 0x1d62546c37713fd 0xf8c36047578eae 0xf8c35f47598f2a) (w 0xf8c3a74a8f8efa 0xf8c3644a918d76 0xf743fb4a9387b6 0x1b12549ca930da2)) (q (w 0x2a4c3ed87cf07da 0x2a563aa872e9527 0x6820f2c1e5042d 0x22da0d0c1510046) (w 0x13c21b5c36706d6 0x27d61bb89f713ea 0x5360a681490351 0x209615f83191049))) (q (q (w 0xc042348a610819 0x26cc3d64a618a76 0x18241bb82cb14c2 0x1c744a681330f6a) (w 0xa1415788bb0f32 0x29c408181090e5e 0x47405080c111be 0x1caa54bc0e314e3)) (q (w 0x1db254cc1031176 0xac423a4a9b807e 0x2a76157810288eb 0x28e24c8c4531321) (w 0x113c4fb4a3988ae 0x1886228862093ef 0x255a348c4510d21 0x11644cf495788a6))))) (q (q (q (q (w 0x21fe229887e933f 0x27721bdc45706f5 0x113451049dd88ae 0x104e45f84129443) (w 0x24ba47ac8f51329 0x11f44f0492f854e 0xa961528308932b 0x10fa184c4510d1d)) (q (w 0x3f4529443f850e 0xf0615783c08d1f 0x27fa392c4510e49 0xa0c52849e1889e) (w 0x47e07d811e93ff 0x1c9a36bc4790dad 0x22fc4dd472788ae 0x19ee22c867a9377))) (q (q (w 0x220a18ac3150985 0x11242d84a518236 0xa36146887e8b63 0x277243fc44f13f1) (w 0x114434d49dd8522 0x1c8e22a87228d37 0x2a324fcc0491451 0x15ac0204a29889e)) (q (w 0x103c18c40418aa6 0xeac24284f6881f 0x13de0118916890b 0x123a2b5c41d082d) (w 0x12545114a5388d2 0x1f2c1a886b4892b 0x1a541a886e2951b 0x2a7e16584908d2b)))) (q (q (q (w 0x204252cc42314b1 0xf3a550c7cb0596 0x14ec50142df85be 0x27e441282e08a77) (w 0x12644d484b285c3 0x27e62808a02904b 0x120a501c1030e6d 0x127a241c4c5110e)) (q (w 0x28cc4704a5d94ba 0x27dc3e74aa38e5e 0x1f723fac7f50fbe 0x1302552c7d90a02) (w 0xcb426d4aa78602 0x183c52c875289b7 0x2aa60ef888a94b3 0x183a555c37709d5))) (q (q (w 0x46c0814aad8a02 0x17462c885d0955f 0x1dba558c5010ef9 0x5ac52a4a8f951e) (w 0x2ad6038855a9567 0x90255bc1c1034d 0xbd44a04ab98132 0xbd61e583d111c2)) (q (w 0x15aa4a0c133042d 0x19fc2e7456b86da 0x118444f85ce8cff 0x2aee2b584ee913f) (w 0x82255ec3db10ad 0x15240f04abf839e 0x211c302833e9583 0x7ec0a380dc9587))))))) (q (q (q (q (q (q (w 0x1b9a0fdc21f0432 0xc043ef4ac58146 0x2cc5624ac78f7a 0x20c03986c4958b) (w 0x1e2450686c08d8b 0x109439941e183c2 0x2932506c6371166 0x2cc36a4a4d8506)) (q (w 0x1d43b74ac98152 0xa32362c6c50d7e 0xb4141819710ee 0x282e505853c8edf) (w 0x105a3b7c15b0edd 0xbd61c5894505ea 0x28ba565c0830415 0x2b360cc81950032))) (q (q (w 0x1ef22e4c2830b91 0xfc06b4acf807e 0x1fd630d87f495a3 0x2022569c2930bf1) (w 0xcf419d82cb0602 0x1cee114873a95ab 0xac415782bd11e9 0x2b660ef84f895af)) (q (w 0x14d256dc043156d 0x10b42f54add8302 0x1ce6139873895bf 0x2b86217842d0bd9) (w 0x2b7a463c3e9118d 0x4cc39b4adf885e 0x2b96175852095c7 0x762573c0130251)))) (q (q (q (w 0x53c39b4ae980ba 0x1cde44b8133104a 0xd1a544ca8903a9 0x245425e4aeb8046) (w 0x2bb60cf8a96897b 0x12c2577c0af0a99 0x163c26844b1825e 0x163e226874689a3)) (q (w 0x2bc626b830f098d 0x131e26b8311098d 0xe3226bc0a101c5 0x6a2579c4fd0756) (w 0x1fc2a64af58046 0x6960a881a495ef 0x137257cc2210b1d 0x16642aa4afb8732))) (q (q (w 0x2496141892495fb 0x2be6136828315f1 0x123c24982e70951 0x2bbe0558aee95ff) (w 0x1ec57b4b018aaa 0x117e1f4845e95ef 0x24a2581c4230a6d 0x11aa494c28302b6)) (q (w 0x2bec2784b058b2a 0x19ac2358afb89da 0x16562aa855d0b2a 0x434235850509d9) (w 0xcc2ac466b8c7a 0x54c0ca4b078072 0x1c1e3628706832b 0x277a584cadf1429))))) (q (q (q (q (w 0xa0c128824d00c2 0x2c2e23484f093bf 0x134a0a7c14f1315 0x193426046598cb2) (w 0x2bfa4c5c46912ee 0xfc1464aff8c96 0x2c3e5838a14961b 0x762588c2290db5)) (q (w 0x108c3f446fb8df6 0x6cc48d4b139042 0xf6c1a887c8962b 0x2e258bc46108c6) (w 0x66a05cc5530af6 0x1bea43bc0d710ee 0xa7237dc0ff00c2 0x232432d4b19836e))) (q (q (w 0x174413c48c98106 0x174613b86e284f3 0x2e258dc2230aa9 0x1aca58ec0350076) (w 0x2c5e58b846107b6 0x2c7e37a869513dd 0x10c44108a8d13dd 0x1aba4f7cb17163e)) (q (w 0x175447c423f847e 0xd443dd4b17909e 0x26c621189b0963f 0x1afa54dca9b0dfd) (w 0x2e2466c901119a 0x1e435c4b218e62 0x1af2591c3b10d8a 0x1d456846bd850e)))) (q (q (q (w 0x6f409681a8964b 0x189c1da8408837b 0x17ee18e85fa964f 0x215c4238b271091) (w 0x1acc114869c964f 0x2ca614d82990366 0x2cae35a84230d51 0x2852542ca850e2d)) (q (w 0x2c9a596c2310bd6 0x4c40f24b278166 0x158c0c8828c83cb 0x9b442388f70d02) (w 0x11e42904b2f8166 0x88410e4b3188fa 0x2cce0cc829d023a 0x1f363e680830ee1))) (q (q (w 0x219a59ac0ad0bc5 0x219e29985370646 0x2cde15882ab092d 0x165c474831b0815) (w 0x1d4a59cc42112ee 0x1ce45704b3b8846 0x2cfe0598766967b 0x4d25a0c1b30edd)) (q (w 0x21a5a1c2b10556 0x16640954b458ae6 0x16a41064b479422 0x2cbe1448b2e8b53) (w 0x2de2a9857b016d 0x2a7a22fc34f08bd 0xf6c293457b8246 0x2c4437a4a9f8452)))))) (q (q (q (q (q (w 0x1db411487c89623 0x225614388949693 0x1d1440087af10bd 0xb2c23486408f5f) (w 0x217e0e1820c8c83 0x18824c7c15b131d 0xc1c2064621884a 0x61406e43078162)) (q (w 0x2d360918a529697 0xa2a5a7ca5115e5 0x208437a87150146 0xa3438b4b518f2a) (w 0xfc3804b538f2e 0x4245a74b558f06 0x2d66165880a96af 0x25c25adc3ed0f29))) (q (q (w 0x20824b8ca090312 0x1b025aec6d307da 0x10c437a4b5b96b6 0x20ac2304b5f9042) (w 0x2a9429b482b88b6 0x27525b0c7dd0fb6 0xfc5254b638626 0x1faa5b2c0d701a6)) (q (w 0x2cc3f54b5396a6 0x2b4c5b24b678f2e 0x2d465a8881696cb 0x1f1e3e383510d61) (w 0x11fc4f98a9d1339 0x2da6412848705b6 0x125a0f2c11703c9 0xb6c1e744818902)))) (q (q (q (w 0x2d5405987ba96d7 0x2b4c06b80d3007e 0xd24156886e95a7 0x2db608284c890df) (w 0x1f5e36683dd0fad 0x183c51986170e65 0xcac2074b6f80d6 0x103e02485f88657)) (q (w 0x1aea5b8c0e10bf1 0x22435d4b738116 0x2c8e0ff8b2296eb 0x942127c283049d) (w 0xa0c12942518506 0x936141824c84a7 0x23ea440c2831101 0x114453348fb88aa))) (q (q (w 0x1136226896094cf 0x231a183c453060d 0x23c2fc44538896 0x231e14388f8811f) (w 0x7ea32bc47b0cad 0x11ec26841fb830e 0x232614888c889a3 0x20fa22ac4551649)) (q (w 0x1e7c590445788ae 0x20fe1438b148f3f 0x1962467c28f119d 0x24b42fa465988f6) (w 0x23e6141897c8beb 0x1cea4bec44f15a9 0x3fc0e2473b850a 0x116622c8926838b))))) (q (q (q (q (w 0x185a340c2830d01 0xa3c2d44617888e 0x249e2288ac28b53 0x2b2a224c44913dd) (w 0xa0c55f49ef8522 0x112e225845e957f 0x299222fc2911331 0xa4c22a445188a2)) (q (w 0x263e141898e88ab 0x163a227c44f13e9 0x111c4d8458f8512 0x11661498458888f) (w 0x18dc3a789f90ea5 0xd4419d49998c1e 0xea416189b89363 0x1e6a4dcca6b071e))) (q (q (w 0x27d615187b310fe 0x12da0c2c18502dd 0x209225bc8e91222 0xf6c3c449f98266) (w 0x144f547858f0a 0x4cc4778ae293d7 0x1fe41ed87dc94cb 0xaac15e89929587)) (q (w 0x1e9616387a49597 0x274c522814916d1 0x2c56051824e95ab 0xf4c468427184e2) (w 0x166c001812a91a3 0xe07f858d110a 0xc23b847b1505 0x66c0be81e90272)))) (q (q (q (w 0x56c440898f04a2 0x161c456864d0ac2 0xd22001c0b30b06 0x161e15582ad0096) (w 0x3722c6c7850f29 0xabc565478582ca 0x4142414a838572 0x2b2e11b86ba8907)) (q (w 0xa5436985cf0d9d 0x39431b4b21846e 0x1ce450a8684964b 0x128c42b8ae115be) (w 0x2dde0468a9496d3 0x2b5c0848aa91405 0x29d41ed872e96f3 0x2df6046872e96f7))) (q (q (w 0x18da5bfc0890bf1 0x10744c44b818176 0x262620d841906da 0xf4c1ed83cb0e5d) (w 0x2e1651987549707 0x1aea5becb7d0d75 0x44c55c4b7796ee 0x2a0c5bb8a03021e)) (q (w 0x110c20b4ab98762 0x2e1e13f89fc96ef 0x163c2e4806b0e7d 0x2c5a39fc2831092) (w 0xe9c16f4b17850e 0x13c216fc3910582 0x28021c8c0ff0202 0x1a24276837d0646))))))))) (q (q (q (q (q (q (q (q (w 0x2b0c5528273096e 0x1a2c331897716c2 0x1f443cd884f0cfa 0x2af43974a018fb2) (w 0x1d4a55ec45b141a 0x28042cb4b6192f6 0x1f643ea842308d2 0xf941f48ac30fa6)) (q (w 0x7fc500cb6107b6 0xddc5854b8988b6 0x1ed40e186091617 0x2e1c13e879d0f5a) (w 0x2ae41218abd1712 0x16fc345866308b6 0x1a14596829884fb 0xddc1db826505c6))) (q (q (w 0x1f7440f875113fa 0x2cc420f84210f72 0x215c42c897b13ea 0x1a2c41888470c36) (w 0x165a3dac84f0baa 0x1f44552842310ce 0xf941f48ac30f36 0x171422d87b507b6)) (q (w 0x12d42a0884f0cfa 0x2ae42df862d04fa 0x9dc4cc427d88b6 0x25f23dac7530c6e) (w 0x2a944988a7706a2 0x8c0218b2114f2 0x38c47285fd11ae 0x11845b7862f0c62)))) (q (q (q (w 0x39459d82890bf2 0x2dec14485f90f6a 0x9f42a082890bf2 0x2dec52d40438c5a) (w 0x1ed653a8a5a8bfb 0xab444140438086 0x25f60b582630992 0x10c2a0845b1401)) (q (w 0x7fc121847312fa 0x116c55c862d04fa 0x10c2a08b788087 0x8d45b440438c5a) (w 0x14044a989cf0a42 0x213c2ea868b1062 0x10e021873284fb 0x2c6216fc2df1459))) (q (q (w 0x2ae43974a01846a 0x24742424a2d87b6 0x42408281131106 0xa5614a8a7894ef) (w 0x1cbc0c583db16c1 0x2ae431685410086 0x60436b404388b6 0x23dc4e785210a6a)) (q (w 0x1754216850104da 0xc84427867d0cde 0x29e6141885910ae 0x4b60df812d0345) (w 0x273c33f83e91611 0x1754136827d11ee 0x12420dfc283109e 0x10c3994abd85c6))))) (q (q (q (q (w 0x2c6649689fc8087 0xdb435e885509d5 0x1b6420e8a8101ca 0x11a4280853b12e6) (w 0x1d843ae87650eb6 0x14ee14485f9050e 0xe3a35ec0df1469 0x105c20c83170586)) (q (w 0xc5e49686bd11ca 0x14ec18b80cd1331 0xa242fc8b1904ca 0x2a841db40cd8086) (w 0x14d425089e8862f 0x6b4556838f8a42 0x1a141a5866f0cfa 0x9943168859109e))) (q (q (w 0x1d4c021892d13fa 0x9f430740cd819a 0x174c30480f90542 0xc4c18b427d8b8a) (w 0x186c20b841906da 0x1f7442b8847083a 0x3344be85bf04fa 0x2ae2066c04308e6)) (q (w 0x1d5a066c0cd08b6 0x116c14386fd14ea 0x14dc584868484fb 0x1f4455289cf04ca) (w 0x2b0c58c872d0f36 0x17541f483db08b6 0x171455c884f0cfa 0x334021845b04fa)))) (q (q (q (w 0x10743a189c684fb 0x2a943ea867f08d2 0x2ae456187d30fb2 0x116c4fe82650bfa) (w 0x3341ed8043125a 0x3344be827c819b 0x336316854108e6 0xfb45c1808d0d75)) (q (w 0x183a13ec3db0e5e 0x174c07c82a1037e 0x171430487210ea6 0xa5444f41bf819a) (w 0x215436042958a02 0x1b741b680e509d6 0xa5420e8431082e 0x1e3c2fc850108d2))) (q (q (w 0xa243c687930f2e 0x2b7434243178506 0xaa457087390aba 0xbac1b689c70202) (w 0x8d42908b31082e 0x19bc33e841d0462 0x213c42b885912a6 0x14ee18b82a98a02)) (q (w 0x43408e8abd15bd 0x12fc0a881570346 0x8d4297851d05fa 0x273c14c838f0832) (w 0x190c326841d0696 0x6b42ea866f0cfa 0x1a2c4bb885710b2 0x205413688f7109e)))))) (q (q (q (q (q (w 0x203440187b30e92 0xe3e18b853b0f26 0x55c14c82350cb1 0x130425d8505048a) (w 0xdb417e89c709e2 0x107419084170832 0x11a42ea86630c9a 0x1a2c4bb885710b2)) (q (w 0x207c3cb8819109e 0xc5c1c788110ea2 0x25741a8869e862f 0x1e0c073872f0596) (w 0x1b7417e831303f2 0xa5420e84310832 0x1e343c987970bf2 0x1f1a14ac2830512))) (q (q (w 0x1064367831301e2 0x175420e86f3132e 0x213c42b885912f2 0xa54154879304da) (w 0x3340df8753062e 0x116c516862d0086 0x20e2066c62d0a82 0xeec03581091106)) (q (w 0x62c49688470c36 0x1cbc1ed8b790e5e 0x33420b836d0716 0xe2c13e41bf8086) (w 0x33442b83db0e5e 0x10e0df841d0086 0x3340218b790315 0xd0a021c62d0a82)))) (q (q (q (w 0x296439740cd921e 0x116c55c80a10e66 0xa2433f41bf8086 0x183c3a982770862) (w 0x2fc06086370bf2 0x1d4c4bc863684fb 0x3e453c4295817a 0x183c3a982a10c12)) (q (w 0x86a154c27d0e42 0x1c843a985f915f2 0x2e145be88830206 0xf6c1f6872f1506) (w 0x116c0df827d0552 0x5d444241bf8086 0x9f645f8b6c8437 0x6fa154cb1f0d51))) (q (q (w 0xe320dfc62d0a82 0x77c4a683ab1572 0xc5e23881bf08b6 0x2d821c7c5410ea5) (w 0x1cbc1ed85410316 0x2ae418b862d0e66 0x9b439f431788b6 0xa5439085f90ea6)) (q (w 0x28439783db0316 0x6fc2a0804316f2 0x116c55c862d062e 0x150456b8a768087) (w 0x10e31681bf0086 0xd1a0dfc469154d 0x1504410429586d2 0xeae021874e862f))))) (q (q (q (q (w 0x1e1225fc31305e5 0x14760d481ab0296 0xd6c1b0838707e1 0xaac156834287e3) (w 0xabc15583c68a5f 0x87c04482408a77 0x43c08188831406 0x2b0431642418226)) (q (w 0x120624089f28bfb 0x40c35ec1091489 0xd861c283608d9f 0x18b20a7c14f03c9) (w 0x2c8c38341e58a92 0x1bf607688cc8db3 0x104a383c1c71111 0x120a1c4c2c30712))) (q (q (w 0x43c41244138222 0x1cb608481030907 0x291a209c1090825 0xd2239fc8230a76) (w 0xabc19747438632 0x135418a47498562 0x17f40598408862b 0x118a26ac82d0c3e)) (q (w 0xa0c4e144638bfa 0x1d6e073869e8eaf 0x26d23aec5fd11ed 0x25dc42b858f11ae) (w 0x48c2d547618bfa 0x48410545ab8bfa 0x17f42cb47658456 0x1e162fe88568b2f)))) (q (q (q (w 0xd923c9c031000d 0x7040d443658bfa 0x1ece11885548f37 0x1a12230c5fd08c1) (w 0x17f43a346858bfa 0x17462e887ca8e8f 0x96a3e3c3e5125d 0x10a3eac883020a)) (q (w 0x10c3ca47d98bfa 0xeb44c240438bfa 0x6b452a43a98752 0x1a2e2fe868a875b) (w 0xa7239dc5fd0e75 0x17f442743ad875a 0x2552411c62f102b 0x24c43e448398bfa))) (q (q (w 0x19c62fe8670909f 0x87c11081c30b11 0x34a2c4c1331462 0x17f406b40d38bfa) (w 0xede2fe83b681af 0x352232c5fd08c9 0x17f406c40d58bfa 0x102e2fe840a81b3)) (q (w 0x101a204c5fd0811 0x17f41de44078bfa 0xefe2fe83be877b 0x10321ddc5fd0775) (w 0x17f41dc440d8bfa 0xcee2fe833a8773 0xce219ec5fd0679 0x17f419f43398bfa))))))) (q (q (q (q (q (q (w 0x21562fe889c867f 0x23c2425c5fd1095 0x17f441448578bfa 0x159e2fe85669053) (w 0x254a442c5fd12a1 0x17f44b0489d8bfa 0x23c62fe898091cb 0x14f2430c5fd10c1)) (q (w 0x17f44bb453d8bfa 0x211e2fe884691ef 0x23e2346c5fd0d19 0x17f41c148f98bfa) (w 0x21262fe88488707 0x275a327c5fd0c9d 0x17f442c49318bfa 0x25462fe89fe90b3))) (q (q (w 0x271a431c5fd10c5 0x17f442049538bfa 0x1a262fe86889083 0x172233fc5fd0cfd) (w 0x17f449445c98bfa 0x25562fe898a9253 0x2c9a4aec5fd1415 0x17f446749618bfa)) (q (w 0xe7e2fe839e919f 0x1a024b9c5fd1671 0x17f441546818bfa 0xc962fe83249057) (w 0x24ca4bbc5fd165d 0x17f443b49338bfa 0x26062fe89b090ef 0x21424c2c5fd1355)))) (q (q (q (w 0x17f45b248518bfa 0x265e2fe8ad29317 0x12da4bcc5fd12f1 0x17f444f44b78bfa) (w 0x26662fe8b16913f 0x2b424b7c5fd12dd 0x17f44c449ab8bfa 0x22ae2fe88aa9313)) (q (w 0x211a1d5c5fd0755 0x186c1de45fd8c4e 0x1b1436c86fe9363 0x16a609185a88d8b) (w 0x14564e88515169d 0x102236cc0c31259 0x35a4dac58311d2 0x1e9419e49c3805e))) (q (q (w 0xf9c1f585ec8f4b 0xa34413875687cf 0x281c41380d487d7 0x108423149c78146) (w 0x28c06a49d1869a 0x27a6036855a93af 0x27ce1cb80630bc5 0x15e1d180570bc5)) (q (w 0x74009813b145d 0x3540cc819700b6 0x7b42c585af01ae 0xe8e473846283db) (w 0x177c14e81ed0535 0x239e2b180d283db 0x27fe2ef85af1665 0x364503c58b0a79))))) (q (q (q (q (w 0x28b646b88f69417 0x23e2517c1ad0d09 0x287c1a44a4782b6 0x2966081821c943f) (w 0x2a2253cc16b1435 0xa0c27884eb03d6 0x2a26099849e9507 0x21fa550c3771071)) (q (w 0xddc2064aa58c36 0x2ae62348816955b 0x1c2a30fc61f0819 0x1dbe35587f10ede) (w 0x196a55ec1cf0f21 0x12ac59b4ac1915e 0x1c9401184d68957 0x2cdc4c644d78e46))) (q (q (w 0x2cc30f828c8e47 0x1c9640a89ae8c3f 0xefa4c6c0231095 0x84437449af86ee) (w 0x5ac1d64ad18f12 0xf8c03a83ba95a7 0x2b7630d884680eb 0xefa473c8e70b81)) (q (w 0x170c29e4af995ba 0x211c2b180d49613 0x172c47b4b17807e 0x10341838b348b97) (w 0xb244748429084e 0x19ec47b869b059a 0x11dc4a942c98602 0x40426042cd88fa)))) (q (q (q (w 0xa8c1644b1981fa 0x2c641bb867b059a 0xa8e18088f70c9a 0x103406c8337077d) (w 0xb26301868c81b3 0x1182166c9470d19 0x245434649478846 0x4de09b81a2963f)) (q (w 0x155a590c4250b2d 0x5044464b2383d2 0x2c9e1148746911b 0x165a166c3010599) (w 0xc042064b2d8846 0x1dc43b6877906ee 0x28b65168538965f 0x241a599c02301a9))) (q (q (w 0x94400c800d02ae 0x211c2b1884901aa 0x241e14188f7115a 0x2cd61ea83d90bd9) (w 0x165a348c2c90d21 0x9ac3404b398862 0x211a5b0c0a9169f 0x2d9616589b19362)) (q (w 0x1a22516c26d1459 0x6dc3d94b698a02 0x2db614d8299036a 0x8425b7c36f076d) (w 0x135a5bcc0cf14b6 0x296c47b44d78602 0x2c7e58f84c096f7 0x21fc1de87cd0e11)))))) (q (q (q (q (q (w 0x2df611487948e13 0x2e0e3f380b30f21 0x23e25c2c32709a1 0x230c3ab4b87839e) (w 0xa0c4e348c3957e 0x2e26133810c938f 0x352503ca070519 0x88c11282691602)) (q (w 0x1c94342858b00fe 0x1552580c53d1096 0x34457b824f04ce 0x23c45778b1a9717) (w 0x15940e28b8b1092 0x6045c241c58a7a 0xd401d81c49637 0xa745808269044a))) (q (q (w 0x71640a85d50536 0x4fc10382450531 0xa442fc42458272 0x69c0a2884c8523) (w 0x2ec12f414582d6 0xfc19f425f84fe 0x223e17e888e9603 0x2e2e10c81c30b91)) (q (w 0x4b40d181bb14a1 0x1514316412d83b6 0x29461a4879883b7 0xeea479c8f30fdd) (w 0x1a2c46287850ad6 0x26be16589ae8ad7 0x1fca5c6c287108d 0x2a1438547d78fae)))) (q (q (q (w 0x8fe11f87f2950b 0x1c5a5c7c5970fe5 0x2e463cb86f713ae 0x2e2a4b7c28312dd) (w 0x14bc3cc4b8b80d6 0x258621189609727 0x51e0a388ff01b9 0x1ec25cac13314b9)) (q (w 0xa445054b978956 0x1e41de4291819e 0x16fc51b85f880f3 0x33c52d4a0b8e56) (w 0xab41a44a0b9416 0xca41a34b998556 0x2e2c42443298692 0x2e6e1b683b69717))) (q (q (w 0x51e4828187028d 0x41408482af1299 0x87c0a389ca830f 0x11820a3c1df0432) (w 0xf6c232490587b6 0x26ae14989aa9397 0x275a439c28f10e5 0x17fc50549d78506)) (q (w 0x84614182108bff 0xc92538ca7114b5 0xa4c43b43258506 0x21de067898a8527) (w 0xea24c5c0cf132d 0x46c51a43a98582 0x168607e85a08237 0x28b2446c4791119))))) (q (q (q (q (w 0x298450549978506 0xb8602482e0945b 0x2ca2153c2a713e5 0xec438449f3850e) (w 0xe14180028e13 0x7b22c4c2830b11 0xa1c4ff41ed8512 0x146e28d87d893ff)) (q (w 0xea2147c28f0b55 0xa243b043a9857a 0x16ae07886b48513 0x1bfa3b0c3db0ce1) (w 0x6bc44647d98452 0x2296452890494c3 0x19c257ac1ad15e9 0x9bc515422d845a))) (q (q (w 0x10342748aa684df 0x1d4c4c286368ce3 0x2ca611387469457 0x2e7636380730ee1) (w 0x2084369890d0efd 0x8a44784b9f8ff2 0x1b0411b87949743 0x1eec05987829747)) (q (w 0xd442cb4ba58e0a 0x2e9e0f386fa8b2f 0xe560318395125d 0x1d9a497c7d90e29) (w 0x8a440d4b7d96fa 0x1cec40d4ba98ef6 0x8a43ab4bab8ef6 0x1c2a5d7c7e9175b)))) (q (q (q (w 0x194419f4acf959e 0x108c3e54651954e 0x1c4c01f87c49763 0x1b7413b87969767) (w 0x9b414448ed91da 0x2ec65d887ba976b 0x1ff620c87fd0835 0xa3a152c31b0549)) (q (w 0x2a644264bb78046 0x9b40e7881e9533 0x1f12128c25104a6 0xe8c47d425396b2) (w 0x207e011833e8747 0xe2c441810909f9 0x239604188e496b3 0x1184232834f15c1))) (q (q (w 0x7c40c085549773 0xa6c14c813f0a72 0x16860ba85a09777 0x2ef6127824d003a) (w 0x2efe35c82370e29 0x10ca065c2e90195 0x246c40b4433864e 0xc0419d491b8ef2)) (q (w 0x29456486dc9783 0x34a562cac50f0e 0x9ac37149b5936a 0xc960d983249593) (w 0x1dc25e1c15b0d01 0x20c5d04b3f967e 0x253427e871d0386 0xabc3ce87030f6e)))))))) (q (q (q (q (q (q (q (w 0x11225d0ca5b0562 0x10941544bc58a5a 0xaa63c288590d2a 0x5ac15882ad0991) (w 0x2f12569cad30d2b 0x296c53a86a70a8a 0x13fc56c86b0978b 0x101c29b836d06ee)) (q (w 0x18bc31888a911ae 0xcc45e286ae8c63 0x29d43538631018a 0x29b4141869f14b6) (w 0x18c6180842b04ee 0x18c435585490d5d 0x28440ca85548c63 0x12ea0cac223044a))) (q (q (w 0x123a353c31b0646 0xf2a09dc1430276 0xa62536c38707ea 0x11a43c64ad99202) (w 0x29ec3bc4bc58f1e 0x2f1e1ed885894f7 0x21ca024c0491435 0xbb402b487382b6)) (q (w 0x2f2e32584a89793 0x58a5e6c605067d 0x220c4bf4bcf8b46 0x7416785e297a3) (w 0xb8c1be8373154e 0x11a4228833f0d4e 0x180c1808bc10d36 0x211c313868d122a)))) (q (q (q (w 0x125c295848086e7 0xebc17d82c48903 0x6cc01681ec85f7 0x13b41bb885c875f) (w 0x2aac3e8449789e2 0x11f423b87e11006 0x1fac41486e68a57 0xb438945e3955a)) (q (w 0x21643fa46af8d5e 0xebc29e46e7908e 0x1d5c413882c875f 0x1fd60ef8af28fa3) (w 0x111a401c1090991 0x147e3a387850a3e 0x241a24cc4e10931 0x17410087750ed2))) (q (q (w 0x21240db81e701fa 0x1d743a386810b92 0xb120f3c26d0506 0xb1616d847f0652) (w 0xcc409987b514b9 0x42414385c51416 0x2da23fc2850e3a 0x259c03780770606)) (q (w 0x1de1bb86171156 0x282c21183510745 0x108c07488b2816f 0x1de1ee80768607) (w 0x1ac434986990d42 0x33c5058283016e 0x314397842314b6 0x8c07380e514ea))))) (q (q (q (q (w 0x62c05d814701c6 0x296c07488b314b6 0xc041818a28816f 0x1fd4165863b0c1e) (w 0x1ac0848a331366 0x29d45058331016e 0x2de2008a5b0316 0x1fd421180770c1d)) (q (w 0x28cc07c82a11166 0xa0c200810916ea 0xc0e52d80cf1416 0x20321d1caed04c5) (w 0xc0c2118077028e 0x33c50582830fde 0x1cf43d487d314b6 0x39436580e908fe))) (q (q (w 0x2ec4718a75016e 0x11fc52d80c50316 0x17fc27b89e080ef 0x4ec0db829e816f) (w 0x198c31880671506 0x2b6c2ef857f0c8a 0x5ec31486250c46 0x101c2b3862d02a2)) (q (w 0x10ac1428a5b0c9e 0x282c180846904ee 0x1924321813c80cf 0xf8c19f85eb0c02) (w 0x38c26b802307c2 0x2dc213842908d2 0x282c18082cb06ee 0x29c410f413b94b6)))) (q (q (q (w 0x183c1bb8066827b 0x174c4d987f50c76 0x4245198b7501f2 0x282c19884010c12) (w 0x18dc52d8a7508fe 0x189c203406780ee 0x2c2c1bb83010cca 0x1824397860f0c76)) (q (w 0x7ec12e429f8386 0x11cc4d9829f04c6 0x282c1988401028e 0x4f20fdca5b14ea) (w 0x4240e689b3053e 0xcc420081fb14e2 0x296c53a847f1416 0x1d8a0e6c42b00ce))) (q (q (w 0x100405b813b1142 0x1b7c375852d14b6 0x282c18083770596 0x11cc37989b30dde) (w 0x1b941988401028e 0x282c3768a5b14ea 0x296c03381cd1702 0xa1438e807708fe)) (q (w 0x1de141823b00cf 0x1e2414185450085 0x1e4443e847f00ee 0x1e22021c28300ce) (w 0x10c2df40678a92 0x40455387408087 0xa4577407781fa 0xa614180d701a6)))))) (q (q (q (q (q (w 0x17b205bc3db1309 0x1e1442c841f069e 0x211c31a89d107ce 0x6c411987248277) (w 0x212402f840c828f 0x7364238627015a 0x7ee16583db0779 0x2ce43a3857d0195)) (q (w 0xa7e218884712f2 0x9c4181c8af13ad 0x1e61f1807884e3 0x3661bc807d01b1) (w 0xf9a1bcc1f511a5 0x1ce459343bd93d2 0xf8e518851a87c3 0x1e121f3c2eb1119))) (q (q (w 0x43456f85eb07ca 0x28040da835506a6 0x11fe40a85d5139e 0xd1a26bc1330a35) (w 0xd8a24ac1a9092a 0x91c47842d785ae 0x13c2123c8490e8e 0x15342f281cb06ea)) (q (w 0x134c32c86530caa 0x6c00881810282 0x294c0cd895d05ce 0x1a34322853d0b5e) (w 0x2c7c18f88f71222 0x70c4a041cb88d2 0xb261648a66863f 0x29921b1c5490d99)))) (q (q (q (w 0x1e944e143758442 0x108446d44d3805e 0xbc3b644f7883e 0xbc3e4457f8d3a) (w 0x3043fe45e58d66 0xd8e03983628bff 0x1e6227ec4fd0c1d 0x180615582ad1292)) (q (w 0x1eaa21bc437117d 0x12143074617966e 0x18a607286f4890b 0x172441c867d0e95) (w 0x25dc3c14631902a 0x193e58b87cb0f76 0xfaa329c18109a1 0x9b412743eb8046))) (q (q (w 0x2b406c424f8166 0x73c1118bbc81b3 0x1e4c3954655827e 0x1c0c01f87988cb3) (w 0xe2e1c5860e8ccb 0x183a0eec1dd0c1d 0x13e430744f589ea 0x13ee27d860e89f3)) (q (w 0x11d2237c46f0c1d 0x13cc307447589ca 0xe1e1c3860e89e7 0x183a1c9c4e50725) (w 0x24fc30741df83be 0x11ce27284728d27 0x183a350c94d0c1d 0x145c30746b191ea))))) (q (q (q (q (w 0x1b2e27289ba8a2f 0x183a36fc4e51381 0x2aa430746e59116 0x1bb64de860e8dd7) (w 0x183a377cad70c1d 0x252c307432f865e 0xbd617a860e8de7 0x183a3a5caf30c1d)) (q (w 0x25c430747939412 0x1ea64ad860e8f4b 0x183a3e9c4e513e9 0xfc430747fd94ee) (w 0xb7e27282de87e3 0x183a0a7c4e5029d 0x21ac30743898712 0x1cfe39f860e901b))) (q (q (w 0x213a3a4c7490c1d 0x13944dc484f89ca 0x21ae5ab860e90bb 0x183a28ac5150c1d) (w 0x61c30745138a26 0x78e27281e2830f 0x94243ecb590c1d 0x2e84307425189ca)) (q (w 0xbee17d860e9117 0x183a295c4e50a55 0x1fd430748a194da 0x1b9e27286e68c1f) (w 0x1e42272c4e50bfd 0x10c53f45ff90f2 0xc04338404394fa 0x1fd65ae87f88ce3)))) (q (q (q (w 0x238c1b685fd0819 0xc0405081f909fa 0x26cc31d88df0e56 0x220c08480c1146e) (w 0x1c744718b2890f3 0x33c16f808f16e6 0x99443c80c1146e 0x23c29f8824811f)) (q (w 0x42405d82810a82 0x444081810f0226 0x23e082888304b6 0x1202070c0e111c1) (w 0x286c59b853b09c2 0xaac08480e1034e 0x23c2070c1f9011e 0xa060358b73044e))) (q (q (w 0x23c431389150ce1 0x2dcc11388470d1a 0x95c47084fd00d6 0x1cac05080e102a2) (w 0x28dc4d9863b11be 0x23c15781090182 0x23e0fc871d050a 0x1824113893b093d)) (q (w 0x2384234806b16e6 0x5440828b1f0556 0x7fc047830103c6 0x1cac345855f0212) (w 0x78a070c285146e 0x23c070873314de 0xe2c53540e183fe 0x220c14088e0844f))))))) (q (q (q (q (q (q (w 0xabc08242818386 0x384140826309fa 0x3860848285011e 0x38431d869517a1) (w 0x7e438e408f811e 0x82a047c08f01c3 0x233439242819612 0x12060e788f085bf)) (q (w 0x12f634684690979 0x13863ef83db0fd1 0x23f2338c26d0a69 0x199c57d48258046) (w 0x173c219853490f3 0x2b744fb44338a02 0x22be00d8aac9157 0x13dc2a680b101aa))) (q (q (w 0x20442c878505c6 0x189c2b188ab00fa 0x70c27c48f5908e 0x24ee466899891fb) (w 0x27aa49fc3111019 0x235c29a494183d6 0x136c27149498bae 0x11c1b48345092a)) (q (w 0x136e1148298892b 0x45608a8165026d 0x1fa209bc5c715a1 0x8a44d6494b8152) (w 0x252e4a586f4929b 0x81a052c0a5162d 0x23f24adc20915ce 0x8843ab48fd89fe)))) (q (q (q (w 0x25a6324896892e3 0x25a24c2c3771261 0x1da43ba8adf1562 0x7cc26e47698efa) (w 0x74c05a84ef0b92 0x25a6078869c89bb 0x1d8c11f8043171d 0x1f5e3eb8784847f)) (q (w 0x185a4d6c3db1139 0x1c7230bc2b90966 0x11d24dcc1131242 0x9a42ca49bb909a) (w 0x26f60848a5c8b2b 0x26124e0c06b13fd 0x107c3e9852b13b2 0x198c1a8835506a6))) (q (q (w 0x1a2c42c87850c36 0x1f5c3f947d3971a 0xddc2d847d78ec6 0x270e58987f68b63) (w 0x275e42689351379 0x23bc4eb84750905 0x120e3af853f0a82 0x120c09786170205)) (q (w 0x1d7c24385410a7e 0x18ec180872a8907 0x185e05088df155a 0x2a5c07185fd8bfa) (w 0x14041bb85ca8ebf 0x17f43a9885d0e66 0x26f651b89bc93af 0x17f412c81c313ad))))) (q (q (q (q (w 0x275e34a8ab284b3 0x9643a78b970205 0x67c4e6804313ae 0x966099872f033a) (w 0x28624ebc69514a9 0x24ac02189d70bfa 0x1cbc557825903ee 0x4bc099819f033a)) (q (w 0x6762418a37137a 0x10c0fbc9b90e8d 0x69c12a8a9d14d6 0x10e13281a9123e) (w 0x69e51a86950bf9 0x238c1328a2f0085 0x28bc0d44043946e 0x10c08d8255825e))) (q (q (w 0x952021c8e304ca 0x7da12ac11b11c6 0x40c42641f791c6 0x7dc12a42598d2a) (w 0x474140871c83ef 0x1cbc3af89b900d6 0x22ca12ac25911c6 0x1d4c3a789b9135a)) (q (w 0x247e52f89b08503 0xa0647182810e5d 0x23c40e180db04b9 0x1cbc466891f151e) (w 0x11d4471828101da 0xc043f440db84b2 0x246c39d85e30ba2 0x28406080bb165e)))) (q (q (q (w 0x177c47b88e901c6 0x1ac06d42818a7a 0x964471872f0502 0x36e12a81a9035a) (w 0x53424d82ab021d 0x7dc06d811b025e 0x28dc021825908ea 0x2972021c483033a)) (q (w 0x1c7206dc475146e 0x4be08e825d10be 0x9ec11f80eb0fad 0x1a2c2af812f0a8e) (w 0x151439788e30bfa 0x1ac2fe8a9d14d6 0x12c408d80db0ebe 0x28dc471872f08ea))) (q (q (w 0x2abc0d38a1881b7 0x36c0b5884d028a 0x28dc39788e30086 0x2e52021c19d0906) (w 0x67402181331376 0x136a021c5c5146e 0x129429140db914a 0x5360748636825f)) (q (w 0x2a020d3c2211715 0x10e445f41f78872 0x6b442b423f8186 0x282c016884a84ab) (w 0x1ac2fc80070662 0x17141578a3484b3 0x9540d1425984b2 0x4140258a030442)))))) (q (q (q (q (q (w 0x1ac12c8023153a 0x2632025c5f9055e 0x18b212ac3311416 0x1ac12a834706d2) (w 0x212a025c04b0bf2 0x282c57c425595d6 0x1cbc163836d0662 0x12c12cc3c500d6)) (q (w 0x9ee35780d68097 0x118a140cac31041 0x25a241c6ab1656 0x212c20740978096) (w 0x1504316440f8046 0xbf413285668937 0x131426482610996 0x26d426a80a10e42))) (q (q (w 0x1ccc24d87530846 0x17e408488831166 0x1ac1988a0b020a 0x200a130c36d055e) (w 0xabc1308313020a 0x8c06b85f884c3 0x158c1a484b180d6 0xf141988a0b108e)) (q (w 0x9ec2e244d5812e 0x9ee423856300d6 0x12c413d81050355 0xcc450588470ac6) (w 0x95213dca9d055e 0xcc4505827b121e 0xe141e282af00d6 0xd1a12ac65d012e)))) (q (q (q (w 0xd7c42385630962 0xf141988a0b04aa 0x197404b82af070a 0x5440f1870084ab) (w 0x193427884c1039e 0x1a2c47b88dd0cc6 0x95437f87110e1e 0xbf42088a9d148a)) (q (w 0x282c1c5847509aa 0x25c025836d0662 0x8c50f425584c2 0x1ac1988a0b1096) (w 0x17e41308255078a 0x282c2074255812e 0xd1a130c06b0662 0x98450f827b86c2))) (q (q (w 0x95404b83c5055e 0xabc13d42618cba 0xd6c3a1427b8cba 0x24213dc27b068e) (w 0x12c130827b1306 0x12e12a8097078a 0x12c2a185490825 0x28cc025c2af04aa)) (q (w 0x9561108216812f 0x1c06380e70c6d 0x118414c88c70136 0x184c2ef85790c5e) (w 0x1ac16383b90c3a 0x282c51b85c506da 0x95404b83dd0662 0x2a745ba82af1106))))) (q (q (q (q (w 0x266400340c78096 0x1714063896b04c3 0xabc4418255146e 0x231a063c04b153a) (w 0x119400386390bbe 0x954063834b06d2 0x2dd444185c507ba 0x12c1578a37153a)) (q (w 0x794459862d012e 0x31e0f288b2812f 0xc6204ac0970129 0xabc487835d070a) (w 0x9842e242558cba 0xf1412a8a1d12d6 0x233204ac04b012a 0x25604b80950a8a))) (q (q (w 0x42448e89590ea5 0x2541898733020a 0xdb415783311416 0x25631680c705fa) (w 0x25e161830d0719 0x444087811310d5 0x22c15783130726 0xc62063c04b012a)) (q (w 0x12c04a808b012e 0xc940034097818e 0x414495872101d6 0xabc4418a370b8a) (w 0x2c940258095012e 0xd2204ac04b012a 0x12c04a825901be 0x18ec09188628097)))) (q (q (q (w 0x21ba04ac71d0c12 0x25e32e83c307ea 0x148c29385010501 0x37e32e883c818f) (w 0x258a087c65d0875 0x197443442558cba 0x98632e83f884b3 0x26fa13dc65d05f1)) (q (w 0x197428c42f98cba 0xbce32e82f2861b 0x243a192c65d0781 0x197417a435b8cba) (w 0xd7e32e85f485eb 0xfc2066c65d0199 0x197439f43618cba 0xe4e32e84be871b))) (q (q (w 0x1b9217dc65d05f5 0x171c22f43b983ea 0x26c5e4809c8783 0x80c39243c38642) (w 0x26740258b6a87e3 0x136a130c26107f3 0x19544e2440f84da 0x33221dc26d0eae)) (q (w 0xc4c1fc82db10ca 0x12fe2a282408963 0x105a26ac26b1629 0x22d212ac31104aa) (w 0x1af213dc3f904f6 0x2bd406b45198266 0x159e2ef858b053a 0x174601a80b101a9)))))))))) (q (q (q (q (q (q (q (w 0x1b6150806d1569 0x178e06988270531 0x22322fac82f01a9 0x17f629385250a0a) (w 0xea61c283a9082d 0x46a061c0c30831 0x5ac0a28a631432 0x10661898692828b)) (q (w 0x2e9a30ec2a70775 0x277410689ef002e 0xa842c585c30cb6 0x9943d187d48cbb) (w 0x1abe4ee876a8d27 0x1cec3bf46bd8e06 0x108420f850e8e7f 0x19e4397450f8542))) (q (q (w 0x169a3a1c2c705b6 0x169e47088bd05f6 0x1e423afca73110d 0x20743bd881b081e) (w 0x169c1c383ca881f 0x11bc3af88e105f6 0xfc43ba81ec8b4f 0x116401f819901f6)) (q (w 0xa8434685610a7a 0x2c5c00e8af68333 0x1ac186475f8542 0x15723ebc72f0fab) (w 0xa84143813b028e 0xe40c9865c828f 0xa1c425853d0e4a 0x442f9465d8106)))) (q (q (q (w 0x2be41ec8017015a 0xddc455884b1092 0xb9429045f38542 0x16fa251c4a3091a) (w 0x23c2e2482f94ca 0x19041bb87a0907b 0x77c31d8a7114d6 0x1eac34a811d0386)) (q (w 0x87410c82af0f3a 0x20bc505833114b2 0x8760c585bf0f6a 0x1e842498619135d) (w 0x1a8453582cb08d2 0x28cc3048a030c76 0x1ac5058331153a 0x25fc238811d14b6))) (q (q (w 0x87410a818b0b7e 0x28b43d64215905e 0x26cc35082cb06ee 0x2a7451986091406) (w 0x28406088df0212 0x282c198811d042a 0x8740c585bf105e 0x4b4316421594b6)) (q (w 0x62c2df8257025b 0x1e8230cc215042e 0x1eb45358469089e 0x18244be8a91055e) (w 0x282c19888831466 0x874044806b0b7e 0x1bb423981db14b6 0x85c0e1882f0316))))) (q (q (q (q (w 0x185a044c619042a 0x213430789af0c2a 0x84c5b8810911be 0x33c505833100d6) (w 0x62c060808914ea 0x1bc4a0421594b6 0x2c2c275800d0032 0x198c19f8aa7077e)) (q (w 0x188c3018915118a 0xddc18084690c4a 0x3e435d863b0c2e 0xa14198828311be) (w 0x282c1658a5b0316 0xcc423989b30542 0x62c0608089013e 0x1be505848714b6))) (q (q (w 0x85403781df0279 0x1822037c5bf0316 0x282c1988109172a 0x1bc2df8a5b14ea) (w 0x1be52d8a750e5e 0x27e52d8a750e5d 0x194209ec1870315 0xb2c53587330602)) (q (w 0x18ec30482af08d2 0x1bc5058331020a 0x8c0ce8151013e 0x59452d8a75050e) (w 0x27e09e818b02d6 0x1bc04488ff0315 0x2240c5809f0a3a 0x4b4131409f8b7e)))) (q (q (q (w 0x16fc037818b013e 0x83c1d18a5a813f 0x62c044809f0426 0x1c7414385c500de) (w 0x117419c406f850a 0x14414e4089880e 0x180c18082c9067e 0x1bc29e85df0d1a)) (q (w 0x27e037874680a3 0x211a096c06f1045 0x69c3a3413d80de 0x1bc29e418b80de) (w 0x69e0378814833b 0x13da0efc06f10b1 0x158c1a785d115ee 0xa8442388590f0a))) (q (q (w 0x2840a2420f80de 0x84e4ee865b0046 0x85603788e70411 0x2b4a10bc2f71335) (w 0x17fc3a3421d80de 0x4fc4ef428380de 0x177c2b288a30532 0x192c253428580de)) (q (w 0xb2603788f0850f 0x1bc4d8833510b1 0x218c10283be85ef 0xd040b8433580de) (w 0x212a19cca890266 0x2c3c4ae43a380de 0xa8434685611226 0x1bc594444f80de)))))) (q (q (q (q (q (w 0x14f623488128a3b 0x11342c188ad09a9 0x4b609684628b7f 0x62a2ffc06f0f09) (w 0x1bc424418b84da 0x251c0f5850e8c07 0x20c4317852508c2 0x23242c2858105c6)) (q (w 0x20c32d84571086 0xbac287445780de 0x149c230894703d6 0x1604418862f0a4a) (w 0x34c42182150b0a 0x1bc0cb460f80de 0x66e037819a832f 0xa6a14ec06f0539))) (q (q (w 0x1bc069429b80de 0x35e03780d681a7 0x82206ac06f01a9 0x1bc105420980de) (w 0xa6603782988417 0x832103c06f040d 0x1bc414420d80de 0x185e15089088c2b)) (q (w 0x256230cc06f1065 0x1bc4af462380de 0x1906037889c8c4b 0x25ea328c06f129d) (w 0x1bc42146a180de 0x19ee037867a8ddb 0x1a2a3a3c06f10c1 0x1bc47b468b80de)))) (q (q (q (w 0x1a36037868c8f0b 0x154a34dc06f0d35 0xa8400245538542 0x15661508558800b) (w 0x1c9a2adc2a10ab5 0x10d2393c06f0542 0xa8415b44358542 0x17ae15085ea856f)) (q (w 0x17b23dac2a111b5 0xa842c945ed8542 0x1536150854c8b27 0x267a2a8c2a10aa1) (w 0xa844ca481580de 0x1a1e03786869047 0x284a184c06f0611 0x1bc0f848298542))) (q (q (w 0x20be03789ce83e3 0x283a419c06f13f5 0x1bc51248438542 0x1a3e150868e908f) (w 0x1b5a08fc2a1023d 0x1bc43146d78542 0x212e03789529093 0x2b7a32bc2a10cad)) (q (w 0x1bc344484d8542 0x1bc1508acc8d13 0x78603781e090af 0x2b8233fc06f0cfd) (w 0x1bc49348598542 0x1a16037868490bf 0x2bda430c2a1160d 0xa8457748638542))))) (q (q (q (q (w 0x21a6037895490cb 0x111a435c06f12b9 0xa8405c444780de 0x219e15088668173) (w 0x25ca1cfc06f073d 0xa8437d486f80de 0x221e1508b1c8df7 0x25e2428c06f10a1)) (q (w 0x1bc1d6489d80de 0x20e60378838875b 0x7b23b2c06f0ec9 0x1bc55041ed8542) (w 0x1c9603787249147 0x241a02bc2a100ad 0x1bc5b448a58542 0x236e0378a00918f))) (q (q (w 0x2d9246fc06f16d9 0x1bc0e248e380de 0x1bc12241c58542 0xa8e03782a2848b) (w 0x2c7a473c2a11669 0x1bc16648f180de 0x23de0378b38859b 0x15aa348c06f0d21)) (q (w 0x1bc4d8456b80de 0x24260378960920f 0x2e42020c2a10081 0x1bc2e5490f80de) (w 0xaa603782a88b97 0x281a065c2a10195 0xa845dc491b80de 0x247e0378bba923b)))) (q (q (q (w 0xeba0cac06f0329 0xdca1d7c06f0542 0x165a1b9c06f0542 0x1bc28f459780de) (w 0xa84037813a8a3f 0x249e0378ad88277 0xa7a495c2a113d5 0x1b9a14fc2a100de)) (q (w 0xa8401446e780de 0x73603781cc8053 0x2c82327c06f0c9d 0x1bc318494180de) (w 0xa8403781ca8c63 0xa84037847e8397 0x253e0378b1688ff 0x13da4a9c2a11679))) (q (q (w 0xa841de44f78542 0x91e0378246877b 0x134a4aac06f178d 0x1bc06c44d380de) (w 0xf8603783e081b3 0xb7a04ac06f0129 0x1bc3e942df80de 0x36e03780da8fa7)) (q (w 0x136a4a6c06f1299 0xa8421944db80de 0x25660378af88867 0x22aa240c06f0901) (w 0x1bc59648ab80de 0x12f603784bc92bb 0x256a489c06f1225 0x1bc47a495b80de))))))) (q (q (q (q (q (w 0x1bc05248f58542 0xa8615083c2814b 0x159a1e1c06f07e1 0x1bc2e843f180de) (w 0x174603785e28acf 0x17d22f1c06f1665 0x1bc09b45f580de 0x103e037840e826f)) (q (w 0x1d7a0ccc06f0331 0x1bc2f9475f80de 0x17ce20e85fe80df 0x6a24afcae90415) (w 0xb224b0c5c5035a 0x2b1247ec74711fa 0x9240cb4963819e 0x16bc06a82498536))) (q (q (w 0x2e340ce85630bbe 0x25ce0d6868492d7 0x25624bcc4310d0d 0x2eb440b497b8106) (w 0x25f640c87790f1e 0xe8a4bfc5af0339 0x23dc38b49838106 0x180a47bc70b0daa)) (q (w 0x42413e498d8106 0x1c0d9829a84fb 0x266e0be888c932b 0x163c392834f03e6) (w 0x7ce4aa874710a2 0x1dfc11487dd0ea2 0x267e1c58416933b 0x242c0e8854d0f69)))) (q (q (q (w 0x5ec347490b8412 0x5ee1808aa70976 0x65a25dc36d0c3d 0x1a32018c1b30062) (w 0x253a30fca530c8a 0x7b40ce49ad8142 0xb8c19082a69363 0x14942738208936b)) (q (w 0x11c3cd49b98452 0x8d42aa40478266 0x20bc342872504ea 0x1a5a4ddc1a70baa) (w 0x80430149bd81ea 0x108402b42018b92 0x118423282ed0012 0x15dc31a809d0136))) (q (q (w 0x82410a80170b82 0xa8202bc0731266 0x118423280090162 0x18d404e80d30a22) (w 0x2603985770ac6 0x2c421084e712cd 0x16cc2a682b703b2 0xe94034856f0ae2)) (q (w 0x26c178800b00b2 0x1bea005c1eb013a 0x3c21082eb1216 0x144423084650162) (w 0x15e42c0863901a6 0x82c0f5800b0aea 0x19d42e0890d0a4e 0xfb403980570012))))) (w 0x13 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,47688366808428672603897123629693132814),(2,1805962143481282566),(3,1179664),(4,164713282907300581937537245383196120678425),(20,117578587760863920896786449),(24,1360130521329647633),(32,193132550029904561722414415878),(33,69823362131476081516896302),(35,8892371088853662294161),(36,8486434619096563007647),(37,14161666199),(40,3948013102775342137361),(51,132503634182202),(54,15089589791725851959306),(55,2332729673507765141262236760924182),(58,12618117929806504124441),(59,1630431714076123171),(60,12618117929805699014681),(68,7018540696129529434651006299881542),(71,118210050777247),(74,8634112154473641590831),(75,8006855315719552426126),(79,491576),(82,409870999954382877),(91,12987070844371909402653),(92,222846737750257574251306500102),(97,8117553791813754798236),(99,7626810007714493832351594782195768),(101,386577386038335467288713041540026365878298),(102,8892285520462017511618),(105,157232243359766),(106,157232243359758),(107,157232243326990),(108,856757880895007686586643243027),(109,4464548965584940269623),(110,98967590625448),(111,977399330331181209),(112,14429708342),(124,35),(129,1589415),(130,1589419),(131,102266997989527),(132,227),(134,14905419600110310195234),(135,1139532216458084546),(136,1589421),(137,1589429),(138,8486344547104082747565),(141,810744151738220686),(143,255045873156951779398740230154),(148,10847144907794660253702),(149,10847144912192706764806),(150,6510313552),(151,13872496542763081728041),(154,1040455772025569454),(155,96723216163139477241561184),(157,15052993577442152669209),(158,428),(162,1058448728514576526),(163,2028481148238765622177537492008985),(166,15100796956),(167,8523413677836462268531),(175,10994520702001000833034),(176,10994736874783114616842),(177,10994736881380184383498),(182,102266259734699),(183,128654538801323),(184,1053944579131490446),(185,128655344124075),(189,60149737269758787654810196241998233606),(191,12214796342),(194,128654740144299),(195,102816619520114),(197,824227455245213722),(202,7870322672225898957079418149060642),(203,1360113478899417102),(204,819698566112337951),(205,1360112928808026126),(206,432),(208,792729752825061391),(210,792729752825872427),(211,413),(220,247603725700719154157431570448),(222,824254950418817166),(223,109412029908202684592807978),(226,30226060341671993282936863),(229,168799163856272483143475468774585410043938),(230,50032745373715),(234,11289668611578937106450),(235,11289920813158069854226),(237,249),(238,102816485367922),(239,6510280784),(240,8264979098123574673466),(241,842273197286178931),(242,225),(243,55010736960401652639285265),(246,130869909538296972991258638),(247,15100985398),(248,1711543788650594357),(249,2454424131129564483342029243564063),(251,1013430326775996573),(252,14429905055),(253,103367622153040725921095702),(256,2213875032562933686298),(259,1396146674501828646),(260,1396146674501828630),(261,1396146674501730326),(262,1396146124410372118),(263,2028481148239097785172451578339351),(264,175925820325917),(265,86446866914429972905386015),(266,2066283061724846440470),(267,1040449724912812182),(269,2312442299146564760276648040136722),(270,1441281085925613624),(275,8634062633025789968498),(278,36574286124867380446683161),(284,614054529363309102598229131288),(285,15101018170),(286,12483035194),(287,8302021228702559617179),(288,136352462463135),(290,96725502816238651771805737),(291,265743168031678486),(292,96725207668329623993933838),(294,1414163272303001642),(295,11585118278274758623263),(296,94909974516707936260407322),(297,1080990368231252039),(298,581898317464849825275187888282),(300,9150666051479267770566),(303,1139513521471742109),(304,9187518998432672481474),(311,14020088509751536082989),(312,4611951758295274070030),(316,2515266397298923014271456770277404),(317,8523391175782854901954),(318,129207382008010),(320,9298276029016866521177),(321,131953878859832),(322,1072090532096617398152890515498),(323,1837526379173314600),(324,4612231007314788188191),(325,94905289007684416478355482),(326,1288079525166702606),(327,463901001343385614),(328,247715023680618510),(329,1734183115005848895502),(330,1085481322938507406),(332,21475328056),(333,21475328048),(334,21475295280),(335,309515236545774027671760773146),(337,37783175096029308653264927),(338,262473514573408822846990909450),(339,2028471242300489109506482273075206),(340,8043708243432174264408),(347,1805998431794724936),(354,571993285735001815661434486886),(356,30790016974870),(358,486447589735653418),(360,12027664488512367419398),(361,12027736546106405347334),(363,1085494517682487497),(366,117661570236615),(367,136351656902704),(368,70730646931632093517963423),(377,8080606260471344087182),(378,986406526230118514),(379,3579064714900919205903),(380,995415927595483293),(381,8671010165468115255410),(383,2028466290842674116885172300431366),(385,1418666320295337998),(387,12765628834200420605963),(388,4243215057748501389391),(389,12175328519691929477130),(390,1040449725315334286),(394,76473450479738995181469900),(395,136355616096376),(396,128657491853515),(399,1040432681274695731),(402,977399330801049742),(404,113813212414094),(405,128657693171867),(407,1017928976990388338),(410,6936868843000473018281953585455155),(412,579425762190501391540126408879),(413,1504246261309063182),(414,1504246261309030414),(415,1504245711217672206),(429,1085484072456282306),(431,986399382491603098),(432,68010010394640720778674290),(433,1013393482733314071),(434,3383355),(437,8892344068353730928655),(439,2028466291749516060052333485178886),(441,2332742054721878788405404268511246),(442,127005875363897),(444,8523229028602338467990),(445,12618090908207934595091),(447,12470404365078758055954),(448,12470512451469814947858),(449,846853145309220565352855535686),(451,118211795902578),(452,8634067138824910782578),(453,120410953375858),(454,69823546729544850863652978),(455,1974396),(456,203417369329699),(457,8670956116774357254286),(458,282280555386464868729455443995),(463,563003285641297949),(465,2080555022),(468,8486488680436583743642),(469,136354878382177),(470,1441258545131896888),(471,450385803542257681),(475,1540279456911474758),(476,9298276030114432458866),(477,1540279456911474710),(478,16617317561419300461217300369379508230),(479,1540278906820018198),(480,6288161063098064325695458599387167),(481,30239791308823),(484,118761685803158),(496,123617277286604794686144546),(497,6789226074074258546785),(499,31738066265495212992593954),(501,5276331805066092019743),(504,15975668589030484992022),(508,127008090284239),(515,1558296054712647754),(516,1558296054712647706),(517,1558296054712582170),(518,1558295504352788506),(519,11807051250635759894710),(521,138554573152450),(524,8670956121173276180594),(537,517249969361716922252418954640481151582236),(538,307039356319764441765379637276),(539,139103322202307),(541,6491148537296380846006412010512430),(543,1441220604195102737),(547,563013731606028348),(548,871585959134056323021737304151),(549,12987052816778924777545),(550,10551974491763392094230),(551,17780452830676257372643791779796344850),(552,12765628834750780792858),(553,1585333595798102089),(554,10551929466763308425241),(555,164715609117155299606560010449384571658266),(556,43433863667734),(559,11437373169657520209951),(560,193520556802136),(561,193520556802128),(562,193520556769360),(565,194620672491619),(566,194621209395299),(567,129208120270962),(568,15705358563),(569,15436898419),(570,15705333875),(575,309521583517174119696590716945),(576,517946396499173398),(577,106394770294026689950908432),(578,9298276030114096889970),(586,5111763977948954719381432126767249),(587,916151799441142539984130727986),(588,1085494518957351078),(589,253),(593,113652235457531251960594505),(595,1621353597059530792),(596,1621361843598065704),(597,136905372786883),(599,1085494518957400233),(600,72846451641947976141234370),(601,1117024664621220008),(603,1032479775976032704315389599826),(605,7784935867357411401742),(606,517973337956999210),(607,132504171765919),(611,1085496717511073962),(616,32947139636544433371283490),(617,827030392408698227366784393233),(618,1414162721943052317),(619,824254950284402785),(620,1139539913509396685),(621,175929981108279),(622,61816606602597340968607646540515205139),(624,9150593986729276547159),(626,8080637785668265959539),(633,124808731189362),(634,134155586912370),(635,14315123814493904920648),(636,134154512908402),(637,1099002567986659442),(638,124258908258418),(646,13724918087124272185396),(647,2515308503280075556285756197109812),(649,1139547610090717298),(650,616562451916671906465533198450),(651,1139534964968824946),(652,1040449725315604655),(653,126456119107681),(654,4026982425),(655,4612231007314788442172),(661,1666451723256750181),(663,13960339651),(669,14497276099),(670,1080992561147732067),(678,1751918947952836614),(679,13651153631026661179442),(680,1769933346462318598),(681,1787947744971800582),(682,14315123789751604543522),(683,2312442300355490579888528234397714),(684,1823976541990764550),(685,1841990940500246534),(686,15089887040847405711394),(687,3449143),(688,3481903),(689,3514655),(690,3547451),(691,1288079526508879883),(693,8080367511959618904086),(694,3481873),(701,108202698242195238399959087),(702,3514653),(703,7600878292668978028559),(704,3383583),(707,932352336927637648),(708,69822218379288214724108314),(709,3547423),(710,9150593984536695742522),(711,53330340937759),(712,14794739135668052885538),(713,1769969634775760968),(714,33798608172834084806772845579677294219875745857570),(715,53332488609809),(716,3186983),(719,3186987),(720,262473513392673069347169959946),(722,3350827),(723,1058472920454709362),(724,31131869222130632009891854),(725,1134993428028817424),(727,3547439),(728,103367400765086945107173401),(729,3186995),(732,3350835),(733,1008893737436971032),(735,3578934090167539179542),(737,3547447),(738,1425454),(739,1117015865104793657),(740,32989308665882),(741,63779392602162),(743,14020088512500852293692),(744,270246766048395286),(745,101),(751,3547457),(752,3187015),(753,157239759593498),(754,9150512881256066441231),(755,3285329),(756,3318091),(757,1824012830304206920),(758,1837523629186318408),(759,3318099),(761,14831853656),(762,252227969492402190),(764,1294366),(765,262471398731836522570574807046),(766,62476170258210127769589112657001414690),(767,6510313560),(768,132506252238926),(769,2080587798),(770,3514703),(772,1884262),(773,3187027),(775,164715609117155299606559870837244756705302),(777,3383639),(778,8389001245),(779,264949393471234821048244518918),(780,544999332492312632),(781,3514711),(782,3813563557349565451057300626683036591835922438),(783,517972787999858726),(784,104576031436796394391986205),(785,563003285842837578),(786,175930249510941),(787,3514715),(788,1116980129030930460),(789,916177787583101432530488442964),(790,240),(792,37783175028475312430604314),(794,3514721),(795,1277980),(797,1917034),(800,563016481593032760),(801,3449191),(802,3481959),(803,1765468785135386664),(806,3416427),(807,76170370343981556345069594),(808,3579064710499651502097),(809,32947139636544433706827810),(810,52174531574135881641439197620817240110),(811,4021867635813772754988),(812,113259361722383),(813,1288077325875011610),(814,34457595853725325345546271),(815,3383667),(816,9298275992726473170974),(817,3449203),(818,927848736225615887),(821,549957784193497929607120731413282958934050),(822,10551974509357457203214),(824,1711436585663037499),(825,1040449725315760270),(828,396364600662482975),(829,27506272499040244306853919),(831,563016481593065532),(832,32989308600346),(834,491568),(835,563013731270230072),(836,68727262249052),(837,420),(838,424),(839,17531121683048928624328710),(840,3948067152569081397327),(841,123157852454973),(842,129205704024239),(845,481935743771099215),(848,68725987041368),(851,1630361895557537869),(855,10552415912150597623822),(856,9298276030116244635762),(861,1245208),(862,10552415912155362811918),(866,963870386419859479),(869,579422437386274564424498511987),(871,127008023109826),(875,299613227610234533879222730786),(876,986395533261389980),(879,837770147146154099),(882,9298276030114432434290),(883,67707889642668919230169110),(885,76171477238698530483658866),(886,3579064711049407315990),(887,138555109695602),(889,986407080079573106),(893,34456525915544701768908806),(894,1117016414861123641),(899,11437526324480443850790),(900,846816880043695580120248672326),(908,102815948431406),(910,1490998),(912,1523770),(913,8560329705974331457736),(914,458800),(915,123623216985037856336625674),(917,1687630),(918,136355549864130),(919,1753174),(921,1785946),(923,74962256293718161173700783),(924,15089999657227509891106),(925,8120623152),(927,1135007169977983024),(929,8523328116583991533599),(931,66528238829624),(932,107214867447922),(933,1017933376915914866),(935,2031736),(937,2064508),(938,14429905046),(939,175930249535544),(940,9150422813659485626426),(941,837756952401887248),(942,8389091376),(943,963141228878316783730038136855),(944,4464634536726975143992),(945,1135030266030686301),(946,11437526317883373985814),(948,511825889608668849075781676435295168954422),(951,4746638492149973699033488326787119),(962,416),(969,1058472919582457970),(973,1085463728604979342),(975,539769060099315557196938428422),(978,1058472919582482546),(979,13651153627726985224245),(980,1099007517198532722),(983,72538648572195291275821096),(985,117270269065076169429549090),(986,1747451636638908488),(995,20106885878558996460207921833785753618),(998,8043744286519219970071),(1000,4612095878432829988886),(1001,36225803605551179217215329625262383121),(1002,1040449725315268631),(1003,1040445322906222615),(1004,819742001720664094),(1018,9298276029012705771609),(1022,1117025214511202418),(1025,15772237994),(1030,990912328974811250),(1034,1288072926217846801),(1039,1504280895925338182),(1041,36272091640008665385730100),(1042,113812741693455),(1043,2629919),(1044,14942272545964605792262),(1045,12987624852550708895836),(1046,1288079525166702614),(1047,175930250043445),(1048,3449209),(1049,4612231017210124402744),(1050,1445722008624889912),(1051,8264979067335235330075),(1052,50583642456090),(1053,16980508768),(1054,118210050646062),(1055,1441218404903411729),(1056,4464634536726706651192),(1057,15089702383366206349318),(1058,2892063),(1059,1288079523287638030),(1060,517972787932479526),(1061,63779392733266),(1062,14942425704640249831496),(1063,9298276019114752237646),(1064,66527433523256),(1065,3088695),(1066,270242368001851406),(1067,411077715827796721407849408258558233034758),(1068,15053106169082507141192),(1069,3383611),(1070,8634062632476034154611),(1071,409871001766641678),(1072,14942074387581001416719),(1073,14351814606019314769930),(1074,14351832620417824284678),(1075,7707625169460216035147098670899272),(1076,517972787932512298),(1077,26391433527334),(1078,12765709902292852490266),(1079,53332421484570),(1080,1360113478899384334),(1081,91277847448039477437923375),(1082,16980574328),(1083,86445796998759650079006742),(1084,990463861641951598581708652594),(1085,12483264570),(1086,120410953236594),(1087,12618090910408166268998),(1088,11142315338119512449038),(1089,1589427),(1090,4611951758295274045454),(1091,1825612476385536330874805383479311),(1092,1396182408629731366),(1093,9150548938095129247858),(1094,31738066224962816346259490),(1095,120402764980251),(1096,2629947),(1097,4611951761595084128287),(1098,270242369075724302),(1099,1044962122311065775),(1100,1085490661941551163),(1101,1139543212648317130),(1102,68725987016733),(1103,37783396492990289057349692),(1104,968391028141899890),(1105,517964540790104090),(1106,17780452833154253255857309269266481170),(1107,3039543),(1108,3383643),(1109,517963990832963606),(1110,3416379),(1111,104576326557677773400432651),(1112,86322065391674),(1113,1835104),(1114,1040449725382910154),(1115,927828394320977935),(1116,1693419988130242616),(1117,113812541137055),(1118,116561924391106),(1119,14765744323),(1120,3383607),(1121,4612203964823887077398),(1122,3449175),(1123,563016481593196636),(1124,3209985700644520189978),(1125,1288114711418036255),(1126,136351656902713),(1127,463901001410535438),(1128,118207567044691),(1129,1040432131183337622),(1130,9150593984536427307062),(1131,3416445),(1132,932341891634380959),(1133,175929980952593),(1134,8633787858466026315806),(1135,117277610963816738579562513),(1136,14430003350),(1137,463919145969901590),(1138,10551929455768729018397),(1139,15052993577442018517068),(1140,3416411),(1141,1040432130981970062),(1142,138550948626493),(1143,15503745190),(1144,58830449360938),(1145,8634112177563386011744),(1146,2332724721747608004249687077175327),(1147,9298167906338033238046),(1148,32438948806682),(1149,12322888959833724805134),(1150,63473070155292609173970966),(1151,102816753819802),(1152,136349642858551),(1153,1053945129088696474),(1154,1585333595798208599),(1155,48384350666774),(1156,4612122917624860860447),(1159,86447494099215538185011214),(1160,3416435),(1161,11142315338119445266446),(1162,3481963),(1163,87421510336535),(1164,13208332681418425950255),(1165,50031738740750),(1166,123323420671525002857349199),(1167,960756330244797695202607726626),(1168,136352528539703),(1169,96218677321870),(1170,11585073225236054728730),(1171,1441288230401441847),(1172,481918149437308975),(1173,143617366974359995321851920390),(1174,14698438810),(1175,1116992773749678110),(1176,846849518089030855946956030024),(1178,113810124955694),(1179,1058466323049865370),(1180,131951059410991),(1181,1116992773346942993),(1182,972895730905194646),(1183,8670960626972464095346),(1184,53332421509149),(1185,118211594494102),(1186,120410617782426),(1187,1585335794821455960),(1188,1445724207648178236),(1189,9150566931048664883227),(1190,544999333566054455),(1191,43433863667738),(1192,68723436568618),(1193,309515236545922659105659748386),(1194,66526963753040),(1195,12765709898993713274909),(1196,47834259308566),(1197,767611684168065468537604784168),(1198,68725987041360),(1199,6288304630892586417713187142393894),(1200,91268994965550),(1201,981886983817388059),(1202,1040449725517127830),(1204,819741454112309264),(1205,265738769448296462),(1206,1085494518957662409),(1207,50031738740758),(1208,175934276608059),(1209,1450044),(1210,4612208495364301086808),(1211,562999985160183839),(1212,4612208489314503819293),(1213,391858252256043039),(1214,96723363845204846522581098),(1215,303),(1216,12322861933837510909966),(1217,47832447049742),(1218,6937391256114866212516770131591240),(1219,972895730301067417),(1220,66196141802114400809312278),(1221,86446239810705904330072086),(1222,47832447049754),(1223,94904624852840169098043423),(1224,12765561280205473407007),(1225,614085967264501865862003212471),(1226,175931524612143),(1227,68726725247035),(1228,3758481425),(1229,31738066224967764349952034),(1230,41875022753527686918798607010226626591),(1231,990912328974418034),(1232,1378133375638200343),(1233,1085496717980950733),(1234,1630361895557636173),(1235,13318999609771288756258),(1236,127008761258150),(1237,1288072927291629590),(1238,85217453137951),(1239,103367400792108542871592982),(1240,3689565013364829315086),(1241,8670987648019868377263),(1242,2028471242300673572443619741220870),(1243,118761684885527),(1244,931024605758256128664122351638),(1245,14315236417679198126114),(1246,1013396788113293328),(1248,15975704552955713871886),(1249,9298276029017134923869),(1250,175930249535536),(1251,265738768374538254),(1252,118211594469399),(1253,1585333595798167632),(1254,986391685037899935),(1256,1585320401255915597),(1257,1044962122311327951),(1258,1058470170803519662),(1261,13208413748962376736809),(1262,1288077325875011598),(1265,1058460275534569670),(1266,70730683825120790760251596),(1267,10551947485560669921311),(1270,1666430276136091730),(1271,11437373169657520111647),(1272,932332544376094766),(1273,11807033199946923212847),(1276,74962256293718160435437736),(1278,106665245892762),(1281,13020627127),(1282,16980033590),(1286,123159933321309),(1288,14315123789751940145186),(1290,14905419600110645796898),(1291,986403780672577695),(1293,1035927981598785678),(1295,1053962173465280654),(1296,28723388447),(1297,128108541165735),(1299,13651113095330338922551),(1301,1585405617769291864),(1304,1040432681274695830),(1307,13892968607),(1308,12617969311018801094687),(1309,8892339564757392293904),(1310,8265082711149895884847),(1311,8338914727845095194738),(1312,986406528377864306),(1313,1008892086827352125),(1314,1040455773166624934),(1315,481917599077490714),(1316,8523413693780991590574),(1317,7600896314770914394139),(1318,11437499272096421175334),(1319,1080966175754780699),(1320,909835989467381838),(1321,13208386729564038815782),(1322,106664440488106),(1323,13020561583),(1328,31738066224962816346284066),(1330,127005942538415),(1332,96217938911248),(1333,1053962723422486682),(1340,8671005645374336917646),(1341,8634112154473641828406),(1344,990912328639144093),(1346,9298167939323516395550),(1347,132501755133982),(1348,1040455772025577647),(1349,1058466322915647630),(1350,9298086833846011830353),(1353,1117015867252736089),(1354,12282150998),(1356,8670811983991746445390),(1357,7600878300365559554063),(1359,13872496536165609562167),(1361,107214665932886),(1362,15827824379233628250182),(1366,12765664862997775466522),(1367,98967590600871),(1368,9150404784419448447030),(1371,1085463728873414798),(1372,9150638968851158327395),(1373,111833718681875605451677746),(1374,1080966172868272179),(1375,11437499272096421175318),(1376,1418681715068755994),(1377,9298167937122211668057),(1379,8265123242997524987979),(1380,927827290380279867),(1381,10201538617),(1383,8265069173412978876431),(1386,9150666051479267893455),(1389,1085463728873529489),(1393,1040438178900009135),(1394,13872496542762075299913),(1400,1085496716705767594),(1406,10884029392041627942946),(1407,123323642009937538569273382),(1408,12322780866295170981919),(1409,14020088509750865256508),(1410,213862125977699),(1413,111829881547431942942285874),(1414,10551947481162623344671),(1416,1116992773615460380),(1417,9298276025712023183453),(1420,199018785882147),(1421,32947139713105627372126242),(1425,2312442301262406305528384630046738),(1432,206716307021912),(1435,15571148995),(1437,138544975421531),(1439,8043618185727237677083),(1440,3948013091778682150929),(1441,127006680727726),(1442,118477903405421912725274630),(1443,16949685320931284633034605010952142854),(1444,1117005969499996217),(1445,98967926169768),(1446,108203104088588605979025455),(1447,32438411829274),(1448,6369300612288459074867893543829551),(1449,86447494243346119557873678),(1450,7600896314764337471503),(1453,9150422813660022513722),(1454,9298275989428407902297),(1455,9298275991627162722397),(1456,50031738830877),(1457,8670987648569691291822),(1459,9298140900131283918875),(1463,465522895143708307142464802077541291606022),(1467,1139531116342124698),(1468,1441184320109928477),(1469,3408030),(1470,1116994974383554617),(1471,100615582834718),(1472,102815008776220),(1473,1080983769818849307),(1474,32947139713105627036581922),(1475,517946396431958042),(1476,122105197404644304371384354),(1478,3506223),(1481,13960241230),(1484,13893132430),(1485,1540347076943732806),(1486,8043600154838469697559),(1487,931007081019835655304376189044),(1489,1116994972370288697),(1490,8043708259925788049435),(1492,136355549462585),(1493,136355549462576),(1494,1441220608355950647),(1495,96723216136084338197880887),(1496,9298140911124588765262),(1497,1080977170870165519),(1498,4612231007314788179999),(1499,644071375254183978),(1503,1116979579207491614),(1504,12322906976431257542670),(1505,481918149437284378),(1506,8634112156672665083962),(1509,1837534625711849512),(1510,1932087675817869326),(1511,14905446625006609326090),(1512,1058452577610752154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577889,get4 s2577889 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577889 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f2005c54d0aa9 0x5ac09a40578626 0x1a63a4810480b3 0x1ac04180e30e05) (w 0x276470872e8137 0x157c106806b0136 0x5445c3868b0142 0x67c08e8721039e)) (q (w 0x42408282ab093e 0x7664ea81728137 0x41415681090136 0x1dac54481d88137) (w 0xab415581090136 0x1e940b6409b820a 0x26c0348a8902e6 0x41415682ab0212))) (q (q (w 0x1a8c1ee87d280d3 0x3a407386bb1166 0x265204dc73301ca 0x150c077875304ee) (w 0x1a6c1a58b9282db 0x5ce4598a0d1282 0x121c04d863702da 0x1ccc1bb81ff01c2)) (q (w 0x175415682af142e 0x2a242e28aa3034e 0x1cca04dc1090556 0x1ec20b6c63702e6) (w 0x10ac34d81738c02 0x18dc0b685430ea6 0x4740cd416d8e66 0x17141a4849f0046)))) (q (q (q (w 0x3c435141eb9512 0xa8622a80310d86 0x158415081eb0f31 0xab409e868d0ac6) (w 0x4241558a890b8a 0x8c03582928543 0x29143398965023a 0x2a242e282ad055e)) (q (w 0x25fc0cd42ed8556 0xbb433288ef023a 0x171415082ed8e5e 0x17e408482ab1512) (w 0x24b44d6872a8543 0x171415681eb05e3 0x158408482ab1512 0xddc0b641eb8d1a))) (q (q (w 0xbb42fc81eb0e66 0x18ec04d85f90542 0x1a40c3815102d2 0x4141558a890b8a) (w 0x137c59b409b8212 0x5bc15684c30c5a 0x41408482ab1512 0x42412c409b8136)) (q (w 0xae4155853f0a82 0x524557416d820a 0x4d459b849f02ca 0x152425941498556) (w 0x52459b81170a8e 0x22fc05f84450572 0xaec15e8109125a 0x414034816d0136))))) (q (q (q (q (w 0x45e0ee84fc817f 0x13a4470806b0419 0x1a2c478872f0abe 0xc0408b82a30d36) (w 0x4740cf8b990e56 0x52409a849f0c76 0xabc084815100b2 0x1c7403481050556)) (q (w 0x1ccc45984230136 0x5960b68753017e 0x5220eec0f30c6d 0x2420f5c2af022e) (w 0x246470853b07ee 0x1cac15182a18e5e 0x127c31d819f143e 0x1d4c1558059026a))) (q (q (w 0x7ac05f873302da 0x42408280690136 0x1b0a02cc165019e 0x23c02140bf81da) (w 0x52409a8119031a 0x4240f580590e06 0x26c03481050556 0x1a60e584bc80b3)) (q (w 0x23c4011833714a1 0x18ec04a8469051e 0x41415682ab02a2 0x171402c86090e3a) (w 0x141c0be8146812b 0x3e421186890a72 0x1aec0d3867d0ba6 0x1ccc07788b301d6)))) (q (q (q (w 0x1cac3328659142e 0xa3c43580231732 0x48c157889b0ea6 0x42426184cb0b8a) (w 0xd2204dc62d055a 0x26c04a41198046 0x16430481510e3a 0x42408282ad03b2)) (q (w 0x1a8c1b48b92812b 0x8c0cb81b30f62 0xcc434685611732 0x2940ee409b8b8a) (w 0x26b449641358e66 0x11540358a94828f 0x4d42b186bb1356 0x4d62fc8147027a))) (q (q (w 0xc6c2c9860706b1 0xf7c42f833d0062 0xc24302856107ae 0x4f434687b70596) (w 0x3842a387330e5e 0x174c22d8135142e 0xc60ff82ad055e 0x22cc28d81db0f6d)) (q (w 0x26c3958031026b 0x42415681d9012a 0x41402c86090b8a 0x2834451403182a2) (w 0x38c07380a101de 0xb2c1bb895900d6 0x285c07087330e5e 0xc401186650cb2)))))) (q (q (q (q (q (w 0x2540ff809b0e56 0xabc084815103b2 0x18242e28105055a 0x544147403180b2) (w 0xab40ec81870e3a 0x18240188109020a 0x1ec204ac5c500b2 0x1a44250834b09c6)) (q (w 0x14a41ff409b8af6 0x1cbc075853b09ea 0xaf415c81090136 0xab41578a170e66) (w 0x1964346864501de 0x6140c480950cca 0x1c742e2863b02de 0x41415681d9030e))) (q (q (w 0x16430480310212 0x3bc32c40958662 0x4142e283310cca 0x7640c3871d051e) (w 0x17140188109055a 0x54408280590c12 0x1ac0e185a88137 0x1af439788e109fa)) (q (w 0x19940cd85ad0ac6 0x1c7409182af0212 0x18b2071c3310b8a 0x51e15681091136) (w 0x70c12b89170419 0x1a2c27f855f09f6 0x51c3a984230d12 0x285c399828f0046)))) (q (q (q (w 0x132c04d88b301c6 0xabc0a880950986 0x7640c3871d0246 0xc40848105055a) (w 0x2562e280590c12 0x1c740a88bb71731 0x42415681d9030e 0x171402c86090062)) (q (w 0xc608280950f32 0x8fc20e812d1165 0x246c3d0841b117e 0x22ec2fc82ad055e) (w 0xc40828b990046 0x1ac04e40958e42 0x4f42b183a30d7a 0x25404dc1870bf2))) (q (q (w 0x2e4c5cc834b0046 0xc408287991176 0x276050892c812b 0x158c2fc80e381aa) (w 0x1e6445d8149827a 0x1eda0b2c1050062 0x100c25b85010a8a 0x11a447887b1080a)) (q (w 0x1e0434a863b01aa 0x158c0b287331236 0x5443a9813d0f0a 0x182404a88bb0bf2) (w 0xc4082879900b2 0x97420289ec82cb 0x11a4050827f11e2 0x211c31d80d50c6e))))) (q (q (q (q (w 0x1e042b186630d2a 0x1ccc48d813d0d16 0x25445d85f902a2 0xc43cc80590c12) (w 0x22ec0a48165020a 0x46401881050f32 0x41415682ab0f32 0xf641ea82fe812b)) (q (w 0xc241bb80d90cf6 0x189c30d85630596 0x4ec04340d9827a 0x3d431b408781b2) (w 0x15cc043826b0f46 0x1a040e985510ab6 0x2cc4b78b8711f2 0x6fc3d6816b0e42))) (q (q (w 0x3e40a8868d122a 0x25401881050ba6 0x21e39980590c12 0x33c0ff80830541) (w 0xba41b7895881b3 0x1a4416588e30646 0x24431d872f059a 0x2cc3c081870d2a)) (q (w 0x174c07c815101a2 0x1643048031020a 0x25401a803b019e 0x23e40e184fc8123) (w 0x3643b581870e42 0x4240a880910c06 0x21c3998105055e 0xd4082802f0d46)))) (q (q (q (w 0x1b0a048c0950076 0x18dc2ad813b01e2 0x18ec1808621039a 0x189c2e980f90d2a) (w 0x2540828031027a 0xf4c1e440d98e66 0x279c107872f01eb 0x7a400285b503ae)) (q (w 0x23e4340806b00ba 0x36439080b312de 0x3e40a8813d0ac6 0x41439980950ba6) (w 0x1a8c04380911166 0x254017803b006a 0x7e41974087820a 0x2dba048c2af0212))) (q (q (w 0x7ec1ed8453001a 0x9b43dc85130f6e 0x70c47c824d002e 0x18d42b289d109fa) (w 0xb2c09e819d0c36 0x54439080910e5e 0xabc08485d301f2 0x1ccc02c8609012a)) (q (w 0x24608280870e06 0x7043cd8a2309c5 0xd2c1a887b10d46 0x1cbc16686910996) (w 0x61c34a808f0c76 0x182404a81510122 0x1c0c399802300b2 0x2460188105010e))))))) (q (q (q (q (q (q (w 0x1cbc1658079017d 0x151c047871d0f6e 0xc409e861b030e 0x1643048095020a) (w 0x1c845b0814c817f 0x54404887a3017e 0x41404387030e66 0x19a44ae84dc8123)) (q (w 0x2242f5833305fe 0x27441ed83d907aa 0x18dc00680e91166 0xb2c1848377135e) (w 0x3e40fc872f16c2 0x189c30d86050ba6 0x2263458663027a 0x3942ad813b0d75))) (q (q (w 0x22cc48b820d024e 0x2d4054863701d2 0x2e1c0e780a1002e 0x5ac39080890e3a) (w 0x24542af81bf0f5a 0x69c346868b0c5e 0x54404387030122 0x182404a85d301f2)) (q (w 0xc4399802300b2 0x1542a64087820a 0x1074064891f0c06 0x15f42ea867d0142) (w 0x69c53588bf04ee 0x7dc3a98637027a 0xabc2e980f9086e 0x9dc14f868480ab)))) (q (q (q (w 0x1ee42a087b08113 0x174c07c86370112 0xc434a80551166 0x21c2fc803b006a) (w 0x15608280950662 0x100402a88b11259 0x27408280870486 0x1d4a02ac105010e)) (q (w 0x284221868104da 0x21c49688bf0db2 0x1543908151020a 0x24603580f480ab) (w 0x18da04ec23f1259 0x24b405080bd169e 0x2a650b872102a2 0x21c15682af00aa))) (q (q (w 0xabc0544055820a 0x1b62043c105055a 0x352054c8bf0886 0x158c07140b58142) (w 0x21c2fc8055027a 0x2f3409e4087820a 0x11a404d40bd8596 0x1cbc047815111e2)) (q (w 0x1643048301017a 0x1a5431d8055012a 0x21c3998031020a 0x6f428a86ee811f) (w 0x1a8c5348167062a 0xc041a887ad0f62 0x2a8c07080bd11f6 0x4240ff866d0e06))))) (q (q (q (q (w 0x158c02a82bb057a 0x23c390813d0c0a 0xc404383310e66 0x1643048095020a) (w 0x23c1578109065e 0xa342fc4031820a 0x39c1a886a28137 0x73c070872f11f6)) (q (w 0x18dc0a3875312a2 0x6fc3d6809b16c2 0x158c30289150062 0x23c390813d0d1a) (w 0x164304809502a2 0x414043873300aa 0x4f42b1809a8063 0x2d8431b80e90e42))) (q (q (w 0xc43d1808f0e42 0x41402a80870e66 0x94c03c403182a2 0x2af43bd40558d9a) (w 0x23e1bc8a3080b3 0x26e492889109b5 0x159c229886309ed 0x1d4440385630c6a)) (q (w 0x8b436040bf8846 0x148a064c79516b6 0x15f406540d9911a 0x17fc096858f0d0a) (w 0xc7409640cb9442 0x4f4302834d0676 0x38e2f087b481c3 0x285407aca650b89)))) (q (q (q (w 0x51e2a88b448233 0x159c146882d0076 0x59621188c68293 0x218c10783e50f69) (w 0x59e09e85630ace 0x99c13481390371 0x5b626d873b1112 0x5be0fe81f509f1)) (q (w 0x13b42a6847d0aa9 0x3f40e7815302b2 0x5662a885f082a7 0x25e186809707f1) (w 0x24fa0c2c2d91179 0x220c242418785f2 0x5c42e241898212 0x6ac0a58b4a832f))) (q (q (w 0xf4c1fc414b8352 0x6a656d85c4833f 0x19c20d5c04b078d 0x15742f641bd8a02) (w 0x7660e085c48397 0xf420eec1130311 0xc620f5c3cf064a 0x26dc41c41f58822)) (q (w 0x17dc18541f78c06 0x2842b541fb8aa6 0x17ac32484a683fb 0x8b60568602841f) (w 0x3e00780111091 0x8fe00e801f11e1 0xe8a13bc1bb0b89 0x84c2e2427f85ee)))))) (q (q (q (q (q (w 0xa861d685c4853f 0x1f220a2c1450b89 0x205c38a88210546 0x26e41dd42a38fd2) (w 0xaee418855f118a 0x2a92166c84508c1 0x1872176ca2111ea 0xb8c00880170642)) (q (w 0x180c1d185ff0c36 0x1b9c3ef813d120e 0xbde45587310fc2 0x77c3df87291369) (w 0x5c008827f0bfe 0x186c1dd86030746 0x8742e24011827a 0x26142f084f6802f))) (q (q (w 0x77c30d887f05c6 0x153217fc13d0bfe 0x1672183c4f7060e 0x20dc3ef43158ab2) (w 0xc9614b8654863b 0x2bc148432f957e 0x4a42cd8551006a 0x73c55f820d0456)) (q (w 0x237a094c19d0b86 0x15642a6810d04d2 0x162c46d80d70102 0x2ac05786390bbe) (w 0x1a741a8865108ca 0x1db438d87750afe 0x876413821c8457 0x84a0a7c14f13f1)))) (q (q (q (w 0x165414d4213843a 0x149c4298a4c843b 0x1a843cb42918942 0xbb219dc7870b1a) (w 0xcf61ed89470ea2 0xd6615680310991 0x239c03e80810ab5 0xbfe17f806f10de)) (q (w 0x1a9208ac1bb0229 0x175421d41bb875e 0xde63c288ad034e 0x1fac3bf89e70f2d) (w 0x3f407d819a874b 0xbfc457891a875b 0x189c3b98767167e 0x1e144888391027a))) (q (q (w 0x1bc18e43bb86ee 0xe441dd80830cb6 0x1e142b189110a56 0x1be3978377027a) (w 0x91a0a5c14b1461 0x8a430743bb8452 0x8ac3be43c98106 0x8ae397876711aa)) (q (w 0x17941ed80110cf1 0x158c115808313ba 0x1c52008c72f027a 0x2772115c795110a) (w 0x44417877d0bca 0x6742ef813d0ac6 0x1c72008c5f90e5e 0xf6c13f43d18106))))) (q (q (q (q (w 0xf7657e895a87af 0x20121efc82f1421 0x23c0a543ed9662 0xccc205408f8266) (w 0x8dc108414b825a 0x1ac011808e8667 0x4f42b1860301aa 0x78404686de87ff)) (q (w 0x150419d8b670846 0xc7409980b30f2a 0xdd43ab433b87fe 0xcec3c385410fd6) (w 0x59a19dc19d0bbe 0x1e2c3ca876708a6 0x59e09e863513a2 0x3621bac1cf02d9))) (q (q (w 0x1c9422980d984ea 0x1e5426d8501105e 0x2cfc5b3871f16fa 0x4f431a831d0166) (w 0x69c337819d0bbe 0x108c05f877e8807 0x354301814b1386 0x1fe205fc13d0ac6)) (q (w 0x1fdc202c773175a 0x10ae05f87890823 0x23a424385410806 0x6742ef80cf16f6) (w 0xf4c26944038676 0x17f43e68351086f 0x136c0be848102da 0x7141148453039e)))) (q (q (q (w 0x1f7c3c387e90ee2 0xcec20187310fc2 0x18d43028563090e 0x6742e185df027a) (w 0x5b60c681a70cde 0x147c39c83e50bd9 0x15045a984230d42 0x274422981ed0362)) (q (w 0xa3418e878b0f2a 0x18d42b180cf129e 0x171401f83ad027a 0xcee0ce85af02da) (w 0x140c133894d0255 0x17b4508859b094e 0x156c2a685510c96 0x2c02201c1b10026))) (q (q (w 0x17a42ac830b002a 0x92e0cd824b0cd6 0x6c40d784031226 0x262c12480af0156) (w 0x1fa422980e1129e 0xcec3f087df0f0e 0x5b42e2803f075a 0x181431a85df0b5e)) (q (w 0x4f40ce89110ac6 0xcc424380cf16f6 0x169c08386e482db 0x2a244d482dd08de) (w 0x41e237813314ca 0x1c820b3c1670f11 0xcc4083842b0166 0x33c5bd88e902da)))))))) (q (q (q (q (q (q (q (w 0xc2e2a0819d0bbe 0x241422587c70d35 0x251c3c587950f1e 0x2b45b389d10846) (w 0x59a19dc31d0166 0x180c1ff80bf0822 0x5b418580770676 0x33c5bd864d11d2)) (q (w 0x6742ef813d0c6a 0x169c2c640778a82 0xc7419d806b0d42 0x253c22c8b0d16a6) (w 0x18d403b85c5007e 0x33c2a0813d0ac6 0x213408c407782da 0x20bc1108771017f))) (q (q (w 0x163c26d828908a6 0x1d7413686350bbe 0x15043f5813d033a 0x1f843ef87870fd2) (w 0x1a7a03bc0770e62 0xfbc446411981ee 0x1c94320852304ea 0x1c7c3608ba3013e)) (q (w 0x1e5428081a70cde 0x2084136892482db 0x1dd42d0430b8efa 0xfbe03585888677) (w 0xc7a03bc54900ed 0x22b43e8824f0442 0x26a127c82d0b06 0xfbc127431f84da)))) (q (q (q (w 0x68a127c0b304da 0x10460e081330062 0x17ea215c0230fa9 0x228c03e8aad0722) (w 0xe4186872f06ee 0x244403580230066 0x2dec4b7891b0c4e 0x10ee05980cf027a)) (q (w 0xbf417f8a3b0689 0x14ac1bb8aad0722 0xcc016830d0e5e 0x23a4488806b0046) (w 0x33c5bd896f1236 0x1b0217fc0b3090e 0x193c2e241198232 0x1dc0678ba507fe))) (q (q (w 0x1a8428c858c861b 0xffc0598b67063a 0xf940c186568897 0x59458182e90646) (w 0x1e24280895d0d42 0x171417f87950f2e 0x33c5bd88d70896 0x12d42a0830d00ee)) (q (w 0x1e54417816c82cb 0x258c0598b6701e6 0x6742ef848707fe 0xebc03a811882db) (w 0x10ec09e861b0f2a 0x14ac1c8816d0b8a 0x1cbc1bb8b7b1222 0x12d40b286010d9e))))) (q (q (q (q (w 0x15041868077019e 0xc742c686a08233 0xffc52280b316ce 0x67c39741658266) (w 0x1e2419e84230bfe 0xbfc3c587950f2e 0x4f431a81650b8a 0x11d42a0830d00ee)) (q (w 0x1f2a08cc5490232 0x1e0c3e4876d175a 0x2df4320879682cb 0x10ac48d416d8f2a) (w 0xfe41e9816d12de 0x1b7407987588307 0x7bc4ab8a3913ce 0x1cbc0378377074a))) (q (q (w 0x186c2ef81650306 0x4f40ce88e90ac6 0x33c2a0811916f6 0x2e22037c077090e) (w 0x156446f88db04d2 0x93c2e241198a9a 0x67e40c818392ee 0xfd406f835b13c5)) (q (w 0x16da17fc7b90da6 0x75e0f481d710c2 0x161a081c1031489 0x1f2a186c52f06d2) (w 0x2d2404f43238306 0x1e0c3e5826d0646 0x1ff203bc54100ee 0x220c46943238dde)))) (q (q (q (w 0xcf609983f100d6 0xe963c4858d128d 0x264a1f8c1091511 0xb0c17e80230976) (w 0x279445a8347057e 0x28f43b742c385b6 0xe1c4b2806b0dda 0xb0c1a5836906b6)) (q (w 0xfe41e980b3019e 0xb6c1f885c50a92 0x1bc2a080770646 0x42c32342c38e42) (w 0x10841aa850f0b26 0x149c23089cb083e 0x208414087f90a4a 0x18e433b8549100e))) (q (q (w 0x884127833d0d6a 0x1cbc243804714ca 0xe001828c808f 0x2f0a085c1830d69) (w 0x1d4452381cd03ae 0xd1417e81830166 0x8c5a0810b06d2 0x67c24381ff0006)) (q (w 0x1c8416180470b8a 0x1bc2a080770646 0xaac544830c8007 0x33c00180478562) (w 0xcb4271400380ee 0x6b4250835b019a 0xa7429383f501be 0x242ef88310d82)))))) (q (q (q (q (q (w 0x251c1cf86390c66 0x19c38f878b07a6 0x1e543cb876716fa 0x22cc59d89908013) (w 0x8c146858311d2 0xb6c45a834705fa 0x1bb43e887f880cf 0xe1c466896500d6)) (q (w 0xd2c1ae835b01be 0x2cc1fc83d300ce 0xfe416d80090a92 0xc03b854100de) (w 0x2a7c0a085568013 0x20c413a829d08be 0x2b428585df0b86 0x1d8431c863301b6))) (q (q (w 0x16341d2842308ae 0x1c7c3c5872f0f12 0x1d9c5be85490f2a 0xc2a0806f0f2e) (w 0x1fe41e4877e80cf 0x171a066c8070502 0x334410410b90da 0x60e48487f6819b)) (q (w 0x1f420cfc9090ee5 0x60c0cf82290106 0x15042a480b3019a 0x2403380030e5e) (w 0x24841f5400980de 0x1e045cc876b0f72 0x150403b80030012 0x47401189128007)))) (q (q (q (w 0x19fa004c49f068e 0xc3994067883a 0xf4c08e82908007 0x1be1fc8a4513a6) (w 0x234a03bc26d013d 0xffc2e2418380d6 0x218c2aa41d7929e 0xf4c1fc858c849f)) (q (w 0xf6c1fc872e851b 0x11bc39b429187a6 0x18b2161c13311de 0x223c4c040038006) (w 0x1a7c0eb802f0b2e 0x4f430287830f12 0x136026808e8647 0xe8c011808711d5))) (q (q (w 0x136067804d00d6 0x2bc05584030495 0xeb41d1813d0c0a 0x6bc0d8819d0b5e) (w 0x23e22980e1129e 0x1aac35286b30d5a 0x171445b896b0366 0x18bc4888323009a)) (q (w 0x121c06781a716f6 0x13600184b50802 0x92e1a6842f08c5 0x8bc0958a151129) (w 0xef448e422f8466 0x1d5c2ee86350496 0x15442ac859b045e 0x1b6136807100da))))) (q (q (q (q (w 0xa7414c899b0a45 0x1e5c1108501105e 0x1c7c243854114ca 0x23b4218867e80e3) (w 0x231a117c7970dba 0x20bc50a84d1109a 0x6c40d785410f2e 0x17145aa81ed01c2)) (q (w 0x1e543c4845300e2 0x33c3c5871f0f06 0x18bc0ce85df096a 0x2082038c1a70cde) (w 0x8ce2a08a6512e2 0x141c0e48abb03e1 0x6bc3ab806d0472 0xfc4b588210362))) (q (q (w 0x8cc2e2854108b2 0x75c05080af0156 0x20143a687c90fee 0x6742ef81ff090e) (w 0x2dec48881a70cfa 0x644340406d819e 0x1f2c403808e8393 0x1342047c1a70c5e)) (q (w 0x20bc33f8535085e 0x6bc047826d0a02 0x177c1d682490362 0x69c33e819d0b5e) (w 0x21941ef875c811f 0xe43df87290f96 0x2e1429a41f1807e 0x9b4280882f0cfe)))) (q (q (q (w 0x23c0d881af0ff2 0x177c0f883ad0492 0x69c33e819d0b5e 0x9b40e4875c811f) (w 0x23c0eb80d50f96 0x1b420885c50a82 0x2dec2c5891100e2 0x121c067804d033a)) (q (w 0x13625a80030802 0x254a036c46b0c55 0x163c2cb83e9036e 0x1c7c3c5816d0e76) (w 0x1e5c5be87670f2a 0x1a7c2a087890f06 0x5e40104071809a 0x934029824b0ad2))) (q (q (w 0x216c2b6863510c6 0x17542ed85dd015e 0x9b44e2822b10aa 0x20840e78351138e) (w 0x1d343be86b30bca 0x1d7439f4021819e 0x1f22010c02100a7 0xa2010c02100a6)) (q (w 0x17342aa856310c6 0x6dc0da83250446 0x5842ac85a28053 0x230c449807f02c3) (w 0x8ac05780ab0052 0x179441081cf036a 0x20143a6877d0d66 0x181421b4029819e))))))) (q (q (q (q (q (q (w 0x67409e81df0b16 0x19ac453895a82f3 0x5e400841c98b3a 0x1c72008c351019e) (w 0x21340e4422b809a 0x50417780fd02ea 0x224c419868708f2 0x8ac0e78229129a)) (q (w 0x121c3a9826d0a02 0x1c42a080210052 0x10ca010c4b5009a 0x175c1cd82ef11ae) (w 0x20cc343894d0053 0x14040e78bad04e2 0x1dcc2e3802f04da 0x1fdc3de86ab0ff2))) (q (q (w 0xebc359422b8fda 0x23a119c8050e9a 0x33c4a78b7b1222 0x1efc39481ba811f) (w 0x8ac0108233011e 0x100424380710a82 0x8602684b50006 0x362038c73b0f29)) (q (w 0x27c33783e904e6 0x2df438f81a702da 0x3663ca87970a02 0x1d9c3c4854100e2) (w 0x6ee026848700e3 0x208440284b506f1 0x1d7c0ca422b8efa 0x27c4a882030b5e)))) (q (q (q (w 0x9b41158459033a 0x1f243be8821039e 0x1b20cac8050e9a 0xadc1ed863d0c1a) (w 0x114c2168769109a 0x20c431a85cf0496 0x17642ee865f11ae 0x14043ba85d50bae)) (q (w 0x14d41b2867c80db 0x1d5c09f81b90302 0x1404036882f138a 0x1dd438d877f04da) (w 0x1b625a8401090e 0x942115c25506bd 0x8ac05085f50342 0x1cbc37b821705f2))) (q (q (w 0x117c26a811d00d6 0x230442d8889157e 0x8a40e7829d0baa 0x3c45ae41a18f72) (w 0x18d433784530bfa 0x4e452685c11182 0x121c13482670372 0x201c3a88229009e)) (q (w 0x72210bc0a30dee 0x4c09c81750ab2 0x216c4448abf049a 0x85c26d85d51182) (w 0x12d424380af0156 0x201c3a88229039e 0x94401a81608393 0x16f42b188ad01aa))))) (q (q (q (q (w 0x6e409c8a4d0b82 0x9a4133807b00fe 0x6840e4809b042a 0x13c25a8751100e) (w 0x8a40e785c50382 0x11e42ad88588137 0x2ac07e807f07d2 0x20cc4a68687015e)) (q (w 0x140418f88931186 0x73c114809b04da 0x12d4200808f00da 0x13c0dd8541032a) (w 0x121c001804d0042 0xfa421782a68043 0x1a1c057807f0a9e 0xc7c461865f1066))) (q (q (w 0x1f2c2ea81cf04da 0x5943b68b49109e 0x65401087bf0e52 0x8602681bb0a82) (w 0x253434380a30051 0x140418f8bad1066 0x1fe43b985c704da 0x150401087ed0fee)) (q (w 0xc200804d0376 0x88450140218c5a 0x88411880be8053 0x7cc2ff834f03da) (w 0x1362438955033a 0x1b6095801d0335 0x41c2e28b550099 0x1e5438f878b019e)))) (q (q (q (w 0x2df40f9409b8f2e 0x1504397858d0136 0x84001848710fa 0x1e243ca871f0f02) (w 0x1edc3fe409b8f22 0x7cc43287b2817f 0x19bc2d783ed075a 0x67404081b1035e)) (q (w 0x9fc4a7896b034e 0x171407ec3db007e 0x26c24380bf020e 0x1504377887d0e5e) (w 0x239a0b0c0210006 0xec31788430496 0xe8c13f81a70c06 0x20143a68821032b))) (q (q (w 0x1cbc0b083d107ae 0xc2a086ef10fa 0xe320b0c09b0042 0x3f439741a18a2e) (w 0x2a426c82fb0342 0xc2378487019e 0x206c2a582c30b8a 0x6860b0809b0042)) (q (w 0x1cbc1e883d71035 0xc0b081a1147e 0x28420b0c02108de 0x27c04088650462) (w 0xfc22c894f12d6 0x6ee2e3809e8343 0x9b40d085c5020e 0x150443e87f90e5e)))))) (q (q (q (q (q (w 0x1e8c04d80210006 0x5843fb87ed0e6a 0xe0a04dc1610fe6 0x2854305884d05c6) (w 0x8c430d842d1422 0x163c510875d0512 0x5861ed826d12aa 0x1ca43e481c18f96)) (q (w 0x24c20e4c4010f7e 0xdb4175832101c6 0x1ea429389cb120a 0x142430988310c6a) (w 0x17542ec85dd09fe 0x9b424387570c32 0x41c2e240e387b6 0x1cbc0718b490392))) (q (q (w 0xc2a0887d0f96 0x1f243c187bf0f32 0x8404d87bd0f8a 0x26e09986de8043) (w 0x30a071c2f900ad 0x1cbc1ed80e30be6 0xc4c16b80cf0962 0x33c03380c2820f)) (q (w 0x1fe4071878904da 0xb5c0238541020e 0xc18980cf0e9e 0xc2a033c62d0042) (w 0xd7c05085411582 0x1cbc04185bf0dea 0x1df43fb84b1039e 0xb5c03387b70f2a)))) (q (q (q (w 0x30e01080030626 0xaec4c485851195 0x1d9c258872f0106 0x38e1898781051a) (w 0x12c415880950991 0x2322083c3130662 0xd7c0e782290142 0x72613688ed0efe)) (q (w 0xf6c44f80db0efd 0x2a408740db8392 0x1cbc13e841d01b6 0xc4c16b80cf020e) (w 0x84001806701c6 0x20c46140c38186 0x12c42a0872f0ff2 0x1e243d187730b8e))) (q (q (w 0x19c00180210186 0x2b54158827a8187 0x38e04182ba81b7 0x18cc07183650ecd) (w 0x1cbc1ed89050c5e 0x9f4189841d01b6 0x30c40d87f30626 0x19e001802100ce)) (q (w 0xc4c03380950f25 0x8600180210662 0x33c04e85430825 0x8600180210a92) (w 0x1dec033c0830775 0x2ac01d8128812b 0x43c4b6858c813b 0x1e543c4822f0bfe))))) (q (q (q (q (w 0x243a061c41d08ea 0x2d4433f87cb007e 0x15941108a650b8a 0x4f40ce809f0ac6) (w 0x842a088ed019e 0x293c0eb40db883a 0x2b240654107819e 0x1ca43de86e31496)) (q (w 0x1e4406781070f7e 0x1bd2065c41d01b6 0x17fc48288d511ca 0x17543178563026e) (w 0x36e3978365027a 0x2494185867f0efd 0x27c2b28b110146 0x41e08788ed033a))) (q (q (w 0x11d406180db12da 0xc36c841d0042 0x1b6a061c0cb019e 0xe4437a86e3013a) (w 0x113430183a310ee 0xf3c1e3806b06da 0x1a2c331813d0ac6 0x27416c8106813b)) (q (w 0x18bc09b846107a6 0x1e441b280db0baa 0x33c36c80cb0186 0x27620e8003090e) (w 0x30e3ca89050f11 0x1f2440b803f1225 0x1fc456789128197 0x16bc06180cb120a)))) (q (q (q (w 0x17140d3819d0c5e 0x26a43978897023a 0x11d4067896d095a 0x1e8c5da87b88187) (w 0x5b2065c7810f6e 0x20c0ca40db8b1a 0x1d343be87f71042 0x24142024107900a)) (q (w 0x17543178165020e 0x1cbc06d8107834e 0x8423a896d0186 0x43e54485c48187) (w 0x1fcc41583fb130d 0x241440d412985b2 0x4a439787f3026f 0x103a094c1a70c5e))) (q (q (w 0x30c09481a70baa 0x27422180cb05f2 0x1b2a04ec41d0006 0x1b7a061c2c112da) (w 0x28420b80cb878a 0x11d41ff8a8909ae 0x4c18a812a8253 0x2ac44083ad0272)) (q (w 0xfc22c8913015e 0x7fc243808f03ae 0xe8a047c19d0b5e 0x7c4432844f0026) (w 0x25443408a1103a6 0x56c136875d105e 0x1efc39487c30f96 0x23e0d385d5011e))))))))) (q (q (q (q (q (q (q (q (w 0x105417e881f02e1 0x28416380cb0f7a 0xffc54481330252 0x10043a7808f0b8a) (w 0xc04e84750a82 0x32e010813d0c0a 0x34439388e71239 0x75c0ca824b015e)) (q (w 0x1d343e487f71042 0x158c0d3862f100a 0xb745444129827a 0x1cbc094808f0b8a) (w 0x11d42a084010196 0x23e00180210e42 0xc04782bf0185 0x23e04e802108ea))) (q (q (w 0x55c0dc804f0021 0x24a44a8813f0446 0x73c0e2826d0eae 0x1e543be87f71042) (w 0x25f40b288050e9a 0x23c01081a70baa 0x1d9c06c873a8023 0xd440bc404f8f12)) (q (w 0x1d444038374813b 0x8d40dc40c38efe 0x20bc13787750e36 0x30c2808bad0eae) (w 0x11dc15a862a8197 0x14201860d08fa 0x38400980af0156 0x1164489894f075a)))) (q (q (q (w 0x114c04e80cb007e 0x69c33e862f0baa 0x16bc34586630abe 0x101402983b1033a) (w 0x5944be8011009e 0xc20084870a82 0x8404781a70baa 0x25541a880ca800b)) (q (w 0x69c33e85d501fa 0x1014029868b0abe 0x5944be801101b6 0x1754002872f0a82) (w 0x84243808f034e 0x204c2018912800b 0x38405780ab1002 0x1164229896b075a))) (q (q (w 0x16bc243803f03ae 0x1f140d3862f033a 0x171440d87910fe6 0x140108475029e) (w 0x21944a7895a8023 0x1fc09c85550b32 0x91c526826904ce 0x2ea402c873b09b6)) (q (w 0x1f143a288010ef6 0x1a2c2af81a70baa 0x14008881b0f22 0x60432b4005890e) (w 0x171c04184808023 0x17b41f2891c809f 0x4aa02cc24b08a6 0xe443088570b3a))))) (q (q (q (q (w 0x8d4175820e811f 0x1404320842d0a42 0x77c19085410f2e 0x1e2c3c4828d0bfe) (w 0x2ae0d3866f090e 0x23e4b5808f0d09 0x148429a82eb0021 0x9b4280875d085a)) (q (w 0x69c33e866f1032 0x2e6c20a40118642 0xffc19c82c70142 0x2be09e861b1512) (w 0x8c40478b47089d 0x10d2047c15b046a 0x84406380cb85d6 0x1d42063c3210eae))) (q (q (w 0x36604780ff12a2 0xedc0408371018e 0x56c163837b120e 0x4405785c50012) (w 0xfb41a5841d0a82 0x121c1ed8955120a 0x6742d785df0802 0x186c0d3866f0c5e)) (q (w 0x1d3c05581ff027a 0x33c02381030e5e 0xc0108475000a 0x14141f340099166) (w 0x136c3a3885102fa 0x1d9c5be81df0e76 0x121c38f8789051a 0x1c74114806e8023)))) (q (q (q (w 0x1404572876880df 0xf6c07185410efe 0x1a2c2438955120a 0x1cbc0d3866f0c5e) (w 0x1dca055c47500de 0x1bc39780ab009e 0x6742ef80090022 0x1401084750e9e)) (q (w 0x8045bc40058c5a 0x69c2ea80a304d6 0x208c137855c8013 0x23b421882888023) (w 0x1d3c2a086dd0f2e 0x22c4113404f8f12 0x1342e2406f8802 0x75c13f841101a2))) (q (q (w 0x16342a087970646 0x14027806f0e5e 0x1c7c3c5874f0006 0x1e4401087890f06) (w 0x18dc05185d0809b 0x622027ca650442 0x4cc2a0816f11de 0x1ac2037c38b14ca)) (q (w 0x26aa055c3890212 0xe3403583d3059a 0xbe421e84411286 0x150437780ab083a) (w 0x23435b40c78716 0x284051823705ea 0x150447681d7013e 0x1343a780050006)))))) (q (q (q (q (q (w 0xffc5e185c4811b 0x2343e18a4b1592 0x2360268021019e 0x1bc2e280c70e55) (w 0x140018021011a 0x13e1f7804e811b 0x171456783030515 0x33c37480a3009e)) (q (w 0x474149404f84da 0xb644a1849d00d6 0xbe4567815b095a 0x13c03780ab0b8a) (w 0x1fc43d185410ff2 0x84067838b011a 0x13e02680050006 0x163c4aa826d1519))) (q (q (w 0x299420885410442 0x1efc39481c080df 0x1bc2e2854101fa 0x140018401090e) (w 0x1d3c027872f009a 0x68411080f480df 0x15043fc826d0eae 0x1fb43de81a70baa)) (q (w 0x13c397806f0e6a 0x60a027c04d0e9e 0x28420b856b09e6 0x1be2ff83ff083a) (w 0x33c05481090e6d 0x33c054887c811b 0x1cbc07e87c48157 0x121c04685c50156)))) (q (q (q (w 0x1d3c002854b0006 0x13c3f9804f009a 0x16e44af8888809b 0x157c0dc80590272) (w 0x274139817d0c6a 0x1cec2c78a210d16 0x1c7c3c585410f2e 0x7ca027c7670f06)) (q (w 0x2df4027872f0b1a 0x1d3c243871f0f06 0x13e0c68005009a 0x114c1e9888d10a1) (w 0x18d437987cb0ea2 0x5f4035826d04ce 0x14c123858f1442 0x35a046c71d0452))) (q (q (w 0x1504046409d80fe 0x210c45240ab890e 0x20bc42c871b046a 0x1f4040826d0eae) (w 0x9fc4ce834f0106 0x19bc0b2897d07da 0x41c4aa81a70baa 0x1cbc1ed804d090e)) (q (w 0x1504063c0210e9e 0x14001804f0156 0x1cba027c04d0e9e 0x197403580a105ea) (w 0x1d9c5be8459129e 0x23406340ab8f06 0x13c2e285410156 0x1d3c0028003090e))))) (q (q (q (q (w 0x226404f404f809a 0x13402787890b8e 0x1cba046c791009f 0xc0468a41012a) (w 0x13c026874f000a 0x13e0fe8602809b 0x2363a081611031 0x1714046815b01b1)) (q (w 0x7fc243822114ca 0x32a046c19d0b5e 0x21445bc87570742 0x2042a0808d0e8e) (w 0xc841f6804f00fa 0x25542ff85d50cde 0x2361ed8401034e 0x299408483b90311))) (q (q (w 0x840468720812b 0x33c02386cf0e5e 0x56c142408d8006 0x9b43ae85c5035e) (w 0x6742a087f9012a 0x1fc4067804703fe 0x2343f687890042 0x11e002874f009a)) (q (w 0x17fc20e806f015d 0x2361f3885080df 0x6742d7808f0e4a 0x23c2c7826704d2) (w 0x1bc2e288130e8a 0x1f404083ed0f22 0x674027866f0b5e 0x1cbc1ed8955034e)))) (q (q (q (w 0xc01084870d9e 0x2a4377406f83fe 0x134067806f011f 0x11c3a78003000a) (w 0x23f2023c0470fe6 0xf4c114896500d6 0x1be1fc871d0716 0x2dc23f89690db5)) (q (w 0x1d9c38d877f00a6 0x25541f680830d8a 0x1bc39783db009e 0x15040d3862f0cde) (w 0x1d3c0018005019e 0x1cba04ac047009a 0x1e243b9806f00ce 0x11c026809500cf))) (q (q (w 0x1dec00180050e9e 0xf6c027406f808e 0x1cbc0378083009f 0x143a780471482) (w 0x11c02680670006 0x152400180050e9e 0xeb44328a108007 0xa62002c0d50492)) (q (w 0xc3164047906a 0x8c0d285c48007 0x2cc48d898f170e 0x1360ce8565039e) (w 0x1d9c5be812f07c1 0x1e0c28080590a36 0x1c7c3ca87970f1a 0x69c337862f0f16))))))) (q (q (q (q (q (q (w 0x14d2033c0030936 0x1d7c508406f8ca6 0xde4111895108b2 0x1df43ab875d039e) (w 0x1754402874d1042 0x219440a4095834e 0x4e409181b90aaa 0x22241338269024e)) (q (w 0x201c3a881cf09b6 0x194a054c8110efe 0x20bc29a871b046a 0x2eb4125826d0eae) (w 0x25402980a90a02 0x175403383ab02ca 0x158c0d3867d0c5e 0x126c345855f027a))) (q (q (w 0x2c6a033c003096a 0x20bc29b8535046a 0x140413687570eba 0x1e2439a87f70ff2) (w 0x175433e8067012b 0x19e25a849b034e 0x1fa458980b30c61 0x107413e40a99042)) (q (w 0xc4c26184cb132e 0x1e54410826d0152 0xf941f488668153 0x19f4211895d0d42) (w 0x12944a940ab834e 0xfa426d8523118e 0x5b43b38b7d0996 0x1e1c189851b0986)))) (q (q (q (w 0x1e5c3c685010156 0x12d4239878b0e3e 0x2be0d3866f0baa 0x9a400c8245049d) (w 0x1dfc26d825104ce 0x2d4c4b7851b00a6 0x1fac5b388070ea2 0x158c0d385d5019e)) (q (w 0x1594345855f027a 0x1cc426840b7833a 0x111c11a842f0302 0x1d5c41782890a6a) (w 0x2dc280826d0eba 0x2de0d3867d0baa 0x99c03f88650aa9 0xcbc12888db036a))) (q (q (w 0x1d443bf80c309b6 0x132c0a881bd100e 0x63426184c900a6 0x2dc5b183130a36) (w 0x12d423980a9015e 0x157c0d3867d0baa 0xc0ce85650d16 0x69c2ea867d012a)) (q (w 0x19e03384b50936 0x4b4266847f06ad 0x213402c89bb118e 0x16dc2dc85b30bce) (w 0x1a9c09640958b6a 0x9d44a983e50dae 0x136c4ed816d0a46 0x2540ea81ff0452))))) (q (q (q (q (w 0x20bc25184ed00ca 0x19bc32186630c9a 0x1a2c5bd85df0c6a 0x140409e884b034e) (w 0x1e5c3c68bc5033a 0x1e2c38f87950f1e 0x134308837e812b 0x47403d83990aba)) (q (w 0x13c4276826704d2 0x276c0d682c908be 0x73c11484db149a 0x198c28d877f00a6) (w 0x1a2c2ef85c30c86 0x1d4440c819d08d2 0x2544088821100e 0x33c001849b00ce))) (q (q (w 0x8c411a806e809b 0xa2404f867d085e 0x1d0413681a70eba 0x1c6c25181ca80df) (w 0x9bc53d87770eea 0x10b41148231046a 0x19bc33e8643085e 0x1a2c144809f00de)) (q (w 0x146c280826d034e 0x19c04a804d0e9e 0x13606780030936 0x4fc4d283970395) (w 0x19fc41784a304de 0x19f4321864d013e 0x1d7442585d50cde 0xd943458b7b04da)))) (q (q (q (w 0x1fdc3f787f90a02 0x1fc43c487350fda 0x126c033804d11e6 0x1524026c003019e) (w 0x20742a1804c80cf 0x252414c404d80ce 0x4fc3a284d080df 0x19fc193809f0462)) (q (w 0x69c33e85350302 0x1d7440d850104da 0x128c1cb87ae812b 0x25440584691096) (w 0x8c429a83270302 0x19bc33e8643027e 0x1a2c3ae809f0cfe 0x1e441368501034e))) (q (q (w 0x13400180671036 0x19e21686d6809b 0x2565b385411705 0x2082054c1211111) (w 0x1ff423840af90ea 0xe2c4cf843d0d62 0x146c3bf40b7925a 0x1cbc140856b0106)) (q (w 0x2de050845b016e 0x267c1b680750e5d 0x3cc21c86d3082e 0x150437b80b70ff2) (w 0x2bc09e861b0146 0x13404a80a110f6 0x2ddc37840758006 0xf8c5d440b78716)))))) (q (q (q (q (q (w 0x88411880050b8a 0xb8c21a83a10e8e 0x20420b836d076e 0x1074190806b01a2) (w 0x255448283ed0ad6 0x100405b872f07b6 0x19bc31785d50146 0x4f430d8563034e)) (q (w 0x21ec057819d0b5e 0x1d402680950142 0x1d440e80751076 0x189c212814a800b) (w 0x3c437a4075827a 0x960128118812b 0x28e2a4851b0ff1 0x2de1c0855b0c21))) (q (q (w 0xc24d80a31039 0x16ac36940a3815e 0x1ec03986f7004a 0x1754051877f0012) (w 0x246c0d38603001a 0x126c40387510fd6 0x9643d8005015e 0x250c238818701bd)) (q (w 0x1b4c1c58a3f0de6 0x20c03986f70e5e 0x1e5c3dc877f0012 0x28c301806b0936) (w 0x94002804d0006 0x262a48b82800b 0xc72012c51b063a 0x8dc28d86c701e6)))) (q (q (q (w 0x2be28d823c8147 0x1400180250316 0x1ff43c840258e9e 0x2cfc5d6852d0dde) (w 0x23b2063c1a70baa 0x59c26d836301e6 0x175438f87870ece 0x32e002852d034e)) (q (w 0x2eb434082350675 0x32c13680530eae 0x20bc25a894f006a 0x35430181a70baa) (w 0x158c026874f018e 0x142968025027a 0xd844ae87888197 0x22f418783450696))) (q (q (w 0x1d9c03986c11142 0x1ac0f582d50f0e 0x17400c814681b3 0x172434082370e36) (w 0x3641368757175a 0x8c00680cb02ca 0x158c063860301aa 0x940d3813d0baa)) (q (w 0x1429683b10dde 0xe92063c74f009a 0x69c31787870012 0x2cc05187568013) (w 0x17543a789630012 0x1400180c7034e 0x1e1c11d83a48013 0x240c581a70c5e))))) (q (q (q (q (w 0x1bea004c005018e 0x27bc22f80b1024e 0x1e1c3b38b7d0cb6 0x28e02680030f1a) (w 0x1724340807d0435 0x8d459f87750c06 0x9b40298757175a 0x157c41780090146)) (q (w 0x4f434585d50ac6 0x1d3c063872f034e 0x26002852d009a 0x7342068427016d) (w 0x189c01a830108a2 0x4f42b180d5001a 0x2bc3ca40358c06 0x2c8c10440af8006))) (q (q (w 0x2a42aa40b78eca 0x2dc03f88630df6 0x7da054c0b1015a 0x2b621186a107a6) (w 0x1b0405680f30f11 0x9d4054860300e6 0x2df441784db11da 0x1e543c687870ece)) (q (w 0x1a2c2af878b0e3e 0x14b400181a70baa 0x2b60268025000a 0x2ce59f80b3175d) (w 0x3402081490ee1 0x80407f805d0032 0x172434080d51786 0x26405981e70c06)))) (q (q (q (w 0x2b41368757119a 0x25f409e85630762 0x1429681a70baa 0x28a004c0250012) (w 0x67a00cc795105e 0x2cc32d877103de 0x157c004872f0032 0x4f434585d50ac6)) (q (w 0x260028025034e 0x21842a68a151375 0x69c2ea882f0066 0xc6c00f81fa8033) (w 0x9604088fb067e 0x1d3c020c51b1165 0x11f423d85348133 0x23c014809e8147))) (q (q (w 0x9b40678009009a 0x221a014c005015e 0x31416483a300c2 0x1d9c38f852d088a) (w 0xea411d878300d6 0x267c4a284710832 0xc1c58a3f05ea 0x1340048401000a)) (q (w 0x23e050802916fa 0x9d403087651645 0x1a2c04f82c90abe 0x14047872f0106) (w 0x1e5438f878b009a 0x2df43b380030f1a 0x2b6301808f8052 0xe7c40684410db9)))))))) (q (q (q (w 0xfdc06f87890622 0x1cc37986c107a6 0x28fc23880ad00d6 0x24002804d0006) (w 0xa45be87670f02 0x244c6872e8013 0x260148767011e 0x175438e8bad0e9d)) (q (w 0x140148009034e 0x10244688946800b 0x160c2c088e90c5e 0x24f445e40098846) (w 0xc0405e402981be 0x23e2a28004809b 0x2b62d783ad03d9 0x18b201dc03b0139))) (w 0x2544408408f811e 0xf3c1c28184813b 0x20940ef40af8796 0x59c7430746))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136354945515551),(2,16644522015),(3,1179664),(4,86748360332910008484978714),(5,247603725516224686323537100806),(7,517972787932028935),(8,306084846928036256627459973148713239285882166704406562),(11,1441281085924638766),(12,2535600812170845502468021033230342),(16,1117021915707818015),(18,30510028758989411291672900727860142936095195283470),(20,64987585156130857062441110),(24,171),(26,2535583483127539239161829917974554),(29,1288072927828500487),(32,126458871079033),(33,69823362131476081516896302),(35,544999333566054456),(36,8486434619096563007647),(37,14161666199),(38,3948067152569081389070),(39,8080218893171848110102),(40,3948013102775342137361),(41,1135007169776148528),(42,846823530906807084782120001591),(43,129207382008015),(44,123323420671536547930841167),(51,20771641865699894035115444214281109538),(52,20605366676720917908702815054700265506),(54,50184320121860138040179832348880232454),(55,563013732343971896),(56,614091105531159512373588181050),(58,3579078221298399395855),(59,8389091384),(60,12618117929805699014681),(67,1794219),(68,4612136431718720839706),(70,2454424128409222995165649341612066),(71,1523743),(72,118210586943511),(74,1116976829959176220),(75,1040449725315358862),(76,136354878718135),(77,8523233532201562980467),(78,9298194897142962077738),(79,491576),(81,208915598712892),(82,409870999954382877),(84,1900385024037485898950414461840225947151402556483904462875),(85,37783396497498837023989851),(86,15975330754186642186254),(87,69823546729544850326700182),(89,69823103471688896651452438),(90,157240564899854),(91,28317943573556630297682133257446462495304586543122),(92,222846737750257574251306500102),(94,463918595677175822),(95,1117025214510596210),(97,53175408002350557433945359296479215632),(100,614074480144493365903556558903),(102,343045836467964948128630038488230717022234),(105,157232243359766),(106,157232243359758),(107,157232243326990),(110,98967590625448),(111,977399330331181209),(112,53331616178190),(122,127005942538286),(124,35),(129,1040455773166624962),(130,1589419),(132,227),(133,7018327808829524591564149137809434),(134,14905419600110310195234),(135,1040455772025577518),(136,1589421),(137,1589429),(138,8892366574258851537069),(139,1017928977057489010),(141,810744151738220686),(143,255045873156951779398740230154),(149,10847144912192706764806),(150,6510313552),(154,126458871177399),(155,12987624852547017867351),(157,15052993577442152669209),(158,428),(162,1058448727105191982),(166,15100796956),(169,503637012683250568798615480422418822086662),(172,1472695771055865862),(175,10994520702001000833034),(177,10994736881380184383498),(182,76171477058551791911370810),(185,15101091918),(189,60149737269758787654810196241998233606),(191,12214796342),(196,1135043458559803506),(203,1053944578527313966),(204,819698566112337951),(205,1360112928808026126),(206,432),(211,413),(212,1085460979356147758),(213,972895730905170071),(221,1117015865104793660),(223,109412029908202684592807978),(230,50032745373715),(234,11289668611578937106450),(236,132503030603822),(237,249),(238,138555109687410),(239,6510280784),(240,8264979098123574673466),(241,842273197286178931),(242,225),(245,968387732626915470),(246,130869909538296972991258638),(249,2454424131129564483342029243564063),(250,1053958324973297819),(252,14429905055),(259,1396146674501828646),(261,1396146674501730326),(262,1396146124410372118),(264,175925820325917),(265,71031291772820798690484255),(270,276896101591522423837693441040250020334900720022388770),(278,50029859618835),(279,76169189527145128001282106),(287,58830448975883),(288,136352462463135),(295,2028377149487147582856308617043978),(297,1080990368231252039),(300,9150666051479267770566),(303,1139513521471742109),(304,9187518998432672481474),(315,132503030833198),(316,2515266397298923014271456770277404),(320,9298276029016866521177),(321,131953878859832),(323,1837526379173314600),(324,4612231007314788188191),(327,463901001343385614),(328,1040445321497026649),(330,1085481322938507406),(333,21475328048),(335,86446866914381592246206495),(336,1441258544795418670),(337,5111781309109910651151394085429335),(338,262473514573408822846990909450),(339,2028471242300489109506482273075206),(340,8043708243432174264408),(349,127243907144467899847467030),(354,571993285735001815661434486886),(360,12027664488512367419398),(361,12027736546106405347334),(367,136351656902704),(368,70730646931632093517963423),(374,284756435760206055206260326431),(376,986401581178413087),(377,8080606260471344087182),(379,554663031952743786334015184918),(383,5111763978251555257802395288043544),(387,3858174576816157536475397603896128374485172230),(388,4243215057748501389391),(389,777502516148259315945191202842),(390,1085481322737418398),(395,136355616096376),(396,128657491853515),(402,6368961373795883984928796530057262),(404,113813212414094),(405,128657693171867),(409,1441218405171699737),(410,6936868843000473018281953585455155),(428,15772434627),(429,1085484072456282306),(434,3383355),(437,8892344068353730928655),(439,2028466291749516060052333485178886),(441,2332742054721878788405404268511246),(444,37783175091530654948974638),(445,12618090908207934595091),(447,12470404365078758055954),(455,1974396),(456,203417369329699),(457,8670956116774357254286),(458,282280555386464868729455443995),(465,2080555022),(469,136354878382177),(470,166029410197518),(471,450385803542257681),(475,1540279456911474758),(479,1540278906820018198),(480,6288161063098064325695458599387167),(481,30239791308823),(494,421967084667289578646179748031015021772834),(496,123617277286604794686144546),(508,127008090284239),(515,1558296054712647754),(517,1558296054712582170),(521,138554573152450),(543,1441220604195102737),(547,563013731606028348),(548,871585959134056323021737304151),(552,12765628834750780792858),(553,1585333595798102089),(556,43433863667734),(565,194620672491619),(566,194621209395299),(568,15705358563),(569,15436898419),(570,15705333875),(577,106394770294026689950908432),(586,5111763977948954719381432126767249),(587,916151799441142539984130727986),(588,1085494518957351078),(589,253),(593,113652235457531251960594505),(596,1621361843598065704),(597,136905372786883),(599,1085494518957400233),(600,72846451641947976141234370),(606,517973337956999210),(607,132504171765919),(611,1085496717511073962),(616,32947139636544433371283490),(621,175929981108279),(624,9150593986729276547159),(626,8080637785668265959539),(638,124258908258418),(646,13724918087124272185396),(653,126456119107681),(654,4026982425),(661,1666451723256750181),(663,13960339651),(670,1080992561147732067),(678,1751918947952836614),(679,13651153631026661179442),(684,1823976541990764550),(685,1841990940500246534),(686,15089887040847405711394),(687,3449143),(688,3481903),(689,3514655),(690,3547451),(691,1288079526508879883),(704,3383583),(709,3547423),(712,14794739135668052885538),(716,3186983),(719,3186987),(722,3350827),(727,3547439),(728,103367400765086945107173401),(729,3186995),(733,1008893737436971032),(737,3547447),(738,1425454),(739,1117015865104793657),(741,63779392602162),(745,101),(751,3547457),(753,157239759593498),(757,1824012830304206920),(758,1837523629186318408),(759,3318099),(762,252227969492402190),(764,1294366),(767,6510313560),(769,2080587798),(770,3514703),(772,1884262),(778,8389001245),(779,264949393471234821048244518918),(781,3514711),(783,517972787999858726),(785,563003285842837578),(786,175930249510941),(787,3514715),(788,1116980129030930460),(790,240),(794,3514721),(797,1917034),(800,563016481593032760),(801,3449191),(802,3481959),(806,3416427),(812,113259361722383),(813,1288077325875011610),(816,9298275992726473170974),(817,3449203),(818,927848736225615887),(821,549957784193497929607120731413282958934050),(831,563016481593065532),(834,491568),(835,563013731270230072),(837,420),(838,424),(839,17531121683048928624328710),(840,3948067152569081397327),(841,123157852454973),(845,481935743771099215),(848,68725987041368),(855,10552415912150597623822),(871,127008023109826),(875,299613227610234533879222730786),(885,76171477238698530483658866),(894,1117016414861123641),(899,11437526324480443850790),(900,846816880043695580120248672326),(908,102815948431406),(910,1490998),(913,8560329705974331457736),(914,458800),(917,1687630),(918,136355549864130),(919,1753174),(924,15089999657227509891106),(925,8120623152),(931,66528238829624),(932,107214867447922),(933,1017933376915914866),(935,2031736),(937,2064508),(938,14429905046),(939,175930249535544),(941,837756952401887248),(942,8389091376),(945,1135030266030686301),(962,416),(975,539769060099315557196938428422),(979,13651153627726985224245),(1003,1040445322906222615),(1004,819742001720664094),(1018,9298276029012705771609),(1022,1117025214511202418),(1025,15772237994),(1044,14942272545964605792262),(1047,175930250043445),(1048,3449209),(1054,118210050646062),(1055,1441218404903411729),(1056,4464634536726706651192),(1060,517972787932479526),(1061,63779392733266),(1062,14942425704640249831496),(1063,9298276019114752237646),(1064,66527433523256),(1068,15053106169082507141192),(1070,8634062632476034154611),(1073,14351814606019314769930),(1076,517972787932512298),(1078,12765709902292852490266),(1080,1360113478899384334),(1081,91277847448039477437923375),(1084,990463861641951598581708652594),(1089,1589427),(1092,1396182408629731366),(1093,9150548938095129247858),(1099,1044962122311065775),(1102,68725987016733),(1104,968391028141899890),(1105,517964540790104090),(1108,3383643),(1113,1835104),(1116,1693419988130242616),(1117,113812541137055),(1118,116561924391106),(1119,14765744323),(1122,3449175),(1123,563016481593196636),(1127,463901001410535438),(1130,9150593984536427307062),(1131,3416445),(1132,932341891634380959),(1133,175929980952593),(1134,8633787858466026315806),(1139,15052993577442018517068),(1142,138550948626493),(1143,15503745190),(1144,58830449360938),(1147,9298167906338033238046),(1151,102816753819802),(1152,136349642858551),(1153,1053945129088696474),(1154,1585333595798208599),(1162,3481963),(1164,13208332681418425950255),(1169,96218677321870),(1171,1441288230401441847),(1172,481918149437308975),(1173,143617366974359995321851920390),(1175,1116992773749678110),(1178,113810124955694),(1179,1058466323049865370),(1180,131951059410991),(1181,1116992773346942993),(1186,120410617782426),(1187,1585335794821455960),(1189,9150566931048664883227),(1191,43433863667738),(1192,68723436568618),(1198,68725987041360),(1200,91268994965550),(1202,1040449725517127830),(1209,1450044),(1210,4612208495364301086808),(1212,4612208489314503819293),(1213,391858252256043039),(1214,96723363845204846522581098),(1216,12322861933837510909966),(1217,47832447049742),(1225,614085967264501865862003212471),(1228,3758481425),(1232,1378133375638200343),(1233,1085496717980950733),(1235,13318999609771288756258),(1240,3689565013364829315086),(1241,8670987648019868377263),(1246,1013396788113293328),(1248,15975704552955713871886),(1250,175930249535536),(1252,118211594469399),(1254,986391685037899935),(1256,1585320401255915597),(1261,13208413748962376736809),(1262,1288077325875011598),(1265,1058460275534569670),(1271,11437373169657520111647),(1272,932332544376094766),(1273,11807033199946923212847),(1278,106665245892762),(1281,13020627127),(1282,16980033590),(1286,123159933321309),(1288,14315123789751940145186),(1290,14905419600110645796898),(1291,986403780672577695),(1293,1035927981598785678),(1299,13651113095330338922551),(1301,1585405617769291864),(1307,13892968607),(1311,8338914727845095194738),(1313,1008892086827352125),(1316,8523413693780991590574),(1318,11437499272096421175334),(1321,13208386729564038815782),(1322,106664440488106),(1323,13020561583),(1328,31738066224962816346284066),(1340,8671005645374336917646),(1341,8634112154473641828406),(1344,990912328639144093),(1346,9298167939323516395550),(1347,132501755133982),(1349,1058466322915647630),(1353,1117015867252736089),(1356,8670811983991746445390),(1357,7600878300365559554063),(1367,98967590600871),(1368,9150404784419448447030),(1371,1085463728873414798),(1372,9150638968851158327395),(1377,9298167937122211668057),(1379,8265123242997524987979),(1381,10201538617),(1393,1040438178900009135),(1400,1085496716705767594),(1407,123323642009937538569273382),(1408,12322780866295170981919),(1410,213862125977699),(1413,111829881547431942942285874),(1417,9298276025712023183453),(1420,199018785882147),(1441,127006680727726),(1444,1117005969499996217),(1446,108203104088588605979025455),(1453,9150422813660022513722),(1454,9298275989428407902297),(1455,9298275991627162722397),(1463,465522895143708307142464802077541291606022),(1470,1116994974383554617),(1471,100615582834718),(1472,102815008776220),(1478,3506223),(1484,13893132430),(1486,8043600154838469697559),(1487,931007081019835655304376189044),(1492,136355549462585),(1493,136355549462576),(1494,1441220608355950647),(1496,9298140911124588765262),(1497,1080977170870165519),(1503,1116979579207491614),(1504,12322906976431257542670),(1509,1837534625711849512),(1511,14905446625006609326090),(1512,1058452577610752154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577889 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121c1fc83f30589 0x37c05740c59732 0x12c44184fc818f 0xae415582588197) (w 0xe5c2ff40cf8562 0x1ec0ac82d081b3 0x185a06dc08300fe 0x83401c81d1038e)) (q (w 0x38e345855f0746 0x740ba8559179d 0x1fc068828f119e 0x6ac01440f180f6) (w 0xa645e82d501be 0x2aa07ec41d0259 0x2ec448240ab8a02 0x16c43f541078f92))) (q (q (w 0x198451341198da6 0x486380870f11ba 0x1712093c16b0b89 0x4cc2e241298346) (w 0x4ce49185c4825f 0x292209fca1b0b89 0x22ec2e24147831a 0x52e52a85c48293)) (q (w 0x17120a7c9b30b89 0xb842e24157956e 0x59644b85c482c3 0x240a0b3ca570b89) (w 0x46c2e2416b831a 0x5be46c85c48237 0x17120b8ca370b89 0x2a642e2417595c6)))) (q (q (q (w 0x12602485c482f3 0x17120c0cbd10b89 0x12542e24115822a 0x61653c85c48307) (w 0xc320c3c2130b89 0x6345a1418b831a 0x26e04d85c4831b 0x1c4a0cac2b106b1)) (q (w 0x1c5a0cfc541000a 0x24bc0cf870100ee 0x25820cfc00503fe 0x170c5268725023a) (w 0x394480411d833a 0xa0a08ec935023a 0x1dc3fc41a181ce 0xa645080288347))) (q (q (w 0x1cec0d6810502dd 0x24620b7c19f0292 0x2934163863f08da 0x190c13383470aba) (w 0x1140d781b10b86 0x674345809f06d2 0x266409186b50e76 0x1e5c3a888071022)) (q (w 0x39c47640458452 0x1dc4cc869f013e 0x67c25a816f008a 0x116114862d0936) (w 0x1641f081b70eb5 0x69c04f862f11da 0x1e2c3cb87830e76 0x1fd20b7c2290e3e))))) (q (q (q (q (w 0x30c1a881df01ca 0x170c0d385d503fe 0x126c3a940c3833a 0x1140b7822900ee) (w 0x1ad2022c19f0936 0x68c3c4407781ce 0x11624d8229008a 0x201425a8379017d)) (q (w 0x126c3ca862d1042 0x3945af40bf808a 0x68e44e862882df 0x9b40ff80eb13e5) (w 0x175449381a70baa 0x208413680bf034e 0x67c24d80450f2a 0x23b205fc543008b))) (q (q (w 0x6ae04f81a581d2 0x2fc0cf80450452 0x84407486f4817f 0x7fc37e81a70baa) (w 0x1438a8795008a 0x1bf43ab4045817e 0x69c2ea81ff017f 0x11f423b84ec836f)) (q (w 0x18b42a280448373 0x188c05882a4808b 0x70601486d2837b 0x1472042c0850e5d) (w 0x3b407486d311da 0x112076c71701d3 0x71602280cf0e5a 0x99c09c80fb07b9)))) (q (q (q (w 0x27c3928a4d04d2 0x198c0dc819d0b86 0x87207dc1cf0d16 0x89411183250e9a) (w 0x6e41bc80fb0452 0x1a2c2ea85650cc6 0x4e60e78365033a 0x72602280210bf1)) (q (w 0xd443c380570f05 0x324420841d0846 0x39c34f80e516b6 0x7fc5be87950f12) (w 0x23b44bc86dc80af 0x15043cb850100ae 0x7fc3c4879516fa 0x121c25a8139038a))) (q (q (w 0x7142a481c9008a 0x68449c8baa80af 0x114010871303fe 0x32640d80570452) (w 0x11424381ff00e1 0x23b403b871680e3 0x150426d8bad107e 0x1c41b285d500ae)) (q (w 0x31a09cc0450042 0x39c045894b098e 0x11ac04281528117 0x83431f805b0116) (w 0x88c0a8818f0aba 0x1acc49381af0362 0x9b44e2875712a2 0x1504410830b087e)))))) (q (q (q (q (q (w 0x6e409c87150e9a 0x17542e185650cc6 0x73c1b2819d0d16 0x121c25a81ff00e2) (w 0x32402b80450042 0x6ac2a080c880af 0x840ff8b7d0e02 0x3b2038c057008a)) (q (w 0x1140108541175a 0x1c5405f8316810b 0x1c41b285d5010a 0x11401081ff00ae) (w 0x1cb2010c1950192 0x840ff87490ffa 0x11629f8021808a 0x1142a281950825))) (q (q (w 0x23c2fc40218042 0x15e29e880a808b 0x1d3a038c0050cc1 0x2160d385d509b6) (w 0x185c2c881d110f1 0x21cc14b8a4c8117 0x2740e789290246 0x18a204ec1cf02b6)) (q (w 0x214480892f04d6 0x3ec11481ff0006 0xe742864003890e 0xc841d086d6817f) (w 0xf641ea80108193 0x24d40cb401191ce 0x3ee4d384a881db 0x1e245ad80e5045d)))) (q (q (q (w 0x126c0ff879502da 0x30c08e87ca8273 0x9b447687f91042 0x140908139010a) (w 0x8424d868b0cc6 0x20fc3ad822e8187 0x27424d87950f12 0x144be81210186)) (q (w 0x16bc0d385d503fe 0x1a2c331819d0b86 0x18b42a280210936 0x136a04ec62d0a92) (w 0x14c43a340c3834a 0x23b40728b5b03c2 0x7fc3ca8b7d09b6 0x126c3cb81a70baa))) (q (q (w 0x1c042a2811d8f12 0x23e0f2862d011e 0x17fa090c0050bf1 0x2e7c42881df0192) (w 0x23b413380e516ba 0x208411484db04d2 0x7fc3a887f91022 0x126c0d3866f0baa)) (q (w 0x1cba064c045011e 0x1fa42178a3f0022 0x199c05f84470a6e 0x68c35981b50b22) (w 0x249c111822501d6 0x1d743ab874d0fee 0x32413680a3175a 0x27423881ff12fa))))) (q (q (q (q (w 0x126c0d3867d0baa 0x1514022808f0042 0x126c07440118c5a 0x460f280108043) (w 0x17543ca80c30239 0x23e0cf849b034e 0x3945ae808d03bd 0x14c13488ed04ce)) (q (w 0x1fe4410822909b6 0x4424381ff0ea2 0x67c24d81a70baa 0x5bc29b4053811e) (w 0x1642046c1a70cfa 0x2fc3598667036a 0x8940d1808d01d6 0x1fdc3a689270446))) (q (q (w 0x28c5d6875d0eae 0x19f42ea805304da 0xc0cf849b034e 0x84001c011011e) (w 0x6dc0cf4011833e 0xe0088003011e 0x23b4410883f00ed 0x69c2ea808504da)) (q (w 0x23c0cf80030936 0x4639c82868007 0x1c2a001c1db0005 0xc38e40218a36) (w 0x1de110817480a7 0x21613082bf0189 0x1438a851b00a5 0x76c3168005150e)))) (q (q (q (w 0x5243fe408d82e2 0x26c5bf8092811f 0x4bc477862d0962 0x2a12049c053011a) (w 0x1c5c13686870a92 0x1c04038809300ee 0x1504002812f11de 0x5c4029808d0c5a)) (q (w 0x9b4110804680ef 0x150438b80711406 0x59425088ef0c5a 0x14c097807708ea) (w 0x143808715011a 0x4bc03b8197126a 0x18b42a28053011a 0x1c604785f8808f))) (q (q (w 0x1403880ed0241 0x18b40468047025e 0x11e316854500a6 0x3cc5df89991379) (w 0x3dc34b4071800a 0xccc14d86b90366 0x11c03886d504d6 0x69c2ea87010e2a)) (q (w 0x1bfc38a8021000a 0x1a72002c0050006 0xc07380e51276 0x27cc07586be8043) (w 0x8436d826b0666 0x1754001877d0ece 0x2640028047034e 0x1cb2002c62d0a92))))))) (q (q (q (q (q (q (w 0x902010c005019e 0xa440ef834b0a5e 0x1d3c0298121000a 0x152401040059166) (w 0x163168545000a 0x112010c84d1429 0x11e0ed80530482 0xc02381350ed5)) (q (w 0x18bc0728a2a80a7 0xf6c42881a71596 0x1c8c2a087b70942 0x7e439780530956) (w 0xae4158862d008a 0x1e8c00280030ed6 0xe3168549008e 0x60400140058486))) (q (q (w 0x17545d482a0808b 0x78c0014047834e 0x1c60b4800280a7 0xa03bc1270005) (w 0x95c001408d8182 0x24e05d8002811f 0xa04dc25b0005 0x98c001409d84ba)) (q (w 0x2fe00281628177 0x57a060c00503a9 0x1c6400140c3800a 0x32647f8002818b) (w 0xa067c0050d1d 0x53c00140e9939a 0x47600289a081db 0xa090ca810005)))) (q (q (q (w 0x1413c41278dd6 0x4e6002879e826b 0xa05cc0050171 0x2e04001414f93fa) (w 0x56e0b5800282a7 0xa0afc25f0005 0x5c0014163942e 0x5964458002802f)) (q (w 0x24aa0b4c1790005 0x1394001416b800a 0x45608a800282db 0xa0b7c83d0005) (w 0x61400140438086 0x5160a2800282e3 0xa0bac6930005 0x140bd4179853e))) (q (q (w 0x45e08b800282f7 0x2da001c1870005 0x1407840b7800a 0x1600280a881e3) (w 0x13c2054c1330235 0x1ec02e805f14f6 0x4ce13284da8237 0x29ec3bf8ab109d5)) (q (w 0x61643488168303 0x17d20c3cab9101d 0x17e438e80230452 0x25ca054c1ad0152) (w 0x52e043814b04ca 0x21c0a588830135 0x7642a081828137 0x11e08280468297))))) (q (q (q (q (w 0x1db20c1c8830175 0x63e3bb8771037e 0x4fa0cbc73b0dfd 0x4fe2c580d50046) (w 0x35c05080230289 0x10bc03340d381a6 0x235c41885330a46 0x175c2ec827504e6)) (q (w 0x1404114801700de 0x1dc439887e30fd6 0xf341a0814480cf 0x101c205836d0142) (w 0x1dc02940d785fa 0x34c03580d6828b 0x19f4397858b1152 0x14cc1e983db0d06))) (q (q (w 0x1d4c280842312ea 0x131426484cb00ce 0x1dc3a7854108e6 0x1ac0148b9c80cf) (w 0x1754397858101a6 0x1dc411480170006 0x70206bc07715e2 0x1604069806b00e6)) (q (w 0x67e11480170baa 0x2600485e302e1 0x12c08481170311 0x1d3c0cf80098012) (w 0x45e03b81830142 0x160431789470199 0x45c39783db02f2 0x60c050854115e2)))) (q (q (q (w 0x1dc3a7806701ae 0x22066c09b0c5a 0x2603b81830142 0x1cbc482813f0c71) (w 0x3343bf84230012 0x19c0c180a101ae 0x1d3c04d862d0a82 0x18b42a285f900ee)) (q (w 0x10a421386d68013 0x235c41885330a46 0x175c2ec827504e6 0x132c2e3801700de) (w 0x1fbc23984c50a02 0x1f7c2a087f90e6a 0x1b22033c0770e9e 0x34c03580730052))) (q (q (w 0xc2ea872f0b02 0x2bc403385c7002e 0x1c2c2a2877300ee 0xe04d862d0012) (w 0x3b2004c47301d9 0x26c00180178212 0x41411482a08007 0x1d3c014c19d0bbe)) (q (w 0x177c46d873880cf 0xfa41f282890bda 0x108c4ae8353033a 0x1dc43bf869d0d42) (w 0x1c6c3ba86ff0efa 0x18b408a814b00ce 0x151404d80030936 0x70c04e40678c5a)))))) (q (q (q (q (q (w 0x15140ba81ba80df 0x1ce2033c62d00ce 0x136c234805913b6 0x1f843f187e50fd6) (w 0x1dc43dd87e90e62 0x69c317819d0bbe 0x5ea04ec68d0c8a 0x1a6c01d856706fa)) (q (w 0x2c4c3e48817030e 0x24540ce858b0052 0x30a014c09d0d1a 0x16422381770b4a) (w 0x1dfc558818f0ace 0x1dd43bc877d0eda 0x6742c5809d0052 0x1a3448a81a70c5e))) (q (q (w 0x1644ed83e08053 0x1c5438b870511ba 0x1bfc37c870d0e1e 0x19140d3862f0052) (w 0x19c04d849b0d1a 0xa624d81dd0006 0x1fe413980050069 0x6fc05b80830a82)) (q (w 0xec2b3817d019e 0x162c2e189150e76 0x67434685c7039a 0x1fc43fb81bb158e) (w 0x1fb439a87df0f7a 0xa43b9870b0fde 0xc033862d0136 0x104001c62d0a8a)))) (q (q (q (w 0xe00183ab0fee 0xa002c3db05d9 0x2340a2400383b6 0xd60c2880e8053) (w 0xf6c48282bb0c65 0x10740298151006a 0x12c38e82fd082e 0x24d44f882f300d6)) (q (w 0x5bc014808d0e5e 0xa4046885d0006 0x21a201ac00302de 0x5b407482fd02a2) (w 0x1fbc3f881bb04ca 0xc0b78029006a 0xcc449a81688053 0xa40b080098012))) (q (q (w 0x1f1201ac00302de 0xf6c3f3880b0612 0x5bc39785411036 0x205c05588188077) (w 0x1d8c07281188083 0x104180869b0c46 0x41c04e83770302 0x18bc462872f0076)) (q (w 0x1a2c331852b034e 0xcd201dc16f0012 0x1ef41658b0b06ee 0x1dcc3f787df0fe2) (w 0x1a2c46286630076 0xa4004872f006a 0x27c2004c00302de 0x23402284710196))))) (q (q (q (q (w 0x1d3a014c0030012 0x94c1db403587b6 0x107420b803506da 0x5bc3978541026e) (w 0x231431781dd011a 0xc014868b034e 0x9940a740298012 0x23401480358376)) (q (w 0x12400140298006 0x5e014801700ee 0xee238808f0e95 0xa400b816f02c1) (w 0x4cc3a740418006 0x1160d385d5029e 0x3ac02a4049940a 0x186c1ed82a90352))) (q (q (w 0x1094228404b827a 0x1fa440b87c90dea 0x284049803b0096 0x4f43138a050092) (w 0xa4004816f0e5e 0x2600180170082 0x186c35580790b75 0x171c165813d00a2)) (q (w 0x1f7c3fb87f10f7a 0x1cbc00487730fde 0x104014800302de 0x2a4c2ff4009802e) (w 0x24c224876301d6 0x18bc397871d008a 0x1040148009034e 0xd200bc00302de)))) (q (q (q (w 0x6ec3fc8a430126 0x2640018009002e 0x2608280528007 0x1c52001c1db0005) (w 0x7940014017832e 0x35400686028007 0x25ea006c13d0ac6 0x1c2427088d506ee)) (q (w 0xa609e861b0e5e 0x1fe201ac3c10ee5 0x60a01dc7eb000a 0x44c0544041820a) (w 0x2843a7816704ee 0x10608280470082 0x11d4257811301b9 0x1043168077018a))) (q (q (w 0x42424c40458006 0x18b409780450252 0x49a022c0030082 0x150402280f50212) (w 0x76c00180410c5a 0xc08880428083 0x772001c04102de 0x18b400185410a8a)) (q (w 0xe8c07880d48007 0x71c11182068083 0xcc4318a108087 0x1cec02080430416) (w 0x20843a888070452 0x1a2c2af813d0ac6 0xeb402040458246 0x1a342b0813d0ac6)))))))) (q (q (q (q (q (q (q (w 0x11e408080188083 0x7ac16384910926 0x1a34322806b00f6 0x82c01c80230246) (w 0x48c25a80410452 0x11e001868b0abe 0x1cec50888630415 0x2d243df87290086)) (q (w 0xcc01f868b0abe 0x1cbc11489ee8093 0x1a2c2af8049008e 0x10424d80450246) (w 0x11e3a78003096a 0x1822008c2ef0021 0x442924047808e 0x175433784db0a46))) (q (q (w 0x1bc44440118452 0x27c34582650abe 0x1c3c38a87d90246 0x2d22023c003008e) (w 0x148c3b88b01126e 0x12242458829003e 0x1dd438d8125023e 0x7405f401f8efa)) (q (w 0x13b41b6801f0336 0x167c2d980c10b96 0x16c0d78a151422 0x12d41d180d5015a) (w 0x158c0ce87750e36 0x69c337813d0c0a 0x1a2c331868d0ac2 0xd1417e81cc803f)))) (q (q (q (w 0x641c983690ee2 0x7c01180391536 0xebc2ea869d105e 0x1dfc3be8ab1034e) (w 0x1c6c3ba87770dfe 0x126c3168003008e 0x55412780e2803f 0x21244ed806902ba)) (q (w 0x1d44403881908d2 0x48c383868d0c8a 0x432023c68b0abe 0x2d342ac89db08f2) (w 0x1fc0ae815508d2 0xeb414780410236 0x1a3432285610746 0x157c09187070cc6))) (q (q (w 0x156c57f404b8d16 0x46c03f814102ba 0x198c1d188cf051e 0x1914091848f0d16) (w 0x22e400c40518d1a 0x69c337811b0452 0xe4280868b0cc6 0x82c10380ff0096)) (q (w 0x1a2c2af80470452 0xa543e440478246 0x1acc1638023007e 0x205c1d7891900a2) (w 0x11c402874d030e 0x42023c68d0c8a 0x2044280873b0362 0x11c39e87fb101e))))) (q (q (q (q (w 0x2a025c003034e 0x23c400784cf0036 0x82a005c28f097a 0x2c30b8015125e) (w 0x2464276870703a2 0x1c5c46e812313b6 0x1c3c33087150e22 0x191402586f90e1a)) (q (w 0x1a2c331855f0d1a 0xc9c153400b8006 0x5ac0f4867f0a6a 0x54424401b80ca) (w 0x35411f801b024a 0x19f409e85630746 0x128c345866309da 0x69c337868d0c8a))) (q (q (w 0x7a442c867e8037 0x15240b5855b0ee6 0x19400d80390066 0x2ac43bc84ed0946) (w 0x6043bf8a7b0efa 0x1c6c3ba87770dfe 0x19bc32286630016 0x7c0d3868d0d16)) (q (w 0x2e24d862d0006 0xd2c1b583690905 0x8c0018393068e 0x5040aa80fa803f) (w 0x2f2a025c8cf051e 0x5417381410ab6 0x146424861f10e2 0x2e31685450015)))) (q (q (q (w 0x42029c2e701b5 0x6435940118a02 0x15601686990d5a 0x1ca400c85450f91) (w 0x42a032c7cb0f7e 0x1b443f4872501ee 0x11dc43180191422 0xb1c17e89190202)) (q (w 0xda45458347068a 0x1514022804300aa 0xcc011800d0246 0x2e3431384b50082) (w 0x1a2c2af868d0c8a 0xc301807b00e6 0x180c006807b00ca 0xc4a786090082))) (q (q (w 0x17e425a800b0142 0x21b42a487728083 0x2a2c1a2877105fa 0x189c1b480d50046) (w 0x2e343b6869d0ac6 0x1bfc3bf894f075e 0xc020871b0eea 0x126c316800b0142)) (q (w 0x2464029848e8083 0x1a34322874500ae 0x151402340458246 0x11400180410c12) (w 0x180c06a80330c12 0x158c00580a1129e 0x11e0018041027a 0x276c27681d10c2d)))))) (q (q (q (q (q (w 0x1e9c147804b0a02 0x2124173868b0cc6 0x1a343228b4d0246 0xc6409088f680a7) (w 0xd2c1b3832b03ea 0x1f6400a820a80af 0x1be42af804b00a6 0x1a2c33187a70e1a)) (q (w 0x2d34091884905ce 0xd1a029c68d0c8a 0x15e1a4832900ae 0x13040c88545002d) (w 0x8c02b8705066e 0x1c5c46e891500a6 0x1c4442482c70d1a 0x11c389870f0246))) (q (q (w 0x11e00180410016 0x112029c0691091 0x35401986090a82 0x162c0508603129e) (w 0x22a022c003033a 0x64439d87250286 0x190c5a68663001e 0x10c02981550d16)) (q (w 0x3e0ce85c30246 0x82c0e880150ab1 0x285402582291112 0x16bc021800f10e2) (w 0x14c0ae819d0b86 0x1a2c3218b4d05ce 0x1c4446e81231092 0x11438786f90e1a)))) (q (q (q (w 0xc00580470a5a 0x640bf400f8082 0x126c3bf87750e36 0x180c00680d50236) (w 0x162c331800f0dfe 0x104050819d0d16 0x1f5a005c0030016 0x6742c586030cb6)) (q (w 0x1240c9873a801f 0x82a020c03f0f92 0xf0c43840438326 0x11e4c1872e808b) (w 0x67416f85c30085 0x11ac3d340439202 0x126414863d142a 0x1d1440080111035))) (q (q (w 0x69c0cc881d0362 0x814278404b8f8a 0x119c0a8836d0336 0x16bc4d184c7128a) (w 0x14e3458663033a 0x1b4c48086410da1 0x14c05780c707a6 0x19aa029c06b0006)) (q (w 0x20a426d8135038e 0x201c3f58821014a 0x201402487e880af 0x140445c80108093) (w 0x19bc02480658452 0x15c3e540498362 0x6bc0d880530092 0x35402283ad0142))))) (q (q (q (q (w 0x158c2ef85af0cc6 0x69c345807300fe 0xc1d1813d033a 0x151402384b5090e) (w 0x460d88010808f 0x18b424d80470015 0x1be40088016808f 0x4638a81a70e1a)) (q (w 0xc023871703b6 0x5e24d800b090e 0xc00b85451765 0x5c0018041008f) (w 0x1c5c0238010802f 0x2c2438003002e 0x88c31240178936 0x218c05c80479422))) (q (q (w 0xb1c58083050602 0x204c36683fd079e 0x1ac1d680451002 0x181403f807300f6) (w 0x1cbc40e80d50bbe 0xe8c09e856313ba 0x126c00b819d0b5e 0xc5d987c50006)) (q (w 0xc243804a8093 0x12624d800b0092 0x6742ef86250129 0x14e30b819a8097) (w 0x1acc02582230406 0x1ec40b88050da2 0x6c40d9807f00e6 0x6742d783a3008a)))) (q (q (q (w 0x1140d880650006 0xe8c0d3866f090e 0x6742d78003075a 0x151402085450ea6) (w 0xc24d800b0092 0x1063898017802e 0x104008c5450021 0x1c5c001800b090e)) (q (w 0x10a00bc0170936 0x5c0018085012e 0x562020c0230016 0xecc11682d30722) (w 0xbdc01484e105ca 0xa6397868b0cc6 0x212c06f85010da1 0x51c1ad846713c6))) (q (q (w 0x259417f836d074e 0x1cbc16d83f90a8a 0xe8c03580730106 0x126c00b862d0006) (w 0x11c30a40458016 0x1cc43f581390a9a 0x1cbc1bd83bf06ee 0xe4c02082c70a56)) (q (w 0x198c05080d1003e 0x3c30d86350bbe 0x18b409e819d0d16 0x8c005849b002e) (w 0x11401680390066 0x3dc021401f8006 0x1fe2020c0030d6a 0x1cbc04182810166))))))) (q (q (q (q (q (q (w 0x205c02787f0808b 0xd40e88018808f 0x2c643a7804f0fda 0x28417982fd008e) (w 0x1e1400785c30c9a 0xe8c01c8023033a 0x11d40a3872f0106 0x15140a380450006)) (q (w 0x3e2a4800308ea 0x1cbc04183310051 0x152014c0390066 0x10c07b86a9045a) (w 0xb400780290082 0x151424383a30072 0x1cbc041849b0c5a 0x5c00f8475028e))) (q (q (w 0x1c4c007c0030016 0xc00787170022 0x1c7424d800b090e 0x6744e084588017) (w 0x1c4557400f807e 0x87c05d80c90262 0x6c42540118432 0x16640958052802f)) (q (w 0x13ba00dc1b11422 0x17ac28183e501b2 0x208407084530cd6 0x6e409e86350ff2) (w 0x13b200fc68b0cc6 0x20bc2808a11160a 0x70c0dc801f0e9e 0x6bc0d883ad0022)))) (q (q (q (w 0x16bc331806b0142 0x11644a7800f0bbe 0xfc243819d0d16 0x1b2008c541096a) (w 0x285450885590b32 0xa00fc3ad0362 0x1ac3aa40118022 0x82014c00308b2)) (q (w 0x148c14b867f0146 0x4f431a845314c2 0x20bc0d3867d0cde 0x86280819d0bbe) (w 0x2c040cd84b909d9 0x16cc00a80130182 0x6a00aca110036 0x2b0c0f980810462))) (q (q (w 0x1fe441088190fba 0x6742d783ad100e 0x2174151402d807e 0x6a019c0a10fb6) (w 0x1fb43f887cf0102 0xb4019882f0042 0x16c1d6800f0052 0x11644a785df0b5e)) (q (w 0x76c0ff8011033a 0x2c3168541090e 0x66a008c003007e 0x4009801b817e) (w 0x16c508801f0b3e 0x15240084001835e 0x181400a40118c5a 0xeb43458663027a))))) (q (q (q (q (w 0x4e01f819d0b5e 0x153a008c0110e55 0xe400c806300c2 0x1a2c33186030746) (w 0x17402f85ca802b 0xa601c80188043 0x15043fc851b062d 0x76c316800b0a92)) (q (w 0x20bc000402d8022 0x177c3fd880f03da 0x92000c5af075a 0x231a012c05b0596) (w 0xdfc159839709a2 0x17bc2d980c10a9e 0x6bc0d88a151422 0x20bc2d783ad03da))) (q (q (w 0xa5c00740338bbe 0xcc23c80a30a46 0x4f430281ff004a 0x198c0d3867d0cde) (w 0x16bc01f83ad0d16 0x11644a7805b033a 0x167c00d400f8a02 0x7b40d78a11023e)) (q (w 0x5aa00dc5af075a 0x11dc0dc848d059e 0x3c2b3801b08f2 0x16c000874f105e) (w 0xfc22c894f075a 0x177c09e856303fe 0x198c321819d0b5e 0x625a80030d16)))) (q (q (q (w 0x13b41da84890a41 0xcc0cd80c10a9e 0x2844058801d0b66 0x158c06a81ed0036) (w 0x69c33785af027a 0x177c417868b0cc6 0x3e00a8021033a 0x213c00a80210052)) (q (w 0x1f043df87290f92 0xc0ff84b50002 0x47404f40018a5a 0x141c13985b709da) (w 0x144092811f0ab2 0x61c0f6823f035e 0x198c4028817101e 0x16bc01f83ad0d16))) (q (q (w 0x11644a7805b033a 0x202400981ec8037 0x16bc01f83ad0ff6 0x11644a7805b033a) (w 0x3c23480168027 0x14040ce85af075a 0x8fc092816a801f 0x11dc3ff81b914a6)) (q (w 0x20bc009800f08f2 0xeb402d801b0a02 0x177c01f8459129e 0x198c321819d0b5e) (w 0x8401440138d16 0x1f24427800f002a 0x4c3e087bf0e52 0x44016852d0002)))))) (q (q (q (q (q (w 0x2c0ff800303b6 0x157402c8a868003 0x1c3437c81af0362 0x157402c870a801f) (w 0x9d45df823501e6 0x185434287250daa 0x126c38b882f001e 0x4f40ce86350bbe)) (q (w 0x1c1438686f90c5a 0x40ed87150006 0xc441815a8003 0x1fa44a38820801f) (w 0x21c40140118fee 0x1d4401d40138626 0xba40de40179042 0x4b41bb88a307aa))) (q (q (w 0x1fdc3f48b130022 0x26c2008c13d0c6a 0x20400c80d5003e 0x4f42b1801500fa) (w 0x6742ef882f0b5e 0x3fc0808496802b 0x14ac00b8011002a 0x198c367872f0026)) (q (w 0xcc40ff80030d16 0x152425a8541090e 0x4423a81028023 0x174c03e80188027) (w 0x3543a7875301f2 0x1cbc0508603001a 0x4f42b18003001e 0x2c00885410026)))) (q (q (q (w 0x6000862d03b6 0x431685490131 0x62fc800b03b6 0x26004862d097e) (w 0x174c07c8089071d 0x28431681531166 0x532004c0010012 0x3bc49c881d0c2a)) (q (w 0x4004849b0a92 0x76c0ee40018006 0xae4000c49b0002 0x2615780008007) (w 0x2005c2ab0001 0xab4000400d857a 0x460ca8000801f 0x43d180fd117d))) (q (q (w 0x12ac4c9818c8027 0x34001800b0002 0x55c00340038012 0x1e744e48458801b) (w 0x400580090f32 0x5e1788000802b 0x12ac3db800502c9 0x541d887a30c5a)) (q (w 0x438180170f42 0x1eaa002c0f90ba6 0x5c00287a1009a 0x1eb43cc8665002a) (w 0x1600087030022 0x1e7438189c90745 0x56000800b0012 0x1e64011802f0019))))) (q (q (q (q (w 0x3601880010c5a 0x2400780b50835 0x1eac08786ae802f 0x5c3d08301017a) (w 0x3400a813d0ac6 0x1e6400887ad000a 0x42400580010e06 0x17fa002c62d0a92)) (q (w 0xdcc34d840b072a 0xc07387ab141a 0xd341a786270f3a 0x18144c080071782) (w 0x58c3d08301027a 0x18b400887ad000a 0x3e42e987a30f32 0xe00780090002))) (q (q (w 0x36506815f0f71 0x58c3d089050d42 0xf6c09e8635000a 0x2400080310f46) (w 0x12ac3db8015801e 0xc0400180bd0f56 0x1e6400281630f42 0x2431680110f5a)) (q (w 0x156a001c00f0002 0x1b8409d8075014e 0x1e6407580e70d86 0x1e8c00281630f42) (w 0x2400085d301f2 0x117434d4017801e 0x1a441a7836f16de 0x1edc25587ab0596)))) (q (q (q (w 0x58c3d089d1002a 0x4f431a861b000a 0x1e6431680110f5a 0x407c85d30f46) (w 0x5a00ac00f0012 0xc32c8037007a 0x18b42a480010f32 0xac01380148007)) (q (w 0x1e8418087a31302 0x18140d4800702c6 0xc0b7879d027a 0x18b400887ad000a) (w 0x2401880010f32 0xe3168549001e 0x62c00040058662 0x4b2003c62d0006))) (q (q (w 0x58c3d0895d001a 0x2400080310f46 0xd2c2974009801e 0x1c00080030012) (w 0x16002800102e6 0x1400081490005 0x2c1a48002800b 0x2c1a14007801e)) (q (w 0x17e2001c00f0006 0x4431d4005800a 0x1e01180068013 0xe8a001c34b0005) (w 0x43d181df0122 0x2e0018007000a 0x20403e83b5060d 0xe8c31383d90f42))))))))) (w 0x4f40ef8013025a 0x3e4005879d0f46 0x42e98009000a 0xf28003000e))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h59 h61 h67 h69 h73 h80 h95 h96 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577889 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4145 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1344,Z2276,Z3683⟩,⟨Z530,(R Z1552 u96 96),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,Z2966,Z3965⟩,⟨(R u18 Z1089 18),Z2088,Z3460,Z4052⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4167,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1394,Z2331,Z3735⟩,⟨Z618,Z1659,Z2647,Z3904⟩,⟨Z926,(R u34 Z1916 34),(R (R Z3092 u59 59) u64 64),Z3986⟩,⟨(R Z1176 u95 95),(R u34 Z2134 34),Z3521,Z4084⟩⟩,⟨⟨Z323,(R Z1446 u96 96),Z2364,Z3786⟩,⟨Z660,(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨(R u18 Z983 18),Z1997,(R u128 (R u127 Z3292 127) 128),Z4007⟩,⟨Z1218,Z2198,Z3578,Z4108⟩⟩,⟨⟨(R u1 Z423 1),(R Z1498 u125 125),(R (R Z2458 u16 16) u64 64),Z3835⟩,⟨Z761,(R Z1796 u67 67),(R u128 Z2903 128),Z3948⟩,⟨Z1046,Z2042,Z3335,Z4031⟩,⟨(R Z1282 u73 73),Z2232,Z3620,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4153,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1364 u59 59),(R Z2299 u61 61),Z3692⟩,⟨Z544,(R u63 (R u32 Z1563 32) 63),Z2598,Z3882⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,Z2977,Z3971⟩,⟨(R u82 Z1109 82),Z2096,Z3465,Z4056⟩⟩,⟨⟨Z305,(R u32 Z1401 32),Z2337,Z3741⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R Z2673 u56 56),Z3908⟩,⟨Z940,(R u98 Z1932 98),(R u128 Z3109 128),Z3993⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3539,Z4091⟩⟩,⟨⟨Z346,Z1455,(R u63 Z2388 63),Z3799⟩,⟨(R Z694 u16 16),Z1751,(R (R Z2752 u119 119) u125 125),Z3931⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3298 127) 128),Z4011⟩,⟨Z1242,(R Z2218 u111 111),Z3591,Z4112⟩⟩,⟨⟨(R Z484 u2 2),(R u32 Z1502 32),Z2499,Z3848⟩,⟨(R u80 Z807 80),(R u34 Z1810 34),Z2932,Z3952⟩,⟨Z1058,Z2047,Z3372,Z4036⟩,⟨(R u18 Z1293 18),Z2240,Z3637,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4157,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1370,Z2320,Z3706⟩,⟨(R (R Z559 u67 67) u73 73),(R u63 Z1572 63),(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨(R u82 Z902 82),Z1886,Z2991,Z3976⟩,⟨Z1132,(R Z2115 u73 73),Z3491,(R Z4061 u56 56)⟩⟩,⟨⟨Z310,(R u32 Z1407 32),Z2345,Z3759⟩,⟨Z633,(R u98 (R u65 Z1695 65) 98),Z2682,Z3915⟩,⟨Z952,Z1958,Z3196,Z3997⟩,⟨(R u32 Z1187 32),Z2170,Z3546,(R Z4096 u56 56)⟩⟩,⟨⟨Z363,(R Z1471 u61 61),(R u63 Z2396 63),Z3808⟩,⟨Z735,Z1768,(R Z2776 u56 56),Z3938⟩,⟨Z1023,Z2020,Z3319,Z4015⟩,⟨Z1251,(R (R Z2222 u111 111) u123 123),Z3602,Z4116⟩⟩,⟨⟨Z517,Z1510,Z2537,Z3860⟩,⟨(R u80 Z814 80),(R u34 Z1815 34),(R (R Z2938 u59 59) u61 61),(R Z3957 u56 56)⟩,⟨(R Z1074 u69 69),Z2067,Z3417,Z4040⟩,⟨(R u18 Z1303 18),Z2250,Z3644,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4161,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3721⟩,⟨Z565,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3898⟩,⟨(R u82 Z910 82),(R Z1903 u69 69),Z3017,Z3982⟩,⟨(R Z1154 u55 55),(R u34 Z2125 34),Z3498,Z4080⟩⟩,⟨⟨Z317,Z1418,Z2359,Z3764⟩,⟨Z643,(R u98 Z1730 98),Z2719,Z3919⟩,⟨(R u18 Z971 18),(R Z1979 u55 55),(R (R Z3201 u61 61) u64 64),Z4003⟩,⟨(R Z1205 u56 56),Z2192,Z3561,Z4102⟩⟩,⟨⟨(R u1 Z414 1),(R Z1494 u95 95),(R u63 Z2402 63),Z3817⟩,⟨Z750,Z1780,Z2787,Z3943⟩,⟨Z1037,(R Z2037 u56 56),Z3325,Z4025⟩,⟨Z1260,Z2228,Z3616,Z4121⟩⟩,⟨⟨Z522,Z1525,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z830,(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125),Z3961⟩,⟨(R u18 Z1082 18),Z2077,Z3439,Z4045⟩,⟨(R u82 Z1323 82),Z2257,Z3668,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4147,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1349,Z2285,Z3684⟩,⟨Z531,(R u63 (R u32 Z1557 32) 63),(R u98 (R u82 Z2586 82) 98),Z3879⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,Z2968,Z3968⟩,⟨(R u18 Z1094 18),Z2089,Z3462,Z4053⟩⟩,⟨⟨Z300,(R u32 Z1395 32),Z2332,Z3737⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),Z2655,Z3905⟩,⟨Z935,(R u34 Z1917 34),(R (R Z3093 u59 59) u64 64),Z3990⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3524,Z4086⟩⟩,⟨⟨Z334,Z1447,Z2365,Z3787⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3927⟩,⟨(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3293 127) 128),Z4008⟩,⟨Z1235,Z2205,Z3579,Z4109⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1499 u95 95) u125 125),(R (R Z2459 u16 16) u64 64),Z3837⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1800 34),(R Z2908 u119 119),Z3949⟩,⟨Z1048,Z2043,Z3337,Z4032⟩,⟨(R Z1285 u73 73),Z2233,Z3632,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4154 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1366 u59 59),(R Z2300 u61 61),Z3697⟩,⟨Z545,(R u63 Z1568 63),Z2610,Z3883⟩,⟨(R u18 Z891 18),Z1877,Z2978,Z3972⟩,⟨(R u82 Z1113 82),Z2102,Z3467,Z4057⟩⟩,⟨⟨Z307,Z1403,Z2339,Z3745⟩,⟨Z630,(R u98 (R u65 Z1689 65) 98),Z2678,Z3909⟩,⟨Z941,(R u98 Z1936 98),(R u128 Z3114 128),Z3994⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3540,Z4092⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1464,(R u63 Z2390 63),Z3800⟩,⟨(R Z695 u16 16),Z1763,Z2753,Z3934⟩,⟨(R u82 Z1007 82),Z2011,(R u128 (R Z3316 u96 96) 128),Z4012⟩,⟨Z1245,(R (R Z2219 u111 111) u123 123),Z3594,Z4113⟩⟩,⟨⟨Z512,(R u32 Z1503 32),Z2511,Z3849⟩,⟨(R u80 Z808 80),(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61),Z3953⟩,⟨Z1064,Z2057,Z3385,Z4037⟩,⟨(R u18 Z1297 18),Z2241,Z3639,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4158 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1375,(R (R Z2323 u111 111) u125 125),Z3716⟩,⟨(R (R Z560 u67 67) u73 73),(R u63 Z1573 63),(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨(R u82 Z903 82),Z1892,Z2992,(R Z3977 u56 56)⟩,⟨Z1135,(R Z2116 u73 73),Z3493,Z4062⟩⟩,⟨⟨Z314,(R u32 Z1411 32),Z2351,Z3760⟩,⟨Z634,(R u34 Z1723 34),Z2699,Z3916⟩,⟨Z961,Z1962,(R (R Z3198 u61 61) u64 64),Z3998⟩,⟨(R u32 Z1190 32),Z2172,Z3553,Z4097⟩⟩,⟨⟨(R Z377 u16 16),(R Z1473 u61 61),(R u63 Z2398 63),Z3810⟩,⟨(R Z747 u16 16),Z1769,(R Z2779 u56 56),Z3939⟩,⟨Z1025,Z2026,Z3321,Z4016⟩,⟨Z1254,Z2223,Z3613,Z4118⟩⟩,⟨⟨Z518,(R u32 Z1513 32),Z2538,Z3861⟩,⟨(R u80 Z816 80),(R u98 Z1826 98),Z2958,Z3958⟩,⟨(R Z1075 u69 69),Z2070,Z3424,Z4041⟩,⟨(R u18 Z1306 18),Z2252,Z3651,(R Z4137 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R Z4163 u56 56),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1391 u123 123),(R (R Z2328 u111 111) u125 125),Z3722⟩,⟨(R Z588 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2643 u119 119),Z3899⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),Z3071,Z3983⟩,⟨(R Z1155 u55 55),(R u34 Z2128 34),Z3500,Z4081⟩⟩,⟨⟨Z318,Z1423,Z2361,Z3765⟩,⟨Z647,(R u98 Z1731 98),(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨(R u18 Z972 18),(R Z1982 u55 55),(R u63 Z3246 63),Z4004⟩,⟨Z1212,(R Z2193 u59 59),Z3572,Z4104⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1495 u95 95) u125 125),Z2435,Z3823⟩,⟨(R u80 Z751 80),Z1789,Z2804,Z3944⟩,⟨Z1038,Z2039,Z3327,Z4028⟩,⟨Z1262,Z2229,Z3617,Z4122⟩⟩,⟨⟨Z524,Z1532,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R Z2963 u125 125),Z3962⟩,⟨(R u18 Z1083 18),Z2080,Z3445,(R Z4046 u56 56)⟩,⟨(R u82 Z1325 82),Z2258,Z3670,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4149,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1355,Z2294,Z3686⟩,⟨Z532,(R u63 (R u32 Z1560 32) 63),(R u98 (R u82 Z2587 82) 98),Z3880⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,Z2969,Z3969⟩,⟨(R u82 Z1103 82),Z2091,Z3463,Z4054⟩⟩,⟨⟨Z302,(R u32 Z1399 32),Z2333,Z3738⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),Z2656,Z3906⟩,⟨Z936,(R u34 Z1918 34),(R (R Z3094 u59 59) u64 64),Z3991⟩,⟨(R Z1178 u119 119),(R u34 Z2137 34),Z3525,Z4089⟩⟩,⟨⟨Z335,Z1452,Z2381,Z3789⟩,⟨Z671,(R u98 (R Z1745 u66 66) 98),(R (R Z2748 u119 119) u125 125),Z3929⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3295 127) 128),(R Z4009 u56 56)⟩,⟨Z1236,Z2211,Z3582,(R Z4110 u56 56)⟩⟩,⟨⟨(R u1 Z426 1),Z1500,(R (R Z2460 u16 16) u64 64),Z3840⟩,⟨(R u80 Z804 80),(R u34 Z1801 34),Z2912,Z3950⟩,⟨Z1051,Z2044,Z3339,Z4033⟩,⟨(R Z1286 u73 73),Z2235,Z3633,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4155,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1367 u59 59),(R Z2302 u61 61),Z3703⟩,⟨Z548,(R u63 Z1569 63),(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,Z2989,Z3973⟩,⟨Z1129,(R Z2112 u73 73),Z3488,Z4059⟩⟩,⟨⟨Z308,Z1404,Z2341,Z3756⟩,⟨Z631,(R u98 (R u65 Z1692 65) 98),Z2679,Z3910⟩,⟨Z948,(R u98 Z1937 98),Z3177,Z3995⟩,⟨Z1182,(R u98 Z2154 98),Z3542,Z4094⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1469 u61 61),(R u63 Z2392 63),Z3803⟩,⟨(R u80 Z713 80),Z1764,Z2761,(R Z3936 u56 56)⟩,⟨(R u82 Z1009 82),Z2013,Z3317,Z4013⟩,⟨Z1247,(R Z2220 u123 123),Z3595,Z4114⟩⟩,⟨⟨Z513,(R u32 Z1504 32),Z2513,Z3854⟩,⟨(R u80 Z810 80),(R u34 Z1812 34),(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨(R Z1070 u69 69),Z2064,Z3395,Z4038⟩,⟨(R u18 Z1299 18),Z2242,Z3641,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1381,(R Z2324 u111 111),Z3718⟩,⟨(R (R Z562 u67 67) u73 73),(R u32 Z1607 32),Z2630,Z3896⟩,⟨(R u82 Z906 82),(R Z1900 u69 69),Z2995,Z3979⟩,⟨(R Z1151 u55 55),(R u34 Z2119 34),Z3495,Z4063⟩⟩,⟨⟨Z315,(R u32 Z1412 32),Z2354,Z3762⟩,⟨Z637,(R u34 Z1726 34),Z2700,Z3917⟩,⟨(R Z964 u67 67),Z1965,(R (R Z3199 u61 61) u64 64),Z3999⟩,⟨(R u32 Z1196 32),Z2174,Z3559,Z4098⟩⟩,⟨⟨(R u1 Z408 1),Z1481,(R u63 Z2399 63),Z3813⟩,⟨(R Z748 u16 16),Z1777,Z2781,Z3940⟩,⟨Z1027,Z2029,Z3323,Z4021⟩,⟨Z1256,Z2224,Z3614,Z4119⟩⟩,⟨⟨Z519,(R u32 Z1515 32),Z2539,Z3863⟩,⟨(R u80 Z818 80),(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨(R u18 Z1077 18),Z2074,Z3432,Z4042⟩,⟨(R u82 Z1316 82),Z2253,Z3661,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),(R Z4164 u56 56),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3724⟩,⟨(R Z590 u16 16),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨Z917,(R u34 Z1910 34),Z3086,Z3984⟩,⟨Z1161,(R u34 Z2131 34),Z3505,Z4082⟩⟩,⟨⟨Z319,Z1428,Z2362,Z3773⟩,⟨Z648,(R u98 Z1732 98),(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨(R u18 Z974 18),(R Z1983 u55 55),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4005⟩,⟨Z1214,(R Z2195 u59 59),Z3574,Z4105⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1496 u95 95) u125 125),Z2446,Z3830⟩,⟨(R u80 Z752 80),(R Z1794 u67 67),Z2805,Z3945⟩,⟨Z1039,Z2040,Z3328,Z4029⟩,⟨Z1268,Z2230,Z3618,Z4123⟩⟩,⟨⟨Z525,Z1535,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R (R Z2964 u123 123) u125 125),Z3963⟩,⟨(R u18 Z1087 18),Z2083,Z3456,Z4048⟩,⟨(R u82 Z1329 82),Z2259,Z3680,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4151,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,(R Z1363 u59 59),(R Z2297 u61 61),Z3690⟩,⟨Z536,(R u63 (R u32 Z1562 32) 63),Z2594,Z3881⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,Z2972,Z3970⟩,⟨(R u82 Z1107 82),Z2093,Z3464,Z4055⟩⟩,⟨⟨Z304,(R u32 Z1400 32),Z2335,Z3739⟩,⟨Z625,(R u34 (R u1 Z1668 1) 34),(R Z2670 u56 56),Z3907⟩,⟨Z937,(R u34 Z1922 34),(R (R Z3096 u59 59) u64 64),Z3992⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3538,Z4090⟩⟩,⟨⟨Z336,Z1453,(R u63 Z2385 63),Z3794⟩,⟨Z690,Z1746,(R (R Z2750 u119 119) u125 125),Z3930⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3296 127) 128),(R Z4010 u56 56)⟩,⟨Z1239,(R (R Z2217 u111 111) u123 123),Z3589,Z4111⟩⟩,⟨⟨Z460,(R u32 Z1501 32),Z2488,Z3847⟩,⟨(R u80 Z805 80),(R u34 Z1802 34),Z2922,Z3951⟩,⟨Z1053,Z2045,Z3341,Z4034⟩,⟨(R u18 Z1290 18),Z2236,Z3635,(R Z4129 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4156,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1369,Z2311,Z3704⟩,⟨Z557,(R u63 Z1571 63),(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨(R u82 Z901 82),Z1881,Z2990,Z3975⟩,⟨Z1130,(R Z2114 u73 73),Z3489,Z4060⟩⟩,⟨⟨Z309,(R u32 Z1406 32),Z2343,Z3758⟩,⟨Z632,(R u98 (R u65 Z1694 65) 98),Z2680,(R Z3914 u56 56)⟩,⟨Z950,(R u98 Z1942 98),Z3194,Z3996⟩,⟨(R u32 Z1184 32),(R u98 Z2157 98),Z3543,(R Z4095 u56 56)⟩⟩,⟨⟨Z353,(R Z1470 u61 61),(R u63 Z2394 63),Z3806⟩,⟨Z724,Z1765,Z2762,Z3937⟩,⟨(R u82 Z1011 82),Z2016,Z3318,Z4014⟩,⟨Z1248,(R (R Z2221 u111 111) u123 123),Z3596,Z4115⟩⟩,⟨⟨Z516,Z1509,Z2525,Z3858⟩,⟨(R u80 Z812 80),(R u34 Z1813 34),(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨(R Z1072 u69 69),Z2065,Z3412,Z4039⟩,⟨(R u18 Z1302 18),Z2243,Z3642,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4160,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨(R (R Z564 u67 67) u73 73),(R u32 Z1617 32),(R (R Z2641 u119 119) u123 123),Z3897⟩,⟨(R u82 Z907 82),(R Z1901 u69 69),Z2997,Z3980⟩,⟨(R Z1153 u55 55),(R u34 Z2122 34),Z3496,Z4064⟩⟩,⟨⟨Z316,(R u32 Z1413 32),Z2358,Z3763⟩,⟨Z639,(R u34 (R Z1729 u2 2) 34),Z2706,Z3918⟩,⟨(R Z967 u67 67),Z1971,(R (R Z3200 u61 61) u64 64),Z4000⟩,⟨(R u32 Z1199 32),(R Z2191 u59 59),Z3560,Z4100⟩⟩,⟨⟨(R u1 Z411 1),Z1490,(R u63 Z2401 63),Z3816⟩,⟨(R Z749 u16 16),Z1778,Z2782,Z3942⟩,⟨Z1032,(R Z2034 u56 56),Z3324,Z4023⟩,⟨Z1259,Z2226,Z3615,(R Z4120 u56 56)⟩⟩,⟨⟨Z521,(R u32 Z1516 32),(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨(R u80 Z821 80),(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z3960⟩,⟨(R u18 Z1081 18),Z2076,Z3437,Z4044⟩,⟨(R u82 Z1319 82),Z2256,Z3665,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z4166,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1393 u95 95) u123 123),Z2330,Z3733⟩,⟨(R u80 Z597 80),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨Z924,(R u34 Z1911 34),Z3087,Z3985⟩,⟨Z1167,(R u34 Z2132 34),Z3517,Z4083⟩⟩,⟨⟨Z320,Z1430,Z2363,Z3774⟩,⟨Z654,(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨(R u18 Z981 18),(R Z1984 u55 55),(R u128 (R u127 Z3291 127) 128),Z4006⟩,⟨Z1215,(R Z2196 u59 59),Z3575,Z4106⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1497 u95 95) u125 125),(R Z2456 u64 64),Z3833⟩,⟨(R u80 Z755 80),(R Z1795 u67 67),(R u128 Z2896 128),Z3947⟩,⟨Z1044,Z2041,Z3333,(R Z4030 u56 56)⟩,⟨Z1274,Z2231,Z3619,Z4124⟩⟩,⟨⟨Z529,Z1536,(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,Z2965,Z3964⟩,⟨(R u18 Z1088 18),Z2086,Z3458,Z4049⟩,⟨Z1341,Z2275,Z3682,Z4143⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
