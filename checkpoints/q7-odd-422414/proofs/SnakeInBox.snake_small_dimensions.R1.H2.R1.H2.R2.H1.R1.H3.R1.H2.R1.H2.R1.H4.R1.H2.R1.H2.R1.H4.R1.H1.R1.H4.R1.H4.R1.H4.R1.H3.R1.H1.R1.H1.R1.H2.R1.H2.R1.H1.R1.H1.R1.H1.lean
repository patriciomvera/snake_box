import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 1360113478899417126) (lf 5973368855) (lf 3522871)) (node (lf 87420906365063) (lf 1515577) (lf 1859683) (lf 3506547)) (node (lf 32437673631771) (lf 1646665) (lf 15906726061) (lf 1523770)) (node (lf 56628003282983) (lf 114363102445710) (lf 136905641107641) (lf 56628003282983))) (node (node (lf 10134610055) (lf 132503030849709) (lf 66526963769417) (lf 3342667)) (node (lf 10035389090457605750792) (lf 1414163272303001642) (lf 128108608643239) (lf 3441023)) (node (lf 120407194837147) (lf 14564270217) (lf 13577380161131920359472) (lf 2031736)) (node (lf 3288670247) (lf 114912858316945) (lf 8658034785) (lf 3288670247))) (node (node (lf 1812062219) (lf 11289920813158069854226) (lf 12765570287955624935450) (lf 3490139)) (node (lf 12013756563) (lf 12685107373) (lf 132506789404873) (lf 123155503644696)) (node (lf 17044242358287) (lf 120410416439435) (lf 1666395090623021106) (lf 17044242358287)) (node (lf 58827831894059) (lf 8855446076609772716176) (lf 3326221) (lf 58827831894059))) (node (node (lf 774704907479523466) (lf 12416622771) (lf 794719) (lf 3441003)) (node (lf 2080563207) (lf 1745101) (lf 1630361895557480490) (lf 126454441230366)) (node (lf 10537345169) (lf 15906480269) (lf 136905641320629) (lf 10537345169)) (node (lf 4094009387) (lf 133055135768722) (lf 3309863) (lf 4094009387)))) (node (node (node (lf 1204363) (lf 97318524510351) (lf 1540282755513368598) (lf 3473723)) (node (lf 113811198713999) (lf 66524279136281) (lf 133606435250403) (lf 3309941)) (node (lf 32437539397643) (lf 5973352521) (lf 132507057627309) (lf 126456320278586)) (node (lf 10847144907794660253702) (lf 62127843434573) (lf 136905573990584) (lf 10847144907794660253702))) (node (node (lf 13355901063) (lf 132503030800529) (lf 136903762026649) (lf 3457359)) (node (lf 14027202705) (lf 12685107379) (lf 127558852591782) (lf 86871082516496)) (node (lf 120407194820755) (lf 50033081294923) (lf 132506789224625) (lf 131955220676686)) (node (lf 7046832169) (lf 132506252353743) (lf 3195139) (lf 7046832169))) (node (node (lf 5033385995) (lf 133602810945683) (lf 14698561690) (lf 3490145)) (node (lf 954862087250813074) (lf 851282596235411612) (lf 136905372803273) (lf 102265050841116)) (node (lf 1288081172555022350) (lf 1053955576194228362) (lf 134156727894226) (lf 1288081172555022350)) (node (lf 10994736874783114616842) (lf 63227623530515) (lf 3244315) (lf 10994736874783114616842))) (node (node (lf 25840603766799) (lf 12685090997) (lf 6376087631) (lf 3178861)) (node (lf 711652314142883974) (lf 6912811079) (lf 129758144512170) (lf 136350046027806)) (node (lf 86871888822416) (lf 44535523106831) (lf 16712114357) (lf 86871888822416)) (node (lf 11879686315) (lf 6241820755) (lf 3440943) (lf 11879686315)))) (node (node (node (lf 1543626759) (lf 11745452199) (lf 5973385241) (lf 3178821)) (node (lf 96217938911367) (lf 136901614297241) (lf 1892455) (lf 3424633)) (node (lf 50029859659795) (lf 14027399367) (lf 70926084186217) (lf 136351925076026)) (node (lf 127004935774343) (lf 62128917192783) (lf 16376496316) (lf 127004935774343))) (node (node (lf 9740205152083657170950) (lf 63225610018867) (lf 136903761928345) (lf 3359063)) (node (lf 3422740499) (lf 103916399648923) (lf 62129454243913) (lf 113259361976336)) (node (lf 120409073868939) (lf 58829979607051) (lf 132506990543024) (lf 128657491050586)) (node (lf 15637749927) (lf 123709085556881) (lf 3350935) (lf 15637749927))) (node (node (lf 11476787339) (lf 837769598330101906) (lf 53332555817045) (lf 3408231)) (node (lf 30238650343447) (lf 1499311) (lf 1117020816129196200) (lf 133051376877596)) (node (lf 1302679) (lf 6241755211) (lf 133605831098546) (lf 1302679)) (node (lf 129204361715851) (lf 63228026183699) (lf 3473695) (lf 129204361715851))) (node (node (lf 43432789794827) (lf 1396146674501828646) (lf 6375989279) (lf 3375473)) (node (lf 48929945346057) (lf 6912794631) (lf 62129722712141) (lf 1490998)) (node (lf 434217) (lf 12322848423038629232654) (lf 70926621122649) (lf 434217)) (node (lf 11879686285) (lf 14564368595) (lf 3244337) (lf 11879686285)))) (node (node (node (lf 4764917767) (lf 62125695688749) (lf 5973286937) (lf 3293509)) (node (lf 6420178585566483398790) (lf 1116994424628740264) (lf 1612345848116297766) (lf 3416479)) (node (lf 50031738707987) (lf 14564335817) (lf 13577380161132188991568) (lf 1884262)) (node (lf 819750800968704134) (lf 62128917192777) (lf 16376496316) (lf 819750800968704134))) (node (node (lf 900812294115631238) (lf 63225878470707) (lf 51133398278171) (lf 3490135)) (node (lf 12013707411) (lf 1548349) (lf 66528037642281) (lf 131951059927056)) (node (lf 51131384569883) (lf 129206509478091) (lf 63228563054643) (lf 128658296356966)) (node (lf 1400875) (lf 132505178546321) (lf 3514795) (lf 1400875))) (node (node (lf 13624500363) (lf 3825639475) (lf 53332555767837) (lf 3539303)) (node (lf 30238650327059) (lf 630857) (lf 59930564976683) (lf 1294366)) (node (lf 15100797085) (lf 14027432139) (lf 1675403390463148084) (lf 15100797085)) (node (lf 1053937981860438154) (lf 133604958691475) (lf 3195173) (lf 1053937981860438154))) (node (node (lf 43433863667727) (lf 12416639155) (lf 12987084341976450695248) (lf 3539313)) (node (lf 7969822186296669536392) (lf 127007083520135) (lf 16175177963) (lf 126456051843126)) (node (lf 1482925) (lf 113813078204559) (lf 13872528070710125068344) (lf 1482925)) (node (lf 1433647) (lf 14564368533) (lf 3359031) (lf 1433647))))) (node (node (node (node (lf 141838208024582) (lf 1360113478899417102) (lf 5973270551) (lf 3309881)) (node (lf 96216999387271) (lf 31339772813337) (lf 63229100089443) (lf 3539315)) (node (lf 50029859676187) (lf 5436416071) (lf 130307900154029) (lf 113262180548666)) (node (lf 30239724199943) (lf 113813011087502) (lf 136904835801273) (lf 30239724199943))) (node (node (lf 11208351879) (lf 132503030849705) (lf 66526963769369) (lf 3359055)) (node (lf 9731956873) (lf 1414163272303001626) (lf 127008828350631) (lf 3473791)) (node (lf 120407060603027) (lf 15638012041) (lf 132507057856721) (lf 119860592590926)) (node (lf 3825541159) (lf 123709085573321) (lf 8657969249) (lf 3825541159))) (node (node (lf 2885804043) (lf 11289920815357093109778) (lf 12765570287405265141786) (lf 3244381)) (node (lf 14161240211) (lf 12685107357) (lf 132506789404841) (lf 131951596797976)) (node (lf 10551960965571011592206) (lf 129206509461643) (lf 134706483716307) (lf 10551960965571011592206)) (node (lf 58827026554891) (lf 1728595) (lf 3211535) (lf 58827026554891))) (node (node (lf 918828891648401546) (lf 12685058227) (lf 6510338127) (lf 3457387)) (node (lf 3691241495) (lf 14228750536) (lf 130307900334283) (lf 128653464518686)) (node (lf 15100780697) (lf 1062963875027697804) (lf 16443662549) (lf 15100780697)) (node (lf 7315234859) (lf 133055538421906) (lf 3309867) (lf 7315234859)))) (node (node (node (lf 9799024774) (lf 11879702695) (lf 1540282755110715414) (lf 3522875)) (node (lf 96217938911371) (lf 11511308765289616048152) (lf 15705358563) (lf 3342709)) (node (lf 50029725442059) (lf 7047094345) (lf 15906480301) (lf 128655343566906)) (node (lf 10847144912192706764806) (lf 53331750412361) (lf 136904768684216) (lf 10847144912192706764806))) (node (node (lf 13356032135) (lf 797232803100295312) (lf 136904298930377) (lf 3490127)) (node (lf 7674638247921714299016) (lf 12685107371) (lf 127008761233574) (lf 100065222246416)) (node (lf 120407194820747) (lf 58829174317131) (lf 132506990739664) (lf 133054732320846)) (node (lf 7046897705) (lf 123709085573265) (lf 3227907) (lf 7046897705))) (node (node (lf 11476770955) (lf 133603213631667) (lf 14698496154) (lf 3514795)) (node (lf 1237015) (lf 1532087) (lf 136905372803241) (lf 1277980)) (node (lf 10671579287) (lf 1053962173263995018) (lf 134156727894194) (lf 10671579287)) (node (lf 10994736881380184383498) (lf 7718264915) (lf 3359007) (lf 10994736881380184383498))) (node (node (lf 43432789811215) (lf 16443187381) (lf 6376087583) (lf 3244397)) (node (lf 819742003801809042) (lf 6912860231) (lf 129758144315562) (lf 100067235512366)) (node (lf 123155906789520) (lf 12322848423588720623686) (lf 16443416757) (lf 123155906789520)) (node (lf 12684992683) (lf 6241853525) (lf 3457327) (lf 12684992683)))) (node (node (node (lf 2617368583) (lf 11745419407) (lf 6510288969) (lf 3195205)) (node (lf 113810124955783) (lf 136901614280857) (lf 57731273482279) (lf 3449251)) (node (lf 32437673615371) (lf 14564270279) (lf 62129722695761) (lf 1687630)) (node (lf 127005875364007) (lf 53331750412305) (lf 1999036) (lf 127005875364007))) (node (node (lf 84122371432583) (lf 63225878454323) (lf 1008925627771322520) (lf 3408215)) (node (lf 5570224147) (lf 12550824107) (lf 62129454243881) (lf 119856431841296)) (node (lf 6862900449933387776138) (lf 12175328513094859710474) (lf 132506722107568) (lf 131956025983066)) (node (lf 12416589993) (lf 132505178579089) (lf 3416479) (lf 12416589993))) (node (node (lf 13624270987) (lf 1089973376620331187) (lf 53332555817037) (lf 3424615)) (node (lf 2080579607) (lf 1499295) (lf 1117024664621220008) (lf 95668115193886)) (node (lf 1302671) (lf 7315497035) (lf 2007157) (lf 1302671)) (node (lf 129205167022219) (lf 12470512453668838203410) (lf 3490079) (lf 129205167022219))) (node (node (lf 43433863536651) (lf 1396146674501828630) (lf 1843297) (lf 3457393)) (node (lf 48932092846103) (lf 12027736546106405347334) (lf 62129722712109) (lf 113261912113206)) (node (lf 160532187676712) (lf 114912858300615) (lf 70926621024345) (lf 160532187676712)) (node (lf 15906250925) (lf 16443416787) (lf 3162419) (lf 15906250925)))) (node (node (node (lf 9597689991) (lf 62125695688745) (lf 8120901657) (lf 3342661)) (node (lf 7600842263877932630150) (lf 1531963) (lf 1612345848116068390) (lf 3359103)) (node (lf 50031738707979) (lf 15638077641) (lf 13577380161132188991536) (lf 1917034)) (node (lf 1035923583082487942) (lf 62128917192721) (lf 1056863) (lf 1035923583082487942))) (node (node (lf 900812294652502150) (lf 63225610002451) (lf 51133398212635) (lf 3539287)) (node (lf 14161191059) (lf 33539064504349) (lf 13282160193960348811304) (lf 86871619387416)) (node (lf 12684861595) (lf 129207314784459) (lf 1666395641519816786) (lf 131956831289446)) (node (lf 58827026571307) (lf 132506252353681) (lf 3547567) (lf 58827026571307))) (node (node (lf 15944059559947) (lf 4094074931) (lf 12839352759550854397980) (lf 3178857)) (node (lf 2080563219) (lf 178126521466952) (lf 1630362445917470794) (lf 113260301500446)) (node (lf 10671562897) (lf 15906480331) (lf 1675405039931916340) (lf 10671562897)) (node (lf 1053944578930204810) (lf 133605361344659) (lf 3309861) (lf 1053944578930204810))) (node (node (lf 81605370651179753903570950) (lf 12416639143) (lf 12987084341976450662480) (lf 3391859)) (node (lf 1269787) (lf 127007486173319) (lf 132507057873101) (lf 128655075131446)) (node (lf 12081004712) (lf 114363102478534) (lf 13872528070709319761976) (lf 12081004712)) (node (lf 26941189349391) (lf 16443416725) (lf 3408183) (lf 26941189349391))))) (node (node (node (node (lf 1138823) (lf 1360113478899384334) (lf 1540282755513466950) (lf 3391803)) (node (lf 113809185431687) (lf 66524279136309) (lf 194620672491619) (lf 3178869)) (node (lf 32437539397651) (lf 5973286983) (lf 16175177933) (lf 119859250413626)) (node (lf 56628540203047) (lf 1712209) (lf 136905574121688) (lf 56628540203047))) (node (node (lf 13355835527) (lf 132503030849681) (lf 136904298930389) (lf 3408207)) (node (lf 114908697059465) (lf 1414163272302936090) (lf 127558852821190) (lf 3506559)) (node (lf 120407060603019) (lf 8560262142083443769480) (lf 132507057856689) (lf 126457662455886)) (node (lf 2751782921) (lf 132505178595529) (lf 3162371) (lf 2751782921))) (node (node (lf 5033287691) (lf 133602945179827) (lf 120410684874907) (lf 3318163)) (node (lf 14161436819) (lf 12685058205) (lf 136904835915977) (lf 136349643374616)) (node (lf 1288081172555055126) (lf 129207314768011) (lf 134706483716275) (lf 1288081172555055126)) (node (lf 58827831861259) (lf 6107603027) (lf 3490065) (lf 58827831861259))) (node (node (lf 918828892453707914) (lf 12148170901) (lf 6510338079) (lf 3506539)) (node (lf 3691175943) (lf 1630279) (lf 130307900137643) (lf 131951999451166)) (node (lf 15100780689) (lf 1695823) (lf 16443662517) (lf 15100780689)) (node (lf 4094042157) (lf 1744981) (lf 3359023) (lf 4094042157)))) (node (node (node (lf 1105927) (lf 97318524477583) (lf 1777753) (lf 3350935)) (node (lf 113810124955787) (lf 136901614297269) (lf 16242229475) (lf 3252619)) (node (lf 50031738724379) (lf 7047159881) (lf 1080994218401956012) (lf 131953878499386)) (node (lf 127005338443943) (lf 62127843434569) (lf 1121530463204868280) (lf 127005338443943))) (node (node (lf 7305658333200028598407) (lf 1080961228892078224) (lf 123709622395033) (lf 3539279)) (node (lf 1204243) (lf 12685107355) (lf 1908841) (lf 102264245534736)) (node (lf 120409073901723) (lf 58829979639883) (lf 132506990739632) (lf 123159932829786)) (node (lf 11879653543) (lf 132505178595473) (lf 3293443) (lf 11879653543))) (node (node (lf 13624254603) (lf 133602945163411) (lf 120410617757850) (lf 3162467)) (node (lf 17044108140563) (lf 1532079) (lf 132506789159081) (lf 119857237147676)) (node (lf 10671579279) (lf 1679437) (lf 134156727763122) (lf 10671579279)) (node (lf 129204361732267) (lf 6107586579) (lf 3408159) (lf 129204361732267))) (node (node (lf 43433863553039) (lf 16443220149) (lf 778319) (lf 3342701)) (node (lf 819742003801809030) (lf 5302181895) (lf 129207784521898) (lf 1425454)) (node (lf 123155906756752) (lf 12322848423588720623630) (lf 1117027414004367540) (lf 123155906756752)) (node (lf 15906218155) (lf 7852466261) (lf 3506479) (lf 15906218155)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 8120967257) (lf 3227973)) (node (lf 113811198697607) (lf 136901614182553) (lf 57731273252903) (lf 3187075)) (node (lf 50029859659787) (lf 15638012103) (lf 62129722695729) (lf 1785946)) (node (lf 127005338427527) (lf 62127843434513) (lf 1933500) (lf 127005338427527))) (node (node (lf 92918464454791) (lf 63225475784723) (lf 1117012018828214424) (lf 3424599)) (node (lf 3422773267) (lf 12550824091) (lf 66527500755017) (lf 123154966773776)) (node (lf 1286173) (lf 12175328519691929477130) (lf 1990771) (lf 133055537627226)) (node (lf 15637815465) (lf 132506252353737) (lf 3449251) (lf 15637815465))) (node (node (lf 11476885643) (lf 1089973376486105234) (lf 53332555816989) (lf 3457383)) (node (lf 1677910023) (lf 1433759) (lf 1925227) (lf 100066161770526)) (node (lf 10671579279) (lf 6241787981) (lf 66528306159701) (lf 10671579279)) (node (lf 837765199746654346) (lf 133605361361107) (lf 3522847) (lf 837765199746654346))) (node (node (lf 25840603750407) (lf 1396146674501730326) (lf 12986944728738600517712) (lf 3482023)) (node (lf 12416393367) (lf 127007486189767) (lf 1639370194860736556) (lf 119858981978166)) (node (lf 1417385) (lf 114912858300559) (lf 13872528070710125199448) (lf 1417385)) (node (lf 15906349229) (lf 14295916693) (lf 3309875) (lf 15906349229)))) (node (node (node (lf 11208302727) (lf 62125695688721) (lf 66526963769429) (lf 3162439)) (node (lf 44533509398543) (lf 33539064487979) (lf 1612345298024710182) (lf 3383707)) (node (lf 85231410240267290920763402) (lf 14027399305) (lf 13577312604388730732592) (lf 1966192)) (node (lf 1035927981531652230) (lf 123709085573325) (lf 25636634718) (lf 1035927981531652230))) (node (node (lf 900812294652559497) (lf 63225878437907) (lf 12765570287955625001034) (lf 3391835)) (node (lf 10403111059) (lf 33539064438813) (lf 13282196226605859799080) (lf 100065759117336)) (node (lf 846763051944411276) (lf 120410282221707) (lf 1666395641519816754) (lf 133056342933606)) (node (lf 58827831877675) (lf 8265082710607389065360) (lf 3383707) (lf 58827831877675))) (node (node (lf 42333143965709) (lf 7852171315) (lf 12839366271999003951132) (lf 3211625)) (node (lf 3691175955) (lf 1679561) (lf 1630362445917470762) (lf 119857371365406)) (node (lf 15100797081) (lf 13758980237) (lf 16712114419) (lf 15100797081)) (node (lf 1417261) (lf 133055538430163) (lf 3326245) (lf 1417261))) (node (node (lf 87420906365067) (lf 12282388647) (lf 15101272273) (lf 3424627)) (node (lf 17044376608787) (lf 113263121064070) (lf 132507057873069) (lf 131953610063926)) (node (lf 1368103) (lf 936862535504150670) (lf 136905641238745) (lf 1368103)) (node (lf 26941189316623) (lf 1098997070630109332) (lf 3424567) (lf 26941189316623))))) (node (node (node (node (lf 1204359) (lf 1360112928808026126) (lf 1540282755513466902) (lf 3440955)) (node (lf 113810124972175) (lf 66524279136297) (lf 194621209395299) (lf 3277173)) (node (lf 50029725442067) (lf 7047028807) (lf 16175177901) (lf 123157785346106)) (node (lf 56628003266567) (lf 53331750412365) (lf 136905574121656) (lf 56628003266567))) (node (node (lf 11208417415) (lf 132503030833297) (lf 123709622493337) (lf 3440975)) (node (lf 11879456911) (lf 1414162721943142426) (lf 127558852821158) (lf 3539327)) (node (lf 120409073885339) (lf 1663051) (lf 132507057660081) (lf 128656685744206)) (node (lf 7046766631) (lf 114912858284177) (lf 3187075) (lf 7046766631))) (node (node (lf 2885902347) (lf 133603213615283) (lf 14698561738) (lf 3375457)) (node (lf 810733705035423890) (lf 12684992669) (lf 136904835915945) (lf 86871887822876)) (node (lf 1288081172555055118) (lf 981897982156300426) (lf 133605898215603) (lf 1288081172555055118)) (node (lf 10994520702001000833034) (lf 7718215763) (lf 3522833) (lf 10994520702001000833034))) (node (node (lf 1171471) (lf 16443154611) (lf 778331) (lf 3539307)) (node (lf 100615582834823) (lf 5302198343) (lf 129758144512202) (lf 133051511095326)) (node (lf 15100747921) (lf 44535523139599) (lf 16712114389) (lf 15100747921)) (node (lf 7315267629) (lf 5973385299) (lf 3408175) (lf 7315267629)))) (node (node (node (lf 2617319431) (lf 11879702671) (lf 6510288981) (lf 3547567)) (node (lf 113811198697611) (lf 136901614297257) (lf 16242262243) (lf 3375481)) (node (lf 32437673615379) (lf 5973286921) (lf 1974385) (lf 133053390143546)) (node (lf 127005875314855) (lf 44535523123217) (lf 1999084) (lf 127005875314855))) (node (node (lf 13745036271623) (lf 1466419) (lf 136904298930329) (lf 3342675)) (node (lf 1812127763) (lf 103916399648939) (lf 66528037642343) (lf 1179664)) (node (lf 120409073868947) (lf 50033081278475) (lf 1085497268139327664) (lf 126458467762266)) (node (lf 12416524455) (lf 132506252353741) (lf 3326211) (lf 12416524455))) (node (node (lf 10403045515) (lf 133603213598867) (lf 120410617757850) (lf 3342691)) (node (lf 1677910035) (lf 1532063) (lf 1080992019110232232) (lf 126454307012636)) (node (lf 1302683) (lf 5436448843) (lf 1099011914909499570) (lf 1302683)) (node (lf 129204227498123) (lf 7718199315) (lf 3440927) (lf 129204227498123))) (node (node (lf 25840603750411) (lf 1499191) (lf 778271) (lf 3285391)) (node (lf 819742003734659206) (lf 56630151012359) (lf 1941613) (lf 102266795671606)) (node (lf 123155772539024) (lf 12322848423588720590862) (lf 2039929) (lf 123155772539024)) (node (lf 12685025453) (lf 7852499029) (lf 3522863) (lf 12685025453)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 6510288921) (lf 3260741)) (node (lf 113811198828687) (lf 833265998702641304) (lf 1612345848116297798) (lf 3219847)) (node (lf 50031738740763) (lf 13490512009) (lf 70926084186193) (lf 1835104)) (node (lf 127005875298439) (lf 62128917192781) (lf 16376496316) (lf 127005875298439))) (node (node (lf 756688309946753158) (lf 32439284424723) (lf 1794139) (lf 3473751)) (node (lf 5570256915) (lf 846779546229620890) (lf 66527500754985) (lf 126453501706256)) (node (lf 51129237069837) (lf 120410416455883) (lf 64329148555315) (lf 136354475212896)) (node (lf 15637881001) (lf 123709085524113) (lf 3482023) (lf 15637881001))) (node (node (lf 13624369291) (lf 1482805) (lf 51133398294557) (lf 3506535)) (node (lf 3691192343) (lf 102266796621982) (lf 59930565173323) (lf 102265185058846)) (node (lf 10671595673) (lf 7315628109) (lf 66528306159669) (lf 10671595673)) (node (lf 1053944579064430763) (lf 120410819158163) (lf 3178789) (lf 1053944579064430763))) (node (node (lf 43432789794823) (lf 1396146124410372118) (lf 12987084341976450695256) (lf 3506545)) (node (lf 12416393353) (lf 113812943986823) (lf 1639371844329504812) (lf 123157516910646)) (node (lf 1482921) (lf 114912858267791) (lf 13872528070710125199416) (lf 1482921)) (node (lf 15906218125) (lf 16443449557) (lf 3326259) (lf 15906218125)))) (node (node (node (lf 13355786375) (lf 11215841098488869093392) (lf 66526426865689) (lf 3342663)) (node (lf 10035389090457605750796) (lf 32439015923739) (lf 128108608643271) (lf 3408255)) (node (lf 87421711769747) (lf 15638143177) (lf 13577380161132188794928) (lf 1982578)) (node (lf 1384489) (lf 132505178595533) (lf 8658034801) (lf 1384489))) (node (node (lf 1138699) (lf 11289668611578937106450) (lf 12765570287955625000986) (lf 3440987)) (node (lf 14161207443) (lf 12685107381) (lf 136905372803303) (lf 1245208)) (node (lf 1302559) (lf 129207314800843) (lf 1666395641519685682) (lf 1302559)) (node (lf 32438747488267) (lf 8855378520966094717072) (lf 3211529) (lf 32438747488267))) (node (node (lf 9887797121271134789642) (lf 7852204085) (lf 6510338139) (lf 3391851)) (node (lf 30238650327047) (lf 1745097) (lf 1630362445917274154) (lf 123155906297886)) (node (lf 15100797073) (lf 15906513101) (lf 136905641320661) (lf 15100797073)) (node (lf 3288703019) (lf 119860996235410) (lf 3211559) (lf 3288703019))) (node (node (lf 113809185431691) (lf 828762948696850582) (lf 15101264080) (lf 3473779)) (node (lf 17044376608779) (lf 126457260597382) (lf 15906726093) (lf 136351656640566)) (node (lf 30239724216359) (lf 114363102478478) (lf 136905641238713) (lf 30239724216359)) (node (lf 25841409253391) (lf 5973368903) (lf 3473719) (lf 25841409253391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfe357821d0dd9 0x1d061c8846306d5 0xdfa3a1c31905c5 0xc441bf4745870a) (w 0xb9424b47478706 0x1d2e39f85208e93 0x172a3a6c0690405 0x1a4c2f445cb8d3a)) (q (w 0x1d3e08b81448bd3 0x2243a8c3a106fd 0x1a4634986908ea7 0x12923aac1170e0d) (w 0x119423d47578912 0x1d6e25785748eb3 0x16723aec5cb0c8d 0x174c2dc875f8d4a))) (q (q (w 0x16723b1c1490ec3 0x1a3c3b2c5bd0d36 0x1da634e868e8ecf 0x1a6a3acc75d0eb1) (w 0x1a6e2ce86470d3a 0x1d9c2bc476b88f6 0x19562db86548edb 0x1d640a2476f893a)) (q (w 0x1dc63b3875a8eb3 0x111a3b4c7690bf1 0x6c42694773867e 0x1d0e1ac87428eeb) (w 0xe9c17147778702 0x16ec2ea43a18742 0x1a9c08b8147074f 0x1a3433545d58b3a)))) (q (q (q (w 0x13d616d84f50c2a 0x19dc2e2c64b0b89 0x1de60c282008cef 0x1dee2f586750ba1) (w 0xd2a3bec39b08f5 0x51a3bfc00b07b6 0x1ddc1c14781822e 0x1d2e257874a8eef)) (q (w 0x2a3c1c1c10405 0xeac1c04785849e 0x175c34a85f28f0f 0x146a2f9c1730482) (w 0x51a3c4c21b0972 0x984128478b8ef6 0x7ac0f685908f1b 0x1e460b187168f1f))) (q (q (w 0x8123c9c4f90a55 0x5242e885b70bd6 0x12fc0c984a68f2b 0x1c7437686f10e32) (w 0x15742a647978e42 0x1e6e27c84e68f33 0x16123cec2c30e01 0x192c324479f8992)) (q (w 0x18a633a86288c93 0x17b4315c64b0c55 0x16d62da85fc8f43 0x18123d1c4670db9) (w 0x1a842ce47a58d32 0x1e9e19b844a8d43 0x1c5a3d4c5b70bd5 0xe7417147ab88c2))))) (q (q (q (q (w 0x1b6a3d7c7130f5b 0x11bc36c47b188de 0x1ec623687b08f67 0x4a43dac12b0015) (w 0x17e634e85f88f6f 0x173c31ac6930c69 0x18c23ddc4090f73 0x1ef634786318d3a)) (q (w 0x3ba3dfc5b50b9d 0x19d435147c1817a 0x8142f5c59d0bd6 0x17be2dd85ee8f87) (w 0x1f1e31d87c5840a 0x10243e4c6350c4d 0x105437f47cb86de 0x18c432347cd8dee))) (q (q (w 0x16e62dc85d28f9f 0x17722e9c61105b5 0x112a2d8c1730b62 0x15742c445dd8682) (w 0x1f4e34d84788fa3 0x14aa3eac08d0015 0x1f5438947d78a0a 0xa8c3d285fa8fab)) (q (w 0x15742a545fb84ee 0x1f6e24484e88fb3 0x191c311c69d0c45 0x1f7634c863c8d3b) (w 0xebc23f47df8c66 0x1f862b384c905c6 0x1c823f1c55d0b09 0x18a42e847e58b3e)))) (q (q (q (w 0x14c23f4c36f0fcf 0x168439047eb8a0a 0x130c25447ed8e2e 0x17a42fe47ef831a) (w 0x2622f4c275040a 0x17f61c0837b00a6 0x189a3f8c7bb0291 0x11bc3d147f38d26)) (q (w 0x1fd6257849a8f47 0x14ca3e5c7cb0e25 0x13423fbc1ad0362 0x1fe6298852d0636) (w 0x14ca352c64b0d49 0xf023fdc319063e 0xe041c1831906b2 0x16de2db86728ffb))) (q (q (w 0x19ce0f581f509d5 0xa923ffc2fb0701 0x1a4c33e48018382 0x8aa303c6071007) (w 0xe141c048058366 0x202634a85a4900f 0x202e0b980030bae 0x15e20ddc1bb0386)) (q (w 0x1a6433d480d8846 0x20460e08206901f 0x194633d86990ca1 0x16962d385a50005) (w 0xe022d3c31105fd 0x1da42bd467b8052 0x169c1bf476984ea 0x1a642f345a78706)))))) (q (q (q (q (q (w 0x205609684489027 0x182a40bc3a505c5 0xa2440645bb8b76 0x20360c2849c8c17) (w 0x206602a805709d9 0x13b240dc33f0705 0x148240ec05100a6 0x13a240fc39b043a)) (q (w 0x154c2c7482189f2 0x209615c85929047 0x13e42c748278aa6 0x20ae13385929053) (w 0x20b629d84ef1045 0x1122417c5530b25 0x19d43314831825e 0x163a33ac6090cc7))) (q (q (w 0xa8a419c59504da 0x19d415248358472 0x163a41bc1c109be 0x1a6432f483989de) (w 0x20f61f983e09077 0x138241fc3a50701 0x13bc2ca48418906 0x19f434986609087)) (q (w 0xa8233ec53b09b6 0x130429548458b76 0x204e409865e908f 0x11fa424c4e10406) (w 0xcfc227484b8752 0x213e2b38592909b 0x21463d980970dd9 0x111c22580c30f69)))) (q (q (q (w 0x214e3d9802b0f6b 0x1c542368713067e 0x24c3da485588ce 0x1ecc19f88550706) (w 0x119c38a846d0e26 0x1c543da87b290ab 0x24c1c147b588ce 0x11b438987b30f6a)) (q (w 0x215e0a987b28f6b 0x1ed423388530e29 0x214e14487208f6b 0x1c642b3874b0e41) (w 0x12b424084a50b1e 0x147c29084e109de 0x16f42d986710cbe 0x1cfc10085e50bce))) (q (q (w 0xea40e082e30e3a 0x1bb41c283a30756 0xb3c16a83810e02 0x1eac0be859b0056) (w 0xc9c42a871b0f66 0x119c38a87b5066e 0x12922cdc46d0e26 0xf5c24782e305ea)) (q (w 0xd0400583370efe 0x6640ce81b10892 0x166c3db82d305aa 0x1c4c3da88550f66) (w 0x166e233871508da 0x1c74240873f1091 0x6c43fb81c1094a 0xb3c0ce81990e02))))) (q (q (q (q (w 0x21441ba837905a6 0x19c04b8093010e 0x11b438987b30b36 0x1ed419388550e36) (w 0x6763498652812f 0xde638983a30f5d 0x112c2cdc04f06fd 0x1c4c04987d48b67)) (q (w 0x8b60bc822c8b7b 0x5dc28682c90b29 0xe8c1d4803d02ea 0x25e04b8381005a) (w 0x14ac29881b509a1 0x17960a787b289a3 0xb8a2f3c4670e29 0xf5c005465f8856))) (q (q (w 0xd041b98379012e 0x57c0ae833f0892 0xcdc3d582cf02b2 0x17943d9846d0e26) (w 0xf5e18982e2812f 0x25c1c0847f07e2 0x179419b87ab0892 0x25e2f3846d0e26)) (q (w 0x25a2f2c1530db1 0x53c225409790ae 0x1a4e0e087008bcf 0x1bc23a5c0c3088d) (w 0x106c2bc477f85a6 0x119c2f387148f57 0x1c6a04bc7b3012e 0x25a3d7c7190906)))) (q (q (q (w 0x20b426d409782a2 0x1f562a985848f6b 0x16142c481b7099d 0x25e04b87b2905b) (w 0xdea3d9c3a30f59 0x202430848498752 0xb8a308c2db0006 0xfdc2c74809876a)) (q (w 0x215618982fc90a3 0x112242bc33b0895 0xcfc1bd485987aa 0x16140db858890b7) (w 0x1bac03486aa90bb 0x11bc06981448dd7 0x2186251848c90bf 0x11da431c6990b99))) (q (q (w 0xcbc308469b8d36 0xc4425448658652 0x12242a448678636 0x164c0fa858e90d3) (w 0x111c02b834890d7 0x1efc0a4486d8892 0x7d40bd486f84e6 0x163c439c26910e3)) (q (w 0xefa43ac58910ba 0xb8416f847f02ca 0x138414f854090ef 0x12b42a98574853f) (w 0x21ee25f853290f3 0x21f620487cf08f5 0x184231ec8630c79 0x16721e2c3cd078a))))))) (q (q (q (q (q (q (w 0x109c17143cd8d46 0x12b429946a3885a 0x197e212865e90c7 0x512404c3af1011) (w 0x105c3dd487f8202 0x166a440c85f01a6 0x1834310459b80ae 0xcce00183330b5e)) (q (w 0xce4441c4ff09cd 0x221e125854a910b 0x12c625883990a31 0x1d8a3b0c7610289) (w 0x1efc139488980d6 0x101c3dc81488f7f 0x22361c885189117 0x38c3ddc7bb0289))) (q (q (w 0x63c26184a6911f 0x224e1c5847a9123 0x18e244ac1170ec1 0x1a96204859d0d4a) (w 0xb6a34fc69f0b39 0x158c2a4461b8c36 0x22662918584912f 0x18e244dc0e30291)) (q (w 0x38c35246398c96 0x22760e987848d4b 0x167415385bb0d4d 0x1a6634c869e913f) (w 0x1a9c300c60f0c01 0xa24450c59d04e6 0xe141bd48a381ae 0x941bd48a585ca)))) (q (q (q (w 0x22a61d488a786fe 0x11e2455c60104ed 0x229c17f48ad8722 0x45c44f48af86f6) (w 0x22ce27f82e29163 0x51245ac25f0ab1 0xd7c23f48b781c6 0x22ee25784969173)) (q (w 0x131c25381af0b15 0x22fe13c854a917b 0x2306263818f094d 0x230e2b082450a95) (w 0xb6a462c8750b25 0xac17e46158c2a 0x12aa463c4a5094e 0x1dd425548c985f6))) (q (q (w 0x1a643024775894a 0x161234cc2a50c0b 0x15742c748cb897e 0x233e19d8446919b) (w 0x22ba153c117054d 0x6c426748d18672 0x1584122854c91a7 0x235e08b844091ab)) (q (w 0x15ea30cc61905b5 0x79c27a47678ece 0x12740d384bc89eb 0x192c32041a7892e) (w 0x192e07182728c83 0xd1a302c6050545 0x236627484e700b2 0x163a329c7f30ca5))))) (q (q (q (q (w 0xbac1b547f38ac6 0x23760f581d491b7 0x12fc29548df855e 0x238e035814691c3) (w 0x1fa603587e9028d 0x182a3adc59f0eb5 0x11ac3a7460b8b42 0x1df62d1877c8e9f)) (q (w 0x21f23c4c59f0f11 0x1194440487d88c2 0x119623287589103 0x1f2a3acc4710fd1) (w 0x16b400147cb812e 0x16be2d780028b5b 0xa2d4c5a90005 0x175c0b940038b56))) (q (q (w 0x175e2ec81728b57 0xb6a0b9c5db02e5 0x185c16d45d98c26 0x1676353859c85b7) (w 0x19322e3c60f0b8d 0x1a5430e45db8d2a 0x16a634b85a88c1f 0x17622ebc6970bad)) (q (w 0x1a3400145d98d2e 0x184e34686148007 0x16b216dc66f05b5 0x191430c45ad8c8a) (w 0x170630685c08c2b 0x16ba2fbc60d0bed 0x11bc45b45af8c1a 0x185e23786a48c1b)))) (q (q (q (w 0x236a30cc0c507bd 0x22642c7461d865a 0x19361ea88968c8b 0x163a30cc6190a95) (w 0x1414268466f8a0a 0x1a362d685f489a3 0x101a34ac33d0895 0x22ba34bc5790f7a)) (q (w 0x15742a446a5866e 0x1ef63e483708d4f 0x15423f4c1030c19 0x51a45bc54b07e6) (w 0x23961b888db8fce 0xe041bd80530695 0x164c0fa850c91cf 0x53c22448e98b1e))) (q (q (w 0x38406d85ae91d7 0x232a477c14911db 0xb9c30848f18abe 0x16bc32748f385da) (w 0x18be2d7862e91eb 0x1ac1ca88db06d9 0x23de081885e91b7 0x165426181ef0455)) (q (w 0x23e6282852b0a62 0x3ec47dc3c30891 0x23c621288f091fb 0x189a3ebc4bf0fad) (w 0x1a5a47fc53b1006 0x190432b469781ae 0x1417f83808caf 0x240e1a5890180a6)))))) (q (q (q (q (q (w 0xfcc2c94905915e 0x1a5e1448696920f 0x1212484c80f0a75 0x198c31b490b91ea) (w 0xbac241840509b6 0x112a486c3cb065a 0x229c005412d825a 0x5ea487c4450b36)) (q (w 0x187c179491184d2 0x159c474461f8b5e 0x245607d84489227 0x163a48bc0fb0895) (w 0xc9c22349198ace 0x165248ec3c31237 0x9b42b6491f84da 0x18fe401863e84db))) (q (q (w 0x1652490c4ad0a55 0x12ea136c58f04da 0x16c433649238356 0x8a4113817a8cdb) (w 0x249e428826c924b 0x14aa494c4c10949 0x14b2495c3150622 0x139a496c5310636)) (q (w 0x22d42bd492f8912 0x15942a548b58aea 0x13e4282886c9263 0xd541a8836a9267) (w 0x11400885ae926b 0x15e249bc36f06d6 0x5ea2bcc5751246 0x190c22d4923858a)))) (q (q (q (w 0xe443b5445b8c26 0x13ec19d84e69273 0xdac02283349277 0xe4423d493d86de) (w 0x14841ab84f4927f 0x136a27ac4af0a32 0x112a4a0c35706a2 0xc542534943868a)) (q (w 0xab42ca49458956 0x24864908496928f 0x1e4a4a4c3850a55 0x152a4a5c319063e) (w 0xf824a6c565048e 0x233c4a7c44b0186 0xf7a467c2e10676 0x10124a8c3470012))) (q (q (w 0xc9c225495385d6 0x253e4a7844692ab 0x1414136495786b6 0xd24225495985c2) (w 0x21b41f080090186 0x2576160817a92b7 0x1ed2015c02b0331 0x112422583c3064e)) (q (w 0x129c01584a48f6b 0x257e07a85888057 0x2586140840d0b11 0x22f42c5827b0055) (w 0x36c205427b894e 0x132417143cf879e 0x259626284a492c7 0x259e2528313118d))))) (q (q (q (q (w 0x25a6218842905c5 0x19ce28086730b29 0x3c605080f10291 0x259a13dc4bf04f5) (w 0xa342c3496b897e 0x16b42f0496d8ad2 0x220e19d888292df 0x164a4b8c2c10b29)) (q (w 0x18824b9c569057e 0x24f403880770b5e 0x24f617583cf06de 0x25d635088030a75) (w 0x12924bbc2df12b5 0xa342c44979895a 0x25f645e817a92f7 0x25fe28082c70b29))) (q (q (w 0x162a4c0c28f02f5 0x26162638983851e 0x132c29681b30b15 0x15a40bd498789f2) (w 0x262e40487929313 0x263616282c702f5 0x163a4c7c2eb092d 0xf2c4a9499189fe)) (q (w 0x25ee2b0897a92a7 0x16424c9c3db0aa1 0xad4128499589de 0x153413080c104f2) (w 0x3440a249978b0e 0x266e1ad84469333 0x15324cec6490cc9 0x23324cfc561048e)))) (q (q (q (w 0xf544d0c2e30a0a 0x233443985929347 0x21ce2ae885d0b12 0x22ba30cc6190a91) (w 0x1dca4d2c37b0626 0xcdc4a749a787e2 0x26ae19c82e29353 0x125a4d6c1ed03a9)) (q (w 0x20b24d7c2e50906 0xb8a4d8c2df0ace 0x9742ad49b387e6 0xb8a4dac53b0a82) (w 0xfcc3b949b78ace 0x244e48982e29373 0xb8a4d4c2e11351 0x6417949bb9232))) (q (q (w 0x20a2179c407080a 0xc641cf82e307ee 0x146028837e937b 0x243a4dfc34309da) (w 0xcfc3b9844b0186 0x2706193837e921f 0x11224e1c3d905c5 0xd0c1bf49c58182)) (q (w 0x27262af8548938f 0x205a3a8c3390ea1 0xb744684817873e 0x272e42882e291a3) (w 0x14ca4e6c4f91296 0x38c3a749cf8366 0x274e131825093a3 0x164c2a782b10891)))))))) (q (q (q (q (q (q (q (w 0x1a222a7c56307aa 0xb9440349d58c2a 0x27660d684a893af 0x276e252831f0ee9) (w 0x5ea4eec6390d01 0xa542c549df8a0e 0xbd44b249e1898e 0x278e13f82d692cb)) (q (w 0x161a4f2c35f05c5 0x14324f3c4c7051e 0xbdc1c0450d85c2 0x27ae1e5840693d3) (w 0x222a4f6c3cb0809 0x239a445c0d30796 0x27be16e83131296 0x97411f85f70c35))) (q (q (w 0x9763d9847e847f 0x164a2fbc5690b11 0xfdc2c349f18ad2 0x21be068886e93e7) (w 0x20242b385230b1d 0x18ca4fac5670b0a 0x15f42c749099212 0x27e6282852b13ef)) (q (w 0x27ee17183f110d9 0x1a224fec39d0cbd 0xd7403149ff8b5a 0xd76086843e80c7) (w 0x2a3bac4890ee9 0x13b2500c027017e 0x44c2d74a038912 0x4542d64a05821e)))) (q (q (q (w 0xecc3f54a078222 0xfdc1f885488fd7 0x1122505c4891413 0x12fc252848f132e) (w 0x28360478382932f 0x13aa507c3f107bd 0x1141994a1186be 0x218629a88608667)) (q (w 0x164a3a5c74b0895 0x34c3f84a13858a 0x28561ac834a8fe3 0x1ef617587bd12a5) (w 0x1f7e22187df0809 0x16524eac9d51169 0xb8a50bc1ef03e6 0x15842a54a19863e))) (q (q (w 0xcac26f4a1b848e 0x287e0f78530943b 0x2886081846b028d 0x14ea511c2f505c5) (w 0x195449048239046 0x14be256852e9243 0x14c2030c1f100c1 0x194429d41f1841e)) (q (w 0x5d411087f8841f 0x289627789268ff3 0xef2513c5ef0405 0x99c1284a2986b2) (w 0xe02515c5510a92 0x6c40cc4a15942a 0x1ad20ccc4a50956 0x26b427346b5875a))))) (q (q (q (q (w 0x204c26f49ad89da 0x28b618f84a89027 0x6060c381811015 0x12620c3c2390a7d) (w 0x203c29f4a2f895a 0x28ce2f782009463 0xa5a51ac23904e1 0x28de2c4885d04d2)) (q (w 0x28e601180250955 0x137a51dc1210895 0xbdc41f4a3d9086 0x28fe42c82e2907f) (w 0x1122520c3db0891 0x12fc2534907920e 0x218e1c288629487 0x28b2049c0930ffd))) (q (q (w 0x120c26e4a4585ea 0xc5417f4a478382 0x1ecc23e89b09493 0x16a42ef818a9497) (w 0xbfe18982fe949b 0x14aa443c55d110d 0x14040bd4a4f8992 0x98415984e914a3)) (q (w 0x294e2c4885d0f1a 0x15742a582a90b25 0x1e3450c858694ab 0x15240628a5314aa) (w 0x164250cc55d0a96 0x9840bd85010582 0x294e2c4885d0f1a 0x26445298a091431)))) (q (q (q (w 0x15742a58549018a 0x13a41ad84ec9433 0x29561ca875894a7 0x295e03680790d51) (w 0x295c36d80690d61 0x2966175836e8d63 0x1d8a2f5c5eb040d 0x6143e14a5b80f2)) (q (w 0x297607184068f87 0x13a249fc5a3127d 0xe441b64a5f89fa 0x1cec175837094c3) (w 0x168c44647298e52 0x2116422859c911b 0x298e38980790db1 0x71c532c5ad0bc5))) (q (q (w 0x22c048800a838f 0x299e17d802c8117 0x1b2a534c94505f9 0x12242554a6b82ae) (w 0x29be175871894db 0x13a2538c5070ff1 0x14ca539c1cd0a02 0x13e42964a759012)) (q (w 0x29e6196836a94ef 0x164253dc13d02dd 0x120c37c4a7d8aba 0xcbc19483c48df3) (w 0xec41db82e2865f 0x7360e68a5e94ff 0x161c2c4831f11a5 0xd14092844a91a7)))))) (q (q (q (q (q (w 0xc3c007803094bf 0xc617083bc801f 0x146a540ca0908fd 0xc443fb4a83895e) (w 0x133626684a7094a 0x2a1620287c906d5 0x247e27c891f1051 0x1652543c4bf0a59)) (q (w 0xafc2c84a898a0e 0x132c4e74a8b8ad2 0x2a36404847e939f 0x15a4547c2690b25) (w 0x2a4e27c85909523 0x2a462b48a910b11 0x15a42c74a9582f6 0x2a661968440952f))) (q (q (w 0x125a54dc3b905c5 0x83c24b46538ca6 0x122445f8a18841f 0x2a760e084dc917f) (w 0x2a7e18f83130ead 0x63412880091359 0x158444e817b031e 0x2a8624485490aa2)) (q (w 0x2a8e19c84ff125d 0x2a9617a8a0b05c6 0x25f6244856112f9 0x286412288c102f5) (w 0x1224552897d0a96 0x2c19c89c292fb 0x25f40f681cf125e 0x2a4bec2f505f6)))) (q (q (q (w 0x294c1a182e307b2 0xbec244897d09da 0x131c253497d85ea 0x140c550817b1387) (w 0xb8c5298339125e 0x25f42a4855f0ac2 0x140e17a82fb0912 0xa8436382b90279)) (q (w 0x1a7c44f87a5021a 0x1b5c27c86e50b3e 0x6e444e80550096 0x2c1a1892f09da) (w 0xfd41ec86dd0f46 0x122445b822f07aa 0x1ba455182e3112e 0x122417d82f50a06))) (q (q (w 0x7540c68a688a07 0x164281848902f6 0x225e0f585948f47 0x139400382490f46) (w 0x22760f7817a8f47 0x25f626185950a62 0x134c0ba82d103a9 0x18642b2825112fa)) (q (w 0x13941a382e106b2 0x1e8c00582f9118e 0x25f6244850300b2 0xcec550c64d05c5) (w 0x1e8c00582f912fa 0x16523d1c0590912 0xabe27287a3055e 0x1e8e17e800707bd))))) (q (q (q (q (w 0x2a4bec2e30676 0xb7417c88d907b6 0xabc2a888b712fa 0x140c24484e500b2) (w 0xf6c1a2800a855f 0x8124a8c951068b 0x1cfc1b8897d8f42 0x207402680ab14ae)) (q (w 0x27140054aa3864e 0x6343698aa3068e 0x1404372817b035a 0x15242a8826709f2) (w 0x25143d8817d12a2 0xb7c18882f9062e 0x13a428186db05ca 0x254624482af14a6))) (q (q (w 0x12241578a531542 0x2a8600282fc938b 0x294c4a889c5068e 0xabe2818489055e) (w 0x14641c6838913a9 0x18dc31885b70d1e 0x3e435d841b080a 0x167c0db83c307ea)) (q (w 0x158c37284d30a92 0x22cc1f28a0b09f2 0xbf4256801f0052 0x14d436e8469118e) (w 0x140c36d82e50912 0xabc49784ef0dd2 0x24bc32688b2803f 0x7e00f8489055e)))) (q (q (q (w 0x80435882170155 0x14cc37241b7840e 0x1aa452b836f072a 0x91449843898156) (w 0x6b40bd802b071b 0x6dc2f6862b0712 0x20740e8804b0da6 0x24bc0f686db05ca)) (q (w 0xc4415784ed0372 0x140c3d88317062a 0x122400f894502fa 0x1544060844c8097) (w 0x106c34b41b787b6 0x280405d80f90d76 0x26b412785510786 0x6bc0c7818d0daa))) (q (q (w 0x1594372817b0b3e 0x13b449781ed09f2 0x6dc30c85530912 0x25143d8804b0016) (w 0xb7c18982f9062e 0x122437482af003e 0x1e3c3ed401f8a06 0x914460817b0a02)) (q (w 0x12242ae8a190a96 0x5ea00fc01f0097 0x7440e78199071a 0x122425581b1000a) (w 0x7520dbc01f0eae 0x314123800b032a 0x73e2b285490a96 0x12ac0d881ed02f6))))))) (q (q (q (q (q (q (w 0x6dc00f87570912 0x12ac0bc81ce848f 0x6de0db801f0912 0x5ec0f582470b29) (w 0x122425581b1036e 0x15620dbc01f0eae 0x8642d8841f0d16 0x146c3c4857b0aee)) (q (w 0x17fc2fc85b70d1e 0x3e435d828904e2 0x5f40fc8199004e 0x9e36a859f0956) (w 0x85c1ca80ab0d51 0x1d94338851b0a32 0x13436e86db08d2 0x2c1a2881d0686))) (q (q (w 0x99401386d3032a 0x152c117824504c2 0xc8c12b85650a92 0x276c0bd859f0636) (w 0x140437486e509a6 0x12b429a804b09f2 0x7c3ab84ab0362 0x6dc27484ef09da)) (q (w 0x92452840278912 0x7c3ab84ab0362 0x9c24481b709d2 0x152c2b28a50804f) (w 0x6c40db84e9004e 0x122400f87570956 0x9e19f837e803f 0x12e241876f0799)))) (q (q (q (w 0x1b020dbc31b09a5 0x1cda0e7c4150836 0x73e0e786c5082e 0x91624b86510a81) (w 0x91e16f82e1077d 0x1502132c01f0dcd 0xabe1e589eb13ba 0xbe616582d30dad)) (q (w 0xc5637e83910de5 0x16ba18bc0790de5 0xb8a191c61b00de 0xd7c2c983458ad6) (w 0x18e02680628713 0x235a007c1a5001d 0xe9452741a588d6 0xfd62378a5c871b))) (q (q (w 0x187220fc46713d5 0x11c447144d388d2 0x146e23587808a07 0xf3a2b5c46912a5) (w 0xc644f743cf88de 0x16c6237889a8af7 0x1dc22f6c5a31159 0xb7435245f98b3e)) (q (w 0x187623888da8bff 0x222a318c4670fbd 0x11bc3f8464d88d6 0x1a2e2368a848ca3) (w 0x24fa34bc46f11dd 0x11c449e46a588c6 0x3ac00380ec8d53 0x3b62d184b081d7))))) (q (q (q (q (w 0x2982258c46713d9 0x118c2f646c188c6 0x1b1623687bc8bdb 0x13d2369c46d1219) (w 0x1c09944f58b3e 0x89453a4133800a 0x1cde24184988dbb 0x126a3b7c33f0895)) (q (w 0x1642d3477185d6 0x1e260af86ae8f03 0x13a4273805903a9 0x1ec617483c48f1f) (w 0x12aa3dec2c90b25 0xd0c2d347df94d2 0xcb422147f1800a 0x1961b080649117))) (q (q (w 0x14ea1b0c0890155 0x19dc050489b8796 0x22b623e89a48cef 0x15b2459c4af0aed) (w 0x14362c985950a1a 0x15b618d83190b15 0x7e373801f0dc5 0xa2420d80d70ed1)) (q (w 0x9ce11c82728ed3 0x1f1246bc28d1301 0x1ac2ea47c5830a 0x1b3608086cc8bab) (w 0x1e0a46dc1470a36 0xaa409c1c11026 0x15742c348e3897e 0x1b3608b86cc91df)))) (q (q (q (w 0x11d22bfc57f0b21 0x35c20b841f0f9e 0x1bbc0e086fa88eb 0x24362d087d28f9f) (w 0x1b1a49ec5a10ed5 0x1af2363c10d022e 0x146a35ec0e301a6 0xdb249fc2030ef6)) (q (w 0x24fa3d0c2030f42 0x28cc2ce493f80d2 0x24fe0e0893e92a3 0x23924a9c3ad0a65) (w 0xc4423f48e588e2 0x271607182749303 0x9da4edc1011331 0x97c0b949dd846e))) (q (q (w 0x15a43f649eb8346 0x1e5603c879493db 0x61a4f7c0790291 0x29401c41878796) (w 0x1cfc38e4039863a 0xc761fb8434814b 0x2322449c4211125 0x19c1c04195832a)) (q (w 0x28061ed88309193 0x2702519c0850ffd 0x198c26e49c180ce 0x295e19f874a94a3) (w 0x297603f834106fd 0x161a530c1130b49 0x6344e14a69897e 0x13ec19c84ea831b)))))) (q (q (q (q (q (w 0x154445b83de9387 0x17fe1ce85fe94eb 0x852542c0df0b49 0x130c53b4aa38372) (w 0x2a9e2ae8592954b 0x2aa625f88290915 0x20a2415c2631055 0x8e43024aab8aa6)) (q (w 0xaf615e85aa955b 0x12f22d5c59f1165 0x12f624c849d060e 0x2a12459c10f14c1) (w 0x121c24c4a6181b2 0x21160e08844950b 0x2862557c567102d 0xb844894ab18912))) (q (q (w 0x1bc2d64ab385be 0x3141284ab580ea 0x2ae627c8530956f 0x112a3bdc77b0405) (w 0x13aa55dc4ed00aa 0x258a55ec1e903e6 0x142629885330a12 0x14244b1c3b31535)) (q (w 0x2a6e0e082a08a13 0x2afe13582690b21 0x26ea560c4830a81 0xae42cc4ac39276) (w 0x133c18f8588958b 0x2a22267c96d0ad2 0x19b427b4ac783d6 0x13041dc85328cdb)))) (q (q (q (w 0x2b2e1d989ba9593 0xa4426284310b15 0x1a7c41d84e0959b 0x1e428d4acf8906) (w 0x264e126899295a3 0x137a569c57b1205 0x1b410149c19382 0x90e346824295ab)) (q (w 0x90a346c4c312a5 0x1efc3064243816a 0x20324a9c0e30f7f 0x151c50c4ad785d6) (w 0x7d40f78a868a8f 0x1bb4531876295b3 0x8a42994adb8db2 0x1b5256ec3ad0996))) (q (q (w 0x214c35f4317862e 0x1af406b86ba90a7 0x2b7e06989ee8d77 0x2b862b482930b11) (w 0x10fa571c55d0c31 0x139a200c6410802 0x1ee420f4ae59356 0x2ba60d6802a95cf)) (q (w 0xf9c1a780750645 0x10fc2208a2107a2 0x1a6c3ee8309074e 0x115434f87d30b3a) (w 0x10043b043238206 0x101a200c69b0ebe 0x1a6c3b086390872 0x1b43574aeb8ebe))))) (q (q (q (q (w 0x2bbe1028aed8e26 0x1002578c5a50cd1 0x25f452c4401822e 0x181c0c3497d830a) (w 0x14144fb4607906a 0x2bce4968a2893ef 0x129a57ac4bf0b15 0xd3c2204af7891e)) (q (w 0x114c34f87d30fba 0x2140cb8a6695f3 0x1bba019c03301ce 0x176c54240e7822e) (w 0x14041638a7c8bb7 0x1a36114868c94cf 0x2ad450380db0ec1 0x172408e4a8580ea))) (q (q (w 0x15842c44afb8006 0x6143b84afd8526 0xa5426385868ee3 0x8e41e58540852b) (w 0x2c06228861a95ff 0x2c0e08c811b0b59 0x25e617289791119 0x2b923cec79d0d95)) (q (w 0x1132572c2e309fe 0x704458444d8786 0x92e117824b0e02 0x1ec620387b10811) (w 0x186c25ac4b51169 0x2a142d784510d12 0x1bc3d880db0d36 0x1d94347841500ea)))) (q (q (q (w 0x1a6a3d8c6a10c6a 0x1ec620a87b108a6 0x1b2a153c1c1054d 0xcc422148b188aa) (w 0x7a40bd4331822a 0x1cda45ac1b503d3 0x15ac39c4a85830a 0x40c30e47278e4e)) (q (w 0x34c5754b05865a 0x12e45264aeb882e 0x12e610e8521040a 0x3c61d385c701e1) (w 0x2a660a3863d1531 0x1862583c33f1359 0xfbc4ea4b099412 0x17e41cc83550d22))) (q (q (w 0x24f434d86a1095e 0x2c2e27c878e8bf3 0x2c3620f87b90e9d 0x1a435981170d59) (w 0x51a356c149028a 0x16e42f78207008e 0x1ace037875f0b3a 0x234a0e9c1d309d9)) (q (w 0x8640b948d38aba 0x86600b84b882e7 0x86225cc4af103d 0x51c1028113021e) (w 0x1a410e839b0ec6 0x17bc25c875f0b72 0x8663b2859d0ce2 0x210240fc4830f69))))))))) (q (q (q (q (q (q (q (q (w 0x2c3e19388418382 0x1923c5c78b0405 0x6c01c406583ee 0x2960fc80a48073) (w 0x29620fbc26f0d75 0x11a453c46bb88da 0xcc6235833094b3 0x224a3cac4710f29)) (q (w 0x167c541446388c6 0x12e62cf84b89127 0x223a236c46d15bd 0x118423a446f88de) (w 0x11c62388a5a88c3 0x118a191c45f0645 0x158c474445f8b42 0xabe23382ae88c7))) (q (q (w 0x2a22113c2270a11 0x11a42ea4467858e 0x92e235824a88d3 0x5ea018c2df0061) (w 0x14e4270446b83da 0x142631486ba88eb 0xdfa2cfc4150e0d 0x62a104c4eb0412)) (q (w 0x175c2f985df0002 0x81c0f2825b0342 0x7043c182a7054a 0x17560e0889e8003) (w 0x175e07d84490d99 0x1e0a2cfc59f0e21 0xae441b45f380da 0x1c4649c87128e0f)))) (q (q (q (w 0x1cf2447c1610d95 0x1b84367872f0646 0x296e2ee87128d9f 0x16bc53cc3991601) (w 0x108c066847b08ee 0x11dc22a888e819b 0x1d406686bf082a 0x191c2dc86af0a36)) (q (w 0x1d943af821915f2 0x1b6438a8117112a 0x33601f86ed0e02 0x33210cc07f138d) (w 0x33616582d304de 0x33420a893914b5 0x100453c847a819b 0x1d403785af082a))) (q (q (w 0x2be432385b90a36 0x223e08b87650ebe 0xc9c19f88410e35 0x1a7c41d85f90896) (w 0x223c38a84150e22 0x1c0437682d30db2 0xb2c38c800b015a 0x26bc38d40cd819a)) (q (w 0xe14389821906fa 0x12bc49e85f91272 0x1abc20a86a1033a 0x1bb43b286710972) (w 0x86602b804f0e32 0x115436c811f0d95 0x1c6a08fc0ad111e 0x1c543b9874b161e))))) (q (q (q (q (w 0x17e449c8713023e 0x1a7c41d80c30d36 0x1bb410c800b082a 0xb2c06687190e02) (w 0x1c52066c2d10e3a 0x222c389411f9162 0x1c8210cc71b0e2a 0xba430840cd819a)) (q (w 0x107c25880e101b6 0x14602c805085d3 0x1c6a1bec3cb1581 0x1c4638c871f0096) (w 0x1b9c420c7b10a35 0x15ac17486da9117 0x1c9456886e085d3 0x239c1748709111f))) (q (q (w 0x1c3a458c4b105ca 0x2564458873d1116 0x1144229838505a6 0xfc20a869b127a) (w 0x1bb43af86390b72 0x2c2a39ec0cd0596 0x1b46368888b92fe 0x1b44174888b0d9d)) (q (w 0x114c1c282d3137e 0x24f431c845108aa 0x123401f875f0d36 0xb2c39e84150dda) (w 0x1c62367c2d1019a 0x101c18183c505e2 0x210437142f18812 0x1a1425a85d2878b)))) (q (q (q (w 0xbe407080db0b4a 0xae421d8a3c85f3 0xf140e08845113e 0x20ec3af85b905f2) (w 0x114435086910d3e 0xb4c20a869b08a6 0x1ce415386e085f3 0x29d411782f90e12)) (q (w 0x24f422982f105a6 0x105431c85bb0d36 0xfc004875f0b3a 0xa9e376848b0a6a) (w 0x1b3a1e2c4d105c5 0xa9e16882cb054e 0xe1441488790f25 0x12d6350893d0d22))) (q (q (w 0xa9c268c0cd082a 0x25d4181823e854f 0x18e41e584b10a82 0x114c35088030ebe) (w 0x9bc23b847b08a2 0x120c05687650c8e 0x1c3c2cf87090e16 0x1b6a11fc4730016)) (q (w 0x15ac39382e90662 0x2b4439542e98796 0x1b9a174c2e90dce 0xb9403384b10a36) (w 0x223a198c8e70b4e 0x25641a5833105d2 0x1144229838505a6 0x191c066847708f6)))))) (q (q (q (q (q (w 0x190431c85b90eca 0xa9c11f86ed0ebe 0x1a5a11fc4150596 0x125436d86b30f62) (w 0x15e43af85b905d6 0x176430d88e70cba 0xb74180857505ca 0xf0c1e28553080a)) (q (w 0x9342a888b70a96 0x33428782d30016 0x11ec1c285350916 0x191c23b845108a6) (w 0x1d94347875f0c72 0x1054153823f0dda 0x2c2c5638820847f 0x8fe268823e854f))) (q (q (w 0xba6170839f0789 0x1c8a11fc2d1047d 0x292424b837b05d6 0x13bc397852b095a) (w 0x120c56784dd064e 0x67441d83850382 0x1a8434f876b0e62 0x1cd4382872f096a)) (q (w 0xb443764331882a 0xcc6066833108e7 0xcc2268c4fd0ff1 0x1c52198c2cb047e) (w 0x7ac585423f847e 0x207c38d45759042 0x12d4401883b0b3f 0x1c6438f86a10d3e)))) (q (q (q (w 0x66e3fb819a896b 0x105406684b5047d 0x1c642cf871e896b 0x1ace53787128b3f) (w 0x18e4202844b0682 0x2c22483c30ebe 0x12d422483db082a 0x205c1bd423f847e)) (q (w 0x1b3e1628598896b 0x111c1e186b30809 0x2c02b859b0da3 0x1dac1c2875f0c72) (w 0x2b3a2cdc331047e 0x1c0438f871b0382 0x66c13f46db8e32 0x1b6c376419b8502))) (q (q (w 0x166c3a5832705a2 0x169a2cdc2cb0662 0x1c7a36dc057009e 0x1c6c38c8701148e) (w 0x1c2e13482c88dcf 0xb222cdc4150b35 0x2c48f85950246 0x13e415388190ff2)) (q (w 0x123416583310b36 0x1ce2198c23f019a 0xbc417c87090baa 0x2c53a803f045e) (w 0x3ec57c848b0a6a 0x1a8438a876b0c6a 0x1542178c4150dda 0xbc417cc0c10186))))) (q (q (q (q (w 0xcc411f82d10916 0x1b6c36842f18596 0x1a8431a800b00ae 0xbe411f82f1082a) (w 0xbc611f83310916 0x1dac3b683850335 0x15427c84ea8337 0x33411f800b00ae)) (q (w 0x154c0cd42f185e2 0x2f4061854d082a 0x8fc06682f10182 0xb8a05ec2d10662) (w 0xeb452e40cd87e2 0x60611981808337 0x197a11fc86b0f79 0x1e9c48942f1866e))) (q (q (w 0x26b417d848c8663 0x166e002833f1036 0x17561ce84630f65 0x2a093c1270279) (w 0xb844ab46d18e96 0x1a5609586948e1f 0x16ce36883410b65 0x1752368ca270d05)) (q (w 0xd6c22547238752 0xf544364727829e 0x141a5472b85c2 0x122c049800a8e5f) (w 0x1cd609589428e63 0x206a39cc34b0705 0x13e446c473d85f6 0x1ef642986f08f63)))) (q (q (q (w 0x19243afc0970ebd 0x1a6e04b869a8ff3 0x232a40cc06d0f41 0x6142f5481f8ac2) (w 0x132c4c145eb812e 0x1f4e04b87d29083 0x1d923f2c7e50e39 0x22843784765812e)) (q (w 0x24b2429c0970f7a 0x157445f487989f2 0x223e2d1871c9117 0x206223bc09708ed) (w 0x1c74357832d072a 0x206604b80a50e36 0x1aae35b81850d55 0x1c6435bc5eb0de1))) (q (q (w 0x25c54c48b194c6 0x250e0d784a8917f 0x255e39d81850df9 0x1a82486c0971219) (w 0x13e42ca46a1812e 0x51604b81449307 0x10120a4c0970291 0x25c23d4405812e)) (q (w 0x51e04b814688f7 0x1df20a1c0970285 0x25c220477d812e 0x10fe04b843e8883) (w 0x11e221ec0970879 0x25c2044479812e 0x102e04b840a8813 0x110a203c097080d))))))) (q (q (q (q (q (q (w 0x25c1b64443812e 0xdbe04b836e86db 0xdc21b5c09706d5 0x25c3b14371812e) (w 0x21fe04b887e8ec7 0x228a450c0971141 0x25c3b648a3812e 0x167604b859c8edb)) (q (w 0xf3234fc0970d3d 0x25c49b43cd812e 0x227e04b889e926f 0x24d23b0c0970ec1) (w 0x25c1794935812e 0x1ca604b872885e7 0xd723b5c0970ed5 0x25c025435d812e))) (q (q (w 0x25d604b89748097 0x1e824ccc0971331 0x25c46d47a1812e 0x181604b860491b7) (w 0x24f24d7c09713b5 0x25c422493d812e 0x271e04b8ace908b 0x10024a8c09712a1)) (q (w 0x25c3e14401812e 0x25f604b897c8f87 0x2be24edc09715b5 0x25c34c4a27812e) (w 0x222604b88888d33 0x2baa078c09701e1 0x25c4374a3d812e 0x291e04b8aac90df)))) (q (q (q (w 0x1e2a2fcc0970bf1 0x25c356478b812e 0x1d9e04b87668d5b 0x1c4205ec0970179) (w 0x25c10c4711812e 0x24e604b89388433 0x22523ddc0970f75 0x25c4f74895812e)) (q (w 0x22bc1ad8902812f 0x197a4f7c3a90a62 0x34c3dd4a4993f2 0x2926524847e8f77) (w 0x27d2322c5670c89 0x27d65248809084a 0x1b52524c6390811 0x26920fbc6bd03ee))) (q (q (w 0x5a2178c3a905e2 0x9e43c646bd859e 0x6143e3840884f3 0x1e7c4d047c781ae) (w 0x194c1b8479f8aba 0x2af42984a5b85d6 0xb543764a5d89fa 0x2a0e3dc840a94f3)) (q (w 0x2a661d7852311b1 0x1bb2556c06b0291 0xe9c04b4abd842a 0x9ae13582969583) (w 0x1e8619681c10f41 0xe02563c3af0fad 0x13244d9407f80fe 0xdba4d9c58b0b12))))) (q (q (q (q (w 0x114c23c4acf80f2 0x1f9c1b74adb870e 0x2ee05d813c8fcf 0x52256fc101028d) (w 0x24074477b8ef6 0x191c23d40e9800a 0x25c1c88aeb8b96 0xfa405b8610812f)) (q (w 0x287e2838a1e95f3 0x21ea580c5671195 0x1dc20f9c8e103e6 0xe9c2ce4771895a) (w 0xea588c143161f 0x70444f403b8642 0x11ec34e836e8643 0x27cc171469d8722))) (q (q (w 0x131c2538965035e 0x13e44de88e093e7 0xc64189885a937b 0x2c562d18a3c9627) (w 0x1afa3a6c21d0e99 0x56c35f4b1782ba 0x2c6e3e483709633 0xe0a58ec3950d5d)) (q (w 0x18fc2214a15942a 0xe541b6463f8a82 0x184258fc6af15da 0x115c085810701aa) (w 0x18d421e8443083e 0xf2c31286270fba 0x1aec3e4856a820f 0x115e1d481f28217)))) (q (q (q (w 0x18ea3e4ca830285 0xee45654ac19582 0x8e408089528773 0x2c8611c89529597) (w 0x1e72591c1650d5d 0xdaa3cec1170206 0xf2c2214b25870a 0x1e463c886be964f)) (q (w 0x2ca635f82910de1 0x110a595c2230dd9 0x2b9c42f463d8c7a 0x2cb616a816895cf) (w 0x1bb2578caf109ed 0xe9c0a34b2f840a 0x1f9c5564b318c5a 0x13403247e780d6))) (q (q (w 0xd82055c37f0156 0xb4c0b44361844a 0x24fc36c4b338522 0x2cd642587ec927f) (w 0x141c2c289ed02f5 0x2ce61c684c9166f 0x24fe357893f0e35 0x97459dc88f0e2d)) (q (w 0x2cfe51b8592967b 0x16425a0ca1f0455 0x1f922c8ca8b12ba 0x23c3c0495d966a) (w 0x75e0eb81db000a 0x2cea2c8c4cb0b21 0xb4c14b478188fe 0xb8c47088d0852f)))))) (q (q (q (q (q (w 0x1652545c38d102e 0x2c84378489d913a 0xe7c4dd4b218e3e 0x118259ac95d074a) (w 0x1b2c37886bf08aa 0x226459a44618e2e 0xe941cf82e30ace 0x132448243a592ba)) (q (w 0x14c443d85330a0a 0x287c48849059572 0x2414292857e966b 0x2c8608b8b208aff) (w 0x2cd42bf8b370a55 0x212c4ae83a5139e 0x1496292858a8aff 0x20cc59bca1f02f5))) (q (q (w 0x14ac2658b438b2a 0x24142bf8525168b 0x1e041d2c95d074a 0x15fe0ae8b3e8a4b) (w 0x213a3c0c327164d 0x2cec0b18567146e 0x5ec4bf8912909f 0x21742c4884f051a)) (q (w 0xe74171895d0ace 0xe9459d85250746 0x40c31e87e8909f 0x25fc2bf86d892ff) (w 0x2ccc59d85670de2 0x162442786cb0e2a 0xe8c1ce82e30ace 0xc9c4ae83a51676)))) (q (q (q (w 0x21a4231457f8a4a 0x213e1e183cb0e3e 0x244633989110b25 0x244a4bfc15d0db1) (w 0x162442e857f1222 0x159c38a89b1109e 0xe741d182e312ba 0xe961d28b3b0a4a)) (q (w 0x162a292c5671189 0x132459c857f939e 0x1e7c4a7833705c6 0x2cf4292884b102e) (w 0xa4c2c645258a4a 0x14941d248c593da 0x10ac59d43a592ba 0x54c0b445258fca))) (q (q (w 0x10b418982df0eee 0xb0c093495d874a 0x1c06488130e02 0x1bb4115809902ee) (w 0x1122064c067042e 0xb1400581230176 0x324111809502f6 0x10b44ae81590e36)) (q (w 0x13bc16f87770ff6 0xd04193831310b6 0xc7c295850700c6 0x2ee1d285250632) (w 0x1fb4218815302d9 0x2ec18982df0eee 0x273c59a40bb874a 0x2ec2bd40c98fda))))) (q (q (q (q (w 0xb7c1898525096a 0x6bc55e40bb874a 0x5ec2938375106e 0x9a4064870103ae) (w 0x13bc1938587055a 0x164c15c88510a0e 0xfc44cb844901f6 0xe94212871b07ee)) (q (w 0xcfc05d833705c6 0xab60a386d8824f 0x148c1c0806702aa 0x112407d8851024e) (w 0xcdc17183a507e2 0x282438f41278176 0x20ec26d848306eb 0x122c38c81270b9a))) (q (q (w 0xcfc19389970e36 0x214427783f107ee 0xe9405d833705c6 0x4ec0a68168824f) (w 0x1fb41d486a30702 0x11241fb8593024e 0xe9419b82e307e2 0x53c0b441278176)) (q (w 0x164c3f686a30276 0x20dc53c442d87ee 0x12d638d88150e02 0x1b64409c7bb0d7d) (w 0xb942168969096a 0x112415c80fb024e 0x21441f8859309de 0xe9420682e307ee)))) (q (q (q (w 0xcfc19b83270176 0x1f9432f8b3a824f 0x49e1d28337024e 0x1cc4164882b0a95) (w 0x142c0b4812d0d2a 0x157455389910276 0x1ecc4a782e3119a 0x10bc212844b0e96)) (q (w 0x2ec1d287e51676 0x268c1f0442d824e 0xe94223874b07e2 0x12d621681270176) (w 0x1fb41d488a90b65 0x49e093842d096a 0x1b6435186510d7d 0x1034047808d11f2))) (q (q (w 0x1fb41d48067074a 0x58c0308530885b 0xb8c21a850506c6 0xd8e32885e480c3) (w 0x10b403084270d7e 0xb9445783a5081a 0x2ec1bf80671092 0xb8a030c7ed0752)) (q (w 0xea421288af158e 0x2a9c1068af6885b 0xfdc53480c9100a 0x23840f9850505c6) (w 0xdfc48284bf137a 0x1842168127115e 0x5ea106c3a50176 0x2a9c2a68ad904c6)))))))) (q (q (q (q (q (q (q (w 0x1294254848f035e 0x2a6a25aca69097e 0x8543768a9d0cea 0x9e4380800903b6) (w 0x8bc15484810946 0xae456c84ef0a4e 0x2a9c466854d0a92 0x1e5a0edca690e36)) (q (w 0x1c044718a3503f2 0x15bc2878973051a 0x1662285c2810922 0x142c0bd850715b2) (w 0x12c40be863b0c02 0x123c38f89f3094e 0x12d4172837703b6 0x1c5420684bf14d2))) (q (q (w 0xfdc1cf89cd024e 0xdde1d2881707e2 0x142e1d2850710a1 0x46408d801913fd) (w 0xa9420f84b1136a 0x19842dd86351006 0x1c0437381c10cce 0x1c6c38f84830796)) (q (w 0x1ee420345b38e32 0x19d6419817a8bcb 0x1a562c384cb0a46 0x1c7c2d982c308c1) (w 0x2c8438044618572 0x1bb416a82cd0db2 0xa3c29684ef08c2 0x15bc134817b0366)))) (q (q (q (w 0x1a542c185930502 0x49c38a840d0a16 0xe7c4b489cd070a 0xddc40b83f707ca) (w 0xe9405d842d041a 0xddc245854900c2 0x205c4e683f707e2 0xe94030820d073e)) (q (w 0x8363d68b3a80c3 0xdfc172806706c5 0x10bc20686bf06f6 0x1f941d28425041a) (w 0x1860308b3b0176 0x4dc24c81ff013d 0x34c067801915f6 0x145c28881c10386))) (q (q (w 0x107c2588443087a 0x18e432084db09c2 0x1a042e386550cc6 0x120c1e586830cfe) (w 0x1c7c1e584831046 0x197c35f835b119a 0x2cec38e80a5085e 0x1c543578327081a)) (q (w 0x8361d28061024e 0x15f42658b410b31 0xe7c28289050a56 0x163a1b1c127074a) (w 0x49c1a589010a4e 0x2ec1b182e307ee 0x16ca216c3a500c2 0x10b429684ef0a92))))) (q (q (q (q (w 0xb14163817b0996 0x103409e82b90586 0x1342b7848b0e2a 0x49c1a580050db6) (w 0xfe41f883f707ca 0x2ec0fc836305c6 0x197c0b783a500c2 0x1c64106836312d2)) (q (w 0x13626a81f9074a 0x1f9417483a91205 0x1354026813d8fda 0x13603081270176) (w 0xb8c3f284251675 0x2ec1d28339139a 0x144426d416f80c2 0x195433182e5092e))) (q (q (w 0x101c0338637142a 0xb5436c80d30c9a 0x233438f83cb0906 0x197c35f890106b6) (w 0x2cec38e842f13fa 0x49c38a8327081a 0x2ec1d280610e32 0x5bc38d804d0dda)) (q (w 0x5a42be86ce841b 0x88c16a852b02f6 0x197c4f785050442 0xe9409383a9085e) (w 0x1c6c02686ed0176 0xd2a1b1c20d02de 0x184093890113f2 0x8340b780bb074a)))) (q (q (q (w 0x10a416a816c841b 0x1841b1820d0e86 0x1c6c02686ed074a 0x2ec0b7813d02de) (w 0x29ea026c061024e 0xfdc1fc8a690192 0xd2c171896900ae 0x23840f9850500c6)) (q (w 0x1fb459d8377137a 0x18409380bb074a 0x5643654057809a 0x18e08681170db2) (w 0x164c09ec2c30d79 0xf2c031863082db 0xd8e0b6820d8e02 0x94416888370dd9))) (q (q (w 0x13bc38d870100c6 0xfc42a6882b0fe6 0xd8c38f85930572 0xea4029838105ca) (w 0xb841a580090fca 0x109c0b781270e2a 0x10942068061064e 0xaa41d283f700ae)) (q (w 0xd8c38f854d0b26 0x14c1d4838105ca 0x5bc1a587e50e2a 0xfdc1f88425084e) (w 0x49c1d2840d05c2 0xd8e02b8061064e 0x19d21bbc8f90fc9 0x14ac26183770442)))))) (q (q (q (q (q (w 0xea4351835b0a62 0x2ec1d287e5086a 0xd8c02b804d00c2 0xb9409e820c8177) (w 0x123c38f857d094a 0x1c54466858f0b2a 0x10bc0b7865f06b6 0xc9c02680570176)) (q (w 0xe94206812700c2 0x15e3d38714809b 0x1c7a030c0fb0206 0x19c38a88cd0c9a) (w 0xdec3bb833706b6 0x1afc03087bb05ca 0x109432f86cb0db2 0x5940af847f081a))) (q (q (w 0x10d205dc04d02ce 0x272a093c2dd05c2 0x29c3bb413d908e 0xb8c564831302df) (w 0x20dc1b086ec841b 0x66c2238065064e 0xb94409406589de 0x1c042eb806511ce)) (q (w 0xfc42c982b9057e 0x141c0bd820d07ee 0x49c4e6871b027a 0x1f9436c868d0076) (w 0x11fc2068a330176 0x1340b3816502be 0x1940bb803a8177 0x57c38082c90266)))) (q (q (q (w 0x141c026816702ca 0x164c15c871b10a2 0xd2c22480fb07ee 0x273405d88ad1202) (w 0x11fc1f882df05c2 0x8a405541278fca 0x2c0bd8085006a 0xd2c0938831057e)) (q (w 0x24044e685930a0e 0xb841fb83f110a2 0x22b4026816505be 0xd605d847f0fca) (w 0x10d4189816f0ff5 0x59c23f87e5006a 0xf2c38f4035809a 0x17fc1ad8715119a))) (q (q (w 0x173c31a8407115a 0x594365806110be 0x34c215842505c6 0x57c36c81670d7e) (w 0x2ec01a840d009a 0x89410a403588fe 0x1bb401d801d0112 0x112407d883700ca)) (q (w 0x21c0fb401d89de 0xb9418f877712da 0xfc420284070866 0x2b4a01dc40d0786) (w 0x198431a803b003a 0x26940eb832709b6 0x1c0428284ef12d2 0x120c16282b912e6))))) (q (q (q (q (w 0x20ac24587d90e3e 0x29a438c84f90e36 0x5ec4f685930192 0x2cec56e8b430a0e) (w 0x162401a87ed009a 0x5ec4f685930192 0x2cec56e8b430a0e 0x7602680350fda)) (q (w 0x1341d683ab1675 0x1cbc4d2401d803a 0x1c4a01ac8e705fe 0x248431b403b803a) (w 0xbac369856b09de 0x8f431f404d8906 0x6f4578406187a2 0x4640304065838a))) (q (q (w 0x2cec206804c80c3 0x1574584404d8076 0x1c5402680ab8e3e 0xc7c2c3404d8fda) (w 0x15244d180c504f2 0x27ea05dc55d0fb2 0xb744bb40c993f2 0x122c02680bb0192)) (q (w 0x2cec3f6801d0e36 0x2732026c29b0e32 0x2cec3f6804d13f2 0x14ac2be8590809b) (w 0x2aa05dcb3b0fda 0x1fb420687150da6 0x2b0420440c98076 0xb3c37686d903ee)))) (q (q (q (w 0x49e01d82cb059a 0x49a09ec55d12b5 0x2ec282896905d6 0x103438c804d0e02) (w 0x13601d8b3b0fda 0x23bc0d98b350b25 0x1e4c4b3848f0aba 0x7402684bf10f6)) (q (w 0x1e32026cb3b0fda 0x984062817b051e 0x2ee3f687d90a92 0x1c02093c01d15d9) (w 0xaa42ca416f8596 0x237c275893e838b 0x28a40fc859505a6 0x3142248715003a))) (q (q (w 0x95412980090182 0x233410b81c50e02 0x1fb459d8527152e 0x1c6a060c04d0632) (w 0x1dec0dc81c109d6 0x5ec0d6827f0196 0xb4c0f785810db2 0x2a5c10b85950b1e)) (q (w 0xc645148b3b0a4e 0x1fb4060801d009a 0x1f1431640c182de 0xcb4253836d0e32) (w 0x1c54275871b091e 0x251c0d6844b0556 0xec2ca81ef02f6 0x2a5c4668217070a))))))) (q (q (q (q (q (q (w 0x1fb459d85290a4e 0x7402683191452 0x14f20e2c0c10de2 0x13ac24081b90da2) (w 0x1c543d0871b1616 0x154c16482d71476 0x8e42ca858f03de 0x30437881c50e02)) (q (w 0xe1401d801d1452 0x2a5c10b81f90632 0x2cec29388cd0e3e 0x2a5c492804d0fda) (w 0x13459d87ed0a4e 0x2cec1dc87ec8183 0x75e4b58718838b 0x20ec26d84810192))) (q (q (w 0x1c54196836d0c4a 0x1c6c1c2803b003a 0x71427783b3139a 0x21b40268b3b0fda) (w 0x258c1d983f1139a 0x3260268b3b003a 0xab409688010e01 0x14ec34183a70b76)) (q (w 0x3ec15c85530906 0x16542c7871b0786 0x28a449d84470896 0x268438f83bd06be) (w 0x1fb459d801d0062 0xa940e0871a838b 0x7e459d82b90aea 0x42c38a420d8e02)))) (q (q (q (w 0x2a1c38c848d038a 0xef44d0835f0e3e 0x7406080c90062 0xec59d87ed081a) (w 0xc60268319070a 0x103427786d303ad 0x21b438a871b0076 0x1c7c00e83b3139a)) (q (w 0x258c1f883f70a92 0x21443f68b3b009a 0x30659d804d12c6 0x123c24581db0969) (w 0xfdc1f889cd0182 0x19c09389630766 0x13459d87ed0062 0xbf401281da8063))) (q (q (w 0x2734247848b096a 0xecc06083f707e2 0xc643f6801d12c6 0x5ea060cb3b009a) (w 0x88411180c9952e 0x14b20ebcb3b0fda 0xef41af81d713ee 0xc6401886ed0182)) (q (w 0x743f68b3b009a 0xa8a026c47d0063 0xaa42dd870100c6 0x282424084db0cce) (w 0x744368715065a 0x1fcc277871b0076 0x153411785930572 0xc417089cd07ee))))) (q (q (q (q (w 0x35c37840c187e2 0x8a40b641db8d7e 0x5ec38c84c30a66 0x13bc28382bf0da6) (w 0x18c38089270b26 0x103431987dd0886 0xcb4026842707ee 0x1c7c1e5871b0076)) (q (w 0x273443687150182 0x109400e82e107e2 0x18c41b416d8062 0xae416582218e02) (w 0xfdc493859309de 0x64c376871b065a 0x123c25882e50956 0x1c64213841f03b6))) (q (q (w 0x103401d816d0ad6 0x21b438a80c10e3e 0x109400e83f1139a 0x259a060c2e10062) (w 0x1b4a0b6c2e3063e 0x1c644ad8715144a 0x1c6c00e8713081a 0x8f4247816c847b)) (q (w 0x30400e8959139a 0xc432f816d8e3e 0x5b60b6804d13f2 0x27d406084910789) (w 0x8f618f8031009a 0x8f438c84c3166d 0x14ac2ca8833009a 0xbac3e3404d809a)))) (q (q (q (w 0x12a40be85e8847b 0x1c4c206823d0e32 0xb8c189831f003a 0x76c3de86f10182) (w 0x94e01889f50d46 0x1b6212ac2170ff5 0xb4c129426185a6 0x1bb401886a30d7e)) (q (w 0x1aca129c04d0a0a 0x1e54328817d0952 0x103412986d901a6 0xc4c18f801d0e26) (w 0x1afc37680c105c6 0xc402685050d46 0x9e60af8a6284a7 0x95412942a395da))) (q (q (w 0xb8c00e86ed0546 0xc402685050182 0x164c1628b2c84a7 0x1fec111817b0aca) (w 0xb8c18f82530dba 0x13428385050d46 0x136018816d0182 0x7dc166874f0e01)) (q (w 0x199c16886d9074e 0x13bc24084db05aa 0x109421788cd15c6 0x10dc018804d0fca) (w 0x1b2c4c685928183 0x1f9421786bf11ee 0x1b620b6c031009a 0x15f40b6825385aa)))))) (q (q (q (q (q (w 0x1f9400e818d12ce 0x1acc345416d809a 0x956196840d003a 0x78c00980b5038d) (w 0x10415784e1053e 0x120c17586d3093a 0x1954314873b0e52 0x110c40786370cc6)) (q (w 0xf2c20386330fba 0x1b4c38c41c7865a 0x5b412a81c70a2e 0x74203863b074e) (w 0x135424781f9081a 0xcb4060871f0796 0x34c12940c1809a 0x1f9421786bf0182))) (q (q (w 0x110a060c04d0062 0xb9c3ee8107023a 0xdb434585c90c4a 0x7040e183950006) (w 0x1c7440c8aed0d5e 0x13541a6840d003a 0xf2c06086ed065a 0x1b640af80d5019e)) (q (w 0xb8c21786bf01a6 0x1343f284250a4a 0x1e742c940038062 0xb3c4b386d90afa) (w 0x1c0402687e5003a 0x123c06086ed0382 0x1f7422184d50a6a 0x103400184070c66)))) (q (q (q (w 0xdb2067c32d0796 0x7428b881904f2 0x1ae206ac031009a 0x1b640af80a515aa) (w 0x33c26f80d508da 0x17bc1d386290cc6 0xc203863b0c6e 0x10bc35f840d0796)) (q (w 0x1354018804d0fca 0xe06086ed065a 0x57c58f804d0e39 0xe9c315846d0db2) (w 0x120426d86670cca 0x1c7c4668ae309de 0x10bc35f801d0006 0xc402687e5084a))) (q (q (w 0x304376832d086e 0x1c04443871e8007 0x8f40e086c50de2 0x74052881915da) (w 0x1f9421786bf081a 0x304376832d0062 0xc38c84d50916 0x40c47240cf809a)) (q (w 0x57c36586d914c6 0xcb400e80cf02ca 0x1c6417580c10dda 0x1012001c0310006) (w 0x1ee40a240c19212 0x112c1e180fb080e 0x1aca067c35b1336 0x1eec17280d5894a))))) (q (q (q (q (w 0x10bc35f840d003a 0x163c2be84d5091e 0xb8c00187150e1e 0xc43f28525084a) (w 0xb941b54107809a 0x18240be8629005a 0x8e441a803d0bf6 0xe540ed86f102ea)) (q (w 0xb4c38082c90016 0x53440a81290d5e 0x1c74217815f0296 0x253c19e83270e3e) (w 0x4ec07d82b91066 0xb8c38785950892 0x13429287e5084a 0x41c36c402d8062))) (q (q (w 0x1c5422480fb005a 0x12942cf402d8006 0x18dc3198663101e 0x1afc20680d3080e) (w 0x163c2be848f085e 0x149421282e30e1e 0xf602687e50062 0x1abc1ca80d50d15)) (q (w 0x215401e86d902be 0xf0c22283e1000e 0xc9c2c7857d005a 0x74247894f0e1e) (w 0x1f9421282e3081a 0x1c5426a80310a4a 0xb6026871d0006 0x109417187271199)))) (q (q (w 0xc402685250fca 0x1b6406980ce807b 0x1c5401688cd007a 0x10bc35f840d0006) (w 0x14943f2842505c6 0xaba001c031009a 0x76c37884810472 0xb3c16989670e02)) (q (w 0x2bb41ca810b0e32 0xb540af86ed0d5e 0x1c74217840d003a 0x1c542c7857d0e3e) (w 0xb8c27f88cd119e 0x1c6c29287e5084a 0xc4026803b0006 0x5b)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3501628076212217737214886696519013108675723278),(1,119305669533775),(7,1188999232510689289),(14,1695873),(15,1040418382992457758),(19,1058466322915647630),(21,8560329705972183711912),(22,14563926145),(24,15034163329),(25,8523328107792261324935),(26,70730646931633742852776140),(28,114910240563337),(29,1056846),(37,4722884455657577693222),(38,16175014017),(40,114363102224523),(43,113813212053594),(48,4243192539749424783379),(49,123701165514779),(50,277331515976455218006417620998),(63,936862535235281035),(69,96217938935951),(73,1040445877024710791),(75,316946805790526174149086535702),(82,131951059410991),(85,1121520566660702322),(93,604188189753744392773382275201),(94,74961887142613322904313953),(96,4280162592939739594822),(100,136905036759208),(102,119311173255368),(103,8744743091962569285654),(115,6863008500583537827867),(116,86871620378763),(117,100066162573463),(118,13577312604388663763017),(120,1072082975572320985181528924174),(133,34760417753075722912129038),(143,119857237205085),(147,79173494628367),(150,120410080764063),(153,837756402579759239),(158,75264672229569507362455756),(161,1288046537603203086),(162,157232243359766),(163,157232243359758),(164,157232243326990),(183,1499194),(185,14905478146905801613352),(192,2332732137901572505995236178280458),(195,13651113095329869160503),(198,1121523315976298665),(202,1040455772629491847),(204,8523413684433464967302),(205,1085487920612253835),(206,3449191),(210,12765561280205473407007),(211,891425031574052344718489616454),(219,1117024664621293736),(221,32340684347767820887670790),(226,37555234682956002344125157172977197070),(230,1085496717980590253),(231,136354475475033),(233,1058470170803527819),(235,1062972669241450625),(237,12215058455),(244,98967926169768),(248,1085497266528444559),(249,1121528813870252205),(251,100066162573335),(260,71335294263840300300902575),(262,777494657245019666799711871002),(263,35063091988392191936053318),(268,12766200861180406939674),(272,557129236714011859075367141423),(275,1121528812594897041),(278,1080963428250878096),(287,134152902312092),(289,34456525915544701768908806),(290,34760454700612563551961138),(291,1080981022584717456),(293,601694174053453080856019460127),(297,1433630),(302,123709555376335),(304,1499166),(306,1058472916629209118),(309,1103483625746530456),(310,136355684122836),(313,11437499272096421175318),(317,9187564043226314375342),(330,1121530463137374361),(331,833264898385633432),(335,7505387856700126030729720984199195),(339,1085496717980680366),(350,14314948153214964662301),(365,220457719136328),(372,9150670554527864299720),(376,75264524637605818181296335),(377,103375185313602399072010312),(380,133605830647955),(383,126458401448070),(394,8855364996965891448886),(395,7600878300365559554063),(398,1117027412326547608),(400,4722848400468722704410),(401,38689869415704281575841821),(407,3357681263619953197062),(408,75264487762128769931346074),(409,32039412254177976394047494),(418,134703866249397),(430,12765561280206010277917),(438,1504246261309063182),(439,1504246261309030414),(440,1504245711217672206),(442,124259378307186),(444,123709286916174),(446,13651108587333000847410),(452,1067468024075223221),(454,1121528814205788361),(464,116562259992721),(467,3547423),(476,1121528814205804689),(486,3473536),(487,1540294299177181203),(491,119311240364231),(506,1540279456575709215),(512,4722803382617142419487),(514,188022394601542),(515,188022394601494),(516,188022394503190),(517,188021991850006),(527,1540294300586934294),(542,1558296054712647754),(543,1558296054712647706),(544,1558296054712582170),(545,1558295504352788506),(550,120410080493651),(555,9187564043226247192749),(557,3431499767861029175324),(559,1585333595798102089),(561,1094506666551582924),(562,38689205292379182997913622),(563,16174653597),(564,4722776353870404902929),(565,130304208887976),(566,1288072927291629593),(567,396355253806817306),(568,576504186167091222),(569,1499182),(570,109412029908191688335450154),(571,1585337444088905816),(572,1585337444088905808),(573,1585337444088873040),(600,1540294300586934342),(604,111225640025575111036100625),(606,891425031574052344718489354278),(614,1085494518957547689),(615,75264487744095128357609640),(616,9150670557278186627245),(617,12322906983029065515087),(634,7464226349789387355817909219360840),(641,1288072926217846801),(644,1914086471850647566),(646,74962330121231250302075052),(653,1288079525166702606),(658,131955959603329),(663,1085497266528452713),(675,9187573052623585460403),(679,1094498968963555515),(694,136903225057464),(698,8892389113697934983342),(700,7627077366491404415415201427030088),(701,1085487371528036553),(703,9187564043775399035049),(717,599234011486632664189098901639),(718,3539072),(722,213856219643910),(723,1035941727305842822),(724,216055242899462),(725,13872496542763753201720),(726,222652312666118),(727,224851335921670),(728,157233854013454),(730,3449143),(731,3481969),(732,3514655),(733,3547451),(734,87420973473870),(736,3350797),(738,3514641),(739,3547409),(741,3383583),(745,213310893555784),(746,8966198612391372660943),(748,216059672625224),(749,117581244339748101895807014),(750,120410416038027),(754,157785824837654),(755,14698496159),(757,4722830383870988599310),(758,1585329197751697487),(759,3547439),(761,91277847339953085911261201),(763,136903694680245),(764,38690090853206458142302296),(766,62871780463815627174445190),(768,3547447),(770,576493741612089370),(771,35063091929821754662772762),(773,13872496542762679066649),(774,157233854013466),(775,3187015),(776,3099395317538511470598),(777,218258695880776),(778,222656742391880),(779,576509135513116703),(780,1099011914909565140),(781,224306009833544),(782,4169319985712931749905),(783,30830486416546749686562822),(785,3383631),(788,3481935),(789,3514703),(791,186368428949510),(794,3449175),(796,3514711),(798,1292583126337929242),(800,3514715),(802,1121528812863660241),(804,3514721),(805,1396146674501828639),(809,1508763056686776390),(810,3481959),(811,2941275),(815,136904298930380),(817,3481963),(822,4132561606655254822952),(823,16376537293),(825,15772237997),(827,13614057440757258764296),(829,936862532081139847),(830,35063092006408789468790858),(838,1085494517682217105),(840,3449209),(841,102261762416683),(843,1842129479837794314),(844,576493741612023834),(845,70375254491224),(846,38689795628726339617996814),(847,3408000),(848,3440768),(849,123709622419609),(850,1585329197751664719),(851,136905506963666),(852,56831271429371022594851248245240856607),(853,8486322008206566809616),(854,86446239720610822038478870),(856,927828394320977935),(857,15436726343),(858,8892339564757392293904),(859,6715191360210583502862),(861,1504258905759932430),(864,12322934001327489499150),(867,711654509138894875),(870,981870484633411611),(877,1035941724151701638),(885,6715398548333900587023),(892,8486321992267675230262),(899,57125729955436995786694682),(901,851282596570955932),(904,8929278100440655380518),(913,1094503367412687055),(917,1094503367010066638),(922,129207314407563),(923,13208386729564038815782),(924,70730204160229230425260170),(926,8671010166567827783815),(927,95667176218673),(928,12322934001327489499206),(929,119311240405195),(930,113813010628689),(931,113813011112078),(932,1612398074985767010),(933,14698496147),(934,11142342353119804121105),(935,1288079525166702614),(936,1058459725644046478),(937,932357836364963985),(938,8264979067335235330075),(939,1094503917638443206),(940,2951834874649078087697),(941,13872496542763753201752),(942,2892063),(943,3506304),(944,70370824765462),(945,70370824732686),(946,3383424),(947,576527279736946744),(948,4722911475602852986905),(949,70375254458448),(950,576527280542253112),(951,129207314800794),(952,13208918152119367163951),(953,129207314825423),(954,74962367014719950362837190),(955,977397681265098894),(956,11142297321521979711530),(958,1585329197751664657),(959,1302582),(960,1558357079218675738),(961,11142315338119512449038),(962,1094477525801844870),(963,1013423728900579470),(964,15100796944),(965,1771099123350428139534),(967,8707921672960638042284),(968,10536878104),(969,132506923630800),(972,136905506832562),(973,132506923581642),(974,103909955985435),(975,1121529914053034196),(977,8043735295270669844679),(978,3416379),(979,120410416455834),(980,3481903),(981,13872528070710124806169),(983,128658296430691),(984,8892389113699881304268),(985,123709286916303),(986,111838994743435552883564642),(987,120407194820742),(989,396355252196163609),(990,136351656902713),(991,2066283061724846440470),(992,819742004003135622),(993,4722830383871055749134),(996,3025581297106457640974),(997,7600454919120706781198),(998,1117015865104736310),(999,8633913996085943459883),(1000,136905506881720),(1001,70375254491216),(1002,136904768684149),(1003,1121528813870252237),(1004,136905506963634),(1005,1094504467595583658),(1006,3416411),(1007,1040455772562309254),(1008,9187582063122851832024),(1009,136905507012824),(1010,16644964481),(1011,2951834874649078054929),(1012,1288079524898267165),(1013,132504909906065),(1014,16644833409),(1015,1085494517078286505),(1016,1058472370161959051),(1017,16309387477),(1018,13208413754460270542886),(1019,132505111175335),(1020,2891904),(1021,132505715417264),(1022,72543814295617704243101838),(1023,1040445877024571527),(1025,3449203),(1026,833263249520951440),(1027,113812742193233),(1028,132506252378321),(1029,1918659564040838266886),(1030,13208332681418425950255),(1031,3416435),(1032,11142315338119445266446),(1034,120410617634975),(1035,132505379938511),(1037,1058466322848465038),(1038,129207784038539),(1039,9187573055923462799541),(1040,132506923581610),(1042,1998909),(1043,958525),(1044,16376537323),(1045,1482931),(1046,9187577558973267247304),(1047,1540213),(1049,1933493),(1050,11585073225236054728730),(1052,1998957),(1053,3416427),(1054,134706416476306),(1055,1085481323139809415),(1056,1121528812863414441),(1057,1540205),(1058,4722848401019082522671),(1060,1085491219147604166),(1061,132506252411087),(1062,1058466323049865370),(1063,73753330474096385843748947),(1064,15839469781),(1065,9150404799263593086998),(1067,129207314784410),(1068,133605361361050),(1069,1058466322915647686),(1070,136905573990569),(1071,157232243359769),(1072,124807925784691),(1073,132502963167313),(1074,27506161805062804009533446),(1075,127007620407462),(1076,1099011915513651410),(1077,1999021),(1078,1053962723422486732),(1079,2066283061724846432270),(1080,130304812941480),(1081,16712098008),(1082,136905573990589),(1083,8855450584058294812829),(1084,132506923376816),(1085,1121528813870252208),(1086,4722803380417381056534),(1087,1288061931101593622),(1088,436887648842498073),(1089,129207784661197),(1090,129207784562893),(1092,576504185093275665),(1093,1121529913650503865),(1094,13577312604388730871887),(1095,16107184225),(1096,1085494518957400233),(1097,13577348635934797389872),(1098,576510784042164246),(1099,15839109291),(1100,9187577559523492823249),(1101,1666395641519816795),(1102,129754453123240),(1103,576493191252230170),(1104,576491542320398358),(1105,576527276448301081),(1106,113813010128967),(1107,114363102478471),(1108,1085491219147604103),(1109,1950088878576943126),(1112,69520835506141548071215146),(1113,1751932692720738310),(1114,128105185681579),(1115,133605831123122),(1116,130307229155533),(1117,13208413754460270772294),(1118,1121523315976634537),(1119,32342160285471891861487630),(1120,1121523315976364201),(1121,1121529913046130869),(1122,75264192569185943292158081),(1123,1044962122311254216),(1124,114363102445583),(1125,1121530463808970968),(1126,16712098028),(1127,133056679338189),(1128,1058472370229600461),(1129,9187573055373639614631),(1130,1121529911972389045),(1131,136901614297260),(1132,8707921672962785788108),(1133,10552519480646496935950),(1134,851282595832750218),(1135,851278747542053002),(1136,1121528814205984976),(1137,75264524642109965081100456),(1138,2914918868503522131982),(1139,8634058125577939419334),(1140,134156526633164),(1141,14698561695),(1142,224852208443402),(1143,136905507012792),(1144,9187573055923462873301),(1145,3099408830539973672970),(1146,195164521971718),(1147,1288079523287638041),(1149,14698102867),(1150,14697521179),(1151,1508769654561849426),(1154,9187564036078280761520),(1155,120410818969754),(1157,3911169165215450349574),(1158,66526963794000),(1159,129207314809039),(1160,1099007515252170920),(1161,1121528264315732168),(1162,14698561563),(1163,14698496027),(1164,16712040661),(1165,14698561611),(1166,14697521227),(1167,16175161525),(1169,103915392925853),(1171,136355684122841),(1172,1085494518957547718),(1173,132506990485703),(1174,132506990485680),(1175,1094504467595583690),(1176,133605830860978),(1177,1085497817022742734),(1178,1504253408134668358),(1179,123624987840968476690931730),(1180,576522881220673615),(1181,1085496717980950733),(1182,66526963761232),(1184,1630361895557636173),(1185,1044962120432033961),(1186,127008761258150),(1188,132506990739537),(1189,132506923507913),(1190,133605830910133),(1191,133055605539018),(1192,576487143736950822),(1193,252231819058208794),(1194,14698102859),(1195,8855473083357954695207),(1196,136355684163789),(1197,8929278094398979686604),(1199,1121530462130610327),(1200,136905572950073),(1201,132505379938449),(1202,1121523315976560841),(1204,136903761952921),(1206,136904768413877),(1207,162179173138438),(1208,15839223981),(1209,16711639221),(1210,576524531696156754),(1212,911193692718559914615343013959),(1213,1121529912375042229),(1214,31132791689943105130586126),(1215,15100747806),(1216,123709555286215),(1217,16175161532),(1218,1121523315305275561),(1219,1121528814138753193),(1220,136905640738984),(1221,1085496718383653076),(1223,1612345848116297807),(1224,16376488141),(1225,1094498968963309715),(1226,16376103021),(1228,1288059732078313497),(1229,130306826453197),(1230,2974049),(1231,1121529911972421813),(1232,1121529914053001416),(1233,9187573055922657452232),(1235,1058466323519676623),(1236,133055605498061),(1237,1058462474557808840),(1238,8670987639222433071242),(1239,10551803352778528759833),(1240,1121528264047395029),(1241,9187564034978970435768),(1243,136905641001160),(1244,1103511116020621519),(1245,136905037021384),(1247,1058470171206344843),(1248,109415461452963107158966287),(1249,1085496716705767594),(1250,1396146674501730335),(1251,4722884455657577725994),(1252,1121529913046376658),(1254,132506923507916),(1255,1121528812326559913),(1256,1288079525166899231),(1257,851282596369686674),(1258,7626502960197297506168624367894600),(1259,113808983597127),(1260,1044962120431968425),(1261,927837191354187798),(1262,11437247068317056942099),(1263,132507057422504),(1264,1121523315305160857),(1265,56221839815635784063762582),(1266,130306356682952),(1267,1121530463137489065),(1268,936862535436583047),(1269,1819518574713471015),(1270,134705208270977),(1272,16711647413),(1274,16712081633),(1276,1121528812930728141),(1280,133605361148051),(1281,1094503917571096746),(1282,1842004685268148230),(1283,1824007878944710662),(1284,133605831155925),(1285,1094503917571219669),(1286,932356186829086859),(1287,119861331779730),(1288,1058460825156141226),(1289,16376045725),(1291,1450157),(1292,1121529913650462902),(1293,1121529913046163637),(1294,13355929156954645700650),(1295,132505111339181),(1296,1288079523287638030),(1297,1040448076048335047),(1299,576514084724908058),(1300,8265082710607321956496),(1301,8966135548799832473746),(1302,1040450824424702118),(1303,1612416766616289318),(1304,1878064824006098994),(1305,1040445877024596103),(1306,11437499272096421175334),(1307,9187577545776375971992),(1308,127008760782983),(1309,120410080534685),(1310,576514084724531225),(1311,1094495119666118810),(1312,133605360877715),(1313,1121528813870399654),(1314,1040450824827379878),(1315,4722884429816101527578),(1316,235851150311446),(1317,9187559539076864024783),(1318,30829600828698431366184966),(1319,1121528814205796553),(1320,1914089222441812010),(1321,129207784546474),(1322,4169319983513908494353),(1323,129207314800787),(1324,12322906976431257542726),(1325,3837386691974577864718),(1326,1085496716772851885),(1327,129207314391179),(1328,1751930493697449994),(1329,113260301246479),(1330,164378196393990),(1331,1121529913650028701),(1332,1121530463808970936),(1333,10671562780),(1334,1094503917571063974),(1335,15435685959),(1336,1117025214175502509),(1337,129207784300717),(1338,1094498968896159890),(1339,132506923630768),(1340,1302574),(1342,136905507045564),(1343,123709286916241),(1344,1094498969366208720),(1345,157785422086166),(1346,108203104088588605979025455),(1347,1121528814205984944),(1348,16174776493),(1349,9187564045975697391823),(1350,132506252411092),(1351,16376078517),(1352,16711876789),(1353,134156593750204),(1354,136903694581928),(1356,596758131924656327539518218446),(1358,13355929156955920621615),(1359,1094503917571219657),(1360,113263121064075),(1361,792729752825872427),(1362,1085496718316142761),(1363,16712097980),(1364,1121530463808987363),(1365,16175161461),(1366,1288072926217814033),(1367,1121531013564604623),(1368,1121529913650503862),(1369,136905305702613),(1370,1823983689688825871),(1371,950361788171845811),(1372,132506923434160),(1373,1058470171944501387),(1375,15839207605),(1377,75264524664632913973436616),(1378,16376496189),(1379,1121528813870391501),(1381,4243016880121228550173),(1382,1121523314298642585),(1383,12322785372643577421855),(1384,10551947481162623344671),(1387,13208332681419029930031),(1388,1121528813870096557),(1389,12987084341976249262157),(1391,1288061931101593614),(1392,136903694655641),(1393,1121529913046417620),(1394,1058470171474780360),(1395,34759975017675815295066134),(1396,70126220951324129169359015),(1397,1292603468309790800),(1398,113259361722383),(1399,11142761241211866308646),(1401,596758433823993266230007300240),(1402,1121528813870317752),(1404,28110587807869520008265734),(1406,1121529912375025817),(1407,13651108582384392953911),(1408,1121528813870317781),(1409,1824007880823758854),(1410,34156102417216046910119953),(1411,71032730817082911062605962),(1414,4243161012901758885910),(1415,2351232),(1416,576477796478664718),(1417,1058466323519627465),(1418,508960090313973785),(1419,15100796952),(1420,10671497240),(1421,1544778107864006670),(1422,79172421165135),(1425,15100780560),(1426,1504317179809054790),(1427,1558308699096301594),(1428,136901613240344),(1429,132503030800430),(1431,1360182748199043086),(1432,184170278240270),(1437,16107962497),(1442,136905372827856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b64069879d15cd 0x1c7c4678715005a 0x1c6c27f88cd0b2a 0x1afc171803b0006) (w 0x1f94292842f084a 0xe2068031009a 0x23dc016c1670d7d 0xc620f863b074e)) (q (w 0x131435f86b30f75 0x2cec3f2801d02ce 0x22e444588e8807b 0x157401e858f105a) (w 0xc438f87d10fc6 0xc0b286cb0206 0xdb2018cb3b0fca 0x18d43148407065e))) (q (q (w 0x173c2e882ed05ce 0xe5403581490fce 0xc638e80310d5e 0x2c1401ec6730e35) (w 0x11fc1ac81630d96 0x2b344f082e302f6 0xe54035810b0e32 0x1c7c570871d1676)) (q (w 0xa442c485670fa2 0x1bc400180d30d7e 0x1363f2803101c6 0x13406ac1670d5d) (w 0x2cec01880d30d7e 0x162442e89108063 0x110c1938910809b 0x213c2c4885d0432)))) (q (q (q (w 0x159c21b8003003a 0x17343ee89b10fca 0xec453f86bf11ee 0x1b2c081847f02ce) (w 0x2cec3f2800302ca 0x19cc570817a820f 0x1c6c359832713c2 0x2c1452a81690c3a)) (q (w 0x1f9400e81350206 0x41c357813f0e3a 0x117421f410b8006 0x219430981110c86) (w 0x1f74314836d0652 0x17342e883ff05da 0x106420881490fce 0x1b2c0b186bf01a6))) (q (q (w 0xc459d888f0216 0x1abc035871d072a 0x11cc3784031820e 0x1f94001804c820f) (w 0x29fc4f08168809b 0x1342b4856702f6 0xc23f87e50ce6 0x34c594404d9676)) (q (w 0x18b41d38aad0b62 0x1abc2b6806b06da 0xe143f28a7f05c6 0x2cec23f8359064e) (w 0x21d4483410b8006 0x1f94001810b0ace 0x47601887150896 0xedc1d8804d1225))))) (q (q (q (q (w 0x2cec23f87e502ca 0x22e4489404d8006 0x1f8c4668ab10636 0x1acc026824707c2) (w 0xf0c22280c30816 0x2cec23f87e5003a 0x59c51b40c38006 0x42c2b382470b26)) (q (w 0x1f9400e80c3088e 0x18d423f8715027e 0xc01881450b9e 0x30e08e80fb1676) (w 0xc9c1b6807908e5 0xc59d847f070a 0x25ec435817a826b 0x261412383e10aba))) (q (q (w 0xf0c20586b3009a 0x30c09a84470e96 0x173c2e886350c52 0x4fc3f2801d028a) (w 0xc018847f0e2a 0x13608e80fb1676 0x91c3e8810b129d 0x1afc37881670522)) (q (w 0x7402680d301c6 0xc423f87150fca 0x2bba018c0031676 0x8e413b404d803a) (w 0x42e0a786d88187 0xc4129411d8062 0x76c35987ca826b 0x186c16984a90822)))) (q (q (q (w 0xe141f080ad0b5e 0xc04123815d0d7e 0xefc18d87e30622 0x2bb43f2847f06b2) (w 0xc0af801d0dda 0xbc02e805b1676 0x134050809f02fa 0xdb431685ef0b8e)) (q (w 0x4d4376873f15da 0x74193811d0892 0x1b2c23f83850e3a 0x1abc0ae86bf02b2) (w 0x1b6459d800302be 0xc436c85e70062 0xdbc5768a78805f 0x120c47f405b803a))) (q (q (w 0x98202ec3cb09a6 0x43430340ad8062 0x165438085530572 0x56436582cf0b1e) (w 0x1b6438f86f11676 0x2b401787150062 0x15a44a18296815b 0x1314188856d0b0a)) (q (w 0x7423f83bf02ba 0x22e401886d90fca 0x147208ec0031676 0x1cfc026853b0926) (w 0x17bc40786710dda 0x18b4312862305aa 0x1abc1ca855300b6 0x1472026c4ef0796)))))) (q (q (q (q (q (w 0x188c16a86710e7e 0x1342c284ad00b6 0x13bc08e87190d66 0xc00e871f015a) (w 0x1c5401886d90fca 0x1c743578395005e 0x16c2408652809b 0x26c438c86b315c6)) (q (w 0xbc01886d9003a 0x12b438e86af072a 0xbe3f280030fc6 0x131448988b90b1d) (w 0x1f8c2ae802f1116 0x1f94001804d0fa2 0xc436c815f1676 0xb5404d402f9676))) (q (q (w 0x157455485488063 0x136001871f0fc6 0x31a02dc7f31519 0xff42a680b91056) (w 0xb3c380409b8ac6 0x57404d8a8c815b 0xc3f6871f02b2 0xbc1e183cb009a)) (q (w 0x2e647587148137 0x31e546864508fd 0x26e1e1809b0171 0x287c0f7822715e5) (w 0x20cc2ca85670592 0x484499801d0b1e 0x742238449102a 0x27b455f858c823b)))) (q (q (q (w 0x47401741218006 0xb7c1f0411d8fda 0x243f680030fc6 0x7427c85050692) (w 0x4ee2b38584826b 0xc282813505c6 0x1c2c2c641358fda 0xb8c2b3812d0b26)) (q (w 0x4b651d87ed0006 0x4f43f680030b09 0x7409a812d05be 0x13e428285070fda) (w 0xbac11c8244825b 0x25cc24186f10e02 0x5ec38c82d30e3e 0x132426584bf1346))) (q (q (w 0x13e438d812d095a 0x1fb404d802f0a0e 0x1240c0412d823a 0xa8424c84e1016a) (w 0x16ec32a8663041a 0x14ec0e086830cfe 0x120c0ee87010dda 0x5ec15c82c105aa)) (q (w 0x165438f85530e36 0x1c64337893b1066 0x12fc4dd89a3091a 0x1fb425684c90996) (w 0x16540f7852c8093 0xdb409386ec826b 0x14b41c2896303ae 0x19fc19386290a56))))) (q (q (q (q (w 0x159c164853f1476 0x8e42c785950aa6 0x4d40bd88410de2 0x1f8c38f81210e02) (w 0x26c08e812d0092 0xb3c3f68003005e 0x163c2b383dc8093 0x4763f68049119a)) (q (w 0x1fb400180bb0fa1 0x110c1778b028177 0x6743208689092e 0x19f433086650ab6) (w 0x2ec38f848309b6 0x159c12b89730e02 0x5ec38c848b07ca 0x132426584bf05c6))) (q (q (w 0x1fb42b7802f095a 0x19f2090c71b065a 0x1c7c19684830faa 0x49e3f680030fc6) (w 0x49c38c8b0107b9 0x13e438d81210fc6 0x47427785070a0a 0x1fb404d802f0006)) (q (w 0x9ea08ec0490e2a 0x48627c848f05aa 0x2272096c1ef0b29 0x162c0908a870366) (w 0xc46584bf0ad2 0x1fb408e804d0a6a 0xd645a24121805e 0x1fb400e84e70f62)))) (q (q (q (w 0x7bc297820e8297 0x20cc2a9817b05d6 0x120c04d85950b1e 0x14d4246814b0e36) (w 0x47402681210e32 0x53601780490fda 0x1762c7855300b9 0x1c6438a814d070a)) (q (w 0x484246814b0e36 0x1fb408e804d0a6a 0x1c520a6c02f0092 0x52c38d871900ba) (w 0x13429a8121091a 0xbc02487ed023a 0x1fb40a684cb1292 0x6744c7405d805e))) (q (q (w 0x49c26d84ad0cc2 0x13e438d832d0906 0x48438c805d09de 0x12438a811d009a) (w 0x12604d802f0fda 0xba026c52308fd 0x4ec0248003151a 0xc0178049009a)) (q (w 0x2464404852a809b 0x1760178049009a 0x110a08ec80911c1 0x163a090c4970cae) (w 0x124026805d0fc2 0x231a026c003005e 0xb3c110405d803a 0xcb402482d50dda))))))) (q (q (q (q (q (q (w 0x164c38d84ef0572 0x1c5401788290b1e 0x18a41c284d2824f 0x120c29d867f08fe) (w 0x124424687b10e36 0x256404d8003003a 0x1c5401780490a6a 0x4ee0938553009a)) (q (w 0x53602480630159 0xae40a686070159 0xb4c37885530b2a 0x1720a6c1270e2a) (w 0x4ec38c814d0a46 0x1241da8535091e 0x9cc056413b805e 0x14ec341860103b6))) (q (q (w 0x11fc09d87b10902 0x7416986f10f7a 0x2564001815d0136 0xbc024804d0a6a) (w 0x69a056c1270aa6 0x19fc2ec86550cba 0x14ec2b9830d0656 0xbac10780c10cfa)) (q (w 0x7fc53c40c18906 0x198c35d849d09ba 0x49e17586290caa 0x18dc20285710e41) (w 0xbac24180c1024e 0xbc026809b0a1e 0x13402e8718809b 0x1c6c24784ef0a46)))) (q (q (q (w 0xf941f988290b1e 0x11fc5468385076a 0x14d405684370172 0x1360248003005e) (w 0x164c031832d0e0d 0x1fcc2b1871509de 0x1c7c024801d0e56 0x1bb4546871b009a)) (q (w 0xb540018049005e 0x16a02ec2cf0e02 0x13438f805d09f2 0x1260248003005e) (w 0xdb2026c3bb08fd 0x112419380fb1662 0x231c38c405b888e 0x3ec3ac82eb00bb))) (q (q (w 0x123c1dd86af003a 0x163c291882907aa 0xe141da805b07e6 0x1fb440480490db2) (w 0x120c02e4063805e 0x189441d880f0f6a 0x18c225832706da 0x1c7c247871b0a46)) (q (w 0xfcc1ea88290b1e 0x12436c801d00b6 0xbc40483b5070a 0x58c365405d8fda) (w 0x288406980638d7e 0x1c7a04dc7ed0292 0x1fcc2a984811136 0x1c6c27c88290f62))))) (q (q (q (q (w 0x203c314836d065a 0x1c5404d85cd0ba2 0xe141d7880900ba 0x1fb402486d9003a) (w 0xc3f6847f005e 0x1ac02686ae80bb 0xc3f686d900ba 0x27d4026c049005e)) (q (w 0x504205405d805e 0x189c3ee86350886 0xcb417584d30c4a 0xf2c24181208137) (w 0x1c0405d81170e3e 0x5ec196856712e6 0x1c6c24582eb05c6 0x132426585070a0a))) (q (q (w 0x14c455c8719095a 0x134017887b0a66 0x1c7a056c0490db2 0xf0c1e580b98a92) (w 0x1c6438d848b0136 0x258c2b38b011052 0x1abc11280ad070a 0x1c5403c806b0dda)) (q (w 0xbc001805d0db2 0x258a02ec04d0092 0x2a3c4d9409b8c8a 0x24cc171817b07e6) (w 0x14c426484cb0a0e 0x8943f5801d0a66 0x1e4376806b0d5e 0xc026805d0db2)))) (q (q (q (w 0x1abc04d802f0092 0x12402686d900d6 0x21e202ec003005e 0x25b44ad817b142e) (w 0xb7416f84c90f3e 0xc0268841003a 0x141c09a406b805e 0x134420896d02f6)) (q (w 0x71204dc02f0006 0x148c38c848d0772 0x16c4d1809b097e 0xbc16886ed00d6) (w 0x12436c805d009a 0x157441e40ad870a 0x1c643a584471196 0x18a41b686bb064e))) (q (q (w 0x2b437885b10ba2 0x1340178003070a 0x2b602486d900ba 0x23843c985050279) (w 0x3064658b01097e 0x18a4205891d06e1 0x38c2e785d10c6a 0x3ec47241218b62)) (q (w 0x49e2238449064e 0x51a09ac4f91585 0x112c1d3813b81f6 0x296c24b83270cb2) (w 0x123409a871b0906 0x12b409389a30e3e 0x484378806b0136 0x2b4060871905d6)))))) (q (q (q (q (q (w 0x1340178003003a 0x31c02486d900ba 0x76026802f0006 0x210402e85b10de1) (w 0xbc02486d90006 0xcb438d406b809a 0xdc41c287930e2a 0x1ac2e886290d76)) (q (w 0x132c00e805d05d6 0x123a035c04d005e 0x132c3f188bd130e 0x26c03587188137) (w 0x1ae001802f009a 0x284a056c46702f5 0x1ac01780ad13da 0x13844a08064815b))) (q (q (w 0x20ec177806109b6 0x173445f88e50906 0x2ec46d81170e3e 0x1c6c2458701065a) (w 0x5e44f6891f12e6 0x12436c805d0a1e 0x1c64056801d0e2a 0x186026802f097e)) (q (w 0x1c6c196848314b5 0x233438f848d0296 0x1c64030817b0a0e 0x13401784ad097e) (w 0x7438a806b00ba 0x19608186ca80c3 0x2c9c38a40bb8e2a 0xc03087e30e3e)))) (q (q (q (w 0x51c2e687dd009a 0x17400e80ad0176 0xf2056c0490db2 0x1c540568327065a) (w 0x8e4437401d803a 0x1afc37887010502 0x23144b689730b1a 0x1c7c00e817b13da)) (q (w 0x13400180610fc6 0x12436c806b00ba 0x45c31e851a8007 0xf6580811c803b) (w 0xbc02689f50005 0x273c4c440038076 0x14ac2c585850a0e 0xbc26589de805f))) (q (q (w 0xbc265817a8077 0xbc50f8594805f 0x26ea017ca910076 0x2abc1cf8899071a) (w 0x1439c402f805e 0x139c1ac88d88077 0x14f440186a08093 0x1760178712809b)) (q (w 0x18646383110949 0x101a035c5b70799 0x1d7a056c41b01a6 0x102a05dc40b0c72) (w 0x16e40a340c18c72 0x1a7a063c0790ebe 0x40c4cc411d9462 0x49e31483cc8243))))) (q (q (q (q (w 0x14ca09ac2cd0dd9 0x9ac2c5413d8986 0x198c1e6414b8b0a 0xe0419b8a22829b) (w 0x11e20a7c3a106fe 0x3ec42c415f8736 0x5b629c844282d3 0xe020c0c2890ed9)) (q (w 0xb0454441a7810e 0xf9c0228610838b 0x289c1ae81a50166 0x16e40a380110c82) (w 0xc2408087610ebe 0x1c620e3c7d30d36 0x6f440541d79176 0x51c15280430022))) (q (q (w 0x1e943af85b90ec2 0x104c30d41bd8d3e 0x168c34e41dd881e 0xbac524875e83c7) (w 0x6c07b8036841b 0x12a41c081af0146 0x131417a858b064a 0xc34f401b8856)) (q (w 0x28e0a684e0806f 0x3de39981170e19 0x227a0a6c8ab0b39 0x273402e420f8472) (w 0x88627d8a8a80bb 0x13a2113c2d5054d 0x146a11ec59503d6 0x3ec3b74245961e)))) (q (q (q (w 0xd0c0e884ec848f 0x205c4dc882884a7 0x95e19f8aba84ab 0x161c2b383d70b15) (w 0x9ae03c837084c3 0x9e60718a830b61 0x101a026c4830099 0x9ee350863511f6)) (q (w 0x284214bc5af03b9 0x1ac29042a386b2 0xe0423e87fc80d7 0xab6001875e854b) (w 0x2c3c56f42af9492 0xbb61ca836e85cf 0xbbe146856114d1 0xa46148842f0b15))) (q (q (w 0xfdc3fd88090865 0xbf65348af510f6 0xe02180c0050db5 0x1aba184c38306b2) (w 0x1eac35f43198756 0xc2e786910e42 0x1c64026871e863f 0x1d6a026c0030e36)) (q (w 0x105423b4325882a 0x158c1ea854c8653 0x1fe03f85fc8657 0x118a00dc3a30035) (w 0x168c0af433d85c2 0x2f62d080bc82bf 0x25a03fc00500fd 0xc42940978b46)))))))) (q (q (q (q (q (q (q (w 0x2f62b780bc8693 0x133a1a6c0030e21 0x168c49c428d851a 0xd7e1d48a9886bb) (w 0x22c21b0c00313b5 0xc12543638006 0xc8e2d083228497 0x5ea000c1170001)) (q (w 0x11fa1b5c2c1057e 0xdfa1bbc84b0baa 0x2c921bdc74713ca 0x14241e643a3864e) (w 0xebe2dc82ac874b 0x14aa1d8c82b02f5 0x13ec0248531116a 0x21c4466404994a6))) (q (q (w 0x11540e343b3954e 0x12602487b0876b 0x7d655381f51199 0x1c021dbcaeb028d) (w 0x1c5438986af08d2 0x6e43c543bb8006 0xc3fc43bd89d6 0xf461758404878b)) (q (w 0xf5e273846b09d9 0x101a1eec8dd09d5 0xe4438943e18786 0x197c2c543f78e3a) (w 0x20ac066854c87f3 0x102a066c17b0aca 0x3ce1e584b101e6 0xff6036821d12f9)))) (q (q (q (w 0xffe1e6862906e1 0x1b22196c32d06d9 0x1b3438281030d8e 0x102e2ae885c8207) (w 0x61a208c1c10d31 0x203c3d28835104e 0x39e07386f48833 0x2a92212c40b02f5)) (q (w 0x11b435f44278446 0x1cc2f544298e26 0x3744ee41bf837e 0x6ac0d184988857) (w 0x8f6280823c8357 0x1482110c2e10441 0xc3e186830f0cee 0x1bea17cc48905f1))) (q (q (w 0x7043bc442d8df2 0x10fe4ac89cc885f 0x11164d38b1305c5 0x49a22ac0030b39) (w 0x1dc4299445d8006 0x1f0c3508217033a 0xbb41b7871d070a 0x1186175800308ba)) (q (w 0x16f41ed81291099 0x29bc1ff41298e26 0x1edc52043ff8006 0x1f6040807d0016) (w 0x1f41ff8a390061 0xc9c094836500ce 0x6e416586b68063 0x19c00184ed135a))))) (q (q (q (q (w 0x12ac38c808b0dda 0xf6c0058023004a 0x122440e8031089e 0x1f64aa83fe8063) (w 0x4a403381550062 0x1dfc23086ae8063 0x24404085bd0dda 0x29b438c800700ce)) (q (w 0x2ea040c023004a 0x22e1b8838f065e 0x45c048c5e30395 0x2c440ef8115140e) (w 0x5ba05dc5eb0f86 0x2ec0a186f1022e 0x2ee001859d074e 0x1bc416582450e01))) (q (q (w 0x19c37680bb01c6 0x1b64006800309aa 0x29b438c87150102 0x1aea05dc023004a) (w 0x1bc407181270116 0x1abc38986b305a2 0x19c05d8083012a 0x29b438c800d0006)) (q (w 0x20436c8023004a 0xebc0a340838e2a 0x19c3b780fb0117 0x25604180810db2) (w 0x20436c80670115 0xcd458d83d08177 0xe92094c62103ba 0x28140898129070e)))) (q (q (q (w 0x9e437882cb0e02 0x2ec07d88fb0006 0x1b6400684d500ce 0x1c4c38c84370102) (w 0x9453680830d66 0xffa05dc0950046 0x19c2278129864e 0x3ec48d88e48287)) (q (w 0x1b6403383c30286 0x20c04a87130d66 0x8c0128a6d0102 0x1afc0b181328287) (w 0x1f2419380d30896 0x1f20aac6d911ca 0x1bc4165815501f6 0x2ec38b814304f2))) (q (q (w 0x19c04a87130d66 0x29b404180810db2 0x2a03ec023004a 0xffa040c04f0246) (w 0xc9c426871300ce 0x20603e8081089e 0x2041ed8a5f0015 0x1aea040c49100fa)) (q (w 0x174419a8629069e 0x18840808adf11ca 0x1f2406d80e10b5e 0x1b2c36c84370202) (w 0x25613c86f08107 0x1acc04187010596 0x113c1e1876f0e26 0x1354033803f00a6)))))) (q (q (q (q (q (w 0x20424880310db2 0x113c094871280a7 0x14c00583db109a 0x14e248807d00ce) (w 0x1c04041c00305cd 0x4bc36586d900ce 0x204029804f0016 0x532029c03100fa)) (q (w 0x1f7c11780e302fa 0x264c42685510de2 0x207400583db05f2 0xc02987190912) (w 0xc601886d900fa 0x290c54381ad11c5 0xeac1d480a480a7 0x2ee2578a848103))) (q (q (w 0x48e5058a9f05c5 0x11ea094c4151279 0x1c5c2708417133a 0xe141d583270382) (w 0x28cc1c187010dda 0x120400182cb05a2 0x21417d81970956 0x1c5a019c0330d7e)) (q (w 0x92c53a402d805a 0xcdc38d848b0e2a 0x1ffc45382e30672 0x1b6404283a113d2) (w 0x4be16886ed05a6 0x92c19081690e29 0xcc24588b7045e 0xb4c36c80030e36)))) (q (q (q (w 0xb4437682cb0e02 0x5561ea87728287 0x34c44089d708c9 0x1b6400186bf082e) (w 0x2140b2871702c2 0x1b643808715022e 0x1c5c08f81c682d3 0x1c5436c800302ce)) (q (w 0x34c44a416f8d96 0x5a40b781ad8d7e 0x4bc0a181550e2a 0x1c0416986d90006) (w 0xc0d6412f8596 0x50e38a816f0db2 0xcc0e089c70e31 0x1dbc225871b064e))) (q (q (w 0xb4c00181330286 0x1c7c16886ed0e02 0x23a20a1c2cb025e 0x111c1d6816f87e6) (w 0x1c644e3832706fe 0x166c38d80330382 0x21400182e102d2 0xb44376870105a6)) (q (w 0x50c165812f0e3e 0x1c6c0e089c68067 0xb8c38c83270672 0xe844f487ff114e) (w 0x1bb4097871f0066 0x21416582d10e02 0x1d22019c00b0006 0xc9c2968383095a))))) (q (q (q (q (w 0x271c10b80a509de 0x7042418783153a 0x45c22140858006 0x4be38a83270796) (w 0x21438d859b135a 0x1c7c35780690e02 0x1d7c3208491091a 0xf3433186550f52)) (q (w 0x4ba042c6ed0006 0x4be38089ad067e 0x125c3b584030ec5 0x212425683850e2e) (w 0x13bc193852d0a62 0x2a744e38217014a 0x1c6c0e084830f06 0x198c0428025025e))) (q (q (w 0xf3432087a90caa 0xc38f848d0ebe 0x1abc03482cb0e02 0x1bb424882d30db2) (w 0x21cc390402585a2 0x1c5c3b58a09082a 0x229c4548385102e 0x4ec42c40858006)) (q (w 0x14c440b839f0696 0x21419384df09de 0x198c3c18217014a 0x1d7c1e685b90f52) (w 0xc38d848b0382 0x1bb403482cb0e02 0xb4c36c86af05a2 0xcfc1228714810b)))) (q (q (q (w 0x1a416587010006 0x21416986d90d5e 0x9424882d10dda 0x3ec05283bc825f) (w 0x554225881706f6 0x4bc45382450e2a 0x1244012808500fa 0x1a416587010006)) (q (w 0x1b6435782d10dda 0x245c38a402585a6 0xc122807d828e 0x1a4001875f0b72) (w 0xb4c36c86af0dda 0xb2c01982d10e02 0x1c541e5801c810b 0x1c7c0428327067e))) (q (q (w 0x1a416587010912 0x1b6435782d10dda 0xbec0cb84ab05a6 0x2c01980250e32) (w 0xc9c000807c803b 0x28c2dc87a90f4a 0x14d43af83cd0d3e 0x7438d848f0382)) (q (w 0x65c17d84ab0902 0x1bb403480250e32 0xb2c16886d90e02 0x2c001826f05a6) (w 0x26b2000c0330d5e 0x217c361401d8672 0x2012c6e501ee 0xba019c005000e))))))) (q (q (q (q (q (q (w 0x8433d407d85e2 0x1abc3be871c810b 0x14427540f78e2e 0x5dc11640518686) (w 0x1b6036832c825f 0x2974298820903a9 0xe7c4e1833909f6 0x50e265857e8277)) (q (w 0x2c1a0b4c5a90b7d 0x198c4e041ad84ae 0x9d20e3c3cd0ec6 0x100c1b741cb8512) (w 0x11ea104c35d0722 0x18d4323840913ae 0x2762116c5cf0b96 0x21fc36541b5836a))) (q (q (w 0x43608686ca8497 0x150213cc327053d 0x169430982350792 0x13dc33686690cd6) (w 0x540f381a90a2a 0x81c4a88307008a 0x19542ce85ef0e6e 0xd4c34f880f079a)) (q (w 0x29620d4c4830146 0x214421a4127824e 0x1c7a0f3c4f91296 0x114c2e9420794da) (w 0x2a9c38f423588a2 0xb9e50c871e853f 0x8e410788fd0239 0xc1e2d0847a85e3)))) (q (q (q (w 0x1c7a196c3a906fd 0x120429c832f8aa2 0x2ba425343358786 0xce63cc871e866f) (w 0xff21a7c1f90f1d 0x180422a4353872a 0xe3e001876286df 0x207c0bd43a581c6)) (q (w 0xc06343bd83e6 0x1ae001806a818f 0x5320ebc1d70e39 0xc107823903fe) (w 0xf263ed871e829b 0xc211882f0301 0x926124871e8303 0x1c7a1fec5650e3d))) (q (q (w 0x153438f43ff8a96 0x113e244871e8813 0x123a230c7850e3d 0x151438f44638a6a) (w 0x11ae2a1871e88d3 0x1c7a236c00308f5 0x158c38f44778aba 0x11f6001857688f7)) (q (w 0x1c7a1eac3d50e3d 0x14d41f143d987b2 0xf6e1ed871e87c7 0x1462244c0030a3d) (w 0xc23c448f8006 0x124e2af871e88f3 0x1c7a127c24f0e3d 0x14d441e424d849a))))) (q (q (q (q (w 0x123629a848c892f 0x1a6a24ec00310f9 0x216438f44b58006 0x132e00188a08987) (w 0x228a267c8cd0e3d 0xc23244d38006 0x136e46a871e88cb 0x185a26ec7f30e3d)) (q (w 0xcf438f44e18006 0x9b629a826c867b 0x1c7a276c8f10e3d 0xc3b244f78eae) (w 0x142e001876c8a13 0x1a82288c0030af1 0xc1e645158006 0x145e001889e879b))) (q (q (w 0x1d8228cc8b70e3d 0x24bc38f451d8006 0x148629a894e8a3f 0x1c7a291c9a30e3d) (w 0x14d446745258c32 0x14ae29a89268a53 0x1c7a297c53512b1 0x153c38f45338eea)) (q (w 0x150e001876a8a73 0x1c7a2a2ca1b0e3d 0xc4ea4549947e 0x12e001804a8a97) (w 0x1c7a2a6c00312e9 0x1f6438f454f9502 0x157600187d28aa3 0x1c7a2afca7d0e3d)))) (q (q (q (w 0xc3b445619262 0x143629a850c8ac7 0x1c7a2b2c0030f55 0x267c38f456b91de) (w 0x15ce515871e8ae3 0x1c7a2bbc0030c09 0xc4224579929a 0x15fe461871e8afb)) (q (w 0x26a22c0cab10e3d 0x280c38f45838a6a 0x1636500871e8b0f 0x10022c8c00312a1) (w 0xc3e144018006 0x11c600184708b33 0x1a622cdc003144d 0xc444459d8006))) (q (q (w 0x16860018a3c8b3f 0x17e22d1c003148d 0x21a438f45b38006 0x16f6469871e8b6f) (w 0xd322dfc0030ecd 0x264c38f434d8a6a 0x173e00188948b93 0x1c7a2e8c0030bd5)) (q (w 0x151c38f45d594ce 0x175e0018ada8a8f 0x1c7a2f1c6a70e3d 0x268438f45e78fc6) (w 0x83e001820e8bd3 0x8320dec0030379 0xc051420d8006 0xed600183b48147)))))) (q (q (q (q (q (w 0x9ea194c0030651 0xc588427b8006 0xbbe177871e8bd7 0x1321bbc3770e3d) (w 0xc08e404d8a6a 0xcae195871e823b 0xeda2fcc9c90e3d 0x7d438f43b78006)) (q (w 0x1096212871e83eb 0xc821d9c3b30e3d 0xc12243218006 0x102e205871e848b) (w 0xc3a066c0cd0e3d 0xc0df430f8006 0x10460018410837f 0x1c7a17cc2f90e3d))) (q (q (w 0xc438f41238246 0x17ee439871e8063 0x1c7a2ffc7230e3d 0x14d421f415582aa) (w 0x71e00181c6887f 0x6a2116c0030459 0xc09341a98006 0xe00182f0824f)) (q (w 0x1c7a178c3bd0e3d 0x1cfc59743bd95fa 0x164c28283448a6b 0x120c52843458b2a) (w 0x5dc1464483879a 0xa36033880682ef 0x1c6438d8a850de1 0x181e11c83208c0b)))) (q (q (q (w 0x1452304c15d0f79 0x107e20f86178c6a 0x1022022c045164d 0x19541e64619845e) (w 0x3ec306810a8c3b 0x205c4b18a290896 0x7bc4968a1f1012 0xe9c28384dd0b2a)) (q (w 0x3ec226410b88aa 0x8e42d1853f089b 0x154c50f83590e02 0x13244dd85151006) (w 0x71428385950572 0x7bc296886b0216 0x1c6a1acc5070b2a 0x1bb438082390afa))) (q (q (w 0xae42468a71054e 0x42c1ac8a890582 0x1b6408085a28993 0x1c6c2be86ed05aa) (w 0xb1c15c82390d96 0xb04380810b1512 0x1ef418f453f9512 0x4cc3e085b101f2)) (q (w 0x112436c80670072 0x5e414c82d5042a 0xb1c160817504de 0x13a4250843f143e) (w 0xfec2a9852d03d6 0x24b429782e307e6 0x14fc26485071052 0x42c1ac8a8903de))))) (q (q (q (q (w 0x2a2416082d68073 0xfcc475826f0072 0x20a4496852f05c6 0x2a240f7853f0a0e) (w 0x24a201cc10b06b2 0x1a42cc40f99256 0x5e630e84988267 0x7ae4e28a350dad)) (q (w 0x20d4086c10d0e29 0x16ec2338a890572 0x25c4380803908aa 0x47c2ae42998a0e) (w 0x14c41c284670072 0x141c09687170a0e 0x7bc4048530825b 0x4b428384dd0b2a))) (q (q (w 0xc4c516412d8532 0x1254254871883df 0x18ac256853505da 0x1154156806b0bde) (w 0xe54376850f014a 0x17940a442998d5e 0xc4e2a98618858f 0x13e426e80f905c5)) (q (w 0x133a07cc44f1276 0xf2c179431f89f2 0xbb617282ec86b3 0x52a1fdc8030a29) (w 0x304156409b8136 0x2a6054812e8183 0xffa097c3cb0239 0x874099443f845e)))) (q (q (q (w 0x125630b84068267 0x1222254c6e9082a 0x32c1c744c9870a 0xe3a296c0670db2) (w 0x14b41c1453180d2 0x1d3c08b863c8a5b 0x147229ac7150e02 0x2fc00041038206)) (q (w 0x32c19385348a7f 0x14d616586d90786 0x283437683af0d59 0xb2c29a810302c2) (w 0x1b6429f80e90196 0x40c1a0852c8207 0x245c28e41038a7e 0xb941e180c082c3))) (q (q (w 0x23a2081c1030196 0xc243d983f30752 0x84014881b010a 0xebe08180bf01de) (w 0x3ac4b4895f01d5 0xa40108309092e 0x14b608180bf01de 0xb8c07580f50ad9)) (q (w 0x214184852d07aa 0x2fc07780210052 0x4a439040f58206 0x14d61c2852d8e2e) (w 0x40c05f80ef010a 0x51207ac3af01ea 0xe9c065816300ca 0x3d436c84550e2a))))))))) (q (q (q (q (q (q (q (q (w 0x212032c10301d6 0x40c07780650782 0x3d41ef82e105be 0xa401d4065817e) (w 0x3bc03288290042 0xf7c1f982e10206 0x12a201dc0bf01ea 0x19606586df0bf6)) (q (w 0x114c08a8111052d 0x1904203843d0886 0x3406582ad0c72 0xa41c1832700ca) (w 0x3ac01d81670042 0xf8c1e1810301de 0x1c5c05f80f5141e 0x3ac01d81670e2a))) (q (q (w 0x360a8810301ea 0x74c12889d30711 0x147c0058519137e 0xaf2010c2df089e) (w 0x4142be85a50576 0x60c30382390212 0x35c0e5402982fe 0x2dc31783d28077)) (q (w 0xbac10680c107ce 0xe3c28e804100ee 0x21620685fa80cb 0x27c0a3813700bd) (w 0x170415685c50b72 0x122427984f10c36 0x17e10e830f07d6 0x5c0578169001d)))) (q (q (q (w 0x8140a481470142 0x17bc1d385c701e2 0x1df423c805f0cf2 0xdc2007c3c5043a) (w 0x644103405f88ba 0x28622781ac813f 0x1ffc3d98493036d 0xf2452984fd068e)) (q (w 0x99c159817b07ae 0x6c405c832f0ae6 0x28e4003800509ee 0x2be1038197089e) (w 0x153c2a3835f0a65 0x13dc22782df0a32 0x1c05780bf87be 0x17e2003c207032e))) (q (q (w 0xd7c0db80af87b2 0x2c1a383810f66 0x2fc2b940cb8362 0x161c52980cb0012) (w 0x81c16682110426 0x1c227819909ee 0x113c13e832e817f 0x9f428c40cb840e)) (q (w 0xf7c05f8207089e 0x32e00480bf0196 0x26b40ea84e5112d 0x2fc0c9844f0596) (w 0x2a06bc0cb040e 0x972075c519049a 0x161c52983470246 0x2fc06580eb01ae))))) (q (q (q (q (w 0xb8a003c44f000e 0x294c09180bf9302 0xb22065c007089e 0x11fc154837310ee) (w 0x140423d85931056 0x48c06585191042 0x113c1e4858714a6 0x11ec11f40cb800e)) (q (w 0xc441df82e302ca 0x1c0206bc47f1056 0x3ae2e687a50542 0x12b4075806b0049) (w 0x58c37684a70102 0xb240e8827d05a6 0xf6415c800b0042 0x20ac2db8593070a))) (q (q (w 0xbd4171847b0a9e 0x8bc15980d705f6 0x7b427281b9089e 0x13fc09184f90196) (w 0x146405f4021800e 0x113c27f81230042 0xb743d14021800e 0x1c01084dd11b2)) (q (w 0xbd44d54025889e 0x5941dd826480d7 0xaac46f82c905aa 0x165411e8833065e) (w 0x147c02c806b004a 0x1c227802109ba 0xb9427040078196 0x1c408a81468043)))) (q (q (q (w 0x107c2a98960804b 0x28a02cc11d0996 0x1d2a035c4d50f5e 0x5430f4081864e) (w 0x30420980410222 0xf2c20f838f0a3a 0x32e17287f4817f 0x11b206bc415060d)) (q (w 0x298411a40eb882e 0x12d42dc838b004a 0x122077c2ad0a86 0x11745674049923e) (w 0xab42dc860c81e3 0x1122081c0fb01eb 0xda42a1410987b6 0x61401d4111855e))) (q (q (w 0x1544250856a8077 0x45646b827f0b7a 0x4de28583130995 0x3a0a8c3a91495) (w 0x1c6c36c871700d2 0x53c1c287b30d5e 0xd0401f858706fe 0xf5438e804f00aa)) (q (w 0xc0416886ed05a6 0x3c40b837e801f 0x3e1ea8341009e 0xfe38080830d95) (w 0x3c22340838db2 0x5aa007c3410bba 0x6b4474819b065a 0x98c134827f0946)))))) (q (q (q (q (q (w 0x4941698593047e 0xe0c29083f30b06 0xb2c223800d0602 0x17740278341001e) (w 0x168c378400f85a2 0x125c47441698e02 0x1ecc1ce844707aa 0x23c1bf8009065a)) (q (w 0x2a0c30641838682 0xe840b5419381c6 0xb840b7419786fe 0x66c0b5416f832e) (w 0xd04047844702de 0x5ae0c181250256 0x26e429380a9047d 0x161c430837b042a))) (q (q (w 0x28340b5825709d6 0xd0404785a706fe 0x14098812500aa 0x169a047c3410896) (w 0x17740278341000a 0x38c37581468153 0x8ec13b41258b72 0x5be1e1844682d7)) (q (w 0x95c24083fb0a82 0x1bb430382390dc6 0x3c36a80fb011e 0x4c409586d70682) (w 0xdec2ca41838bba 0xc8415c822f0656 0x1b5c0c1801f0822 0x4c407d808f0dda)))) (q (q (q (w 0x177402780a90256 0x49428e401f8682 0x3ec047814f055a 0x3c2ee804f0152) (w 0xf542234125803e 0x1672092c341024a 0x64c3e786ef104a 0x2422383c3092e)) (q (w 0xb9407d808f0dda 0x13c1a0801f0706 0x17740988125001e 0x3ec0b78192824b) (w 0xd0400f838305ca 0x22a095c5dd009e 0x1bfa045c3ab0dd6 0x22c37b81290b0a))) (q (q (w 0xdec22289b90256 0x95c27582a3093e 0xdfc1c2801f024a 0x15402780a90706) (w 0x3c04785dd01f6 0x295c005400f8682 0x14409d401f801e 0x772027c39f09f6)) (q (w 0x3742018937126a 0xc0c1aa8af880a3 0x34c0b186be80ab 0x23e349871a8117) (w 0x15ca054c2250e39 0xe4402d40dd889e 0x4960d4848280b7 0x8d202fc2eb00bd))))) (q (q (q (q (w 0xd442ae412b8732 0xab4315838706da 0x4ee114813c8263 0x4f638a81170e01) (w 0x174a0b7c5a50469 0x9453080ef083a 0x1bb2012c2ad0b72 0x113c0154183818e)) (q (w 0x65e1d0837e8057 0x920cdc4ff099d 0x142432385cf0bae 0x72e07d827a836f) (w 0x7462a188630b7d 0x2b5c13b822f0669 0x4441c741d5830a 0x81e22780488223))) (q (q (w 0x5425a80550a85 0x101c28e838f0082 0x5615782ad0c72 0x1c540698b0d0e01) (w 0xd64307823480ab 0x150c31c84b10606 0x21ea108c2ad096a 0x622054c71d0152)) (q (w 0xf2c382421392de 0x85629e853b0472 0x51a114c7550e59 0x16e42cd8b270666) (w 0x17aa11fc2ad0c82 0x177c2d480710226 0x9cc13b82870312 0x62622a86010472)))) (q (q (q (w 0x1aa2061c0e30185 0x17b41c882eb126a 0x166c47681dc84a3 0x27aa12bc211017e) (w 0xe642a1425d8c2a 0x1abc176829884cf 0x5f4156862b0e3a 0x17bc37680a5040a)) (q (w 0x114122420588aa 0x1bdc37780e704ae 0x8a2022c2ad0c82 0x114071860d017e) (w 0x16ca022c2ad0b72 0xb1454940e7882a 0x38c378422987fa 0x66e0cd896884d3))) (q (q (w 0x121a13dc59f0d5d 0xd9c220427d91ea 0xb440c1427f8aba 0x9622f80248307) (w 0x1bb416889d10de1 0xab42dc870115a2 0x1bc12b42878e2a 0xea44e6847e852f)) (q (w 0xa1c38942998a5e 0x95c35a837e8547 0x1bc0348b27064e 0xdc12287dd00ce) (w 0xa1c38081170922 0x95e15182d10dda 0x19c59383270659 0x45c01b82450fba))))))) (q (q (q (q (q (q (w 0x95e15182570e02 0x124438982990089 0x11214cc257050e 0x14bc47340458922) (w 0x11fc20686f10042 0xa6438980450752 0x17d2022c28704ae 0xa9a120c241156a)) (q (w 0x90212bc2d1089e 0x9142e7825b0162 0x95c38d83210822 0x11413782d10dda) (w 0x158212bc701022e 0x6540bd800b0492 0x113c21381cd04a6 0xe0428281f0832b))) (q (q (w 0x11fc38b41cd91ce 0xb94237840d082a 0x35c38b41cd839a 0x191c0e683850752) (w 0x1bc439089d10b96 0x45c12b82d7032a 0x11409f82a30e02 0x65606986be808b)) (q (w 0xe040be80671021 0x11438a41cd8956 0x6dc21080ee808b 0xb4414b86ec81df) (w 0x45c1b28491048a 0x19c3c0837e836f 0x45c15682450c82 0x45c0348318822f)))) (q (q (q (w 0x45e3808473048a 0x7c637880e30b9d 0x1002077c0ef0b9d 0x59c38b852d0256) (w 0x36c35786bf0b4a 0x1a403a806f01a6 0x1c5423982450b9e 0x7c4022871d0e02)) (q (w 0x1122022c7150e02 0x21e4171882907e6 0x29940e4412b8a5e 0x7c603387448393) (w 0x31a124c255121d 0x52129c713122e 0x11cc378841501c6 0x1c840228253002b))) (q (q (w 0xf1c2a642538e2e 0x193c30d84850aaa 0x117c1358019140a 0x142415686470c56) (w 0x298c06384710262 0xc9c00a8713027e 0x1c0426a849104a6 0x11407c87170e42)) (q (w 0x661fb852c802b 0x5600a80f98e2e 0x94e0078a570001 0x11ba12ac045002a) (w 0x112c07d8465114a 0x954378841501c6 0x5419f87170e42 0xbe406e4015808a))))) (q (q (q (q (w 0x18206ec4c307aa 0x48c171847f0636 0x374091c44f1106 0x11c4045803e81bb) (w 0x1c4c00a813f14c6 0x95606a86be8117 0xe3c08780770311 0x11cc37880e30a3a)) (q (w 0x1c8438084910116 0x40403140778e26 0x1c04238818301a6 0x374389801508e6) (w 0x56022801500ee 0x437880e302c1 0x5419f800f0e96 0x5c5264015808a))) (q (q (w 0x25e449a40178342 0x5c408406386ae 0x11c4089810f0f06 0x9bc239818314c6) (w 0x17bc3898491027e 0x10541fa401788aa 0x114297886d0786 0x5c37882ad0c72)) (q (w 0x5438087210e36 0x21fc0388a6080ef 0x18c22d85d315be 0x1c741ae85ed083a) (w 0x117c00b86f100ee 0x1c042318045086e 0x1c4c38b871b0e42 0x16e428486710c8e)))) (q (q (q (w 0x5e00a82ad0c56 0x116a03bc5e10315 0xc82045c14f07ca 0x111c07d832708ea) (w 0x10141e181c10892 0x20ec1c281cd05ca 0x4a420a85ef0c72 0x11cc22a82ad006e)) (q (w 0x58638d870108c6 0x16c41c280211191 0x11541d3852d082a 0x1bc438b8721002e) (w 0x1c84022801702c2 0x184200bc717002a 0x3fc070838b08b2 0x4a425a813101fa))) (q (q (w 0x3f603c818308e2 0x3fe16884110dd9 0x14720b0c48107fd 0x38c20a81898396) (w 0x196c1f785108317 0x38434788b308b6 0x4c4063838b096a 0x105407e81110a12)) (q (w 0x10dc248850f0a5a 0x1c5c3908701008a 0x11cc09f8a630e26 0x28a00cc7170032) (w 0x3f62e484810102 0x70400c800f0002 0x1c04022801708e6 0x102200bc0150e36)))))) (q (q (q (q (q (w 0x1fbc1d8817b07fa 0x112407d846f05ca 0x19c3ff40198216 0xf54163800b102e) (w 0x42e00783c307b6 0x1c5c088c18b0e41 0x5e02280170de2 0x80c2d681a100ed)) (q (w 0x44c08780e11022 0x11540c184710bde 0x11cc38981c114c6 0x124409f87010e36) (w 0x71a03bc26f002a 0x1c6c35f81c101a6 0x14ac35184ef0e02 0x542c183a91096))) (q (q (w 0x5c02282d10dda 0x14ac23f40e180ee 0x1abc26f83ab09de 0x7043a5874d064e) (w 0x20ec380871b0002 0x1c7422a80370bde 0x5c16886ed01c2 0x1dc00a8045001e)) (q (w 0x40e080fc81c3 0xb4437687010e36 0x38403b800f002a 0x38c1a44077808a) (w 0x26bc281825481c3 0x38c13d40fd8202 0x5c07e86cb02ca 0x16e437887130e02)))) (q (q (q (w 0x1bc207ec077055a 0x2240a740e181c2 0x16e40b1824a8113 0x5c15680e101c6) (w 0x1dc37887010472 0x38c085801881c3 0x8403382a48033 0x6419e8089071e)) (q (w 0x4fc1bb840d05ae 0x3f407086f101c6 0x1dc00b8015008a 0xe2a98002802f) (w 0xd2c1bf83850251 0x16002883f05d2 0x9e200ccaa30dd9 0x36c11f40458786))) (q (q (w 0x13d203bc2450022 0x226338841d0842 0x17b422f841d09e9 0x243a06dc39106ba) (w 0x88c49140e1870a 0x4f4080812b0d96 0x260c15c859d01f6 0xa9c41084d10372)) (q (w 0x3f600b8701091a 0x4ae07d844b0279 0x6f209fc22302f5 0x14742bb80b10466) (w 0x4ac0228448829f 0x132022c0fb027a 0x1c64241829d105e 0xae442182b90e36))))) (q (q (q (q (w 0x60e07e80170e02 0x145440180450e01 0x5a2022c0371076 0x1c6c0c1804501fe) (w 0x5c38080fd0f5e 0x19c122871481fb 0x14d407fc38110b6 0x67439081d705ca)) (q (w 0x4f20c1c7130a2a 0x184a0c5c0fb0ede 0x1c542f881a508a2 0xdfc013821f064e) (w 0x62c0a3806703fa 0x3fc17287f50342 0x7941c283970736 0x1c040768893091e))) (q (q (w 0x5b428b40ed895e 0xcfc0dc8715027a 0x1c0427384e9064e 0x11ca0b6c2ad0c82) (w 0x16740a3816903f6 0x13bc44980ed0316 0x36c389818302da 0x1c74380848d0e2e)) (q (w 0x19c432387190e42 0xab432085b90a12 0x5c07e8515033a 0x59401f40db89aa) (w 0x1c4c1ca83690d5e 0x1c7438082e501fe 0xfe1c280db01fa 0x3b637682d104d1)))) (q (q (q (w 0x16e428e814703fa 0x2c7438940ff855a 0x4ac365833f02ca 0x1fd407f813d0202) (w 0x1c04449848f007e 0x1c64390871d095e 0x14540ce85090ce2 0xfe06d801701fa)) (q (w 0x11242c783f304d9 0x13a206dc0fb027a 0x210c15c859d0372 0x123401f84ef01b6) (w 0x1bc201fc0170e02 0x85c00c40db85a2 0x664498a9d0906 0x154c0a781ab08f9))) (q (q (w 0x13bc2ca858f0572 0x1140a380670032 0x1ebc38d849902fa 0x16e40ce883b007e) (w 0xdc25786710d1e 0x1c7428482ad0a2a 0x1c64390870101fa 0x140c06a4019802e)) (q (w 0x17c0a08064807f 0x78c0a0849c80bf 0x152207ec4150722 0x15d207fc85710f2) (w 0x13e4414859508d6 0x1600280bc8257 0x8bc2718ac50aed 0xf0c23d84090172)))))))) (q (q (q (q (q (q (w 0xb9417b840505c6 0xe1446888a70702 0x1424323841501ae 0x2e605e82ad0c72) (w 0x51205ec0e101ad 0x3bc08340e1922e 0x9a2077c713018e 0x173c12280670172)) (q (w 0x1c8438a813d01de 0x2e600b80190e02 0x914156864104fd 0x2e438b40ef8e26) (w 0x59c42f86be8173 0xb4437680690d5e 0x173c122813d04d2 0xab42dc87010e2a))) (q (q (w 0x2cc0b740b98172 0x864077807108be 0x173c12280110e26 0x190428486470e2a) (w 0x141344071855a 0x1c5412280670b9e 0x1c8409e80b900e2 0x1c72002c0170e02)) (q (w 0x1c8400c800501ce 0x1aba002c0170e32 0xb440b386ed00d2 0x38c06986f10d7e) (w 0x173c12280050e2e 0x4fa002c7010e2a 0x3fc224812b08ce 0x3ec08086cb0452)))) (q (q (q (w 0x31c07640718e02 0x6403880b98a3a 0x2432038c713000a 0x226284835d0112) (w 0x1c8403883f70251 0x64c37840718e2e 0x295c3b980010786 0x1dbc40d80fb05ca)) (q (w 0x1c4073c031001e 0x17a038c0050032 0x10dc07d844b064e 0x6438980b900bf) (w 0x2e600280170e32 0xd94013815506f1 0x6403880b90062 0x10541e84027800a))) (q (q (w 0x1c6407d84490786 0x36a038c2ad0c72 0x1c406386ed0c1a 0xab42dc80050e42) (w 0x17240004071802e 0x62407180018de2 0x1c4389800f082a 0x122c00c80050e42)) (q (w 0xfa038c027002e 0x19406986bf00be 0x16e421b87190e26 0x2b43c8403f855a) (w 0x40448a86cb0786 0x17c306800080bf 0x1c438b803f001e 0x122c15685b90c72))))) (q (q (q (q (w 0x1c043908005004e 0x13d2000c0170032 0x1e4a002c2d906aa 0x8aa00bc4f90772) (w 0x7cc43d87f70416 0x8944b688e28033 0x7cc43d813b02f6 0x9e25f8061097e)) (q (w 0x640d981ef0199 0x179c0f9887b0fae 0xbc200cc4bf0ad6 0x11a44f1403f8286) (w 0x18605585fa80bf 0x5ea032c08506b9 0xbbc23b81f513ce 0x18ac104838e80e3))) (q (q (w 0x118c01340ab855a 0x163a013c4bf002e 0x154c1e188e91336 0x84a056c53d0a82) (w 0x6440bd40b98346 0x43c05c8276819b 0x150a05cc23904e6 0x86010838f051a)) (q (w 0xbca069c75d01c1 0x34c05e40db8786 0x133401540d3867e 0x1572015c44f0982) (w 0x722002c397000a 0x83c06c804303c2 0x99a021c0110b46 0x9040a340e18842)))) (q (q (q (w 0x14742dc80b104b6 0x3b615683210822 0x6ea077c3e90969 0x9dc03a823b0462) (w 0x3fe28a85b5071e 0x9dc13a82590485 0x406020818500ea 0x11c0ef85ad0121)) (q (w 0x37c0a085d10b32 0x19c4002404781b2 0x4040a440058a12 0x2461d38601028a) (w 0x4403d85a90b85 0x3944858afe8023 0x1924194407b8922 0x6a44064101855a))) (q (q (w 0x137c2a98994820f 0x20ec21c843b023a 0x2742e8410f806e 0x2a7204ec1c1085e) (w 0x142e94107820e 0x1607085b3083a 0x9f407281d50181 0xbac56b81bf0856)) (q (w 0x115430084d5030a 0x178a095c515033a 0x158a09dc551156e 0xf8409b413f895e) (w 0x50e1448564826f 0x76204cc1f90131 0x7e4115414583f2 0x53e0fc82d68293)))))) (q (q (q (q (q (w 0x20120aac1f90bf9 0x1d4c376416983f2 0x5be0fc89ac82db 0x238a0c1c1f90331) (w 0x7e41b0418983f2 0x64e0fc82a68323 0x1bb20ccc1f90359 0x29cc376418d831a)) (q (w 0x1fe0fc807e8343 0x72029c1f900a5 0x7e419b401d83f2 0x6960fc82048347) (w 0xf72054c0a90dd9 0x7e402f41a983f2 0x6ae21386ec80bf 0xaa050c1f90141))) (q (q (w 0x2343f8402b83f2 0x1661e58058811b 0x6b626289b70b11 0x1b62036c39500d9) (w 0x66453c41b38002 0x61406541bd891a 0xe6c3578a79034e 0x13a4277848f070a)) (q (w 0x4413b40cb895e 0x29e40c284b90ba2 0x6e4107811b0232 0x19c4300819d0196) (w 0x8e428484550a2a 0x1c6438b871d0e2a 0x12340d980010e02 0x1c840d981bd06ca)))) (q (q (q (w 0xfdc04487128023 0x135438c87170e3a 0x123411387210022 0x6742ed40118366) (w 0x162578515000a 0x1c7453c818509aa 0x4438c87210e2e 0x29e40d940118366)) (q (w 0x1e4c1c280d68113 0x19240ce8499095a 0x64c24082ad0a2a 0x1c8438b8719030a) (w 0x1aba008c0110112 0x154c21f40cb9632 0x1a3c2d58a3504e2 0x120422a86010a12))) (q (q (w 0x67425781850932 0x1c6438e86090a2a 0x28bc4c540d784de 0x123438c84dd030a) (w 0x35c27c81930902 0x4428a819d0e02 0x4639080890366 0x35e36c818b0c19)) (q (w 0x9420c5c455074e 0x62c389806513a2 0x1c6436c870109aa 0x1424323871d0e2e) (w 0x18e43158455074e 0x29e40c5c011055a 0x6fe137814e837b 0x3942d286850ab5))))) (q (q (q (w 0x46c21e83ef04be 0x61c13882770856 0x8e40c284190796 0xdc38087190e2a) (w 0xab432084550c02 0x5bc19385151006 0x15bc2468199011a 0xe140d3408d8022)) (q (w 0x179c20680f70a86 0x203424c82e5095a 0x191c38c8717030a 0x120428a819d0a12) (w 0x9bc0c5808d05ce 0x9da072c011037a 0x6141ae85ed00a2 0x1c7438983f70472))) (q (w 0x191c38087190e2e 0x18ac22a86010a12 0x4ac3894187855a 0x3940c387010e32) (w 0xe5837a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644522015),(1,9039890947661952901162),(2,36574212409956377234776102),(3,1058472921126355058),(6,14161666199),(7,14698537099),(8,1117021915640709175),(10,1117021915707818015),(11,1121528814138884241),(12,9187564043225105825906),(13,1121523315909451977),(14,71032730763038616022237231),(15,129207314800774),(16,7637388944061812170774),(18,7139707791294703840158286361124887),(19,9187564043224971616371),(20,34760565182894980355907613),(21,72846451641938078321229871),(22,9731571736),(23,136905372664015),(24,129207314276466),(25,13893034119),(26,70730646931633742852776140),(27,416),(28,132505849405495),(29,11437526317883374034969),(30,9187564045975429062872),(31,9187564043225643221106),(33,2332739565541955787718727924113423),(34,6862706768207549816859),(35,262474420308425731350280232983),(36,1085496717980942542),(37,517972787932479526),(38,1053968764427460658),(39,1085496716705767610),(40,826973266125254940452681342999),(41,75264524664630714949877807),(42,8043618148895879847961),(43,113813212053594),(44,9186996512695974772758),(45,66196436765371994835509262),(46,1121528814138654798),(47,4969752433894334578095672135663663),(48,136904366047346),(49,7464753747913861870062463093432397),(50,1121458986962133071),(53,1035891143395065898),(54,100949475383917387656323089),(56,1121528813870047346),(59,2332739577028079383761593745752087),(61,61481480326429051585099423284207960074),(62,9187564042676491477199),(63,7674777888648294653999),(64,14698045515),(65,102265185861646),(66,16711041113),(68,16644522030),(69,38385900738543650610322938611429343260),(70,581901339336546373845471649839),(71,128655343083563),(72,1072090532207288853196399960086),(73,1040445877024710791),(74,819700216856043534),(75,34155733468823774910734358),(76,5829819724262903169071),(77,75264524646616315769307288),(78,747748126294438480562763456529),(79,8671010155020405497970),(80,71032915284523648157630511),(81,58830449360938),(82,131951059410991),(84,9187518994580220280878),(85,508960089508667406),(86,111834493805471296291356722),(87,1121520566324584562),(92,421969244703354975981790823339307602886662),(93,886401642377635721902182293551),(94,12987566294214372171873),(95,34760380886610822390079510),(96,5503500310),(97,11437499272096353927199),(99,43433863667738),(100,136905036759208),(101,10670506000),(102,1040430481513177223),(103,8744743091962569285654),(105,71032472508575398626582550),(106,15100747792),(107,10552596069886232608823),(109,103375185804502455439441992),(110,581901642232232708787301433458),(112,66528037576777),(114,8855495627751887945783),(115,1058466322847776799),(116,86871620378763),(117,193520556703769),(118,34458333727990773306351642),(119,53332220223571),(120,360331405596942367),(121,12618090910406958063641),(122,3691241498),(123,1585399025263312984),(124,136355549806798),(126,36574175444395790155636763),(127,2332742040212813377453618920415254),(128,8120967260),(129,10402324511),(131,492788352587072324802083729717676285968422),(132,120406859210866),(133,4888632708974676500066144635576342),(134,119857236893723),(135,465500215336639020521167863835),(136,1117013110621134879),(138,75264487532422646597861490),(139,68009715143139550554710047),(142,63779392602162),(143,119857237205085),(144,10551947467966604615705),(145,71032915311551844737204338),(146,34760565381062160053256230),(147,481935193277063238),(148,8120967248),(150,16174653495),(151,63779392675890),(152,53331616178190),(153,4169428061659701960721),(154,1531950),(155,103367622202575371939274774),(157,9187496464489939107954),(158,119859249930267),(159,4464621029224144486425),(161,1693419988129865753),(162,1053936882281431087),(163,157232243359758),(164,797231703320035375),(165,9187523502580377649304),(166,34758794277445106273533967),(167,102266796490799),(168,1121522766153654479),(170,62871780463806830141816879),(175,1585329197751697425),(176,134152364900451),(180,833263249386504239),(181,11437499269896189689875),(182,932357836364718126),(183,8670987639222432776239),(185,14905478146905801613352),(187,1121528264047124661),(188,57181517660198),(192,846743256909144089),(193,8523413684433464639535),(196,75264524642109965081051183),(198,1121523315976249390),(200,113260301246486),(201,1085496717980680239),(202,10200801303),(203,954876934013198478),(204,8670987648569691291695),(205,1121525514395394162),(206,3449191),(208,129207784284206),(209,8560329705972183736367),(210,1080943080708104206),(212,71335294236808805857968175),(213,1085496718316085294),(214,9187528014428624224440),(217,16644522142),(218,127006882013353),(219,571990866813037042330451271711),(221,32340684347767820887670790),(223,102265185034287),(226,16174768301),(227,62871780058454819286016022),(231,136354475475033),(232,8892123343589384847416),(233,1058470170803527819),(237,12215058455),(238,224306882355276),(243,1117025214511390872),(244,98967926169768),(245,93698613920561147794612262),(248,113813010128911),(249,1121528813870252205),(250,16711524466),(251,100066162573335),(259,8892389116448660373618),(262,56630755057686),(263,517946396431958042),(264,4243210557447610237006),(266,111833681932502646108471351),(272,1121528814138679501),(278,10589363421503984173078),(282,1747449987975569480),(286,15772434605),(290,50031738740750),(291,129207314800667),(292,132506923524303),(294,100617327632498),(295,102816350888050),(297,129207314800823),(302,35364179619045444489150503),(304,1121523864255914168),(306,1058472916629209118),(313,11437499272096421175318),(328,1121523865665069209),(330,1121530463137374361),(335,16711647346),(342,428),(365,220457719136328),(375,9187564043223428407410),(382,9187564043223495475352),(383,126458401448070),(388,113813212414094),(394,8855364996965891448886),(395,7600878300365559554063),(398,1117027412326547608),(399,136905372819570),(401,36574249231378680520106013),(402,13872496542763753201761),(404,193522167455836),(405,120410818887794),(408,75264487762128769931346074),(412,136903291977842),(414,131957100552306),(418,132504574460085),(422,1053968764359983142),(423,8707921672960638025775),(425,4169428074854378496017),(430,62128917250127),(433,8486430115495793778730),(437,12685107368),(439,311),(442,124259378307186),(445,1067469673812541582),(446,13651108587333000847410),(454,1121528814205788361),(455,2080555022),(465,1504317188130594886),(466,3691241486),(467,3547423),(473,136901278630002),(474,436899195593678877),(475,3579064711049407315982),(478,1121515066619011186),(486,424),(487,1540294299177181203),(488,1540287703315791951),(491,1058470170803470504),(493,120410684416114),(507,131955220553809),(508,1121523865665241272),(509,371),(514,188022394601542),(515,188022394601494),(516,134154512908402),(517,136903694557298),(520,481918149437284378),(524,15385102521462652592154),(530,1121515066552057970),(532,1288142753326555167),(534,8634112154473641828406),(546,1058466323519627468),(550,120410079911963),(551,129208120270962),(554,432),(555,9187564043226247192749),(557,3431499767861029175324),(559,1585333595798102089),(560,842271545871089778),(561,15705333875),(568,43433863667734),(569,1499182),(571,16712114290),(577,517973337956999210),(582,15436898419),(583,1657386792527921232),(586,5906251798),(602,6510313560),(606,891425031574052344718489354278),(612,1657439569421631536),(613,30790016974870),(617,66524144877593),(621,1121511768218574962),(630,9187564043226247241842),(635,1058473471284658290),(644,413),(645,66528238829624),(646,74962256307208068395270259),(648,931039717331005828323848421448),(650,420),(652,124259109585010),(653,1288079525166702606),(654,2080587798),(657,9187564036628237844594),(658,1099002568523808882),(660,129207314784371),(664,25840603807761),(668,1017933926604693618),(673,6510280784),(674,1121520564580032626),(676,986400482003206258),(677,930967483754975380807849967688),(680,136904365719666),(687,136905036890226),(688,124256962101362),(694,136903225057464),(696,1121511768487010418),(700,124257364779122),(701,1085487371528036553),(702,481918149437308975),(703,1121520564311597170),(704,1121525515335155826),(705,120410416455795),(710,120409073803378),(712,26391433527334),(720,53332421107737),(727,224851335921670),(728,157233854013454),(730,3449143),(731,1099007517198532722),(732,3514655),(733,3547451),(735,66527433523256),(740,1017933924591100018),(743,50031738740758),(744,463901001343385614),(746,1121525511442636914),(748,216059672625224),(753,136904365981810),(755,136904768684146),(756,1121528812595118194),(758,1585329197751697487),(759,3547439),(761,91277847339953085911261201),(763,136903694680245),(765,16711876722),(767,1053966021890269298),(768,3547447),(770,108207494967663784778072111),(771,4243233054552609906714),(773,13872496542762679066649),(774,157233854013466),(775,3187015),(781,224306009833544),(788,3481935),(789,3514703),(796,3514711),(804,3514721),(805,1396146674501828639),(810,3481959),(815,136904298930380),(825,15772237997),(838,1085494517682217105),(843,1842129479837794314),(850,1585329197751664719),(853,8486322008206566809616),(856,927828394320977935),(857,15436726343),(861,1504258905759932430),(864,12322934001327489499150),(922,129207314407563),(926,8671010166567827783815),(928,12322934001327489499206),(929,119311240405195),(934,11142342353119804121105),(936,1058459725644046478),(951,129207314800794),(955,977397681265098894),(961,11142315338119512449038),(963,1013423728900579470),(964,15100796944),(969,132506923630800),(973,132506923581642),(979,120410416455834),(980,3481903),(983,128658296430691),(987,120407194820742),(990,136351656902713),(991,2066283061724846440470),(998,1117015865104736310),(1012,1288079524898267165),(1018,13208413754460270542886),(1021,132505715417264),(1025,3449203),(1029,1918659564040838266886),(1030,13208332681418425950255),(1040,132506923581610),(1049,1933493),(1052,1998957),(1053,3416427),(1056,1121528812863414441),(1061,132506252411087),(1070,136905573990569),(1075,127007620407462),(1077,1999021),(1084,132506923376816),(1085,1121528813870252208),(1089,129207784661197),(1090,129207784562893),(1094,13577312604388730871887),(1096,1085494518957400233),(1097,13577348635934797389872),(1120,1121523315976364201),(1136,1121528814205984976),(1139,8634058125577939419334),(1140,134156526633164),(1145,3099408830539973672970),(1150,14697521179),(1154,9187564036078280761520),(1161,1121528264315732168),(1162,14698561563),(1167,16175161525),(1181,1085496717980950733),(1182,66526963761232),(1186,127008761258150),(1193,252231819058208794),(1195,8855473083357954695207),(1202,1121523315976560841),(1204,136903761952921),(1206,136904768413877),(1209,16711639221),(1215,15100747806),(1217,16175161532),(1224,16376488141),(1245,136905037021384),(1250,1396146674501730335),(1255,1121528812326559913),(1259,113808983597127),(1263,132507057422504),(1264,1121523315305160857),(1267,1121530463137489065),(1269,1819518574713471015),(1272,16711647413),(1274,16712081633),(1276,1121528812930728141),(1283,1824007878944710662),(1287,119861331779730),(1289,16376045725),(1294,13355929156954645700650),(1306,11437499272096421175334),(1314,1040450824827379878),(1319,1121528814205796553),(1328,1751930493697449994),(1329,113260301246479),(1332,1121530463808970936),(1333,10671562780),(1339,132506923630768),(1340,1302574),(1352,16711876789),(1353,134156593750204),(1354,136903694581928),(1358,13355929156955920621615),(1360,113263121064075),(1365,16175161461),(1367,1121531013564604623),(1369,136905305702613),(1370,1823983689688825871),(1379,1121528813870391501),(1381,4243016880121228550173),(1388,1121528813870096557),(1391,1288061931101593614),(1392,136903694655641),(1394,1058470171474780360),(1402,1121528813870317752),(1418,508960090313973785),(1419,15100796952),(1425,15100780560),(1426,1504317179809054790),(1429,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11541d38a7901ad 0x192c4bf81da81af 0x4ae11c826f04e6 0x183406088fd0279) (w 0x61e22a83a701c6 0xf0c23f83a3088d 0x8340608715081a 0x57435f81db01e6)) (q (w 0x1acc09581870db2 0x9bc38087190e26 0x18ac22a860101ca 0x35e06b82ad0c72) (w 0x11dc4c8865f0bf5 0x39400880d701e7 0x76a095c1bf01af 0x61413b835301aa))) (q (q (w 0x9bc38c871d0e26 0x1c0411c84550c02 0x35c072812b011a 0x23600880e501e6) (w 0x173c28e82470e29 0x35e123860c81ab 0x3961b2888500b9 0x44027c04f00b9)) (q (w 0x13a095c365011a 0x15a4549404f86ca 0xa8459581e90572 0x20844dd81b910f2) (w 0x293a0c3c93b09f2 0x1e6c4dd8327164a 0x1220c5c93b09f2 0x29e436c4187830e)))) (q (q (q (w 0xbac0c58048834f 0x4ac04687090e06 0x44156862b091a 0x62c11c81868317) (w 0x4ac00884550b76 0x12340c9808d091a 0x234008831f011a 0x1c5420a82108023)) (q (w 0x69a046c7210e2e 0x2c5a095c011002a 0x2f4046418789a6 0x1c8420a80f906ba) (w 0x40205ec71d0e2e 0x191c05e418b823e 0x2f600884910a12 0x1b640c3c1870e41))) (q (q (w 0x1c0411c8011002a 0x2aac29e40bd817a 0x145440181930902 0x2f409587010472) (w 0x183c06d85b6817b 0x142c11a86390aa6 0x1c5415680e1096a 0x113c24883650332)) (q (w 0x64c38e80f9082a 0x2f40958717089e 0x55c0c540db8022 0x994095844f0332) (w 0x1ef400880bd002a 0x1c5c06d80f904de 0x44095844f0326 0x37200ac721017a))))) (q (q (q (q (w 0x4ac00a80070142 0x5605e826f0022 0x1c045658a130d95 0x1afa050c0150ad2) (w 0x22144b4844500aa 0x17dc206835d0e26 0x6840bd80a10502 0x1560088015031a)) (q (w 0x15041e1891512a5 0x1204380823907f6 0x1efc02182448143 0x13540508715027a) (w 0x1c4a021c7010472 0x286206844506ba 0x14f42a985290b12 0x1c0411c801507f6))) (q (q (w 0x38c02c40bd8902 0x10c14080bd0e2a 0x1b6438e823900aa 0x9bc00a814f0e02) (w 0x1564b48ae08087 0x162a05ec5011375 0x1c5a06dc969035a 0x6ac06440438086)) (q (w 0x53c021812d09f2 0x10e008801504de 0x1cc22d810511e5 0x103c0318051029a) (w 0x17b43a086c10826 0x1c4c1fb832706ba 0x191c21b819902de 0xab431585090ce2)))) (q (q (q (w 0x14600887010e3a 0x2a44075844507ed 0x2f40bd80550d7e 0x2842c2885d098a) (w 0x144240853d0aa6 0x191c40185290e6a 0x1c7411c85090a2a 0x540088a790e02)) (q (w 0x46c03d40518086 0x200c20c80590232 0x1c5411c8515006e 0x5400884d50e02) (w 0x12940d7826080ab 0x15202cc4c7094e 0x6a2028c71700a2 0x6d43a189831542))) (q (q (w 0x159c5578af50ada 0x5c2c781690292 0x4b427c8a770f26 0x10c53c8051097e) (w 0x85200bc011002a 0x2a52021c5151006 0x5ea028c65f00b2 0x13fc1a78833031a)) (q (w 0x197a028c23d00a2 0x156548883309fe 0x6bc2b3886705c5 0x197c1fc885d08fe) (w 0x1540bd8529098e 0x16600a8011002e 0xa040be836f03d5 0x52c2c5886702ba)))))) (q (q (q (q (q (w 0xb8c32f84c508fe 0x21ac33985670676 0x5400b805902ea 0x5ea02cc26f0022) (w 0x154c021405580aa 0x120432f885d0087 0x5402c801700a2 0x10c2c740638022)) (q (w 0x120402c806309fe 0x54008801700a2 0x15600b801500aa 0x154240804310d5) (w 0x5400b805100b2 0x11342a040178022 0x14544018239041e 0x2784149817a8087))) (q (q (w 0x52028c96915ea 0x5c13780110b02 0x2bc00e82e28023 0x11407a40098012) (w 0x56008871b0f5e 0x200c05680110f5d 0x1c0411c80110a2a 0x1c541be871a802f)) (q (w 0x4428a88030e32 0x5e3808239002e 0x183408980130171 0x69c06180e30b62) (w 0x135c0218714803b 0x1d04093832709b2 0x19c41868305111a 0x1c74156862b0a12)))) (q (q (q (w 0x5c248801c8087 0x115430083a70e02 0x1562c18912803b 0x166137814f0039) (w 0x4e404680870115 0x24f407b821106aa 0x12441b284150202 0x1c8407085090c8e)) (q (w 0x5c07c871d0e2e 0x1c6c2be860700b2 0x7438082390022 0x57c20b80ca80c7) (w 0xcc438a810f096a 0x1424323846312ca 0x1ce07d871b0e3a 0x4e422d84f11439))) (q (q (w 0x17b402183eb021e 0x1cc38983f70d4a 0x191c00b871700c6 0x16401b883b0a12) (w 0xae430381c10e3a 0x8e4008871b0afa 0x61a021c01d0e02 0xcc408640638472)) (q (w 0x1ce07d896502b2 0x2c8a001c0030b25 0xc38a810d00da 0x10c03180730e26) (w 0x704303857d0572 0x5c231871d0e36 0x4400e82ad0c56 0xe380823900b2))))) (q (q (q (q (w 0x154409d826313e1 0x76001826f002f 0x152a021c3250e2d 0x137c202851307d2) (w 0xdfc1c0832705ca 0x3dc1c28397010e 0x105409480f90652 0x1c5c39081c101c2)) (q (w 0x6cc38080030e36 0x1a3c15686490c72 0x22401b883b0a12 0x5b202cc71d0022) (w 0x18e474858f06b6 0x17ca036c35b06f5 0x21407b4073843a 0x18c032871280f7))) (q (q (w 0x11dc284864700f6 0x16400880030e2e 0x20e454e40638e3a 0x20ec24084770e36) (w 0x740018701006e 0x440318059003b 0x163c067871480b3 0x103432f80e30b9e)) (q (w 0x11dc53c85fb0db2 0x16400187010112 0xce41e1849480c7 0x2160df806280cb) (w 0x163c474815300d9 0xcf404281430aa6 0x1e22001c0110006 0x1afc001871300e6)))) (q (q (q (w 0x1c7438d872102ba 0x4404280630e02 0x115434785ef00b2 0x44031801d0a12) (w 0x40409c8a6a8007 0x181c00086d90e42 0x22438082390afa 0x129a00ec0110e36)) (q (w 0x6142df8719095a 0x1afc51a842302fa 0x9bc231801d0f7a 0x115430087210e02) (w 0x1b6200ec0110112 0x1aba02cc00102ae 0x2a031c09d02b6 0x3c3db806d8212))) (q (q (w 0x5c42ac40738126 0x1a1c32e84bb0a22 0x117c16d85d90a96 0x18c38c80730e26) (w 0xe141aa811f08b2 0x1b2c20a81290652 0x1c84380850f00b2 0xab432480010db2)) (q (w 0x11542f785090d1e 0x44001871b0112 0x16ba00ec717003a 0x186c11b80410026) (w 0x15f420887830402 0x85c1aa830b07de 0x74449e84b50572 0x108c30585bf0302))))))) (q (q (q (q (q (q (w 0x1c5c00e87bd0d7e 0x1c040e0872104de 0x11542f785090d1e 0x44001871b0112) (w 0x56401486ca8027 0x7622a8601146a 0x740ed841b026d 0x4c0ae87bd0d7e)) (q (w 0x1b6404482ad0c72 0x9bc380871b0e42 0x582000c0010022 0x13bc2be8a9d045e) (w 0x4e2c9858f0572 0x14140d780db05f9 0x129c02981890346 0x540d3401d897e))) (q (q (w 0x9bc2458017002b 0x29a2014c0010022 0x5f42b48a350502 0x118c0c684a702f6) (w 0x62020c4bf025a 0x1c5c2a183850152 0x12fc2f3840d0a1e 0x180400880290082)) (q (w 0x4001870108aa 0x7040c281068033 0x67438d87190f5e 0xa628a80371076) (w 0x5c00c87010022 0x4008826f0916 0x20ec009871a8083 0x742318477006e)))) (q (q (q (w 0x9bc38080190082 0x4e00080030022 0x1c0400880290029 0x44137848b002e) (w 0x14404d40118002 0x4425f8ac70cbe 0xc096826f0026 0xe37880018002)) (q (w 0x259402a401188e6 0x1b640ca80d48027 0x5e0a8847e802b 0x6ca00cc22100b9) (w 0x4200ec00305a6 0x1dc28e4029829e 0x1b6409e87170e2a 0x12340cc84d506ca))) (q (q (w 0x5201bc7010022 0x1d442ea842512d2 0x1ec1da80670d96 0x16e432487150a36) (w 0x1c0401b82ad01ce 0x1b6400e802902ee 0x6dc38a40158e2e 0xa438086d90e2e)) (q (w 0xa4019801f006f 0xd0c0054041802a 0x25942bf800907ae 0x54020844f1182) (w 0x7401480330022 0x221432f80168013 0x56246801d0012 0x5400e80f30011))))) (q (q (q (q (w 0x1b6408b8714802b 0xcc00f80178052 0xa2020c0090052 0x104003405184a6) (w 0x26004801500a2 0x51c3578067032d 0x17bc022874d1566 0x28c2dc8455064e)) (q (w 0x1c6c04787af055a 0x1c7400880090db2 0x17240054015803a 0x1062458033001e) (w 0x1c0438d813d01d9 0x104022c0110002 0x1b6400a80090052 0x118c00980368083))) (q (q (w 0x4e00e80090082 0x11407d800f00d9 0xcc000801301da 0x2438d87010052) (w 0x283c2fd40138022 0x9341ed8338806f 0x106019800f0016 0x11dc4f384db0765)) (q (w 0x4e00986d8808b 0x5400d8055002d 0x4e0098009003a 0x11dc19e848b0a49) (w 0x3140fa8114802b 0x54022800d006e 0xa400e80130082 0x123407280098012)))) (q (q (q (w 0x204005400d803a 0x4438d808f00d6 0x340148033001e 0xc9c0f881468027) (w 0x1c5c035813d0a86 0xab42dc871b011e 0x27e401a40158022 0xbc2068543070a)) (q (w 0x5200bc01d0012 0x24017840d001a 0x62009c013003a 0x2abc2cb401586ca) (w 0x5ec28381f315b2 0x25b400a84631182 0x740098019897e 0x22009c0090052))) (q (q (w 0x17a200dc01d009e 0x15ec00d848b06ea 0x74014802f0082 0xd6009801b8012) (w 0x2401a80710051 0x6a009c013003a 0x160c4dd400d801a 0x120c2778017071a)) (q (w 0x1b8436f801d0012 0x4400686e30382 0x3600d80130dae 0x74006801900e1) (w 0x522006c0090052 0x6403e4013814e 0xc240538154802f 0xbc482865f05fe)))))) (q (q (q (q (q (w 0x2400680170752 0x4400e80290066 0x2400e80290032 0x17a00cc01b002f) (w 0x63c4f3809901d2 0x5ec0538891051e 0xa4432f835b06f6 0x238443d84ed05de)) (q (w 0x6425f8457007e 0x440148033002e 0x2400683a9003a 0x3616980028013) (w 0x2ac36c40098012 0x11cc0048a630e26 0xb4c001871d0e2e 0x1c4a00bc0010de2))) (q (q (w 0x2400886b1034a 0x1b2a00bc01702ca 0x1c0436c8a6315be 0xab42dc80170012) (w 0x5e00182d30022 0x77430d80ef07a1 0x44c35d86970716 0x4c41d386290c72)) (q (w 0x11541e682ad018e 0x1c4c38b8a630e32 0x20a00cc0090e02 0x640b1800914c6) (w 0x2421440198022 0x4400c82ad0b72 0x100c07840198db2 0x1c4c1c981910a86)))) (q (q (q (w 0x5c01386af0012 0x6400880090e2e 0x1c437840098366 0x6cc00b80010012) (w 0x277c01e40018032 0x25b4563865f1082 0x5c0008003097e 0x3436c81b30032)) (q (w 0x1c82001c29b0003 0x2004c71d1126 0x1184000400d857e 0x5e15880008023) (w 0x200cc2b70001 0xb2c000401b8586 0x9e09a8000803b 0x2014c2cf0001))) (q (q (w 0xaa40004033856a 0xf61558000806b 0x201fc24f0001 0x25cc00040418582) (w 0x13e29c8000808b 0x2028c5450001 0x15e400040538ae2 0x1662c6800080ab)) (q (w 0x202ec1d30001 0x714000405f86d6 0x11e00180468003 0x1502001c0030121) (w 0x36405880b3085a 0x154400b829e80c7 0x9c3b78362802f 0x25436c406b8372))))) (q (q (q (q (w 0xb2036ca630d66 0x1c5436583230242 0x6c36c87210de2 0x6e01382ad0b72) (w 0xb941c184e50b29 0x6142e887f500ce 0x1c6439086f106c6 0x6c1e686550372)) (q (w 0xb638e802700d6 0x1040a2800f06c5 0x7b4286400f8372 0x3e00780418b2a) (w 0xb4007801b0081 0x1d3436c400f804e 0x16443d489570d56 0x3c01380a5079a))) (q (q (w 0x11c0a3400f8372 0x126c4eb848e8037 0x1744257818500ce 0x19c438c87210de2) (w 0x1c741e686550a12 0xb61b184e909de 0x2200dc01b071d 0x6c0fd84e909de)) (q (w 0x1b6426a87190de2 0x142433882ad0b72 0x3c013848d005a 0x1bc405d871a8013) (w 0xf3432a87190e42 0x2601380090e3a 0x1afc29b81670085 0xec13b86af02f2)))) (q (q (q (w 0x38c0998185095e 0x1a3c36c87190e42 0x9c28a85b50a12 0x1c5c2d0828a801f) (w 0x67c0b286030462 0x5ec3658a0704ee 0x1fa430680e3138a 0x1d43b78715047a)) (q (w 0x123426a801b14c6 0xab42dc80090ade 0x61436c85150b6a 0x2601386f10e32) (w 0x12cc09280e301fd 0x2438d8605069a 0x1bc409981850d5e 0xf3432a86d90e32))) (q (q (w 0x1652004c71d004e 0x123441084f9007a 0x155c026401b8012 0x18c06f81bb0462) (w 0x12dc025812501fe 0x1bc438d8605030a 0x195436c87190e42 0xb628a8803079a)) (q (w 0x12200dc0270036 0xee072882100d6 0x70c25e8a610cb5 0x5ec092819f01fe) (w 0x1ebc0c2812d101a 0x1b6438c86f10e36 0xec1e686550a1e 0x1234013801b0ade)))))))) (q (q (q (q (q (q (w 0x3c38e40098012 0x1c72007c009008a 0x6e0bf85910436 0xb2007c00f0de1) (w 0x22016c00d13e2 0x5aa007c00f123e 0xb4004403b81b2 0x1b640818027001e)) (q (w 0x67c02f40098de2 0x8bc0dc80ff0032 0x3e22a860104ee 0x3c00d81730401) (w 0x9dc13a8ab504b2 0x11542f786010076 0x19c426481c6801f 0x15c06d40198a12))) (q (q (w 0x27ac35f8721025e 0x132c1408283050a 0x1bc55a880b0462 0x5fc0a080fb00ea) (w 0xc1412e401b804e 0x132c203811d07da 0x6c05a80b7079e 0x7fc00c84f309e2)) (q (w 0xab431c800f03fa 0x1c740a080fb004e 0x1c4a007c00901ea 0x3c38d401980f2) (w 0xd12007c0270032 0x5ec1c0800d05ea 0x19c357868d075a 0x64013812d00d2)))) (q (q (q (w 0xe940048027001e 0x7a006c6f10db2 0x11c4389400f8e7a 0x6636c802701c6) (w 0x30438b82e50f0d 0x1abc38a83cb017e 0xe3c0338069001e 0x38c1b28491004e)) (q (w 0x6436c8009001a 0x3623880268013 0x172004c0090de1 0x74004400f8686) (w 0x13c09140098052 0x1e004844f000e 0x115200cc191004d 0x7e068801b8006))) (q (q (w 0x1bc436c80d10019 0xa400e86bf0e26 0x1c5c20b8542801b 0x24079402d8d7e) (w 0xf601a829e8077 0x8b406b40418672 0x2c5420b87150062 0x1afc378871d0e2e)) (q (w 0x3400e81f70db2 0x3340c140318012 0x8f457282f5128a 0x9c22785610a32) (w 0x27a021c009003a 0x8f4008817b05f6 0x113c0218055001e 0x61409f400f8012))))) (q (q (q (q (w 0x1bc438e87190e42 0xc401d80118d7e 0x34007801d004e 0x1c5c2d087148063) (w 0x79c42586d90d7e 0x340188249002a 0x1bc400f8718802b 0x7401386d90d7e)) (q (w 0xf4032401f8012 0x740fb85fb081a 0x8438b40318012 0xee00e86d90de2) (w 0x7401881f7039e 0x8c005403d801a 0x239c03f838100b2 0x10d416e82f5148a))) (q (q (w 0xf42ff833d08fe 0x3400480270062 0x1e9c474400b802a 0xfc01b80170047) (w 0x122c23b85510bc6 0x24006800b002a 0x74013800b0022 0x5ec1c289ce8017)) (q (w 0x27d40858053005a 0x340fa847714d2 0x102008c40d0012 0x442bd843307e2) (w 0x7dc01789f50db2 0x340058009003a 0x740fb803a8023 0xb600881cf001a)))) (q (q (q (w 0xb8c2a480330655 0x6d4009402f8012 0xb7c17a87fb0eee 0x164c01a84088027) (w 0x4c21a831d07e2 0xb42ff847f0002 0x5400480270022 0xa400f800b001a)) (q (w 0x11c400187248003 0xe013800908aa 0x9a005c1310049 0x1602006c0090036) (w 0xeda008c009003a 0xc5c379831501fa 0x1bdc37f87cd0dfa 0x13dc172801901c6))) (q (q (w 0xbc4a2817b0362 0x3c11e888300aa 0x242278265004e 0x24ec01582e28027) (w 0x24227804f004e 0x4600e80110026 0x109402f85010abd 0x400483bd0816)) (q (w 0x4e00080090336 0x1c4c03683c300b5 0x1b6438b802714c6 0x1c8200ac0110e3a) (w 0x1bc438b80e301a6 0x5600980150db2 0x1b6400880e30005 0x7400a82490de2)))))) (q (q (q (q (w 0x1c64071800c8023 0x105404b400d8de2 0x994013871301c6 0x1c8400786f10012) (w 0x5600987170e3a 0x1c8438c81850009 0x135400486f10e2e 0x1c740098015004e)) (q (w 0x3c1034005803a 0x14008800d0012 0x1a002c01d0db2 0x1b64002800d001e) (w 0xa541d94005803a 0x4004804508ee 0x10942188522800f 0x14400080390bc6))) (q (q (w 0x11dc011400d8012 0x5c07180030012 0x34003848b0012 0x1bc400280070916) (w 0x122c00480608007 0x1b640028003000e 0x1c4c00581908007 0x84284864714c6)) (q (w 0x38c20a81110e2a 0xc01387170e42 0xe00e86d90de2 0x1bc435780e30a61) (w 0xc0008167004e 0x14801d0db2 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h32 h55 h59 h61 h80 h95 h96 h97 h107 h110 h114 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1151 u31 31) u55 55),(R u43 Z2174 43),Z3579⟩,⟨Z331,Z1394,Z2488,Z3840⟩,⟨Z621,Z1799,(R u126 Z2788 126),(R (R Z4050 u32 32) u96 96)⟩,⟨Z924,(R (R Z2009 u111 111) u119 119),Z3113,Z924⟩⟩,⟨⟨(R u65 Z125 65),Z1212,Z2240,Z3670⟩,⟨(R Z378 u16 16),(R (R Z1469 u31 31) u61 61),Z2624,Z3883⟩,⟨Z648,(R u98 Z1840 98),(R Z2884 u55 55),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u18 Z971 18),Z2041,(R u63 Z3270 63),(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1259 u17 17),(R Z2300 u61 61),Z3739⟩,⟨(R u65 Z449 65),(R u126 Z1535 126),Z2679,Z3931⟩,⟨Z735,Z1893,(R (R Z2938 u59 59) u61 61),Z735⟩,⟨Z1038,Z2063,Z3380,Z1038⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1316 82),(R u63 (R u43 Z2388 43) 63),Z3805⟩,⟨(R u43 Z530 43),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3975⟩,⟨(R u80 Z814 80),(R u98 Z1950 98),Z2995,(R u80 Z814 80)⟩,⟨(R u18 Z1081 18),(R (R Z2114 u97 97) u107 107),Z3505,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1158,(R (R u43 Z2195 43) u59 59),Z3594⟩,⟨Z336,Z1404,Z2525,Z3848⟩,⟨Z626,(R u34 Z1810 34),Z2795,Z4059⟩,⟨(R Z940 u17 17),Z2014,(R (R Z3120 u123 123) u128 128),(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),Z1227,Z2265,Z3684⟩,⟨(R u80 Z399 80),(R u95 Z1474 95),(R (R Z2645 u119 119) u123 123),Z3897⟩,⟨Z657,Z1854,Z2904,Z4110⟩,⟨(R u18 Z983 18),Z2045,Z3319,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1271,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3762⟩,⟨(R Z509 u66 66),(R Z1547 u96 96),Z2690,Z3945⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125),(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1046 u17 17),Z2074,Z3445,(R Z1046 u17 17)⟩⟩,⟨⟨Z308,(R u82 Z1325 82),(R u63 Z2396 63),Z3810⟩,⟨(R Z560 u107 107),(R u43 Z1754 43),(R (R Z2748 u119 119) u125 125),Z3979⟩,⟨(R (R u80 Z824 80) u96 96),Z1965,(R u126 Z3004 126),(R (R u80 Z824 80) u96 96)⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3539,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u95 Z1166 95),(R u43 Z2227 43),Z3632⟩,⟨Z343,Z1430,Z2594,Z3860⟩,⟨Z631,(R u98 Z1826 98),Z2870,Z4063⟩,⟨Z953,Z2019,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z953⟩⟩,⟨⟨(R Z165 u2 2),Z1239,Z2269,Z3716⟩,⟨(R u1 Z420 1),Z1479,Z2653,Z3906⟩,⟨Z664,Z1872,(R (R Z2909 u119 119) u128 128),Z4128⟩,⟨(R u82 Z1000 82),Z2052,Z3328,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1282 u81 81),Z2330,Z3786⟩,⟨Z518,(R u127 (R u95 Z1597 95) 127),(R Z2697 u114 114),Z3958⟩,⟨(R u95 (R u80 Z756 80) 95),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),(R u95 (R u80 Z756 80) 95)⟩,⟨Z1065,Z2083,Z3464,Z1065⟩⟩,⟨⟨Z315,(R (R Z1363 u31 31) u59 59),(R u63 Z2402 63),Z3826⟩,⟨Z574,(R u43 Z1766 43),Z2756,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u18 Z891 18),(R Z1984 u55 55),Z3083,(R u18 Z891 18)⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),Z3547,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1186,(R u43 Z2232 43),Z3639⟩,⟨Z347,(R Z1442 u96 96),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨Z637,(R u98 Z1836 98),(R Z2880 u55 55),(R (R Z4073 u32 32) u96 96)⟩,⟨(R Z964 u81 81),Z2028,(R (R u126 (R Z3229 u110 110) 126) u128 128),(R Z964 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),Z1248,Z2283,Z3722⟩,⟨(R u65 Z440 65),Z1500,Z2665,Z3914⟩,⟨Z681,Z1881,Z2932,Z4153⟩,⟨Z1023,Z2056,Z3337,Z1023⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1290 18),Z2342,Z3792⟩,⟨Z524,(R u34 Z1719 34),Z2710,(R (R Z3966 u32 32) u96 96)⟩,⟨(R u80 Z807 80),(R u98 Z1932 98),(R (R Z2990 u50 50) u62 62),(R u80 Z807 80)⟩,⟨(R Z1072 u81 81),Z2100,Z3489,(R Z1072 u81 81)⟩⟩,⟨⟨Z320,(R u95 Z1368 95),(R Z2459 u16 16),Z3832⟩,⟨Z615,Z1782,(R u126 Z2781 126),Z4044⟩,⟨(R u82 Z910 82),Z1997,(R Z3094 u59 59),(R u82 Z910 82)⟩,⟨Z1129,(R u98 Z2158 98),Z3572,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1153 u31 31) u55 55),(R u43 Z2179 43),Z3586⟩,⟨Z332,Z1397,Z2499,Z3841⟩,⟨Z622,(R u34 Z1800 34),Z2789,Z4053⟩,⟨Z934,(R (R Z2010 u111 111) u119 119),Z3117,Z934⟩⟩,⟨⟨(R u65 Z126 65),Z1215,Z2242,Z3680⟩,⟨(R u80 Z384 80),(R (R Z1470 u31 31) u61 61),Z2636,Z3884⟩,⟨Z651,(R u98 Z1841 98),Z2897,Z4104⟩,⟨(R u18 Z972 18),Z2042,(R u63 Z3272 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1260 u17 17),(R Z2302 u61 61),Z3745⟩,⟨(R u65 Z450 65),(R u126 Z1536 126),Z2680,Z3936⟩,⟨(R Z746 u16 16),Z1894,Z2946,(R Z746 u16 16)⟩,⟨Z1039,Z2064,Z3384,Z1039⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1319 82),(R u63 Z2390 63),Z3806⟩,⟨(R u43 Z531 43),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2732,Z3976⟩,⟨(R u80 Z816 80),(R Z1955 u110 110),(R u126 Z2997 126),(R u80 Z816 80)⟩,⟨(R u18 Z1083 18),(R (R Z2116 u97 97) u107 107),Z3524,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u95 Z1160 95),(R (R u43 Z2196 43) u59 59),Z3596⟩,⟨Z340,(R Z1420 u32 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3849⟩,⟨Z627,(R u34 Z1811 34),(R u126 Z2799 126),Z4060⟩,⟨(R Z941 u17 17),Z2016,(R (R Z3122 u123 123) u128 128),(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1229 u96 96),Z2266,Z3686⟩,⟨Z402,(R u95 Z1475 95),(R (R Z2646 u119 119) u123 123),Z3901⟩,⟨Z659,Z1855,(R (R Z2906 u119 119) u128 128),Z4111⟩,⟨(R u18 Z985 18),Z2046,Z3321,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1274,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3763⟩,⟨Z512,(R u127 (R u95 Z1592 95) 127),Z2691,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u80 Z751 80),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),(R u80 Z751 80)⟩,⟨(R Z1048 u17 17),(R u43 Z2076 43),Z3460,(R Z1048 u17 17)⟩⟩,⟨⟨Z309,(R u82 Z1329 82),(R u63 Z2398 63),Z3813⟩,⟨(R Z561 u107 107),(R u43 Z1763 43),(R (R Z2750 u119 119) u125 125),Z4017⟩,⟨(R (R u80 Z827 80) u96 96),(R Z1979 u55 55),(R u126 Z3010 126),(R (R u80 Z827 80) u96 96)⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),Z3540,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u95 Z1172 95),(R u43 Z2228 43),Z3633⟩,⟨Z344,Z1436,Z2598,Z3861⟩,⟨Z632,(R u98 Z1827 98),Z2871,(R (R Z4067 u32 32) u96 96)⟩,⟨Z961,Z2020,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z961⟩⟩,⟨⟨Z172,Z1242,(R Z2271 u107 107),Z3718⟩,⟨(R u1 Z421 1),(R u95 Z1484 95),Z2654,Z3908⟩,⟨Z665,(R Z1875 u33 33),(R (R Z2910 u119 119) u128 128),Z4129⟩,⟨(R u82 Z1007 82),Z2053,Z3331,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1283 u81 81),Z2331,Z3787⟩,⟨(R u43 Z519 43),(R u127 (R u95 Z1598 95) 127),(R Z2699 u114 114),Z3963⟩,⟨(R u95 (R u80 Z758 80) 95),(R u34 Z1911 34),Z2965,(R u95 (R u80 Z758 80) 95)⟩,⟨Z1069,(R Z2089 u33 33),Z3465,Z1069⟩⟩,⟨⟨Z316,(R (R Z1364 u31 31) u59 59),Z2435,Z3829⟩,⟨Z575,(R Z1769 u33 33),Z2757,Z4038⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1985,Z3088,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3553,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1189,(R u43 Z2233 43),Z3641⟩,⟨Z349,Z1447,(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨Z638,(R u98 Z1837 98),(R Z2881 u55 55),(R (R Z4074 u32 32) u96 96)⟩,⟨(R Z966 u81 81),Z2031,(R u63 Z3235 63),(R Z966 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),Z1251,Z2285,Z3724⟩,⟨(R u65 Z441 65),Z1506,(R Z2670 u50 50),Z3919⟩,⟨(R u80 Z700 80),Z1886,(R (R Z2933 u59 59) u61 61),Z4154⟩,⟨Z1027,Z2057,Z3339,Z1027⟩⟩,⟨⟨Z249,(R u18 Z1293 18),(R Z2354 u62 62),Z3793⟩,⟨(R u43 Z525 43),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2721 u55 55) u61 61),Z3969⟩,⟨(R u80 Z808 80),(R u98 Z1937 98),(R (R Z2991 u50 50) u62 62),(R u80 Z808 80)⟩,⟨(R Z1074 u81 81),Z2109,Z3495,(R Z1074 u81 81)⟩⟩,⟨⟨Z322,(R u95 Z1372 95),(R Z2460 u16 16),Z3835⟩,⟨Z618,Z1791,Z2782,Z4045⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2005 u111 111) u119 119),(R Z3096 u59 59),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1132,(R u98 Z2163 98),Z3574,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1154 u31 31) u55 55),(R (R u43 Z2191 43) u59 59),Z3591⟩,⟨Z333,Z1398,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3842⟩,⟨Z624,(R u34 Z1801 34),(R u126 Z2793 126),Z4055⟩,⟨Z935,Z2011,(R (R Z3118 u123 123) u128 128),Z935⟩⟩,⟨⟨(R u65 Z127 65),Z1218,Z2261,Z3682⟩,⟨Z386,(R (R Z1471 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨Z653,Z1850,Z2898,Z4108⟩,⟨(R u18 Z973 18),Z2043,Z3317,(R u18 Z973 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1265,Z2320,Z3756⟩,⟨(R u65 Z452 65),(R u126 Z1545 126),Z2681,Z3938⟩,⟨(R (R Z747 u16 16) u31 31),Z1898,Z2947,(R (R Z747 u16 16) u31 31)⟩,⟨Z1043,(R u43 Z2065 43),Z3397,Z1043⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1322 82),(R u63 Z2392 63),Z3808⟩,⟨(R u43 Z532 43),Z1746,Z2736,Z3977⟩,⟨(R u80 Z818 80),Z1958,(R u126 Z2998 126),(R u80 Z818 80)⟩,⟨(R u18 Z1087 18),Z2117,Z3536,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z88,Z1161,Z2223,Z3613⟩,⟨Z341,Z1424,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3854⟩,⟨Z628,(R u34 Z1813 34),(R Z2802 u114 114),Z4061⟩,⟨Z950,Z2017,(R Z3123 u128 128),Z950⟩⟩,⟨⟨Z139,(R Z1234 u96 96),Z2267,Z3688⟩,⟨Z406,(R u95 Z1476 95),Z2647,Z3902⟩,⟨Z660,Z1866,(R (R Z2907 u119 119) u128 128),Z4124⟩,⟨(R u82 Z997 82),Z2047,Z3325,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1277,(R (R Z2327 u110 110) u125 125),Z3765⟩,⟨Z513,(R u127 (R u95 Z1594 95) 127),Z2692,Z3951⟩,⟨(R u80 Z752 80),Z1905,(R (R Z2961 u123 123) u125 125),(R u80 Z752 80)⟩,⟨Z1053,(R u43 Z2077 43),Z3462,Z1053⟩⟩,⟨⟨Z310,(R u82 Z1332 82),(R u63 (R u43 Z2399 43) 63),Z3817⟩,⟨(R Z563 u107 107),(R u43 Z1764 43),(R (R Z2752 u119 119) u125 125),(R (R Z4019 u32 32) u96 96)⟩,⟨(R (R u80 Z828 80) u96 96),(R Z1982 u55 55),(R Z3015 u114 114),(R (R u80 Z828 80) u96 96)⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3542,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1178 u119 119),(R u43 Z2229 43),Z3635⟩,⟨Z345,Z1440,Z2604,Z3866⟩,⟨Z633,(R u98 Z1828 98),Z2872,(R (R Z4069 u32 32) u96 96)⟩,⟨Z962,Z2021,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z962⟩⟩,⟨⟨Z173,Z1245,(R Z2273 u107 107),Z3719⟩,⟨(R u1 Z423 1),(R u95 Z1485 95),Z2655,Z3909⟩,⟨Z671,(R Z1877 u33 33),Z2912,Z4130⟩,⟨(R u82 Z1009 82),Z2054,Z3333,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1286 u81 81),Z2333,Z3789⟩,⟨(R u43 Z521 43),(R u127 (R u95 Z1599 95) 127),Z2700,Z3964⟩,⟨(R u95 Z764 95),(R u34 Z1916 34),Z2968,(R u95 Z764 95)⟩,⟨(R Z1070 u81 81),Z2096,Z3467,(R Z1070 u81 81)⟩⟩,⟨⟨Z317,(R (R Z1366 u31 31) u59 59),(R Z2457 u16 16),Z3830⟩,⟨(R u80 Z597 80),Z1778,(R (R Z2778 u50 50) u62 62),Z4040⟩,⟨(R u82 Z906 82),Z1988,(R Z3092 u59 59),(R u82 Z906 82)⟩,⟨(R u82 Z1120 82),(R u98 Z2152 98),Z3560,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1192,Z2235,Z3642⟩,⟨Z363,Z1452,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z639,(R u98 Z1838 98),(R Z2882 u55 55),(R (R Z4075 u32 32) u96 96)⟩,⟨(R Z969 u81 81),Z2039,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z969 u81 81)⟩⟩,⟨⟨(R Z193 u66 66),Z1254,(R Z2297 u61 61),Z3735⟩,⟨(R u65 Z443 65),Z1508,(R Z2673 u50 50),Z3923⟩,⟨(R Z722 u110 110),Z1887,(R (R Z2934 u59 59) u61 61),Z4155⟩,⟨Z1032,Z2059,Z3341,Z1032⟩⟩,⟨⟨Z262,(R u18 Z1297 18),(R Z2355 u62 62),Z3794⟩,⟨(R u43 Z528 43),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3971⟩,⟨(R u80 Z810 80),(R u98 Z1938 98),(R u126 Z2992 126),(R u80 Z810 80)⟩,⟨Z1076,(R (R Z2111 u97 97) u107 107),Z3496,Z1076⟩⟩,⟨⟨Z328,(R u95 Z1378 95),(R u80 Z2479 80),Z3837⟩,⟨Z619,(R (R Z1794 u97 97) u107 107),Z2783,Z4046⟩,⟨Z917,(R Z2006 u111 111),Z3111,Z917⟩,⟨Z1135,(R Z2166 u110 110),Z3575,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1155 u31 31) u55 55),(R (R u43 Z2193 43) u59 59),Z3593⟩,⟨Z335,Z1403,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3847⟩,⟨Z625,(R u34 Z1802 34),(R u126 Z2794 126),Z4056⟩,⟨Z936,Z2013,(R (R Z3119 u123 123) u128 128),Z936⟩⟩,⟨⟨(R u65 Z128 65),Z1224,Z2262,Z3683⟩,⟨(R u80 Z387 80),(R (R Z1473 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨Z654,Z1852,Z2901,Z4109⟩,⟨(R u18 Z974 18),Z2044,Z3318,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1268,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3758⟩,⟨(R Z506 u66 66),(R u126 Z1546 126),Z2682,Z3940⟩,⟨(R (R Z748 u16 16) u31 31),(R Z1900 u97 97),Z2958,(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1044 u17 17),(R u43 Z2067 43),Z3399,(R Z1044 u17 17)⟩⟩,⟨⟨Z300,(R u82 Z1323 82),(R u63 (R u43 Z2394 43) 63),Z3809⟩,⟨Z546,(R u43 Z1751 43),(R (R Z2747 u119 119) u125 125),Z3978⟩,⟨(R u80 Z821 80),Z1962,(R u126 Z3003 126),(R u80 Z821 80)⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),Z3538,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u95 Z1163 95),(R u43 Z2224 43),Z3620⟩,⟨Z342,Z1429,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3858⟩,⟨Z630,(R u34 Z1814 34),Z2859,Z4062⟩,⟨Z952,Z2018,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z952⟩⟩,⟨⟨Z146,Z1235,Z2268,Z3706⟩,⟨(R u1 Z417 1),Z1478,Z2652,(R (R Z3903 u32 32) u96 96)⟩,⟨Z663,Z1867,(R Z2908 u119 119),Z4127⟩,⟨(R u82 Z998 82),Z2051,Z3327,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1280,(R (R Z2328 u111 111) u125 125),Z3774⟩,⟨(R u43 Z516 43),(R u127 (R u95 Z1595 95) 127),(R Z2696 u114 114),Z3955⟩,⟨(R u95 (R u80 Z753 80) 95),(R u34 Z1906 34),(R Z2963 u125 125),(R u95 (R u80 Z753 80) 95)⟩,⟨Z1059,(R u43 Z2080 43),Z3463,Z1059⟩⟩,⟨⟨Z314,Z1341,(R u63 (R u43 Z2401 43) 63),Z3823⟩,⟨(R Z564 u107 107),Z1765,Z2753,Z4034⟩,⟨(R (R u80 Z829 80) u96 96),(R Z1983 u55 55),Z3071,(R (R u80 Z829 80) u96 96)⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3543,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,(R u43 Z2230 43),Z3637⟩,⟨Z346,(R Z1441 u96 96),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨Z634,(R u98 Z1829 98),Z2873,(R (R Z4070 u32 32) u96 96)⟩,⟨Z963,Z2025,(R u126 (R (R Z3228 u110 110) u125 125) 126),Z963⟩⟩,⟨⟨(R Z188 u66 66),Z1247,Z2276,Z3721⟩,⟨(R u1 Z424 1),(R Z1498 u125 125),Z2656,Z3912⟩,⟨Z680,Z1880,Z2921,Z4139⟩,⟨(R u82 Z1011 82),Z2055,Z3335,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1288,Z2336,Z3791⟩,⟨(R u43 Z522 43),(R (R u95 Z1600 95) u96 96),Z2706,Z3965⟩,⟨(R u80 Z804 80),(R u34 Z1922 34),Z2969,(R u80 Z804 80)⟩,⟨(R Z1071 u81 81),Z2097,Z3488,(R Z1071 u81 81)⟩⟩,⟨⟨Z318,(R (R Z1367 u31 31) u59 59),(R Z2458 u16 16),Z3831⟩,⟨(R u80 Z608 80),Z1779,(R (R Z2779 u50 50) u62 62),Z4041⟩,⟨(R u82 Z907 82),Z1991,(R Z3093 u59 59),(R u82 Z907 82)⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),Z3561,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1203 u32 32),Z2239,Z3651⟩,⟨(R Z377 u16 16),Z1464,Z2623,Z3882⟩,⟨Z645,(R u98 Z1839 98),(R Z2883 u55 55),(R (R Z4076 u32 32) u96 96)⟩,⟨Z970,Z2040,(R u63 Z3269 63),Z970⟩⟩,⟨⟨Z194,(R Z1256 u17 17),(R Z2299 u61 61),Z3737⟩,⟨(R u65 Z447 65),(R u126 Z1533 126),Z2678,(R (R Z3925 u32 32) u96 96)⟩,⟨Z724,Z1892,(R (R Z2935 u59 59) u61 61),Z724⟩,⟨Z1037,Z2060,Z3352,Z1037⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1303 18),(R u63 Z2385 63),Z3803⟩,⟨Z529,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3972⟩,⟨(R u80 Z812 80),(R u98 Z1943 98),Z2994,(R u80 Z812 80)⟩,⟨(R u18 Z1077 18),(R (R Z2112 u97 97) u107 107),Z3500,(R u18 Z1077 18)⟩⟩,⟨⟨Z330,(R Z1391 u123 123),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3839⟩,⟨Z620,(R (R Z1796 u97 97) u107 107),(R u126 Z2787 126),Z4048⟩,⟨Z922,(R (R Z2008 u111 111) u119 119),Z3112,Z922⟩,⟨Z1141,(R u43 Z2172 43),Z3577,Z1141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
