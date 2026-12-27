import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2577048 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 100617260679318) (lf 66528037642343) (lf 3482023)) (node (lf 50029725442067) (lf 3825606689) (lf 132507057856721) (lf 117659421818926)) (node (lf 11342766217) (lf 12470512451469814947858) (lf 25636634718) (lf 136355548954736)) (node (lf 7583703085) (lf 53332555817037) (lf 3522875) (lf 7583703085))) (node (node (lf 11544002701) (lf 136901614297269) (lf 1925227) (lf 3391869)) (node (lf 10403111055) (lf 5973352521) (lf 16376553650) (lf 119859250413626)) (node (lf 10994736874783114616842) (lf 12617996333166656798742) (lf 3285391) (lf 10994736874783114616842)) (node (lf 32439284441139) (lf 138553499295962) (lf 3342667) (lf 32439284441139))) (node (node (lf 1812127763) (lf 1414162721943142426) (lf 62129722712141) (lf 119856431841296)) (node (lf 10625756950164750401552) (lf 5436399631) (lf 139104933028021) (lf 2064508)) (node (lf 7315365933) (lf 66526426882073) (lf 3326241) (lf 7315365933)) (node (lf 133053390684339) (lf 1827031) (lf 3391835) (lf 133053390684339))) (node (node (lf 14429659287) (lf 8389107765) (lf 16175194347) (lf 131951596797976)) (node (lf 10847144912192706764806) (lf 62128917192781) (lf 1121530463204868280) (lf 126458870415456)) (node (lf 1360113478899417102) (lf 1794139) (lf 3522863) (lf 1360113478899417102)) (node (lf 16443154581) (lf 63229100089443) (lf 3424615) (lf 16443154581)))) (node (node (node (lf 2617434119) (lf 3825655849) (lf 66527500754985) (lf 3424627)) (node (lf 10404224881745549475850) (lf 1441222253261226016) (lf 1085498367650955440) (lf 1490998)) (node (lf 15637881001) (lf 7852433491) (lf 8658067569) (lf 138555109113976)) (node (lf 91882494582086001678942224) (lf 51133398229021) (lf 3440961) (lf 91882494582086001678942224))) (node (node (lf 3154255887) (lf 136901614280857) (lf 1630362445917470794) (lf 3408255)) (node (lf 10335993998) (lf 7181393995) (lf 66528306159701) (lf 131953878499386)) (node (lf 129205167038635) (lf 14497276054) (lf 3449251) (lf 129205167038635)) (node (lf 63225878470707) (lf 1826911) (lf 3244369) (lf 63225878470707))) (node (node (lf 5570256915) (lf 103366643826858) (lf 68727060930605) (lf 131951059927056)) (node (lf 1417385) (lf 1504253957957533710) (lf 2039929) (lf 128657222615126)) (node (lf 15906218155) (lf 53332287234073) (lf 3260709) (lf 15906218155)) (node (lf 4094107701) (lf 53332555735073) (lf 3318163) (lf 4094107701))) (node (node (lf 1253401) (lf 95509714816837451367415836) (lf 16040943791) (lf 102265050841116)) (node (lf 127005875364007) (lf 132506252353681) (lf 68727329235005) (lf 136354475212896)) (node (lf 96218744414351) (lf 104575551798932480008470554) (lf 3309875) (lf 96218744414351)) (node (lf 31339772796951) (lf 1892455) (lf 3309929) (lf 31339772796951)))) (node (node (node (lf 11275534473) (lf 66524279136281) (lf 13282196226605859799080) (lf 3342709)) (node (lf 14698373275) (lf 6912811079) (lf 64329148424243) (lf 126456051843126)) (node (lf 32438747504683) (lf 7852433429) (lf 8658034785) (lf 32438747504683)) (node (lf 132503030849705) (lf 68725987057741) (lf 3547567) (lf 132503030849705))) (node (node (lf 11678122127) (lf 1116994424494424216) (lf 131407546245291) (lf 3539327)) (node (lf 122056126677134) (lf 5436448843) (lf 68727597867093) (lf 1753174)) (node (lf 128655344107691) (lf 53332287348821) (lf 3383707) (lf 128655344107691)) (node (lf 11289920813158069854226) (lf 794719) (lf 3359063) (lf 11289920813158069854226))) (node (node (lf 1237015) (lf 1548349) (lf 139104396091627) (lf 100065759117336)) (node (lf 1368103) (lf 7583965261) (lf 66527500640313) (lf 138552827412566)) (node (lf 15906349229) (lf 136904298930391) (lf 3309863) (lf 15906349229)) (node (lf 12416622771) (lf 106390194929471084095471648) (lf 3490145) (lf 12416622771))) (node (node (lf 48932092911641) (lf 139100906021037) (lf 62129722695729) (lf 123155772080156)) (node (lf 3288670247) (lf 63227757764691) (lf 14020102025498287898684) (lf 133056342933606)) (node (lf 1071953480082833550) (lf 14899970267) (lf 3473719) (lf 1071953480082833550)) (node (lf 1396146674501828630) (lf 1612345848116068390) (lf 3539307) (lf 1396146674501828630)))) (node (node (node (lf 2885902347) (lf 8120639529) (lf 136905372803241) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 56630687883271) (lf 1666395641519685682) (lf 136351656640566)) (node (lf 58827831894059) (lf 48934106488855) (lf 1056865) (lf 58827831894059)) (node (lf 1080961229026328720) (lf 139103322218715) (lf 3260741) (lf 1080961229026328720))) (node (node (lf 792713258540826760) (lf 32439015923739) (lf 15839617194) (lf 100065222246416)) (node (lf 2214797329) (lf 7315529805) (lf 13724936103172250435636) (lf 1917034)) (node (lf 4094009387) (lf 66526963769431) (lf 3162395) (lf 4094009387)) (node (lf 133603213615283) (lf 15101321435) (lf 3539287) (lf 133603213615283))) (node (node (lf 47832446984211) (lf 8389107771) (lf 138554573168874) (lf 119856968712216)) (node (lf 56628540203047) (lf 5436416017) (lf 13872528070709319761976) (lf 131956025983066)) (node (lf 26941189349391) (lf 136354476007638) (lf 3309867) (lf 26941189349391)) (node (lf 12685090997) (lf 123709958095064) (lf 3228003) (lf 12685090997))) (node (node (lf 972861642219094152) (lf 1135011022027194524) (lf 13577380161132188991536) (lf 133051376877596)) (node (lf 7046832169) (lf 50033618214931) (lf 139104597409980) (lf 133056611369066)) (node (lf 62125695688749) (lf 14765744282) (lf 3326265) (lf 62125695688749)) (node (lf 100617327796375) (lf 15571148966) (lf 3342701) (lf 100617327796375))))) (node (node (node (node (lf 1543626759) (lf 1515577) (lf 62129454243913) (lf 3506545)) (node (lf 50031738724379) (lf 1441222253529727024) (lf 1085498367919587536) (lf 131953073193006)) (node (lf 15637749927) (lf 12470512453668838203410) (lf 1958111) (lf 138554572243056)) (node (lf 3288670225) (lf 68725987057755) (lf 3277117) (lf 3288670225))) (node (node (lf 1171471) (lf 101717107875993) (lf 59930565173323) (lf 3416479)) (node (lf 14966546583) (lf 7047094345) (lf 1990834) (lf 123157785346106)) (node (lf 10994736881380184383498) (lf 12617996332616565440534) (lf 3293443) (lf 10994736881380184383498)) (node (lf 63225610018867) (lf 123160135155868) (lf 3440975) (lf 63225610018867))) (node (node (lf 3422740499) (lf 103916399648939) (lf 62129722712109) (lf 123154966773776)) (node (lf 368681) (lf 5033746447) (lf 136355885498548) (lf 119861129461846)) (node (lf 11879686315) (lf 66526963769429) (lf 3178789) (lf 11879686315)) (node (lf 1482805) (lf 1843297) (lf 3473755) (lf 1482805))) (node (node (lf 118209782161559) (lf 4094009373) (lf 16175194343) (lf 136349643374616)) (node (lf 100617059377319) (lf 62128917192777) (lf 136904768684216) (lf 128657893703776)) (node (lf 1360113478899384334) (lf 51133398278219) (lf 3211569) (lf 1360113478899384334)) (node (lf 9002857885867424759956) (lf 194620672491619) (lf 3457383) (lf 9002857885867424759956)))) (node (node (node (lf 4764917767) (lf 3825655833) (lf 66528037642313) (lf 3506547)) (node (lf 10404368996933625331722) (lf 630857) (lf 1085497268139327664) (lf 117659958689846)) (node (lf 15637749897) (lf 6241853525) (lf 8658067553) (lf 15637749897)) (node (lf 97318524526737) (lf 68725718605853) (lf 3473729) (lf 97318524526737))) (node (node (lf 3154239499) (lf 136901614182553) (lf 1630362445917470762) (lf 3441023)) (node (lf 14899429526) (lf 6107521035) (lf 66528306159669) (lf 133053390143546)) (node (lf 129205167055019) (lf 122060287959190) (lf 3482023) (lf 129205167055019)) (node (lf 63225610002451) (lf 6510338139) (lf 3162451) (lf 63225610002451))) (node (node (lf 99516339658901) (lf 103366643826842) (lf 13429734148749316948012) (lf 136349106503696)) (node (lf 1482921) (lf 1504253957554880526) (lf 66528306077785) (lf 131955757547606)) (node (lf 12685025453) (lf 66526963769369) (lf 3309861) (lf 12685025453)) (node (lf 7852204085) (lf 53332287299617) (lf 3375457) (lf 7852204085))) (node (node (lf 31338296188951) (lf 103916399665309) (lf 16040911023) (lf 1277980)) (node (lf 100067236446375) (lf 16107962577) (lf 14020102025498824900700) (lf 138553498501216)) (node (lf 792729753094504590) (lf 12765570287955625000986) (lf 3326259) (lf 792729753094504590)) (node (lf 31339772698647) (lf 57731273482279) (lf 3342697) (lf 31339772698647)))) (node (node (node (lf 1812062219) (lf 3825639449) (lf 136905372803303) (lf 3252619)) (node (lf 119859250954395) (lf 6912925767) (lf 63228563054643) (lf 128655075131446)) (node (lf 58827026571307) (lf 1761367) (lf 1056889) (lf 58827026571307)) (node (lf 132503030849681) (lf 53332555702301) (lf 3178821) (lf 132503030849681))) (node (node (lf 44532435656719) (lf 1531963) (lf 15973843179) (lf 83572547584016)) (node (lf 2214830105) (lf 6241755211) (lf 68727597867061) (lf 1785946)) (node (lf 128655344124075) (lf 66526426882133) (lf 3490065) (lf 128655344124075)) (node (lf 11289920815357093109778) (lf 6376087639) (lf 3424599) (lf 11289920815357093109778))) (node (node (lf 47830433718291) (lf 4094124085) (lf 132507057873069) (lf 102264782405656)) (node (lf 30239724216359) (lf 5436448785) (lf 13872528070710125199448) (lf 123159932829786)) (node (lf 15906218125) (lf 123709622509721) (lf 3326247) (lf 15906218125)) (node (lf 12685058227) (lf 106390194929471083827036192) (lf 3514795) (lf 12685058227))) (node (node (lf 48932092846089) (lf 139100906021021) (lf 62129722499121) (lf 126454307012636)) (node (lf 3825541159) (lf 63228026200147) (lf 139104664527069) (lf 136354877866086)) (node (lf 1071952929991475342) (lf 122060556427418) (lf 3506487) (lf 1071952929991475342)) (node (lf 1396146674501730326) (lf 1612345298024710182) (lf 3178861) (lf 1396146674501730326)))) (node (node (node (lf 5033385995) (lf 8120639513) (lf 131957033582760) (lf 3187075)) (node (lf 846763051944411276) (lf 5436416071) (lf 1666395090623021106) (lf 138550679928886)) (node (lf 58827026554891) (lf 47834326425623) (lf 3162371) (lf 58827026554891)) (node (lf 1080961229026295952) (lf 123709890977949) (lf 3293509) (lf 1080961229026295952))) (node (node (lf 936845489248256140) (lf 1414163272303001642) (lf 15973834922) (lf 102264245534736)) (node (lf 53328528744465) (lf 7315628109) (lf 139104933028083) (lf 1966192)) (node (lf 7315234859) (lf 53332287348761) (lf 3244315) (lf 7315234859)) (node (lf 133603213631667) (lf 15101321431) (lf 3178841) (lf 133603213631667))) (node (node (lf 47832446984199) (lf 68723570860085) (lf 131957302050988) (lf 123155503644696)) (node (lf 56628540137479) (lf 7584096337) (lf 136905574121688) (lf 133055537627226)) (node (lf 26941189316623) (lf 123159866687640) (lf 3359023) (lf 26941189316623)) (node (lf 12416622741) (lf 123709958095056) (lf 3309923) (lf 12416622741))) (node (node (lf 972878684850667668) (lf 4094107697) (lf 13577380161132188794928) (lf 136349911810076)) (node (lf 7046897705) (lf 63227757748243) (lf 139104597278908) (lf 136355146301546)) (node (lf 3288719401) (lf 14899962010) (lf 3359035) (lf 3288719401)) (node (lf 101167352135846) (lf 130857454854310) (lf 3285391) (lf 101167352135846))))) (node (node (node (node (lf 2617368583) (lf 3825655861) (lf 62129454243881) (lf 3359091)) (node (lf 50031738707987) (lf 1441222253529727008) (lf 1085498367919587504) (lf 136351119769646)) (node (lf 12416589993) (lf 5973385299) (lf 1949918) (lf 136355683172466)) (node (lf 7583703081) (lf 53332555816989) (lf 3350935) (lf 7583703081))) (node (node (lf 1140973579) (lf 136901614297257) (lf 59930565173291) (lf 3359103)) (node (lf 14966546575) (lf 7047159881) (lf 2007157) (lf 126456320278586)) (node (lf 102816082665643) (lf 14899937495) (lf 3326211) (lf 102816082665643)) (node (lf 63225475784723) (lf 138553297944732) (lf 3457359) (lf 63225475784723))) (node (node (lf 5570224147) (lf 103916399648923) (lf 68726792478797) (lf 126453501706256)) (node (lf 434217) (lf 1504253957957566534) (lf 138554908754100) (lf 123159664394326)) (node (lf 12684992683) (lf 53332287332377) (lf 3195173) (lf 12684992683)) (node (lf 4094074931) (lf 53332555800657) (lf 3490139) (lf 4094074931))) (node (node (lf 14429905047) (lf 8389107757) (lf 16175194287) (lf 138548666662936)) (node (lf 127005338443943) (lf 62128917192721) (lf 1121530463204868280) (lf 131956428636256)) (node (lf 1360112928808026126) (lf 50033349713947) (lf 3162419) (lf 1360112928808026126)) (node (lf 1499191) (lf 194621209362531) (lf 3506535) (lf 1499191)))) (node (node (node (lf 92919001391241) (lf 8120639543) (lf 13282160193960348811304) (lf 3277173)) (node (lf 12550643867) (lf 178126521466952) (lf 1990771) (lf 119858981978166)) (node (lf 8560118009301034123400) (lf 7852466261) (lf 1056893) (lf 8560118009301034123400)) (node (lf 132503030849709) (lf 68725987057749) (lf 3506497) (lf 132503030849709))) (node (node (lf 3154239495) (lf 833265998702641304) (lf 1630362445917274154) (lf 3473791)) (node (lf 14899429518) (lf 7181262859) (lf 68727329415253) (lf 136351925076026)) (node (lf 102266259734699) (lf 14899929238) (lf 3514795) (lf 102266259734699)) (node (lf 63225878437907) (lf 6510338139) (lf 3293523) (lf 63225878437907))) (node (node (lf 12080840853) (lf 103366643761306) (lf 13429788191944845393964) (lf 138548129792016)) (node (lf 1482925) (lf 1712209) (lf 66528306077753) (lf 133055269191766)) (node (lf 11879686285) (lf 103972048106303450790821912) (lf 3326245) (lf 11879686285)) (node (lf 4094074901) (lf 106390194929471084095537232) (lf 3440993) (lf 4094074901))) (node (node (lf 48930482233367) (lf 139100906021045) (lf 1974385) (lf 117658213859356)) (node (lf 126455515512999) (lf 16107839632) (lf 14020102025498824900668) (lf 128658296356966)) (node (lf 1071953480082866342) (lf 12765570287955624935450) (lf 3359031) (lf 1071953480082866342)) (node (lf 30239992635415) (lf 1612345848116297798) (lf 3391851) (lf 30239992635415)))) (node (node (node (lf 2885804043) (lf 8120639541) (lf 132506789404841) (lf 3375481)) (node (lf 1286173) (lf 5839052807) (lf 1666395641519816786) (lf 131953610063926)) (node (lf 58827831877675) (lf 48934106587207) (lf 8657969249) (lf 58827831877675)) (node (lf 132503030833297) (lf 68725987057693) (lf 3195205) (lf 132503030833297))) (node (node (lf 44533509398543) (lf 33539064487979) (lf 130857723322538) (lf 85771570872336)) (node (lf 2214830097) (lf 7315497035) (lf 13724918087124272185396) (lf 1835104)) (node (lf 1417261) (lf 48934106603545) (lf 3162391) (lf 1417261)) (node (lf 102816619602099) (lf 778331) (lf 3473751) (lf 102816619602099))) (node (node (lf 47830433718279) (lf 4094124077) (lf 139104127639725) (lf 1245208)) (node (lf 56628540153895) (lf 6510223433) (lf 13872528070710125199416) (lf 126458467762266)) (node (lf 1433647) (lf 136903762043033) (lf 3162411) (lf 1433647)) (node (lf 12148170901) (lf 123709890961617) (lf 3539297) (lf 12148170901))) (node (node (lf 84628054252200188107210772) (lf 139100905971869) (lf 62129454063665) (lf 128653330300956)) (node (lf 7046766631) (lf 63227623530515) (lf 139104664527037) (lf 138553901154406)) (node (lf 1450033) (lf 122060556427418) (lf 3522871) (lf 1450033)) (node (lf 1396146124410372118) (lf 15973810407) (lf 3244397) (lf 1396146124410372118)))) (node (node (node (lf 5033517067) (lf 94300641405253634983526424) (lf 136355080093864) (lf 3219847)) (node (lf 990895282651873428) (lf 5973286983) (lf 1999091) (lf 1523770)) (node (lf 58827831861259) (lf 12617996333166656897094) (lf 3187075) (lf 58827831861259)) (node (lf 1080961228892078224) (lf 139103053766813) (lf 3342661) (lf 1080961228892078224))) (node (node (lf 936845489248256136) (lf 1414163272303001626) (lf 1941613) (lf 1179664)) (node (lf 6509830169) (lf 5436432455) (lf 136905641320629) (lf 1982578)) (node (lf 4094042157) (lf 66526426882121) (lf 3326235) (lf 4094042157)) (node (lf 102266796671155) (lf 1843423) (lf 3211609) (lf 102266796671155))) (node (node (lf 10256777027746147745798) (lf 68723570860061) (lf 138554371817644) (lf 126454038577176)) (node (lf 10846928735012546469894) (lf 6510223377) (lf 136905574121656) (lf 136354072559706)) (node (lf 25841409253391) (lf 136354006220952) (lf 3457327) (lf 25841409253391)) (node (lf 16443187381) (lf 123709958062288) (lf 3342691) (lf 16443187381))) (node (node (lf 972878684850667656) (lf 4094107681) (lf 13577380161131920359472) (lf 138548935098396)) (node (lf 11879653543) (lf 63228026183699) (lf 139104060407996) (lf 138554169589866)) (node (lf 3288719377) (lf 1810525) (lf 3391803) (lf 3288719377)) (node (lf 101167352135830) (lf 15973802150) (lf 3375473) (lf 101167352135830))))) (node (node (node (node (lf 4764852231) (lf 66524279136309) (lf 66527500755017) (lf 3391859)) (node (lf 50031738707979) (lf 1441222253529661472) (lf 1085498367919390896) (lf 102266795671606)) (node (lf 15637815465) (lf 6241820755) (lf 8658067577) (lf 138554706460786)) (node (lf 7583703057) (lf 68725718605909) (lf 3375425) (lf 7583703057))) (node (node (lf 1140973575) (lf 136901614297241) (lf 58830516477995) (lf 3383707)) (node (lf 14966513807) (lf 6107537483) (lf 68727597867123) (lf 128655343566906)) (node (lf 129204361732267) (lf 122060287959190) (lf 3350935) (lf 129204361732267)) (node (lf 32439284424723) (lf 138553499295900) (lf 3490127) (lf 32439284424723))) (node (node (lf 3422773267) (lf 102816351084699) (lf 68727060930637) (lf 128652524994576)) (node (lf 160532187676712) (lf 1504253957957566478) (lf 138555110105268) (lf 126458199326806)) (node (lf 11611234445) (lf 66526963769417) (lf 3227941) (lf 11611234445)) (node (lf 7852171315) (lf 53332555800609) (lf 3277149) (lf 7852171315))) (node (node (lf 117659959230615) (lf 8389107741) (lf 16040943847) (lf 100066027552796)) (node (lf 127005875314855) (lf 101553901350691461164236816) (lf 2072701) (lf 133055940280416)) (node (lf 97318524510375) (lf 12765570287955625001034) (lf 3277107) (lf 97318524510375)) (node (lf 31339772796967) (lf 194621209395299) (lf 3211625) (lf 31339772796967)))) (node (node (node (lf 11275468937) (lf 66524279136297) (lf 13282196222757367775272) (lf 3309941)) (node (lf 14698127515) (lf 5839069255) (lf 64329148555315) (lf 123157516910646)) (node (lf 1400875) (lf 7852499029) (lf 8658034801) (lf 1400875)) (node (lf 97318524493969) (lf 53332555767837) (lf 3522881) (lf 97318524493969))) (node (node (lf 11745239183) (lf 1116994424628740264) (lf 1630361895557480490) (lf 3506559)) (node (lf 14899396750) (lf 12175328519691929477130) (lf 68727329415221) (lf 138550948364346)) (node (lf 128654538801323) (lf 1777753) (lf 3547567) (lf 128654538801323)) (node (lf 11289668611578937106450) (lf 6510338135) (lf 3342675) (lf 11289668611578937106450))) (node (node (lf 12080873621) (lf 102816283967642) (lf 13429788193594314162220) (lf 85772107743256)) (node (lf 12081004712) (lf 6510223437) (lf 66528305946681) (lf 136353804124246)) (node (lf 15906250925) (lf 103972048137830297449857048) (lf 3162407) (lf 15906250925)) (node (lf 7852236853) (lf 106390194929471084095537184) (lf 3473761) (lf 7852236853))) (node (node (lf 48932092846103) (lf 103916399599773) (lf 62129722695761) (lf 119857237147676)) (node (lf 126456052383911) (lf 50033618231379) (lf 14020102025498824769596) (lf 131956831289446)) (node (lf 1071953480082866318) (lf 12765570287405265141786) (lf 3424567) (lf 1071953480082866318)) (node (lf 1396146674501828646) (lf 1612345848116297766) (lf 3457387) (lf 1396146674501828646)))) (node (node (node (lf 5033287691) (lf 3825541145) (lf 136904835915945) (lf 3424633)) (node (lf 33537319477275) (lf 6912794631) (lf 1666395641519816754) (lf 133053121708086)) (node (lf 32438747488267) (lf 48934106587159) (lf 1056881) (lf 32438747488267)) (node (lf 132503030800529) (lf 105181121531399715324264476) (lf 3227973) (lf 132503030800529))) (node (node (lf 82209907429036952849072136) (lf 33539064422427) (lf 130857723322538) (lf 95667175669776)) (node (lf 6509830173) (lf 6241787981) (lf 13724936101522781667380) (lf 1884262)) (node (lf 3288703019) (lf 53332287348809) (lf 3375385) (lf 3288703019)) (node (lf 133602945179827) (lf 778327) (lf 3490135) (lf 133602945179827))) (node (node (lf 47832447000599) (lf 4094124061) (lf 139104396091565) (lf 117657945423896)) (node (lf 30239724199943) (lf 7583965257) (lf 13872528070710125068344) (lf 128657491050586)) (node (lf 26941189349415) (lf 136904298930329) (lf 3244331) (lf 26941189349415)) (node (lf 16443154611) (lf 1013431976714764496) (lf 3162467) (lf 16443154611))) (node (node (lf 828746454143238280) (lf 139100905906333) (lf 13577380161132188991568) (lf 131951865233436)) (node (lf 3825606697) (lf 63228026216531) (lf 139104597410012) (lf 131957099724906)) (node (lf 3288719405) (lf 122060556427418) (lf 3211577) (lf 3288719405)) (node (lf 101717107957911) (lf 130857454854310) (lf 3309933) (lf 101717107957911)))) (node (node (node (lf 95118293082253) (lf 101717107974297) (lf 136355549880488) (lf 3375485)) (node (lf 990895282651873420) (lf 7047028807) (lf 16376553650) (lf 117660227125306)) (node (lf 10994520702001000833034) (lf 12617996333166656897046) (lf 3227907) (lf 10994520702001000833034)) (node (lf 1466419) (lf 139103322218653) (lf 3162443) (lf 1466419))) (node (node (lf 936845489248239752) (lf 1414163272302936090) (lf 68727060930667) (lf 117657408552976)) (node (lf 6509830161) (lf 5436432399) (lf 139104664576181) (lf 2031736)) (node (lf 7315267629) (lf 48934106505241) (lf 3391773) (lf 7315267629)) (node (lf 133053122248883) (lf 1827035) (lf 3359067) (lf 133053122248883))) (node (node (lf 12282175639) (lf 4094074909) (lf 138554573168812) (lf 128653061865496)) (node (lf 10847144907794660253702) (lf 7583965201) (lf 136905573990584) (lf 138553095848026)) (node (lf 1360113478899417126) (lf 136354476007576) (lf 3506479) (lf 1360113478899417126)) (node (lf 16443220149) (lf 123709823844560) (lf 3408231) (lf 16443220149))) (node (node (lf 1269787) (lf 4094042145) (lf 132507192107217) (lf 1425454)) (node (lf 12416524455) (lf 12470404365078758055954) (lf 1139544861982818492) (lf 133057014022256)) (node (lf 7583703087) (lf 53332555817045) (lf 3473723) (lf 7583703087)) (node (lf 101167352037526) (lf 1908841) (lf 3457393) (lf 101167352037526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18de0c3817f0c6d 0x1b741d582db0589 0xb121d5c7010dd2 0x1ba2385c2db0762) (w 0x161a386c6e10802 0xd2c330470f8c4e 0x163a388c7010dca 0x186430b458f8a5e)) (q (w 0x156a389c5890c2f 0x18642e6455b8c4e 0x1c5e20084d28e2b 0x1c6629886250a01) (w 0x189238dc6270b95 0x14042e5871d8c4e 0x15ea390c3d30e3f 0x14ac2f1457b8c4e))) (q (q (w 0x1852392c3f30e47 0x1c9e280871d8e3a 0x107a394c20303f9 0x189c2fe472b8206) (w 0x140423e872d8c4a 0x1cc630985f48e5f 0x165a399c44d0a8e 0x1136146844d0e62)) (q (w 0x5ca299c5d30a65 0x3640af47318256 0x1cde0bf82888e6b 0x1ce636c83850ced) (w 0x18c239dc62f0a01 0x19da39ec5010a5e 0x4640b0473f84ae 0x1346268847c8e83)))) (q (q (q (w 0x172c2fe828907a6 0x186c2b247438b0e 0x159606381b10a86 0xa0a3a2c20d03dd) (w 0x52427c474784b2 0xef40574749828a 0x1d3622884828e97 0x10ca3a7c35509c5)) (q (w 0x184057475188a2 0x1d5603080aa8ea7 0x2ac02f80610d15 0x1d561e087548eaf) (w 0x1742298c5310c3d 0x1d6e2c687598ba6 0x13923aec6010b49 0x174c2d344e586ae))) (q (q (w 0x15ba2afc55f0b4f 0x189c2df45298a52 0x188c2be456f8b96 0xa34293859c8b7f) (w 0x18ac280475f8a9a 0x1cf639e85748c57 0x15723b0c0e902d9 0xedc35847638a56)) (q (w 0x15b6313856c8ecb 0x161a389c71309ad 0x18642d947678ada 0x16c631385b08ed3) (w 0x14042ae86010c59 0x1582313c1630abb 0x1dae0b185618a5e 0x1b3a3b6c7690b45))))) (q (q (q (q (w 0x8023b7c68b041a 0xce434c477181d2 0x172a3b9c68f0d16 0x188c31047758b62) (w 0x1de608180ce8eef 0x1dee347820d0dd1 0x31c2bb861d0a89 0x14b42e883d08aef)) (q (w 0x6cc29085668a5b 0x164c14645218a92 0x1df61de85048acf 0x149e06385270a99) (w 0x1de22a6c4bb09bd 0x1dfe26f84e3097a 0x1aca3c0c75b050d 0x1ccc06347838122))) (q (q (w 0x170631185c08e67 0x1e1637a84130e05 0x1e1e36584130d8d 0x1e2628785150dd1) (w 0x3943c5c41507f5 0x1e3e07481728f1b 0x1bc43c8c2f70da9 0x96412b867c8de3)) (q (w 0xa1c38786248f27 0x1e56133870f8a02 0x1e5e35282570ce5 0x8723ccc40107e1) (w 0xf8437145778aee 0x1e760ea804e8f37 0x18ba3cfc41d0909 0x1444380462f8ba6)))) (q (q (q (w 0x17fa3c4c7890dca 0xe2c36947a18a56 0xa223d1c6710dd6 0x186430447a582fa) (w 0x1a3406c86d48c13 0x14c629886048f4f 0x92a302c61509b1 0x146a3d4c1d103b2)) (q (w 0x42a187ab8c36 0x44c08d87ad818e 0x1ec61ff84d48f5f 0x181a254c4a909ad) (w 0x4640b247b38c46 0x181c31185de8f6b 0x147428d80008bbf 0x147625384988a37))) (q (q (w 0x198a303c1430261 0x1a123dbc20b041a 0x1602342c6ad0232 0x144058452f8a5e) (w 0x1ee606c83f28b03 0xa222b8c52b0ae1 0x14ac2c547bb841a 0x94427d452b8bfe)) (q (w 0x13da2ffc4a50b17 0x8c0b047bd88a2 0x1f0610686be8f7f 0x13ea3b3c76703e1) (w 0x17ba3e1c37d094a 0x52c0b747c58c02 0x3f40b747c7828a 0x15c62b885e28f93)))))) (q (q (q (q (q (w 0x10b22f1c1a90479 0x188c2f647cb8232 0x1f361d886b48bdb 0x8ea3e7c43d09f9) (w 0x186c2d547d18a5e 0x135a3e9c5930b57 0xffc1f647d5894a 0x167e30d859e8faf)) (q (w 0x12243ecc3ff09b1 0x1a0c0be86488fb7 0x1f760aa817f0d07 0x7ca31bc6370d05) (w 0x10fc278468381a2 0x1f8621f847a8fbf 0x6722f0c6190bc1 0x67c100419d819a))) (q (q (w 0x1f8e1d483da8c33 0x136c27181dd0989 0x1f9e1a084d68fcb 0x6660cd80c90331) (w 0x17f20cdc19f049d 0x15c40f947e98ada 0x42420d457187e2 0x138a3f5c4db09be)) (q (w 0x1f1421647ed820e 0x15fc3b181608fdf 0x7f407f80ec8aff 0xed435947f18402) (w 0x43d585928fe7 0x69c3d64593851a 0xffc26e47ab8342 0x1d7e3af80c68feb)))) (q (q (q (w 0xf3a3fbc4bb09ed 0x174c30147818f02 0x136c08484de8c07 0x148629080c68ff3) (w 0x135a3fdc1bb0945 0x129c38ec5010e3a 0x1ffe38f83ce8ffb 0xd9c400c5c10c51)) (q (w 0x142c1c188038a02 0xaac2c94805875a 0xd441934807854e 0x143413382849013) (w 0x144c38982849017 0xffc25284d28e27 0x1a3417b868a901b 0x10a2407c3bf0782))) (q (q (w 0x104c2444811887e 0xbe417785929027 0x205e1ff8488902b 0x86c14484d902ea) (w 0x17bc30085c29033 0x17be1c1836c8b87 0xf3a3e4c7c902e5 0x182a2b7c36b0ade)) (q (w 0x206e2e284950ba6 0x13c22e8c6030ba1 0xb8c23b460384fe 0xb6c23d481d8806) (w 0x208604780ac903f 0x7c2411c2db07a1 0x20960cf873d8e7a 0x1804316c62d0a01))))) (q (q (q (q (w 0x2a22d2c2cb0b4a 0x1c541e746018046 0x39c3c545b38b66 0x1e2e16a83d28e2b) (w 0x188c314c6290a01 0x16da310c621104f 0x13aa317c5010c5e 0xe0c3ff48298c42)) (q (w 0x16762ce828c9057 0xf32416c61f09d9 0x16da312c6250e36 0x14bc31845b78ba6) (w 0x202a38dc5010482 0x15d2405c5d50b1e 0x2f43ff45758b22 0x20be11384de8b23))) (q (q (w 0x1c5a418c25d0479 0xefc1b847178e4e 0x20ce149831c8e4f 0x1412396c72d0a01) (w 0x10041f6483588c2 0xfdc07f84e2906f 0x6dc24f4839882e 0x119c282483b897a)) (q (w 0x165e2cb828c907b 0x1cae1fa872b07f9 0x8fc2bec8270af9 0x20fe20984da904f) (w 0x13ba420c051015d 0x18c1af4843894a 0xa321afc325065a 0x75c263459b8b36)))) (q (q (q (w 0x1132263c49d0946 0x3d42084845827e 0x140207ac3ed07e6 0xefc28246258c4a) (w 0xa32424c461108f 0x174c2e247d38fa6 0x174e40583ce8b8b 0xf422bec57d0479)) (q (w 0x212e1be880b8e3e 0x2006280880106d5 0xb12426c3ff0909 0xa4c385484f8526) (w 0x214e209848290a3 0x17ba42ac20b0511 0x14643c045ef875a 0x20ae1d6882a8f03))) (q (q (w 0x1e522b7c3ad0add 0x144c3a147958a1a 0x148e29180008e87 0x2292c5250001) (w 0x150c06340018a3e 0x150e2a280c68a3f 0x31a2a2c547018d 0x152c06345478a92)) (q (w 0x15262ca828c818f 0x1402146c5990519 0x188c29f45018c62 0x152e30d85d68a7f) (w 0x14e229ac61b0a69 0x186c2a745398c36 0x155630d85548a9f 0x15222a1c61d0a85))))))) (q (q (q (q (q (q (w 0x184c2ec45498c3a 0x630980008b2b 0x165a2a2c6130a89 0x17ec2a345978c26) (w 0xa362fd828c8a8f 0x148a2ccc5c90b59 0x17242cd45238b92 0x14f62c2853c8b37)) (q (w 0x154a2a0c5850a81 0x16142b545538b0a 0x15e62c285788ad7 0x1d1a292c5850a49) (w 0x142c41545858a1a 0xcf4199859a8b5b 0x175e154884e8b93 0x13522ecc0831061))) (q (q (w 0x185423c84ed04f6 0x18a438c87a10eee 0x95c14245fb8c5a 0x186e15488028c27) (w 0x187620384090ebd 0x93c1258145025d 0x18c638c85868c47 0x15a23a3c72d08f5)) (q (w 0x1db416548038a46 0x20c623185049057 0x213e27d815108b5 0x149a42bc08d0495) (w 0x1cb423b485984ca 0x216e29285dc8e5b 0x11ea42ec6310511 0x4543af485f85be)))) (q (q (q (w 0x1ca60cf872890c3 0xdd23a3c43f0e8d 0x18242d1437580fe 0xa5c16445a3892a) (w 0x163c1424863804e 0x219e1de83dc90cb 0x1792434c62109dd 0xa4c1f683670b8a)) (q (w 0x18c414245e58552 0x125421184ea90d7 0xdaa211c77706ce 0x176627785d90922) (w 0x10ca436c3bd07b1 0x15c18f486f887a 0x21ce147880690e3 0x135a43ac59b0bd1))) (q (q (w 0x163c30a82850bfe 0x17da2d8c5b90b62 0x179c20645b98b36 0x1f142da440d8a86) (w 0xa4c1f0831d0852 0x1d7a2f3c2f70552 0x11da2fbc449088e 0x213c27b4877887e)) (q (w 0x21e62298484909f 0x13bc10184a509bd 0xe2c04185d890f7 0x206e40d83668bb3) (w 0x126243ec3ff0905 0xf0419241e983d2 0x22063e9830090ff 0xc9a312c2db0c49))))) (q (q (q (q (w 0x17e2441c3c100c2 0x2f414248858a4e 0x112e2fa844a910f 0xc02444c1d70495) (w 0xc0640285ef0092 0xa5419080030595 0x18e031832a9117 0xb12195c4bf093d)) (q (w 0x1492446c2b70566 0xb2416280170006 0xc840228302911f 0xefc4184303863a) (w 0x224e1df83769123 0xb241628017055d 0x1d36230874c855f 0x211244ac37d06e1))) (q (q (w 0x100423b847d0576 0xaec1598428908b 0x226629385ea912f 0x1ddc38e827d09dd) (w 0x9c4097489b8c52 0x21f41f6489d849e 0x9340e981be90fb 0x161c144489f849e)) (q (w 0x228e12c870e9143 0x117a452c4cf09dd 0x229e21d84330252 0x11de168844708ed) (w 0xa12454c4a50e39 0x482455c71d0bfe 0x159a090c5450aae 0x103a2cfc2af0b3e)))) (q (q (q (w 0x23c055487590ea 0x7440e048ad877e 0x137a457c20103fe 0x22ce10188b1865e) (w 0xf3245ac2850ffe 0xa1245bc38d0662 0x96414348b984b2 0x130413684fa9177)) (q (w 0x22fe0df8248917b 0x230628f8555023d 0x230e31586090929 0x231613581b50495) (w 0x20f21efc37d07bd 0xb341ee48c7877a 0x106c06584c49193 0x14b6166852c9197))) (q (q (w 0x2a2466c2550a3d 0x16440348cf80fe 0x20ce17b883291a3 0xb34243462f8c5e) (w 0x6ec094824891a7 0x235e3ad83d291ab 0x92a46cc15109f5 0xb6c43b48db8376)) (q (w 0x12f40dc84a090ef 0x237e22b84f891bb 0x1762470c3bb07b9 0x52409645d984ba) (w 0x239613287ac91c7 0x6260c485430ac5 0x150e20c841301d9 0x21c22b1c45509f1)))))) (q (q (q (q (q (w 0x80c27048718676 0x68c24b44e1894a 0x129c27748e7895e 0x6040c2852691d3) (w 0x102406a83ee91d7 0x166c30784b491db 0x13ac0e7830d11df 0x11c28d48f189e2)) (q (w 0x23d62cd860e91e7 0xfb23eac2030fa9 0x4c47948f78546 0x182e2db860a91e7) (w 0x23e620b822b09c5 0x149a47dc3e5085d 0x11d414448fd842a 0x185c2c383d309b2))) (q (q (w 0x1cec31587190eb2 0x240617b831e91ff 0x7ea481c2f70639 0x15ac2ce4905833e) (w 0x130426f41af835e 0x13ce27984da8ad7 0x2ba483c1c103f5 0xb6c23e490980be)) (q (w 0x11f2486c7a11217 0x1dec26a490f87fe 0x147c2aa81229223 0x1a6c13986668aab) (w 0x174a489c383070a 0x86c34c45d3872a 0x245e0aa8030922b 0x13c248cc12b049d)))) (q (q (q (w 0xaa41b6491b84ba 0x15960238564923b 0x247e10a82610509 0x98414281cb09dd) (w 0x5dc0bd851e9243 0x249615c844e9247 0x249e12982130509 0x24a60bb817b018d)) (q (w 0x93a495c09106f5 0x15ba496c24d03a6 0x64c0b7492f870a 0x24ce0c6816e9263) (w 0x5ca0e9c1d309f5 0x5c2303c1710c0e 0x23405649358326 0xaa42174937877a))) (q (q (w 0xa4c41588329273 0x24ee08180ee9057 0x196a49ec0e502d9 0x24fe105877b06aa) (w 0x1faa43ec72310f9 0x12523f2c7e51196 0x6343cf44958bbe 0x15840b045df8192)) (q (w 0x232e40886ea8fd7 0x128c24e81d70379 0x25060ba816a837b 0x7fa4a1c1390f59) (w 0x524242494581d2 0xff408180ea928f 0x2f432c494987ea 0x95c05a82869297))))) (q (q (q (q (w 0x24fe49f868e929b 0x238e21d88e30865 0x7f24a7c0d90d6d 0x3b406580ff0382) (w 0xe8c27d4951915e 0x25560d4849892a7 0x12620cdc10f0335 0x15840af49578f66)) (q (w 0x256e0d481ee92b3 0x8ea42ac17f10a9 0x1184471495d82ae 0x258610184de92bf) (w 0x23c1bbc39d06ed 0x227644e824a92c7 0x24123dfc10f0f7d 0x14bc0af823b01a2))) (q (q (w 0x36437049058ac2 0x259e25086e692cb 0x8ea40bc2cd102d 0x125a12dc1a104b6) (w 0x12ec24e496987c2 0x25b614982c892d7 0x11f2485c5191215 0x15740b2496f85be)) (q (w 0x189e06c862692e3 0x190a4b2c9650d1d 0x99c338497385be 0x25de04680aa92eb) (w 0x25e623084530869 0x14024bdc2db058d 0x25f612c87d18fa2 0x47c2acc5230ab1)))) (q (q (q (w 0x5ac23580ee92ff 0x130c27c416b82de 0x177e23285de9303 0x12124c1c46502d9) (w 0x514125498588ba 0x7641244987849e 0x9c422a89809313 0x263613888be9317)) (q (w 0x2a246cc8d909ed 0x115c2ef498f82d2 0x49c22a84348bbf 0x4943e3824c9323) (w 0x264e23485048f8f 0x19f24c4c1d11311 0x19624cac383070a 0x14124cbc6dd0696))) (q (q (w 0x1c8c1f8499988d6 0x1a8c1c286689337 0x267e1c28666933b 0xb124d0c4510909) (w 0xbc31e49a38552 0x269e1e0892a934b 0xf4a4d4c0650659 0x11a421d49ab85ba)) (q (w 0x26be1e0832c935b 0x118421d49b180ca 0x26d61e080aa9367 0x265433783950dbd) (w 0x26de41a812e932b 0x24024dcc4bb09f1 0x8401c45b38b66 0xaac15388149377)))))))) (q (q (q (q (q (q (q (w 0x26b609589ac937b 0x1282398c4690e61 0x26543d144a1894a 0x26fe22d84f88f47) (w 0x25e24e0c35707b1 0x53c0b64979824e 0x11e24e1c5030292 0x271e0bf89c58802)) (q (w 0x272620984630909 0x272e260826d09f1 0xf0c3e685190b21 0x273628c886a8b23) (w 0x1cb224ac49507d9 0x6c2396c509087e 0x15442b480e1018a 0x8fc00280470a46))) (q (q (w 0x15ec0af81610476 0x46414185870ab6 0x584009823e818b 0x3142c3855b0af6) (w 0x10aa062c1190506 0x157c0b141b18232 0x156e1be84fc8aa3 0x2f428c820b10b9)) (q (w 0xf84392862c8ad3 0x19541a086be8af7 0x273e23285048e4b 0x274619c83410cb5) (w 0x2744331833b0dd1 0x1b141a586568cc7 0x274e14983f093a3 0x274633189d10d9d)))) (q (q (q (w 0x1ac24eac2a90df9 0x11ac3c749d7865a 0x1b8c19d865e8f1f 0x41c081817093b3) (w 0x275e03289d693b7 0x27424eec4191309 0x21d24efc32f09c6 0x226c2d64875851e)) (q (w 0x1f3c23d489b8706 0x18942fe837d13c3 0x1a524f1c2db0e32 0xe141b649e585b6) (w 0x214e231885293cf 0x258a4f4c0650d61 0x17c3444963877e 0x1d4e1e0875293d7))) (q (q (w 0x1e3245dc50d1175 0xefc410478d88c6 0x1f8628487e09043 0x1f7a474c50711d1) (w 0xecc48047df8a12 0x24f6235893c9203 0x175a4d0c4611341 0xebc45b45d7876a)) (q (w 0x20ce1da8832916f 0xcb248fc507123d 0x145441149ed8a06 0x262e066898a9047) (w 0x221a4e3c50f138d 0x145443b48878a32 0x18be1da862e90ef 0x21d24eec0c913b9))))) (q (q (q (q (w 0x143c38b48758526 0x1ff628387fc8e2f 0x1892445c3b71115 0x143449046258a2a) (w 0x17961db85e49243 0x16c22fdc5070bf5 0x144c40c45b18a26 0x278e1d889e29033)) (q (w 0x22da40ec5151039 0x142423b48b78a16 0xebe1d7887088ef 0x25ea438c3b31205) (w 0xec441149038762 0x215628b88549047 0x18924bdc3c113ad 0xed430d46258762))) (q (q (w 0x20ae1db882a8c37 0x25f2451c50d1145 0xedc2f3497d8a1a 0x211628788448bcf) (w 0x1c3a4f1c51513c5 0x52422d49ef84ae 0x27ce177880693e3 0xfba4fac46b0ef9)) (q (w 0xb7432649f787c2 0x27ee16e863493f3 0x27f60b681490261 0x12124ffc2a91055) (w 0xa4c37a4a0193fa 0xc741b183cc9407 0x281e20f83f6940b 0x282637a84010e11)))) (q (q (q (w 0x1902505c02f0e95 0x17c0554a0d870a 0x103e44c840e941f 0x2ba508c41309b9) (w 0x117c21a4a13805e 0x25ee4bd86b0942b 0x1b1250bc3bd07b5 0x1b9c50cc6d31202)) (q (w 0x1b3425386d08dcf 0x287602880a89437 0x237a22bc45709f9 0x5241244a1f8986) (w 0x288e0da80ce9443 0x289638184a70dfd 0x160a513c1391181 0x100426a45838a8e))) (q (q (w 0x9341378a229453 0x182c24c4a2b849e 0x6ec0da84c4945b 0x7fc0738a22898b) (w 0x14c44744a2f83fa 0x141c31088e88a63 0x187c25084ee8c43 0x6a40f844a18e32)) (q (w 0x28c6136824a91d3 0x28ce3e683a907b9 0x28d611180e303fd 0x28de26e84f50909) (w 0x10ba51cc41307e9 0x12ec26e4a3b8586 0x1a844ff869e947b 0x1aae35386ab0d4a)))))) (q (q (q (q (q (w 0xfd24ffc2a90da5 0x29062098a3f88c6 0x202a2b8c0d90ae1 0xe143594a438a22) (w 0x1c82522c66b0d6a 0x4c40b74a478a22 0x268e1da89a29493 0xb1a2bfc57f047d)) (q (w 0x14022afc1610abe 0x364379495992b2 0x14243164a4b8d32 0x57c00a8942949b) (w 0x5fc143494382c6 0x29460d381f4949f 0x1b9a529c3a10139 0xbdc4aa4a558b6e))) (q (q (w 0x22c625288b092ab 0xb1c14982a90dd9 0x3643764a578592 0x29660b187410d26) (w 0x24c242ec20d10b9 0x3a44e14931805e 0x296e1be809e9387 0x166a52ec3bd0159)) (q (w 0x86c4434a5f871a 0x21661308858910f 0x1842486c90d0c59 0xf243ef4a6191d6) (w 0x62c0c780ce94c7 0x17f416d87e094cb 0xe342ce47e18e32 0x298425a4a678722)))) (q (q (q (w 0xd1c3c54a618396 0x297e1c88a5e8f17 0x382534c48d120d 0x29ae0af8161000a) (w 0x149a06fc00901bd 0x13b2103c20f040e 0x29aa266c479099a 0x2b2535c51f0a9e)) (q (w 0xaec2264a6d805e 0x29be3e2842a889b 0x1c6430f88a50ffd 0xa143c5852714ce) (w 0x161c38c85cb123e 0xb6c39048a58e32 0x112e2a2844a94e3 0x15160c8818d019d))) (q (q (w 0x3ba4b7c18712dd 0x29ce0b9816f01fa 0xae4150831111dd 0x13c41e8809909de) (w 0x2664908395079e 0x260a188c43d0ab5 0x12e22adc10f01a2 0x153c28f49218612)) (q (w 0x27061de89c08a9f 0x156e4ad855b0475 0x15f253ac4bb09f5 0x143c5144a778352) (w 0x29e60bf88a29453 0x22d6280858f1169 0xfbc1f9829f0821 0x83c06981ee94f7))))) (q (q (q (q (w 0x29fe1a383cc94fb 0x28723e8c1190fa1 0x2a060b181f50046 0x2972541c43d1391) (w 0x126a542c02300fe 0xf8c490c4971242 0x147c293854b0c22 0x271c3f48744950f)) (q (w 0x4440af47e981b2 0x114423084869513 0x2a3617483da9517 0x1d5a547c3bf0d85) (w 0xe54361866d011e 0x1d5e1c18a8f0706 0xd362a485bd0699 0x33a2a4c1190475))) (q (q (w 0x2a3e0cb85bd832a 0x210e28c88431169 0x210a45ac3831045 0x233a421c7190c3e) (w 0x76427c4a918046 0xf8424d4a9383ba 0x136418684b6952b 0x22142274a9789aa)) (q (w 0x2a6615a844e910b 0x208a54dc17f0e1d 0x18444904a9d86fa 0x1cbe200872e953f) (w 0x2a403f86190481 0x1d040af802301a2 0x9062b0852f0232 0x186629385eb14f5)))) (q (q (q (w 0x241a3e5c2a90f95 0x4642bf490781c6 0x19e4253867c8aff 0x2a8e01481609543) (w 0x9e2552c20d0ccd 0x200c0d942798296 0x1c241c186dc8367 0x2a9e0be87ba9007)) (q (w 0x1c02554c3390b59 0x5241264aab9046 0x19fa557c151155b 0x3440ad8ab182e2) (w 0x6ca0adc1750046 0x1fac28041b3808e 0xf4415c84ea8fd7 0xcdc1988a670b3a))) (q (q (w 0x9a62c1826889d7 0x138a2c1c2930f71 0xf3c411832f0f0a 0x1d642c780989567) (w 0x1cec280853f0eee 0x19ba04cc2670c52 0x22c424c453f877e 0x1a442098694956b)) (q (w 0xb7416d8648956f 0x1c642c387a48c93 0x2aee28486e49573 0x21a255ec35b09bd) (w 0x62c0b748698706 0x24543284abf824a 0x131450846518f6e 0x245616e8640898b))))))) (q (q (q (q (q (q (w 0x2b060c780e302e1 0x2b0e260822909bd 0x1d6426b87c3079d 0x2b162c4858d0c2e) (w 0x2b1e111821f019d 0x7f2510c2711441 0x3340df4ac9958e 0x2b36149857a9597)) (q (w 0x140c20c81970909 0x2ab61388aac959f 0x2ab6556812f0499 0x2a9a568c2f70c35) (w 0x190419c82dd11ae 0x1ffa46bc6dd0d1a 0xf4a553c71d0f86 0x207a569c197102e))) (q (q (w 0x2b3435c481f82fe 0x208a566c6bd0d6e 0x19022e8c81f0ba2 0x1cda56ac64d0706) (w 0x222256bc8230eb6 0x166c494488984d6 0x1d6452283d095b3 0xb6c0bf82870b1a)) (q (w 0xe4c1c7859c95b7 0xe4e167859a871f 0x2b2256eca211591 0x15444b64adf9446) (w 0x67c2be455181b2 0x2b8e2a189a095c3 0xc0a22bc27708ad 0x9ec5534ae58536)))) (q (q (q (w 0xe3c47e828495cf 0x1c643ff82d50b0e 0x80c0ff48fd8e42 0x2ba60b1828901a2) (w 0x2bae1c0837f0b35 0x2a2a576c41309c5 0xe1433c45bd8b7a 0x1de3ce807695df)) (q (w 0x43420b84190ddd 0x2772086c0d101b2 0x2bc628186bb0876 0x2bce1368271019d) (w 0x1ada57ac1d7019d 0x21e257bc5031472 0x138a43cc503032a 0x253c5664af98832))) (q (q (w 0x238c0de89490d12 0xa2257dc67f0a06 0x1bea562c519158a 0x44411d46858d0a) (w 0x8640fe819f018e 0x33a57ec203042a 0x6ec5644aff8456 0x23be15188ee9603)) (q (w 0x2c0e289817f10b9 0xbdc24c87c306d5 0x2a6e28b8a9a8f87 0x140c08480ff07ed) (w 0x81402c87ae8213 0x2dc04c4b058412 0x1fc04689950cde 0x1e5204cc6df0a32))))) (q (q (q (q (w 0xefc3594b07816e 0x92c02888249613 0xa0a412c08d0152 0x163c259805911ca) (w 0x834280871d0e7a 0x7bc02d8b0491cb 0x43c124819f03ea 0x2c16280857512b2)) (q (w 0x934582808d0ce9 0x2c2e06c8959021e 0x6000853b0111 0x14ec087859511f5) (w 0xbe403f8089049a 0xaa430d85ef05ee 0x17141c18b0b0d72 0x146431687c50e76))) (q (q (w 0x43c21d453b960e 0x140c06c89590b2b 0x2c2e06883fc91f7 0x234125819f1502) (w 0xcdc1e64b0d8a06 0x17bc17c82bf13e6 0x19aa4f9c38306d6 0x14ec47d86b7161a)) (q (w 0x15842ba8b070056 0x229dc5190a02 0x186c2e285ef0092 0xe0c28c873b160e) (w 0x14ec35840018552 0x3641fe86f48a77 0x14642818b0501a2 0xa241018ab2960b)))) (q (q (q (w 0x2c344ca867d016e 0x2c1437e88fb0dea 0x1d642c785610aea 0x14ec368873b0a02) (w 0x2a229dc3610a32 0x199a559c08d13d6 0x14ec34d8ab3160e 0x2c2433f869d0046)) (q (w 0x83400086fa8a77 0x2a40cf80510e7a 0x19d2582c5190496 0x1fc04685ef0552) (w 0x1cec2e28b05161f 0x2a82582c519160e 0x19ec19c889b098e 0x2c1447d86b7161a))) (q (q (w 0x15d42b0802b005a 0x8c58385190a02 0x8c55986669543 0x2a843584ab3960e) (w 0x209433e4aa19566 0x1a6c106885d016e 0x8c28c8aa10e12 0x6cc53e88e4904b)) (q (w 0x1d642ba84b313e6 0x140444d87fd0b8a 0xb419c820d0e76 0x1a1c35786ad0056) (w 0x146429d88250d62 0xda20d9cb090cfe 0xcdc16782bf102a 0x9321b4c3cf07a2)))))) (q (q (q (q (q (w 0x15840b0810f161e 0x1cec2808b070b8a 0x16540b0453b8a32 0x146428185010ac2) (w 0x6cc584867f0a76 0x46c000453b8d82 0x239628183fc904b 0x35c412843b0d4d)) (q (w 0x15840b08163021e 0x14ec34386af0a02 0x14642818b090366 0x2dc56241b38cfe) (w 0x10ee281843a8a77 0x18d24f9c3bf0d19 0x13f253ec0b7017e 0xdbc1be807f155a))) (q (q (w 0x1bb437882a90c36 0xe141b44aa186c2 0xda628c8675016e 0xdbc1b682f715dd) (w 0x1fc04683690552 0x2ab44e581be9567 0xac0168ab30496 0x146439d87590b8a)) (q (w 0x2341d188bc955b 0x1b1a1d1c24d117e 0x3640b08aad07fa 0x14044ac856101a2) (w 0x1ada45ec5190a06 0x256447d80d107fa 0x146445e810f0a06 0xd844b583a3021e)))) (q (q (q (w 0x217245ec67f1612 0x83438e48fb816e 0x13ec33d84a50672 0xaa41b6837d070a) (w 0x1cec3ac85c506d2 0x23ec33643698a32 0xac01683690d9e 0x83429d43698a32)) (q (w 0x1b2437d86750672 0xe1442e867a8a77 0xaa4163836d0792 0x1cec1b485a70b8a) (w 0x146403f808d0a76 0x8341fe86f286d3 0x256439e80d101b2 0x8c05480510a06))) (q (q (w 0x43c3f5810f0a32 0xda4125824d033e 0x1fa435d43698a32 0x10cc35b843d08a2) (w 0x92c35f819f1292 0x2b1229dc503011a 0x1afc3e080b70672 0xda429d866b0d62)) (q (w 0x1a2433f8b09117a 0x2344cf836c86d3 0xa4c41b453b80fe 0x1fae57d86b08fd3) (w 0x6ce28c81b306d2 0x2343608b070cd5 0x9343df80a886d3 0x14042b083690f7f))))) (q (q (q (q (w 0x1efa1b4c05f0a32 0x13f241bc5010ac2 0xdac0cf837d15ba 0x1ac445ec2f70f86) (w 0x1efc03f87830d7a 0x18ac2e285610c12 0x14644b5873b0a02 0x23ee33f805f06d2)) (q (w 0x19e44cfc2a913cd 0x171435988bd0df2 0x146431586090e76 0x1b244cf866c8df3) (w 0x1fc04686f90d86 0x14042e285610f7e 0x17c3fd85190e76 0x1be633f8369077e))) (q (q (w 0x17c0fe82470875 0x235646a8b008f7f 0x2b7c11187bf106d 0x1be447d88d51316) (w 0x19fc28c836900be 0x2094016816286d3 0x146428089590ac2 0x20de00981608df3)) (q (w 0x6ce0d983690d39 0x209400088370bdd 0x140406b85c50ac2 0xaa428c86f90e76) (w 0xf1c45484fa8003 0x43c21a436986fa 0x10d628180d912b2 0x6ca37cc2d514fd)))) (q (q (q (w 0x205c1e641b38782 0x1d6430a836909b2 0x140c39d8719154e 0x834412c33906d3) (w 0x22a61158af8906f 0x23ee11484bd09bd 0x9fc42c84eb0ffd 0x1bfc24e84a510d2)) (q (w 0x1c6417b87590c3e 0x1b641c1861b0e76 0x146438186f70d96 0xfc2275c17b02fe) (w 0xa4c0678149109a 0x26436a824d01b2 0x18b43918503077e 0x180c40540998a32))) (q (q (w 0x122424282cd087a 0x1c6430f81750a06 0x3644e946038a32 0xffc4c5caf7109b) (w 0x237404c83830c06 0x1c8c28189dd0992 0x14640ba848d0c5a 0x175a04cc5031472)) (q (w 0x2376281884d102e 0x1bf446e8a390de9 0x169c28180990dbe 0x146439d862d0e46) (w 0x92204cc175077e 0x12144c281491596 0xe0c37a499f8a06 0x1bb436a86f10c36))))))))) (q (q (q (q (q (q (q (q (w 0x28e44cf83ff109a 0x18b439185030132 0x2660ba83bf0a32 0x6e4067814911a5) (w 0x92c12685d70d2e 0x186c29d8ab7101e 0x1a6c1c182a90c06 0x5fc04c89f30d26)) (q (w 0x169c281817513ba 0x26628c873b0b8a 0x59414082c11015 0xfc40cf810f03de) (w 0x1fc06c824b049a 0x180c1b683ff0f0e 0x1b2436883830552 0x1c8c04c86c30d16))) (q (q (w 0x18b42e285610aea 0x5fc28c873b0a02 0x10b204cc3bf09d6 0x186c3e2837d0f9e) (w 0x1bfc15482f70c5a 0x14ee37b86cb0db2 0x23742168a831541 0x17142d386b30552)) (q (w 0x18b43e287230e76 0x10b4188861a8d17 0x27cc34b82a9101e 0xefc31687c50d16) (w 0x43c29d86b90d62 0x146404c896b0746 0x19fc1df817f02ea 0xc4620986a48133)))) (q (q (q (w 0x2660d980990d39 0x83419c87d90c05 0x1b5c37e86fb0706 0x14ee28c87190c2a) (w 0x1a2e52f828f0605 0xffc49486030b32 0x1c7426c84b30962 0x1b7c36e820d0672)) (q (w 0x1c6430a873b0b6e 0x216443446978a32 0xf9424e85dd094a 0x1fc126810f085e) (w 0x1f1439d85c50bde 0x1e1e24685190c5a 0x1464106833909b1 0xaa417b880491a7))) (q (q (w 0x234c36e87090e0a 0x14ec263899f07fe 0x146438c861502ea 0x1f6229dc3bf09d6) (w 0xe0c2d686030502 0x27cc34d87730d32 0x1f6628c87190c2a 0x286c3a280d90f0d)) (q (w 0xffc12584d5033e 0xe0c2f7860300fe 0x1b44367876f0552 0x1f6429d86c30d92) (w 0x1c642e285750c2a 0x5ec28c873b0a02 0x2aba275c3bf09d6 0x19dc27c89bf011a))))) (q (q (q (q (w 0x2a9c26b80b7094a 0x1c04365820d0672 0x146438c86150d2a 0x17be28c88368a77) (w 0x2bac49447878d7e 0xa0410a87ff0f16 0x1dcc34c836986d2 0x1cec3ac817513e6)) (q (w 0x1e1c35848378a32 0x5fc0ba853b106e 0x180a275c67f09d6 0x1abc469838307fe) (w 0x1ab438c85ef0c2a 0x1ac434386a90d42 0x5d428c809909d6 0xefc33f81b302fe))) (q (q (w 0x13ae28188a68133 0x1b0429dc3830c05 0x18b4391884d07fe 0x13ac5848af70a32) (w 0x24a2275c6b10d12 0x1be41e683938726 0x1c743ac84b30962 0xe0c10683390e76)) (q (w 0x1c0c38086cb0db2 0x17be0bf85190d2a 0x83419c87fd0d2d 0x1b7c4f986c30dba) (w 0x213446986f28d2f 0xb1419c8a048f0f 0x14ec16687091406 0x140c3c383ff0912)))) (q (q (q (w 0x1d642db85a702ea 0x1c8c38c86150e76 0x248a3c3c5190c5a 0x126c0e183e30a96) (w 0x9340cf8129019e 0xbdc1b5807f0496 0x234c38487050706 0xfa421083ff082a)) (q (w 0xe041478ad8906f 0x1c741e688710956 0x1c1c10683390952 0x122429d82cd0e12) (w 0x140c3c384c7106e 0x1d642e285b702ea 0x182438c86150e76 0xc023c3c5190c56))) (q (q (w 0x24a42cc859b054e 0x135425984a70962 0xe0c29d86f907fe 0x1e1c36886cf0ede) (w 0x1c642e287590c2a 0x146434b87d90e76 0x19fc0d984eb0bde 0x138a180c099077e)) (q (w 0xcbc1ff8ac315fe 0x2522275c833109a 0x1c8c27586ef0a06 0x1bfc39d862d0b6e) (w 0x25ac34a86cb0db2 0x272c06744eb8252 0x268422884190f0f 0x25ac1d1812909d6)))))) (q (q (q (q (q (w 0xfdc37743a3877e 0x67c3a280d101b2 0x19dc1ff808d0496 0x15d430a80b711a6) (w 0x140c2808719154e 0x1b2c19c820d0a32 0x5fc1d186950e02 0xc043a8851902ea)) (q (w 0x2640d9867f0a06 0x213418886ac8133 0xffc30a872311a6 0x146429d87190c5a) (w 0x1a72180c17f0d52 0x1f5c27140998132 0xa0413d88a48623 0x2b4437f43a38a32))) (q (q (w 0x1b6436586f70ff6 0x1b641c188a7077e 0x146428186a90e06 0x3b21fbc3bf02fe) (w 0x27740fe81ff098a 0x13ae02f8503044e 0x1b7419c83a30ff9 0x13623ebc6df0db6)) (q (w 0x1c1441bc3390746 0x229628c87190c2a 0xbdc30d88370df5 0x14ec1c183ff114a) (w 0x20de28c87190c2a 0x231438a801f019d 0x1e8c03f86f5013e 0x186c1b7862f06fa)))) (q (q (q (w 0x1c2415482f70672 0x20dc32686fd0e0e 0x146439d85c50fae 0x11142ce409f8a06) (w 0x20a442c83470686 0x286c3ab86211136 0x1b2436886cf0d9a 0x1fec275809f0d86)) (q (w 0xefc0f281750a32 0x5ec0be81770d3a 0x19fc0d9809907ee 0x11160118164813f) (w 0x2a40688561021e 0x1efc0ff8501049a 0x13ae02f8519044e 0xce426c82810b59))) (q (q (w 0x185429d83ff0d7e 0x93238ac5190e32 0x2b7c10181290f7e 0x17c1ff841509b2) (w 0xfec0738ade8eaf 0xc74501875710f2 0x1c1c38482f70672 0x16dc3eb87150c9a)) (q (w 0x235438c86150e76 0x14641df850300be 0xe8c3d8853a8e0f 0x1b0c36886cf1436) (w 0x146438c86150e0e 0x23540bd817d02ee 0x1a7427583bf00be 0x19fc0d983f7013e))))) (q (q (q (q (w 0x5fc35d409f8132 0x150c1fa8acc87ef 0x140c11381ff01a2 0x1c1419c836889d7) (w 0x146439d875902ea 0x6d450f812e86d3 0x22f403f824b049a 0x17c27586b306d2)) (q (w 0x18ac304873b0b8a 0x1fec3588519077e 0x26404f83f70d3a 0xfdc3a8867f0366) (w 0x6cc33f8503013e 0x187c53140998782 0x14643a387191536 0x149c2d082ae813f))) (q (q (w 0x814224844710ea 0xa0c40f847d0412 0x1d642c785fd116e 0x1cec28087190b4e) (w 0x27e16d809f0a32 0x1b620d9c6310505 0x1a52157c6d70fc2 0xf3416d86f70002)) (q (w 0x21a425284df065e 0x1d641df82af0706 0x163c14182030e76 0x1b62157c5190a02) (w 0x105c067409f813e 0x19dc377826f04d6 0x137c19784350c4a 0x13c4252843d09ba)))) (q (q (q (w 0xefc04f838310d2 0x2dc38c861f0992 0x163c14182030e1e 0x27e28c82510a02) (w 0x244c43488b10c49 0xabc04f89f30d2a 0x14042c782830406 0x2a0204fc51904a2)) (q (w 0x15d42b089590336 0x7ac190419b8a02 0xe041bf88750336 0xffc271832f079a) (w 0x82416d808d08fa 0x1a6c36f87030cfa 0x2dc1418203013e 0x16dc3ac858f0bfa))) (q (q (w 0x1cec28087190e1e 0x13241df82510a32 0xabe05f870e813f 0x243a04fc09f0cfd) (w 0x1c6419784db0bfa 0x21a416d8625094a 0x1b0c36586d10706 0xefc1288519013e)) (q (w 0xbdc24e86fe813f 0x21a425283830c36 0x1bda1b4c3bf0db2 0x1c0c3658369114e) (w 0x1464281809f02fe 0x43204fc2510cfe 0x2bda086c00d032e 0x14fc046819b01b2))))))) (q (q (q (q (q (q (w 0x262c344419793e6 0x13ae426867286d3 0xda4336826b019d 0xf3416684870296) (w 0x137c1ff8419065e 0x13c4252843d09ba 0x80c0cb838310d2 0x163c30f87230506)) (q (w 0x1c643168b070eb2 0x1464281873b0a02 0x434067419784a2 0x234137826b0336) (w 0xa0c33e864d0406 0x1c3c2c780b7017e 0x14640cb869b0a02 0x43633f846d04a2))) (q (q (w 0x65e33384eb0cd9 0x272442183ff016e 0x9bc0a88995090a 0x18b439182510a06) (w 0x1064067419b8a32 0x66c1358b090a76 0x65a0cdc3bf02ea 0x180c05b83ff0826)) (q (w 0x1c8c0cd89951086 0xefc12885190c5a 0x27c33f810d0d82 0x436552867a813f) (w 0x65e4f9820d0db9 0xa0c0cdc7c10d11 0x94428c85010b1e 0x12161df85ef06d3)))) (q (q (q (w 0xf3433d83390cd9 0x121c166880b016e 0x1d64281826f02a2 0x1afa275c5190e76) (w 0x146438c861511a6 0x1f6429d86b107fe 0x12141b486c10d2e 0xefc04c867f013e)) (q (w 0x1aa450886a4813f 0x137c1978625086a 0x80c106843d0d5a 0x163c30f828309e2) (w 0x140438c84a50d4e 0xc0443483830002 0x1ac434386a10d5e 0x19fc28c83bf013e))) (q (q (w 0x2b6a000c09904a2 0x1b6429f809f816e 0x7a448043018a32 0x19e4252832f05ee) (w 0xffc51e84dd09c6 0x19dc10182db08fa 0x17f430480b70506 0x18ac38785b70b1e)) (q (w 0x146439d85010e32 0x1a5404f866683d3 0x19b21b4c2510a32 0xda40f486cb013e) (w 0x9441df85190602 0x2dc581409f84e6 0x27cc36c853f0dba 0xa0c3ad83cc83d3))))) (q (q (q (q (w 0x19ec08682db0672 0x2aaa180c5190cee 0x1e042c683390eb2 0x146418080b7050e) (w 0xda608681b28603 0xc0628c8301070a 0x1dbc05b838515ad 0x7a418086cb0cda)) (q (w 0x94428c83bf013e 0xabc31a409f84e6 0x8ac26e84f5159e 0x94428c80cf0832) (w 0x7a6138827304da 0x1e0419788a9019d 0x9440f480b7070a 0x7a6584827104da))) (q (q (w 0x234a157c51906d1 0x2bcc46b833915a6 0x146428189f30dba 0x2dc3874301877e) (w 0x9cc1288519055e 0x27e33f809f03d2 0xa142ce82050a4d 0x1404405858f059e)) (q (w 0x1a5428c83370662 0x14643ff8677016e 0xefc39c8677016e 0x5ec0bb817f0d96) (w 0x10641158a3683d3 0xabe0ba80cf0a06 0x163430b87590601 0x65c05b82850b12)))) (q (q (q (w 0x9cc12885190a7e 0x205c4694197877e 0x1c643ac8615079a 0xce428c85030e76) (w 0x10b40ac82c68603 0x13dc33a843d0552 0x169c3e284a50f7a 0xf2439d862d0e3a)) (q (w 0xce44e6830106fa 0x146433d8667021a 0x8401f410d82ea 0xfe19c86be8043) (w 0x43405b83850ffe 0x9441398519032e 0x16342968020821b 0x2dc1c28285001a))) (q (q (w 0x19b43b780cf0c7e 0xabc1df810d0d86 0x27c0ba817d03d2 0x1464136827304e2) (w 0x26434e82510cfe 0x3b2000c3c10002 0x5fc35d84c515e2 0x8c2b0816302ea)) (q (w 0x91406880a90a02 0x17c0fe81ff0486 0x26433f8519044e 0x9bc56f40218002) (w 0x8c3b5409f80be 0x91406880a90a02 0x6ca076c1fd03fe 0x94428c80ed0406)))))) (q (q (q (q (q (w 0xce42e940ed80be 0x1b2c38083a3016e 0x5fc28c86770e06 0x2b7a086c17b02ee) (w 0x27c4ca810d09d6 0x27e0ba805f077e 0x40c35d843b1309 0x88c56481ff0486)) (q (w 0x5d40bf809f0192 0x140c010805f01da 0x8600080990cfe 0x88c0ff810100ed) (w 0x9c402f80cf1592 0x264010826d04e6 0x61e0869d0002 0x13f2010c0b713dd))) (q (q (w 0x8cc3f54077873a 0x8a457f40998a32 0x26604c8000813f 0x3b6119851915f5) (w 0x40e19b82d50e41 0x8ea010c5190041 0xcc41c9410d83ce 0x9fc3ff880b0206)) (q (w 0x1b020acc51904a6 0x10ec35c419784b2 0x65c3e8823b021e 0x7f4280819f0a5e) (w 0x19fc28c822700be 0x15f20d9c0990002 0x3440cf81631522 0xa0c10181ff03fa)))) (q (q (q (w 0x163c02f819703d3 0x90e28c85010ac2 0x40c1c0837f0b39 0x96436f852702b2) (w 0x5dc28c825304fe 0x16ac34542af82f6 0xffc28f80c70c06 0x1c7426c84b30962)) (q (w 0x1b641d18339091a 0x1cec2db86dd0fae 0xc0628c87190c2a 0x12c41e682cf0ebd) (w 0x1afc19c86f90966 0x1d64180838310d2 0x1f6a180c5190e76 0x1ffc1e68281059a))) (q (q (w 0x185439d87590a06 0xda60ba85190e32 0xa0457e81030b35 0x40e28c85010a5e) (w 0x5ec15783010d81 0xefc121817f02ee 0x4358867f0366 0x25ac37f41b38132)) (q (w 0x1af2121c6d90f86 0x1acc3e182af92d6 0x58c01180a900fe 0x7f40cf81ff01a2) (w 0x158439d85c5044e 0x146431586090a02 0x2a2180c3bf00be 0x90c03f8237088a))))) (q (q (q (q (w 0x43c21d4243877e 0x1f4411d86f70727 0x67c0ff80d10486 0x1cec2e2822703fa) (w 0x1824280852f0ac2 0x90e0bf805f0c56 0x2a2c27e82cd1095 0xb43d643a388a2)) (q (w 0x1c6c0b28087010a 0x9fc1d186b90232 0x67c0ff80d104a6 0x14042b0822703fa) (w 0x5ec0bb81750a32 0x1f4457186b88793 0x5d412186b30792 0x7fc1df85190602))) (q (q (w 0x17c11381fd033e 0x15842c781e88487 0x9f43ff41e98a02 0xce44f1430189ae) (w 0x278a1e4c6dd0db2 0xe4c4ac4419807e 0x90437b81ff01a2 0x158a216c05f0a02)) (q (w 0x87c38e80cf094a 0xce421682030446 0x140412087010dee 0xce4180442d80be) (w 0x13f4252837d0d7e 0x10b435c845109f2 0x17c12081e90832 0x146438c86150a02)))) (q (q (q (w 0x146413f8ae68603 0x13e43ea81fc8833 0x1f2c3e8843d033e 0x67c1c9823a885b) (w 0x1404297805f03fa 0xa043ff4393958e 0x13f4252837d09ae 0x1bdc1c9845509f2)) (q (w 0x1b6419c8419085a 0x185402f83bf0e02 0x146431687c50e32 0x1f2c37d441982fe) (w 0x13f421e88250dba 0x9ec0ac83a306fa 0x146431687c504fe 0xdfc081415982ea))) (q (q (w 0xce41b488250702 0x5d428c86fb0dae 0x344222410382b2 0x67c03f82010152) (w 0x158408c87d1104e 0x1d4408143698a02 0xc0420c815906d2 0x17c1df85190a06)) (q (w 0x19fc04c81b30486 0x1b5a04cc0010d62 0x23f2081c6fd0706 0x7a20acc519016e) (w 0x146407681e980be 0x10ca121c2510cfe 0x2b8c35d43018a06 0x5fc0ba83690d72)))))))) (q (q (q (q (q (q (q (w 0x3b4113805f03fe 0x94435885190486 0x25744ad42438cfe 0x114418043a38352) (w 0x9dc33b43018d72 0x1bdc1c9833902b2 0x17c1b483010e02 0x5fc128851901da)) (q (w 0x19fc358817b02ee 0x404c81b30486 0xa0c0f4819a81db 0x94428c85010b1e) (w 0x2640d9824301da 0x61e080010cfe 0x1ad204cc0870a45 0x21404c40018002))) (q (q (w 0x3b617885928133 0x33a0acc32f0651 0x3644fb41b38286 0x90e19c871c83d3) (w 0x1bea13bc4011099 0x1c0a178c6ad0232 0x1bda180c5150a16 0x7fa194c6a90232)) (q (w 0x2f4330436980be 0x106614986ee8727 0x18ca216c34b0d59 0xf4416e864b0696) (w 0x8842b54435879e 0xb7450689fa888b 0x19941a58708890b 0x10b62168652898b)))) (q (q (q (w 0xf4c1e7838313f1 0x10d41c184c489d7 0x199419d86d089eb 0x13ae27a84ea8a5b) (w 0xf3c1e882db0e21 0xcec32e44f58786 0x14fe046824c8a77 0x1b443678a1b09dd)) (q (w 0x136026809a8a87 0x26aa04dc4610ea1 0x10d42758ad5132e 0x13ae38c8604886b) (w 0x267435045638802 0x1bdc51289688b13 0x10fc41445a18dfe 0x198419d86ca8b57))) (q (q (w 0x17be4ec86c88ba7 0x180e329833b0d3d 0x1816327833b0cd9 0x1aea01cc0110071) (w 0x18c635b86bf0ac6 0x13a0a9c15308bd 0xea4000404f83c2 0x19e603086548003)) (q (w 0x24c233ec05f0ca9 0xedc4b6468b88ca 0x1a5e1de8a8c876f 0x1cda37cc51712dd) (w 0xec43c547058a2e 0x1c1e28789c48763 0x21a21d9c3b314ad 0xeb42d947118a16))))) (q (q (q (q (w 0x16961da85a48b67 0x24721d8c5110761 0x145c40f43b5876a 0x1cde289885c8e2b) (w 0x1c423a3c5090e8d 0x145c2e843ad875a 0x1c4616e82c68ba3 0x168638085a10ddd)) (q (w 0x24ba3abc149019d 0xf8435b476b8106 0x1e0621f86e28edf 0x108e2e087b30845) (w 0x18c23c5c35d07b9 0xa4c36a47b18e4a 0xeda3dfc3211202 0x8c3a547c3859a))) (q (q (w 0x1f5e16f83b68fab 0x1a7e34f83390d45 0x1f6636383410cb9 0x1f6e074846b07f9) (w 0x1f8637583390da1 0x1d7a3f5c9cf0cfd 0x13b444b830f095e 0x256240fc25d1236)) (q (w 0x32c483482587d6 0x1fa61f087e8906f 0x1c0436583390dc9 0x1a7e34f86ac9087) (w 0x33a425c39906e1 0xb6c1db485d824a 0x21d610d865490d3 0x195243cc0bf1349)))) (q (q (q (w 0x2f4329489b817a 0x1ec643a87b0914b 0x229e02f8879015d 0x297c42c89290e1d) (w 0x2432454c7ff14ce 0x19fc0bf86b70802 0x22f616d89a29163 0x19aa462c8a71135)) (q (w 0x275c35848d5811a 0x283c32a48d78672 0x22c435d48dd817a 0x1c3c0a087069163) (w 0xc3c2ce88eb0a4e 0x158c38b8219042a 0xb8417187190bfa 0x1ac2171ca470ffe))) (q (q (w 0x235c17148fd86be 0x229c3d842e38d6e 0xf0c47e82e31162 0x95430e42e38d76) (w 0x86c443892709d6 0x1afa30ec7190b0e 0xae40d742e385c6 0x108c414849705fa)) (q (w 0x150c3f08a1b04c2 0x187c31586090c52 0x1b020d7c6cd0e32 0x6bc40544238b5a) (w 0x1b34364838307c2 0xd0c1a387e10d8e 0xf0c0f284230672 0x108e17b8a94835f)))))) (q (q (q (q (q (w 0x1ae435e819f0d6e 0x8cc0d7889d0d62 0x18ac30483c306be 0xb8c4e782e3106a) (w 0x5144e789b6835f 0x6bc0dd824b049e 0x1d320d7c6b305c6 0xdf416687bd101a)) (q (w 0x18ac3ff8a470c2e 0x2ac30e867c8a87 0x172c1e7838106fe 0x6bc34e86b70e32) (w 0x86c3f341af91ae 0x644071816c8c3b 0x6bc35946cd88ca 0x22a42cc8ae4835f))) (q (q (w 0xe3448f817b1252 0xce439087ff1146 0x1cec2db87190b0e 0x6c413d88248f63) (w 0x129421e824309a6 0xce412884fb09fa 0x18a42f687190c2a 0x5dc2b241b18232)) (q (w 0x1f4411f82150432 0x4640d8886b0e1e 0x1ec436f85430dae 0x14043ff852f06fa) (w 0x1fac19c848d0d42 0x8fe36a81e50d62 0x90e38c85871155 0x74a0d7c37b035d)))) (q (q (q (w 0x18bc47e41d383ae 0xf0c35986bd0d6e 0x11943f8454391ae 0x1ef644a87fe8acb) (w 0x1adc08c81b1104d 0x150a0d8c6b90d3a 0x1fec2a1c8d70f7a 0x16b40d886c08f7b)) (q (w 0x8fc3ff837d00fe 0x273c35883390cfe 0x1ef42a181af05c6 0x6ba11fc3c306be) (w 0x1a72048c23f0122 0x1ec61b086c10f62 0x1fc3ff837d0361 0x123411f87b10672))) (q (q (w 0x19fc3588543035e 0xb8c4e789a90122 0x24441a82e28123 0x2fc05e86328123) (w 0x6c646e8090835f 0x1ae211fc0b711a9 0xa4c16582a912be 0x18b4057875d0046)) (q (w 0x1adc35980bd0cfa 0xb8c1e1823f11fa 0x19aa0d8c0910362 0x23740478543816e) (w 0x24e20d8c0910362 0x231404847b187c2 0xbec07640918362 0x6c63c9854881db))))) (q (q (q (q (w 0x26a23dec7e30f99 0x1afa3f1c7650752 0xd4419247eb86a2 0x1f8e3f18688901b) (w 0x129c13380b30e25 0xcbc35e86c10cd6 0x1c4e3e6839b0732 0x8443898399098d)) (q (w 0x1f343f583530caa 0x1c4e3de87e30fe6 0x28ca3dec1a30e89 0x18450947138e26) (w 0x1c4e38987648fc7 0x1eb2412c18710bd 0x1be4323485f81b6 0xf741a8876490d7))) (q (q (w 0xf763e687130752 0x256a1a9c3531105 0xf541b8471381a2 0xf743e683a9064a) (w 0x1c641d4c7650fe6 0x141c284870087bb 0x1d9605f86408e33 0x12823e6c3a91145)) (q (w 0x20fa250c3a915c2 0x2e432147f3897a 0x25c20d7c1af0cb6 0x191a441c3a901b2) (w 0x20c2504887830e 0x3540f944a184ba 0xea44054895841e 0x1e063c086e49017)))) (q (q (q (w 0x1f2a44ec0290c79 0xb6c36c47cb887e 0x229e15488109147 0x19ba454c0b50c81) (w 0x5fc14148ab816e 0x231632882889163 0xe84406c3bb1019 0x25ec0de43a1898e)) (q (w 0x1c3a46bc3130466 0x2cc32a470f8752 0x6e442e48dd8cd6 0x15761d4855c91fb) (w 0x92a3f1c3c10fc5 0x1d5247ec24d11fa 0xb6c37b4907811a 0xea416582c90552))) (q (q (w 0x243e3c086ea921b 0x244e37780d90d29 0xc061808abb0dd5 0x1cda315c3a90c55) (w 0x1c7c27a47378752 0xf742e544f58752 0x20061d488008e3f 0x1c7448ec05102b1)) (q (w 0x1f0428983a90e7a 0x128c0cf87fb0d12 0x12ec35f849d094a 0x235c34e83a1093a) (w 0xc761d4831c8743 0xf3a1e9c3a907a5 0xea41b643cf8752 0xdae1d4836a86db))))))) (q (q (q (q (q (q (w 0xf421b3c3a906cd 0xea41e643d18752 0xc861d48320879b 0xc7a191c3a90645) (w 0xea41b7431f8752 0x1d0e1d4874286df 0xb22163c3a9058d 0xea416242c98752)) (q (w 0xb2e1d482ca858b 0x1ffa3cac3a90f29 0xea43fe47ff8752 0x1cf61d4873c8ffb) (w 0x17ea38ec3a90e39 0xea428045fb8752 0x18a61d486288a03 0x18b239dc3a90e75))) (q (q (w 0xea440d462d8752 0x223e1d4888e9037 0xc0a38dc3a90e35 0xea42ec43038752) (w 0x218e1d488628bb3 0x167a446c3a91119 0xea4390459f8752 0x235e1d4897c8e43)) (q (w 0x15ea396c3a90e59 0xea4461457b8752 0x15a61d485689187 0x157a38bc3a90e2d) (w 0xea4414455f8752 0x18861d486209053 0x291a2bec3a90af9 0xea4521492f8752)))) (q (q (q (w 0x25761d48a4c9263 0x1d1a3e8c3a90fa1 0xea453c47478752 0x25661d4895892db) (w 0x1542313c3a90c4d 0xea441345518752 0x861d48020904f 0x2a6a4b7c3a91605)) (q (w 0xea453b49718752 0x158e1d4856292fb 0x1efa2d5c3a90b55 0xea438847bf8752) (w 0x18c61d486308e23 0x13aa21ac3a90869 0xea404844eb8752 0x26161d48ab88123))) (q (q (w 0x29c2171c3a905c5 0xea447f498b8752 0x1cbe1d4872e91ff 0x2052121c3a90485) (w 0xb2c1698025004e 0xea614982a90bae 0xa44cac16f0cfd 0x16dc19049978046)) (q (w 0x267e28686c0933b 0x12f4067496b92d6 0x25ac35e49a1893a 0xee61dc837092d7) (w 0x1b224d4c93b1305 0x1b0a1d9c2a90766 0x103a364c6d5076e 0x26ae23e847b0282))))) (q (q (q (q (w 0xd161a283490b39 0x157a1a4c1dd0459 0xf4a2afc2a90232 0xaec23d475b8eb6) (w 0xb842e585fd07a2 0xb3c1c083d08577 0x24ce2328932936f 0x57a4e2c2db07a5)) (q (w 0x118c40949cb81e6 0x214e429814f1027 0x27223adc75b0f49 0x3ec207445388a6) (w 0x27264e58a6a8f4b 0x272e2c7856115d1 0x31c10282530505 0x35c08881170a46))) (q (q (w 0x15840b1816101a6 0x1c7c1e649cd8b1e 0x187a38fc5110672 0x1c6a4e9c4f107ba) (w 0x144c12149d78232 0x27661de89928487 0x1db61db876d1065 0x233a4f1c0e907f9)) (q (w 0x129c3f348cf805e 0x250606889408fcf 0x7f2400c2f71001 0x2c2c0fa49e7843e) (w 0x259a4f7c5030a52 0x146435a496785ee 0xa4c1fd86e093f7 0xb344d143fb8a06)))) (q (q (q (w 0x283617b836e940b 0x10a250dc1d909f5 0x182c19145c38b86 0x1ae41f085e48c17) (w 0x1e763ce807a8bcb 0x141450fc3bd13f5 0x6344a38932944b 0x22fe4c488be928f)) (q (w 0x1afa4c4c1a90d51 0x145c35d4a338a26 0x10f443e85b4946f 0xf8414985e71066) (w 0x21f617e836e8bcf 0x1aca521ca1f139d 0x290435b876d06e2 0xcbc358863d0052))) (q (q (w 0x290c33f82e9059a 0x287c2898a330fd6 0x144e35e89fb07aa 0x12343b6c96b1465) (w 0x24e2289c5131487 0x1f1433f83f302ba 0xf842da84650e46 0x20cc41585e70526)) (q (w 0x290435986b70552 0x144c19786b90d62 0x27ec51983510d7a 0x27ec4cf8a1f1096) (w 0x16d623084328a27 0x290c4cf809b0a25 0xe7c1ec4513946e 0x175c1f085a287b3)))))) (q (q (q (q (q (w 0xf8440d45a385ee 0xc9435845e78552 0xbdc2898a1f1037 0x11fc282476d8eda) (w 0xe641dc447f87ae 0x287c42586b28773 0x1db64fd876d133e 0xaa41f085c306cd)) (q (w 0xe6435c86b30d6e 0x10f424083d706fa 0x4c28d445188a2 0x1144279847e8903) (w 0x1db44fd896b1062 0x287c4cf8513146e 0x11fe2da86b888a3 0x206c1dc86b30b46))) (q (q (w 0xb3426d84a50d6e 0x206a1ebc96b07ae 0x1ae435b86b30b46 0x120e2418751059a) (w 0x1adc35985e70d71 0x25ac3b6848308c2 0xf5c252839906fa 0x144c51b89fb08a2)) (q (w 0x144c26d899f143e 0x11fa1ebca37147e 0x206c149849507c2 0x104c1ff84a50d6e) (w 0x1adc2f2881a88ff 0x13dc1be83990d66 0x104c23f8a2508c2 0x25ac22883d707fe)))) (q (q (q (w 0x28dc289899f143e 0xf5e51989fb0eda 0x2282228c4631071 0x189c343447f87ba) (w 0xc8a241ca590d4a 0x184c338449585ee 0x18b2279c3d70d46 0x1e8426844f78f42)) (q (w 0x1282268c62d08fe 0x16dc19144a18716 0x168e0bf847e8a27 0x18a21d9c3b3058d) (w 0xf5c38745b592ae 0x17963ae862c8b87 0x18b22f3c8650a01 0xe0c1e7470f8fde))) (q (q (w 0x105423184888edb 0x1fbe000835a882b 0xd2626d834909c5 0x20b226dc7c50c59) (w 0x20ae21f850907ba 0x128a416c2db0e8d 0xef400048338372 0x5b6077816c9073)) (q (w 0x2782425c2510b85 0x168a432c3db059a 0xef446445a38a2e 0x23261eb83dc9143) (w 0xaa449c849306dd 0x33426089be92af 0x267e01780a892d7 0x29ea206c0f90819))))) (q (q (q (q (w 0x84438e41e783ce 0x278610685e6937f 0x1c3a4fdc07f06d9 0xe0c405470f8552) (w 0x28961eb8500943f 0x28ce19883370b39 0x20622ebc5e50bad 0x167240cc5870c2a)) (q (w 0x240251bc2d705a2 0x1dd619d83d30eea 0x28fe28583951015 0x2d4521c2570b85) (w 0xa4c4ce873a948f 0x29360c387cc933b 0xc724e9c25913a5 0x11ac171431d902a))) (q (q (w 0xcbc1884a578a06 0xf84315899d0bc2 0x136c21743118526 0x296610686ac89b7) (w 0x18a22aec55d02c5 0xc643cc4a5f87ae 0x298e0d4871a8f33 0x12d2535c17f02bd)) (q (w 0x9644e984ed061e 0x1c5225ac3dd0c3e 0x1d32276ca4f0a56 0xf6a295ca8b020e) (w 0x9cc29f474d873e 0x29c613988568a7f 0x1acc17b8ab51201 0x18ac3d9876906f6)))) (q (q (q (w 0x7dc028819f0c52 0x27a453bc1bb0d7a 0xf5c53b4a7987ae 0x29de4f480a1014e) (w 0x264c235876f0d71 0xcec05e872094f7 0xdf44324a7f85b6 0x1e542fe88010d82)) (q (w 0xf7403f8783048a 0x19ac0598a7902fe 0x29dc53f86b5126e 0x6ec35e89e90cfa) (w 0xc42122c3d70cfe 0x20d435b86b907ae 0x14412286bb1482 0x6ec35e89e903ee))) (q (q (w 0x1294516831e848b 0x1ad426f82f70676 0xefc1de87ef0d66 0x1440cf82450d7a) (w 0x19f44d881bb03ee 0x182c24d424593d2 0xa4c49586b305ee 0x14142358a7b0d6e)) (q (w 0x1af44f48051033e 0x6ca0ddc2450376 0x5cc0b8835b0fda 0x9140dd8503077a) (w 0x6d453b89b100be 0x10ca0dac1f903ee 0x1b820ddc50308be 0xcec31941f78f36)))))))))) (q (q (q (q (q (w 0xc461eb84f6848b 0x11f21adc2930929 0x25a436b445f89ee 0xf5c39d44958db6) (w 0x182e2e986e489ef 0x125624c82f70929 0x1b9236bc17f0e05 0x279a324c64912e6)) (q (w 0xb6c38141b7836e 0x1e6e16d860a8db7 0x1aea3f6c2a30f49 0x15c19047ef9482) (w 0x67c4b348658676 0x25a60da81fe92cf 0x116c4b9c0cd1319 0xce41e7445b93e2))) (q (q (w 0x28b60c98488931b 0xca24b4c96903f5 0x118c2b24a7782fe 0x22e628688b88acb) (w 0x1ac228bc517149d 0x142c3b64a4f8782 0x24ae1df892a8edb 0x2424e2c5151389)) (q (w 0x141c3f340918a22 0xaee28a82ba8a0f 0x295a3a9c7530d61 0x14ac2de47e788ca) (w 0x13b628c84ec8a57 0x16aa22dc45b08b1 0x143c39745098a12 0x16f628c88fe8b57)))) (q (q (q (w 0xfe2143c3d7050d 0x5ba20bc41701ce 0xf62397c12b08d2 0xef43a643d9877a) (w 0x24626480908e9b 0x274a2b1c50f0ac5 0x14544c5450d8a1a 0x16c62d8831e8a2b)) (q (w 0x1e7a47fc0830ce1 0xecc364479f8292 0xd9c03f8a5a8767 0x1f5c36a46c986de) (w 0x262e36186410db2 0x274e33885150ced 0x1a8c36984a10ce1 0x17943eb44a18dd6))) (q (q (w 0x1ecc24a86f08faf 0xcec2d644958b6a 0x14b41c186588de3 0xc4c1e983d10676) (w 0x229645286a294af 0x10ea0e9c1d3019d 0x1ab252dc0cf024e 0x13f253cc6530436)) (q (w 0x8c2510c2711442 0x29ee3b881fd0002 0x1b7a4a3c503128d 0x243c38749d593aa) (w 0xc0618086d30dc6 0xc1602483051101 0x1b94374870d1221 0x296434347898f12))))) (q (q (q (q (w 0x1a5410687009103 0x29d40a887f69223 0x296610688b882a3 0x1aba53fc5150db1) (w 0x99e3c9866904ce 0x1e4e33288190e05 0x29f433880b50c85 0x29f616d86a89033)) (q (w 0x167a540c4bd0939 0x1272159c2c50566 0x299a25fc0cf097e 0x167e1e783d305aa) (w 0x8ec00c81370241 0x1bc1914121847a 0x1bea037c2f710e2 0x11fa09bc6930f76))) (q (q (w 0xeec40d47bb87ae 0xf5c30d43bb8d62 0x297a541c2f71037 0xe7c3354a8b8b82) (w 0x2a4615482c6951b 0x1e603e81db00f1 0x291a0edc4bb0ff1 0x46441347f982fa)) (q (w 0x178c2ff8954952b 0x19622ffc7b30b7e 0x187432c4a9b8416 0x18761eb86c30dba) (w 0xf5c14285171221 0x1af417b85b49543 0xf5c40486b30d62 0x6d40cf88d9094a)))) (w 0x9c427e81490492 0x5261de8371077a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123160269013145),(16,53330273763357),(28,6494010602255776071820),(31,136345952133207),(38,6936786505969716887692),(39,16442949781),(49,999917878961954969),(55,103367400738063147178860569),(59,1139540462795194525),(60,972877035583225992),(72,1035949972367810657),(76,1824007880823758854),(77,16980517099),(79,136901614207129),(98,21269960392203468486235826836610613295),(99,222104838832168),(111,10847144907794660253719),(118,34759827421229969580310534),(122,891425031574052344718489616454),(129,9298212975316300472413),(132,127008559800489),(134,94902890714780953148211239),(144,6368939076971017257972522568499240),(155,792356587177355434948380983328),(164,626472924439910992315493572781),(168,1139547611231649965),(169,138554573168781),(172,14429634649),(173,130845172359183),(181,6715407572583371309198),(182,71939572589096243238879400),(196,33851841631294956146851856),(203,16911933499),(204,131953275027600),(205,16644489273),(206,1080963428250878096),(215,123155504037921),(216,94909974701381909530165295),(217,98967926169768),(219,1094475326912929942),(221,1135039063265108140),(222,16308977846),(233,1139531664017686696),(237,1139547611231617193),(243,59822521210098784730594229708680224808),(244,108203104088588605979025455),(251,8634112177563386011744),(259,1842038771873669164),(287,102814739865633),(288,130872972157213357795311663),(289,9335043359741414146080),(290,5608458770086332391440),(301,11585118260682304167978),(307,138550948626493),(308,37478951172067865624117276),(315,108203325476538537428312111),(316,1135011022027235484),(323,175925887369248),(326,220457719136328),(343,16980582514),(345,826975986208353579167042306118),(349,15200626076826045120544),(354,183623811153990),(355,183623811153934),(356,183623811121166),(357,183623408467982),(369,74962256289212361784426593),(376,9150639005135377129515),(384,76171182126842491328790570),(385,846853145309220565352855535686),(386,34457669766817254566592539),(392,369),(398,6936809416135599331503817682403334),(399,1540279456911474710),(400,1540279456911376406),(401,1540278906820018198),(404,8855491099955487432747),(405,139104529850546),(418,1837521980254421017),(420,9187523502580377649304),(422,36271058496239748084465688),(425,15101255833),(429,12618090917005437362198),(431,1117015867790123191),(435,1558296054712647754),(436,101167352037529),(437,1558296054712647706),(438,1558296054712582170),(439,1558295504352788506),(442,122060556427291),(443,1139532766213546138),(455,1837521980522823709),(457,1080947480969617441),(464,133605495619799),(465,6369444173129812637842476311650351),(468,826976288808747869547623153681),(469,827018908498896212193383628870),(470,563013731606028348),(471,12618009843415447429145),(472,1585333595798052896),(473,100953940049995807582715918),(474,1558304301117038618),(475,1504258906229702670),(476,16980386011),(477,15101263958),(484,5132063720526950969898954687963184),(486,12987084341976316444752),(487,12987084341976316444704),(488,12987084341976316379168),(489,12987084341976047943712),(491,129),(492,139103322177693),(494,3383424),(495,123709555343453),(507,16106528815),(509,70125962683387496823971911),(518,33853797224871843798065196),(519,36271648864101102147436584),(522,1085494517749383337),(523,136904701305001),(524,1080990361923018823),(529,111829881547431942942285874),(534,9150422813660022513722),(538,7140032177226632102037444595818528),(541,15772410026),(546,1139547609419407541),(549,33853944816841031007174696),(550,37480722275694266527842348),(552,1121528813870317737),(553,9187564045425672847533),(555,1139543211641249949),(557,8929305125893824798902),(559,576522881690370096),(571,1657393389933232205),(575,70372502667296),(576,1751915099662180358),(577,6125867125761287662362824324538382),(578,8043483056850581823569),(586,69290918202838283242896288751320490034),(592,623995230308496479277219315808),(596,113643749955256794804297784),(602,921066079466777105720622407732),(607,139104529776808),(610,9298275989428407902297),(611,16913465587),(614,63145794043468081231188187460934246448),(616,38690090848689662831493152),(621,576519582752784426),(624,1121523865060548665),(626,9187577554574884929689),(629,576527279736946744),(630,4169450602748455542816),(633,96722330548270654896406560),(634,74962255937879908031365152),(635,428),(640,3539072),(643,113643639274792352479641625),(644,563013732679901276),(646,68726725247035),(649,1932092074401251350),(650,62128917250080),(651,1441214007192444960),(653,213856219643910),(654,13651153631026661179442),(655,213308745809960),(656,34456525915544702910005266),(657,222652312666118),(658,224851335921670),(659,224853617901608),(660,3449143),(661,9335137998013805789329),(662,9298122867041077305433),(663,3547451),(664,13688047119174080364604),(665,3514641),(666,3186967),(668,3186971),(669,8486186877131357364311),(670,3350811),(671,139100771664029),(672,3350817),(673,10469777441),(674,132503232192687),(675,220455571390504),(676,11585037196439035723823),(677,3187043),(678,1139547611231617208),(679,162181455118376),(680,31133049948863736691679246),(681,3350823),(682,32038674276311596202786826),(684,164378196393990),(685,427446165326031897868702185011335372660786),(686,576487143736918030),(687,32342123342433154566053902),(688,3547439),(689,544997684231733304),(690,1085498914118189206),(691,213310893555784),(692,53330005327897),(693,1139547609419415733),(694,3383607),(695,316941969902793790644325449754),(696,31435871654542306642878486),(698,3547447),(699,36269877760486248263516184),(700,3350841),(701,4722884455657577693222),(702,576493741612089370),(703,32340979549718945017839630),(704,122056126611479),(705,13208332681419566800943),(706,1441220604195176496),(708,8265123232005697019962),(709,139104597278781),(711,3547457),(712,53332488683545),(713,3099395317538511470598),(714,15973834795),(715,218258695880776),(716,3318099),(717,222656742391880),(718,224306009833544),(719,123323420685049545634807840),(720,7505115550093248009750285254524978),(721,62126165450784),(722,576510785049116686),(723,3514703),(725,544997684231667760),(726,563003285842886688),(728,5131994359914411246737366922297366),(729,2596433184796295188168745448374294),(730,576524531696025650),(731,3514711),(732,200666509836360),(734,4464621025927824343072),(735,3416379),(736,3416411),(737,4026925088),(738,3514715),(740,1824024375511933004),(744,4169450602750603026464),(745,8855401009271242760281),(747,4722848424660730306640),(748,7708172398800220013494626989596701),(751,9335169526511208620205),(752,3449191),(753,11585073225236054728730),(754,2744448),(755,70372771168288),(758,3416427),(759,8634085150470546735193),(763,37783101318056363772248104),(765,4612231017761558331496),(767,8458391268877788209022059355234330),(768,10335993871),(769,7896044216647773003834),(770,7895909108658951888924),(771,8781704123664878059662),(772,3449203),(773,8855446079355061403737),(777,11806492700365767835677),(779,3449209),(780,7261399777570449922909246547361830),(781,576519582350270546),(782,113648177610738079072419930),(784,563016481593065532),(785,1053945129088696474),(786,62128917282904),(787,4722830383871055749134),(788,3408000),(789,3440768),(790,3473536),(791,4722884453457749278807),(792,9150666050922934370360),(795,131953073455153),(804,131956428898385),(808,136351656902713),(817,1117015863091470423),(828,14429642776),(830,12282159128),(833,1396207697464320022),(834,9150639005139001606187),(837,132502896590993),(843,132506252443793),(847,9150593984536695742522),(853,4908922549543368172693783256186894),(868,104579020079579251822182474),(870,1085468127255675049),(875,1135039055814598703),(877,1135039055814991953),(883,846824135148410040490903928854),(888,4612122917624860639257),(892,202317723664401),(898,1441214006924009504),(899,13577348635934797389872),(901,1504264404458881094),(902,9150621011627119288416),(903,576520133112717354),(904,1504255606821888014),(905,11437733490063571353655),(906,1657386792527863855),(907,544999334170386520),(908,136355549028477),(909,576493191252230170),(910,576527280542253112),(911,544988887400505424),(912,576514084523606048),(913,3481959),(914,136349643120727),(915,1802459),(916,100615380738099),(917,136355549921511),(918,563012083009781840),(919,1058448728581857422),(920,1058448728514674830),(921,37480722275684918531293224),(922,11142297321521979711530),(923,66524144861216),(924,8855419025868775497821),(925,3506304),(926,576491542320398358),(927,1080949679992578107),(928,11142315338119512449038),(929,124523824041332732282142752),(930,1396182408629731366),(931,563012083009585200),(932,139104596893867),(933,15100723342),(934,139103322112157),(935,1121523864993988761),(936,139104396099819),(937,10268819542),(938,14429667481),(939,130304208887976),(940,3514721),(941,316941969755170280864213106705),(942,3481935),(943,3099395317540793450536),(944,8781690611216795689130),(945,3481903),(946,981863890114265121),(947,1445686270402904086),(948,3449175),(949,316941969865886788397945847837),(950,12987070831177367224352),(951,126451555590243),(952,1040432131183337622),(953,9150593984536427307062),(954,2596433184796258276661797782233110),(955,3416445),(956,128105185640615),(957,1117015865104793657),(958,1949921),(959,9187573042176412975271),(960,8855491120847081283680),(961,12550627418),(962,9298280537558256320614),(963,9335174027359171215528),(964,931005871798895180185370263648),(965,9150598492536249647256),(966,132506654728361),(967,1040432130981970062),(968,8486484121853924925523),(969,68460353539465616126322581170297700384),(970,68722698223645),(971,1035930179346415677),(972,886401642303803699714391851031),(973,72543814282076662012780625),(974,7969822200590723391638),(975,614091106047866501526417924264),(976,3481969),(977,1135030266030686301),(978,36271648864101102483046444),(979,8486484158686758821927),(980,102816753819802),(981,17833685210871661313736710),(982,1918659564040838266886),(983,32340684347767820887670790),(984,13355960682153648021546),(985,3416435),(986,11142315338119445266446),(987,136349642858551),(988,13208332681418425950255),(989,3758489632),(990,11437526324480443850790),(991,103371644061172647422779414),(992,16643465271),(993,1504317181419773966),(994,3481963),(995,8781492448434943377550),(996,1071952929991499918),(997,109412398870107955571154991),(998,68723436552224),(999,139102986403949),(1000,4722848401019082522671),(1001,186372858675272),(1002,15100723215),(1003,4722875446258225520654),(1004,8486466127797655748697),(1005,15503646895),(1006,131951059410991),(1007,14020088508102268911676),(1008,9298167937122211668057),(1009,118209245290641),(1010,9298280542513844240600),(1011,9150661521487938191457),(1012,108203325485551235583762519),(1013,123709622509688),(1014,36271648864106050285371436),(1015,16711999600),(1016,1035928531555958934),(1017,9187573055923462799541),(1018,136905573728361),(1019,1139547611231781084),(1020,32438747373585),(1021,16308986039),(1022,563016481593032760),(1023,576514084792107040),(1024,4722884447410435317786),(1025,9298276025712023183453),(1026,563003285842837578),(1027,3357685765020355543046),(1029,576514084792041504),(1030,16711950551),(1031,1004402780179947574),(1032,13356005721448725102666),(1033,1121528813870252208),(1034,27506272503542194532073478),(1035,1085498363892015185),(1036,123155772473377),(1037,58830046847058),(1038,13577312604388663763017),(1039,34714700495735221733825297156590293775344506044445),(1040,14698127502),(1041,1585329197751697440),(1042,1657395039200706577),(1043,576493741612023834),(1044,576529479565672540),(1045,563013732679901244),(1046,563012083009724464),(1047,1121530462130856089),(1048,16175128798),(1049,16308986037),(1050,16175161566),(1051,8929061902373466005673),(1052,14966702233),(1053,136905506611381),(1054,15772475614),(1055,1121530463808970968),(1056,14899331095),(1057,9150666047630171045977),(1058,61147003124512628533347499552801423432),(1059,1949915),(1060,16175161563),(1061,12683968544),(1062,13208337187767973240879),(1063,1139544862251368668),(1064,12322934004627232448586),(1065,1121528813870252205),(1066,11806425144171730042905),(1067,103366643826845),(1068,224858516987944),(1069,195164521971718),(1070,842272098110234792),(1071,255032272741467601822619418634),(1072,264944558653512676857186967592),(1073,1504258905759424519),(1074,12618009843414642122777),(1075,15101264080),(1076,12322934004627232448526),(1077,13577857559735456055400),(1078,15101296856),(1079,15973834861),(1080,12618090910408166268998),(1081,27506272508045244336586758),(1082,10201538617),(1083,13577366650333239771233),(1084,96216864792609),(1085,940909693458729988909940834361),(1086,12765664862996902658067),(1087,1769687),(1088,1116994974383554617),(1089,4722830383870988599310),(1090,37480832969660159670714408),(1091,1053921485226065969),(1092,1103484725190959258),(1093,12619077197077225750535),(1094,183624683593798),(1095,15090940898555117887506),(1096,16175128795),(1097,14765744282),(1098,11437526317883373985814),(1099,1630361895557636173),(1100,198465338834984),(1101,10201341985),(1102,9664061455),(1103,1089973926376063130),(1104,15101263953),(1105,1080983763846643793),(1106,1008908581313396769),(1107,13356005721448725102683),(1108,981863889644036125),(1109,981870487184031777),(1110,14698127510),(1111,1089973376687325334),(1112,11806492730052850417711),(1113,136905572950073),(1114,12987070839973862924320),(1115,12987070831177098764368),(1116,1441220604195176480),(1117,1441220604195110944),(1118,12322934006826255736902),(1119,8929070911222122463402),(1120,17531343052985563827470346),(1121,576524531696156754),(1122,96723215973969597569564704),(1123,15772475617),(1124,413),(1125,896344759033901351275193958474),(1126,1747430194484248616),(1127,96217334947867),(1128,225331384385906642157557702662),(1129,13872496536165609562167),(1130,12550627356),(1131,68723436568618),(1132,139104597278893),(1133,1094478076094898330),(1134,10470228001),(1135,1139544862318100653),(1136,123709555400912),(1137,130857655812270),(1138,15503974566),(1139,13651153627726985224245),(1140,11437499272096421175318),(1141,224857711607857),(1142,13208413748962376736809),(1143,297140974715045566830726447156),(1144,63140926257734053179022696360545189960),(1145,1751928294405693446),(1146,205064556347464),(1147,13208332681419164295238),(1148,1121523315305160857),(1149,1121529912375025817),(1150,8965964399368870363290),(1151,8264843959346414444571),(1152,12618090910408166268950),(1153,1504264404458881038),(1154,1072111691360620170398830813226),(1155,118210050629785),(1156,122058072858766),(1157,1657386792259428400),(1158,100954161428872561898864654),(1159,9298240005718076661856),(1160,1117024661197946937),(1161,8855473083357954695207),(1162,981863890114265169),(1163,9664847919),(1164,1058448728716075162),(1165,114852675792881974466011165),(1166,14429134871),(1167,1441220608355901472),(1168,921139219441970303187357696050),(1169,213308745850927),(1170,13429788193594314203180),(1171,11806492700365566509081),(1172,222104838873135),(1173,1794235),(1174,102816485294234),(1175,544988887132012576),(1176,544988887400448032),(1177,1085463729074946190),(1178,8892402596457726746766),(1179,123707608768654),(1180,1630361895557619754),(1181,128108541165735),(1182,1040428282691272873),(1183,8265118744350733107257),(1184,788223402808057895),(1185,6125438744705404038538038238920710),(1186,1040432681274695830),(1187,8892375601248845799566),(1188,130857387344046),(1189,981868288160776225),(1190,11806492700365230940177),(1191,126447528566823),(1192,8929260061856581927062),(1193,9335151502766045102236),(1194,111829918476942290041921591),(1195,896373164769245056595105497114),(1196,576487143736950822),(1197,11437499272096421175334),(1198,28455182449),(1199,132506923253934),(1200,136905573990457),(1201,16980336797),(1202,8486511180284925698087),(1203,73752739570232999381983283),(1204,1121499123901980838),(1205,9335174029561348718773),(1206,563012079788089376),(1207,544997681010171936),(1208,62126433886240),(1209,9335142475223409205418),(1210,1008892086827352125),(1211,122058341326998),(1212,132506923163821),(1213,1499222),(1214,4722884429816101527578),(1215,17531121683048928624328710),(1216,9335169527061367193780),(1217,1085464278964977830),(1218,576491541783379985),(1219,102816283992218),(1220,8855274888140710928435),(1221,827016490278295077665666449422),(1222,106390195037559124419862560),(1223,788223954242453654),(1224,1139541563380457645),(1225,15772401839),(1226,1071953479747092526),(1227,1071953479746068495),(1228,15503966383),(1229,1914087023149891622),(1230,576517383058546710),(1231,96217603424401),(1232,136905506521256),(1233,1504261105521393734),(1234,11745222672),(1235,14698602683),(1236,72846377850447738093035690),(1237,500916914189722934589693033385873897816104),(1238,15772115119),(1239,1761430),(1240,1761463),(1241,16175161514),(1242,14429667478),(1243,12987084341976249245728),(1244,1139547611231781052),(1245,6494028618853308809352),(1246,3357699280217485934598),(1247,4722911482202137485337),(1248,136904298954905),(1249,8744797145060078903469),(1250,1585329197751664672),(1251,13577348635934797389871),(1252,6125540257300004097690147737665578),(1253,1072111387911986396603986739214),(1254,1072094761824330511264897974286),(1255,16175055023),(1256,1117015867252736089),(1257,8855446047464928575516),(1258,1135035763588563019),(1259,4722848400468722704410),(1260,15772426415),(1261,1071984816164249742),(1262,76171514199768713148104873),(1263,8560298174177856389209),(1264,576527276783886368),(1265,130857387352239),(1266,1080963972637270070),(1267,824258249557745814),(1268,12282159190),(1269,10268893238),(1270,16040779926),(1271,15533198964176602939414),(1272,131957302050987),(1273,122607761047606),(1274,15503990959),(1275,13208386729564038815782),(1276,1134986279256858705),(1277,1558330689396105290),(1278,71939831077705953421156518),(1279,1008926170479853643),(1280,596759038655941526813286981798),(1281,1135033558256771143),(1282,1504317181688242246),(1283,9150666055327893749926),(1284,9298276032309361516649),(1285,123706803404945),(1286,12765664862997775466522),(1287,122058072866969),(1288,1121530463808970936),(1289,122057535963281),(1290,9298240007917838631082),(1291,15101296848),(1292,846818694760842776950768074774),(1293,1139544860908789941),(1294,10335928343),(1295,4722929486155488034848),(1296,1139531664554606765),(1297,842273747646120104),(1298,432),(1299,18438258805648117498970122),(1300,13872496542763753201720),(1301,6899906535768945041562),(1302,8892402627796626956433),(1303,8523238036351483216022),(1304,1139513522210095258),(1305,1837521980254511180),(1306,824254950418882710),(1307,224307956056145),(1308,136905372844263),(1309,13355924648406678847503),(1310,1139547611231748280),(1311,563003285104230429),(1312,16712081639),(1313,32438814507037),(1314,123159933321309),(1315,32438814482449),(1316,71939720181063231424790670),(1317,9150620988537844391975),(1318,563012079787966481),(1319,1826902),(1320,11437247068317056942099),(1321,76170591758954743282745492),(1322,1062225701984066208323351543830),(1323,7140032168157253376597763792961568),(1324,11806479223651947700256),(1325,1058468520059592872),(1326,15100756110),(1327,416),(1328,36272091640024608841080881),(1329,4722884429266077171738),(1330,98967926202513),(1331,1837537373954220104),(1332,6863017558368784269427),(1333,1360149213027319846),(1334,122057535996049),(1335,1914089222441812010),(1336,139100771729565),(1337,8781686107067345354894),(1338,1139547611231649980),(1339,8855491099951259574315),(1340,1116994972370288697),(1341,5030609577711838081359729759944854),(1342,1080966171660525626),(1343,8855418993431706009632),(1344,16712097973),(1345,517972787194454103),(1346,15099715599),(1347,61479310120983581885907971940762877992),(1348,11142099159290017587238),(1349,347),(1350,139103322218524),(1351,132503232192657),(1352,1504261105521393678),(1353,139104060121269),(1354,4722848401019082498074),(1355,7627107077052457967525339045756980),(1356,13429788193594314154028),(1357,981868287690743863),(1358,1585388572453380128),(1359,1010270902270517682980094640178),(1360,96723216235194864068059168),(1361,1360113478899417105),(1364,4612231007314721300512),(1365,106394622792077815088644128),(1368,1071953479478657070),(1374,9187577550176100221080),(1375,8781492448434943303822),(1376,8781474434036165386382),(1383,9187564045974891733137),(1384,4722884455656839667799),(1386,9298140877039728304144),(1391,6899906536868456636566),(1398,1121528813870317752),(1402,134702188298408),(1412,1826906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577048,get4 s2577048 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577048 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6437b84230ddd 0x130a0dac6cb0dfe 0x52606688d90292 0x9c622a81290871) (w 0x1ae435e8ad10d61 0x9c41cc837d0d66 0x1fec4d883d70292 0x9c60ee8a1a8293)) (q (w 0x130e0418257104d 0x192a37fc839141d 0xef401786e9017e 0x1c82404c0ab0152) (w 0x2b7a242c7ff090a 0x2a2428f48d9946a 0x286e10282091246 0x2a2608b802b1105))) (q (q (w 0x10a2528c05914a1 0x33a158c2b10572 0x29d42a681db03b2 0xa242c288a483b7) (w 0x142c414454d87ae 0x193c05b865a9053 0x2f405986708c9f 0xf84352464f8c9e)) (q (w 0xce43904aa58d4e 0x2ab608c8734954f 0xff2557c3d70bc9 0x5440ed4ab388ce) (w 0x6414b859283b7 0xa6c17e82f31272 0xf841da82cb0562 0x1d741548a910c36)))) (q (q (q (w 0x1cec2e2862d0f8a 0x13ac18c81f28537 0xfbc1f385dd040e 0x14042ba862d0e46) (w 0xbce1c1871e840f 0x2ee16e80bb0e41 0x1b9437181f71195 0x125624a862887df)) (q (w 0x1c7e32284230c8d 0x232e39d872114a9 0x1a8c372896d0dd5 0x202c239850c94ab) (w 0x32c0ce4ab58f9a 0x5fc268892e833b 0x3543cc84ea89a3 0x15d4200820f112a))) (q (q (w 0x2a42107c50f0a02 0x1b82287c2df0052 0x1fd41f8453b8a76 0x142e2858a1e8f33) (w 0x1e7e232879f1351 0x123c25ac6110969 0x96c21588d711d6 0x14bc4ae87c5087e)) (q (w 0x1fd612c882b0a02 0x11e225ac8eb0969 0x235c3fa848f11de 0x1f143d0825b0856) (w 0xc3c280852f12ba 0x143415b82591056 0xa8c430448f887e 0x11e410482b7091e))))) (q (q (q (q (w 0x25743d085850e8e 0x20ac18785010b1e 0x123e21f850d04b2 0x109e2d384270589) (w 0x148c16480030641 0x20441b1804905fe 0xa7c15284270936 0x1cec2db85a70b3a)) (q (w 0x18a43d9895d0f8a 0x20ac187846d0e32 0x47421f850d04b2 0x103a17fc5af0d5a) (w 0xbfc145889707c2 0x14344ae87c508ea 0x1c6421f84b511d6 0x60406386ad08da))) (q (q (w 0x28dc396428b830a 0x12d40d485e30516 0x14bc24787f511d6 0xc3c23687190a02) (w 0x10fc28682591056 0x2022145c6ad0df6 0x15f417fc05100fe 0x68434288b903e2)) (q (w 0x163c145825b040a 0x1c64280852f0aea 0x686356825908da 0x186a12dc29310c9) (w 0x1672145c38705de 0x1ffc390837f05aa 0x1cec3ac89b7068a 0x5ec10b847e868b)))) (q (q (q (w 0x86c1a5875a842f 0x14cc01b4363817a 0x2ec4c2873b00e6 0xa416e817d017a) (w 0x1ce0be87ba806f 0xe1e14983390641 0x24d2207c2b90e65 0x89c0fe442788ca)) (q (w 0x12d61eb882688ff 0x90a291c3d70e35 0x17c4a2453386fa 0x20ac0e585e68b5f) (w 0x27822f1c8eb10b2 0xbc0b8468590b2 0x1c6e16688128e33 0x1cce10d83410485))) (q (q (w 0x126a3a3c33b1389 0x146c2cb81a505ea 0x113c44285f30bea 0x1c09f80f908e2) (w 0x5944ac829f002e 0x1c8c280856113ee 0xad431487b30c5a 0x19fa00bc3e109b6)) (q (w 0x17944d141a588ca 0xbd60c38632856b 0x113e12c887b1171 0x1f3a280c3e1114d) (w 0x2a2c1da427384e6 0x15d4297855a8bcb 0xd24331455b8352 0x26f416245f3865e)))))) (q (q (q (q (q (w 0x267419183370796 0x1cec2db85a70526 0xf1c18b836a8beb 0x209c13f89588c53) (w 0xf8c023849a8cc7 0x159c29e854b0112 0xd9c15382ab1466 0xcdc19883c70c36)) (q (w 0x22617b80b70a32 0x14661bf83810acd 0xe061c082cf0799 0x298a1e6c4a30d79) (w 0x15c34a437586ea 0x14441e9453d8cc2 0x19641a086dc8a23 0xd06190832305ee))) (q (q (w 0x152e32d80570dcd 0xc9a29bc56d0a6d 0xb3450b43278782 0x15b624689808acf) (w 0xf3230dc7ab0475 0xfd435b44938926 0x17fe1be85fe8dcf 0x10ba39dc49d0d79)) (q (w 0x1af208ec11d055a 0xf5c4ce449f893e 0x1f3e1df837a8eb7 0xa5c2cb88f70569) (w 0x136c08f897f0aae 0xf5c31585e10552 0x155e1df8992823f 0x33a3fac3bf139d)))) (q (q (q (w 0x13aa3f9c8530fe6 0x102c16b847d0502 0xf761eb83dd0bfa 0x85410c85f70999) (w 0x167447583d70506 0x202602b8654842b 0x209e1e180011135 0xe0c56785090d75)) (q (w 0x33c360845d094a 0x6e424e86b30d72 0x1f1c31e8503108e 0x140c05f8879047e) (w 0x1b0222ec4a3104e 0x5bc087869d11ae 0x28d4067819f0316 0x17c01781b708fe))) (q (q (w 0x226c413845d0a06 0x127405f863c893b 0x1a9c41686a8893b 0x12740de44a38d5e) (w 0x140c3b0445d88ba 0x14261eb88b0893b 0x48222fc3d708bd 0x3de07b81a9040a)) (q (w 0x6a403f8a1d0e79 0x702090c3d714c6 0x6e435e41c1891a 0x12f625e86bc8373) (w 0xa0a144c3d70511 0x12340df428387ae 0xf4e1eb83d2837f 0x1af21e7c3d7079d))))) (q (q (q (q (w 0xf5c26b44bb8976 0x13661eb84d889af 0x1352269c3d709a5 0xf5c23d44d587ae) (w 0x13c61eb84f088f7 0xf4223cc3d708f1 0xf5c27743d187ae 0xa161eb828489df)) (q (w 0x1af223ec3d708f9 0xf5c25447618efe 0x1dfe1eb87fe8953 0x1cf23fdc7fb0d79) (w 0x1fdc35e473d87ae 0x1ffe41d86bc8fef 0x1c722b7c3d70add 0xf5c315471d87ae))) (q (q (w 0x18b61eb862c8c57 0x23c22ecc3d70bb1 0xf5c317482787ae 0x20ee1eb89268c5f) (w 0x25420dec1bd0d79 0x12344574847891a 0x1c861eb872090c3 0x25323f2c48d0fc9)) (q (w 0xf5c2bd486587ae 0x21ee1eb88c28af7 0x202a062c3d70189 0x26e435e480b87ae) (w 0xcae19586bc912b 0x1af2263c4c70d79 0x123435548af947a 0x15f61eb857c8d57)))) (q (q (q (w 0x1f422d2c3d70b49 0x29d435e47d187ae 0x230e1eb8a969163 0x189a477c3d712b1) (w 0xf5c2d9462787ae 0x23c61eb897c8b67 0x18c240fc3d7103d 0xf5c3b5463187ae)) (q (w 0x10d61eb84348ed7 0x13aa2d0c48d0b41 0xf5c48d44eb87ae 0x20de246883691ef) (w 0x1af2171c3d705c5 0xf5c44143a18742 0x23161eb88c49107 0x26da47ec8fd0d79))) (q (q (w 0xf5c400491b87ae 0x249e1eb89aa9003 0x272a45fc48d117d 0xf5c4e6492f87ae) (w 0x120e1eb8482929b 0x1af24a8c9a10d79 0xf5c53148339066 0x184e1eb861292b3)) (q (w 0x136a3bac3d70ee9 0x236c35e44db87ae 0x1c3e1eb870e91b7 0x175a3f3c3d70fcd) (w 0xf5c4c645d787ae 0x116e246845a92bb 0x227a4bec3d714ad 0x128435e489f891a))))))) (q (q (q (q (q (q (w 0xf5c2da44a187ae 0x1f5e1eb87d68b6b 0x6d24b9c48d12e5 0x54435e41b5891a) (w 0x12161eb848482a3 0x1af227ac3d709e9 0xf5c26149819502 0x179e1eb85e68987)) (q (w 0x275a412c3d71049 0xf5c4df498587ae 0x167e1eb859e931b 0x4da25fc4bf0d79) (w 0xf5c544413787ae 0x85e1eb8216933b 0xd8a4d0c3d71529 0xf5c14d436387ae))) (q (q (w 0x268e1eb8ab48537 0x123a01bc3d7006d 0xf5c268448f87ae 0x12341eb849489a3) (w 0xd161eb8344892b 0x2ea0edc1db0d79 0xf5c14540bb87ae 0xf5c24688ca8517)) (q (w 0x81e1eb82069197 0x1a122f1c3d70bc5 0xf5c553468587ae 0x5e1eb80169353) (w 0x157215ac3d70569 0xf5c266455d87ae 0x113e1eb844e899b 0x198a2fac3d70be9)))) (q (q (q (w 0xf5c1c0466387ae 0xdd61eb83748703 0x1af21ebc48d0a95 0x23ec35e448d8fe6) (w 0x6de0db86bc8a97 0x1aa222ec45d0d79 0x49c57a46bd8e7e 0x70622281c08e7f)) (q (w 0x59435c81190d39 0x161a222c0af0046 0x61c3dd47f39192 0x26ae38686f891f7) (w 0xa4c4cdc99b0c59 0x12824dbc3c10d8a 0x16fc35180950bb2 0x1b4c52f87770b82))) (q (q (w 0x18aa250c6710dd6 0x131437545d98a52 0xfbe4ff83ee898b 0x17924dcc8c90c3d) (w 0x2cc2f345e58716 0x28419649bd8416 0x266453940a18782 0x19e2050c3c10142)) (q (w 0x94405089ed137a 0x26c434488d50492 0x19e4105873c937b 0x2844f689bf80a2) (w 0x26c434489bd033e 0x17143e289568143 0x82c27b862d0e7a 0xcb41e680510cf2))))) (q (q (q (q (w 0xf04050810f048e 0x26b435c878300fe 0xff2050c9b10d12 0x82c23586838d06) (w 0xf8402886790d6e 0x227c08784db065a 0x79405083c10552 0x1aca050c62b0a52)) (q (w 0xcb2050c0a1134e 0xf341e0819f137e 0x26b435c40a18142 0x1c4437540a18142) (w 0x1992196c9d50c9a 0x26c434449578b5a 0x256a050c0a1134f 0xb6c22f49bd8bb2))) (q (q (w 0x272e0d4873c937f 0x273631683e114dd 0x275e36983390db9 0x16dc3ac84351431) (w 0x15ec35249e193a2 0x14dc03a49ed8d4e 0x11ec3f6847880eb 0x1fb64758a9e8a6f)) (q (w 0x1a9c35281e90d0d 0x28f61be877e943f 0x1a8a52bc89b0d69 0x1dfa531c6a90a2a) (w 0x24822c4c6a30b12 0x22f434a4a6f8c1a 0x6a44c248bd8d26 0x127c252871c94eb)))) (q (q (q (w 0x25ce09289729503 0x2404544c7690c55 0x11ac0c78718952b 0x5d4141471981ca) (w 0xa0e3f98282952f 0x179a3f9c19f093d 0x1c8c3164a9f84b2 0x1d9e3b388c4954f)) (q (w 0x18f2462c37d1035 0x1a8a55aca8d016a 0x1ad255bc669016e 0x18bc3584ab98a86) (w 0x2b0e43f86b09577 0x16d2562c77f0d69 0x2ab43794ac785ee 0xbdc2b74ac98d5a))) (q (q (w 0x2b2e12b88f08adf 0x18342f581e71241 0x81410485470a4e 0x17ae0bd861883cf) (w 0x179a566c77b09e5 0x1b4a567c6bf041a 0x7940de48ff91fe 0x206040887c95a3)) (q (w 0x37e0f880df03dd 0x1a8243ec3390ac5 0x2b4e39e8a950352 0x1ad256bc0bd1431) (w 0xe7c52b4ad9817a 0x2dc3394adb91ba 0x432a40b78dc2 0x13c03d4add877a)))))) (q (q (q (q (q (w 0x1fce25287f2809f 0x12e256fc2cd0e41 0x21424c857d039e 0xb7439041ad835a) (w 0x1fc4d280a88933 0x21c402882bd141a 0x1ac416e86b3152a 0x17043158769065e)) (q (w 0xcbc39083bf14be 0x2740ea81be857b 0x21e435a409d8496 0x1ec0518a5283ab) (w 0xefc025856b03be 0xbaa25cc4df077a 0x5c401d893b1472 0x12e40678a65003e))) (q (q (w 0x140c271802f13b6 0xbaa25cc3bd0002 0x11fa43cc3bd15da 0xea3cec05f0f3a) (w 0x5c40a3893b10f2 0x276c0678a6502de 0xbc3ce850309c6 0x2ada43cc3bd0002)) (q (w 0x1a2430488ab12aa 0x6ec180862b1016 0x1e8c1e086b1059a 0x4c2455c3bf077a) (w 0x22ac01d81530866 0xbc281810f02ce 0x242c01086768077 0x128446485fd0946)))) (q (q (q (w 0xec0b78a1502ea 0xef4281893b15da 0x129427183ff005e 0x1f92010c3bf09be) (w 0x92c010893507fa 0x12f40eb856b03be 0x13c0518879019a 0xbc28184df0f3a)) (q (w 0x1a3a010c3bd0002 0x18ac242876907ae 0x1dac333403b8d62 0x13e4f9880f0d1e) (w 0x1dfa0a9c3ff137d 0x1ae20efc80b0f36 0x222125c6b31506 0x297c40086090b82))) (q (q (w 0xb6c312850b0c56 0x1ff417f40898706 0xbfe54a877f1002 0xf5e1de8001007e) (w 0x6a412c85310a39 0x8a41eb868f0dd2 0xbdc10183bd043e 0x1ba412c86208943)) (q (w 0x147628189e28947 0x128a298c3bd0002 0x1ae21ebc3bd07ae 0x1ac417b881b14b6) (w 0x12841eb822b0782 0x1ac41de80010406 0x1a3c34d83830782 0x23921ebc531077a))))) (q (q (q (q (w 0x18ac29481ef01a2 0xf5e1eb82030352 0x14403f899f0ec9 0x96439e857d0bce) (w 0x1a3436986df0352 0x410183bf07ae 0x1a7432a8531077a 0x1a2438983fc87af)) (q (w 0x89c31585290a06 0x128634e86550406 0x1ad431e80bf0f75 0xef400082030326) (w 0xf2436944a382ea 0x8dc09086888793 0xbc14183c91002 0x764138819d06fa))) (q (q (w 0x410183bf043e 0x15b2090c175077a 0x8bc06789c30296 0x408284a30242) (w 0x4241174105877a 0x4861de80010a3a 0x676281841f0dcd 0x292210fc0cb07d2)) (q (w 0x2117c503014a 0x1e211bc3bd131e 0x8dc345800f06b2 0x33411780cb0782) (w 0x292203cc3bd0002 0x26c4fe8079014e 0x4840668a93043e 0xef42818001020a)))) (q (q (q (w 0x128432a83c10d62 0x1e8a03cc3d70d3a 0x254a082c37d04e2 0xbfa090c1dd03b2) (w 0x1afc36087830672 0x41409083bd0d6a 0x8a43d486b1011a 0x410183bf0782)) (q (w 0x91c3c74105877a 0x4ac12541218ee2 0x5bc13c88be83b3 0x33a0ecc7a303b2) (w 0x48435881d912e6 0x140c04680a3014a 0x408483c1077e 0x6fa090c105077a))) (q (q (w 0x766090824f020a 0x76424e814b019d 0xef40008109049a 0x41442e8121020a) (w 0x4161de80010212 0x1952084c5031471 0x198203cc079020a 0x28b438141058a2a)) (q (w 0x48616689f90f0a 0x23242e589c50fdd 0x14542d6870283b3 0x8a61de86b4843f) (w 0x12e401041d983b2 0x8be0c3845e8043 0x33a11bc6d90c82 0xdf40cf84c11442)))))))) (q (q (q (q (q (q (q (w 0x8bc40585b515aa 0x8dc17b84a50d76 0x1ac41ff83bd0c92 0x1b9211bc3bf0782) (w 0x192411b8643045e 0x138c47c83ff0042 0x16bc0ec832f09be 0x7661de80011482)) (q (w 0x28c4051835900f5 0xef41e08af503c2 0x136435f407b819a 0x173430b83f507fe) (w 0x1bea0f0c503079e 0x78419c86dd1506 0x7641e086b1077e 0x1b4c54186e283c3))) (q (q (w 0x1ec27d837d03c2 0x76435883bf04da 0xf041de80010f1a 0x1ad455486c080f7) (w 0xefc0f0c6b30d7e 0xf041de81d90d62 0x8bc0cd807a845f 0xef400081d90b5e)) (q (w 0x24cc052889e80f7 0x16bc03d80cf024a 0x26b41de80010f1a 0x67203dc3bd0002) (w 0x76403d88e501ca 0x1ee1de800107d2 0x116c3e387870d81 0x1ad40ce823f0112)))) (q (q (q (w 0x8cc28186bb0d66 0xf0435883bd0002 0xfa407281d5077e 0x140c1fe83bd0002) (w 0x1ec1de80010b5e 0x2261de8001135a 0x1a2c40c808d113d 0x1440cd873c814b)) (q (w 0x78c0cf81d50152 0x234444804b04d6 0x2ae434483bd0002 0x1e340528125019e) (w 0x16bc03d80891482 0x1e41de86550002 0x18f405f86b48097 0x22612a8a8680f7))) (q (q (w 0x117a052c4a50b69 0xb7437387ef07fe 0x8a40ba850307d2 0x2fc24c41d98c7a) (w 0x76435f863d0672 0x2fe11483c10d62 0x27ac0d489ef0c55 0x1a4025869d00a2)) (q (w 0x78e4ac869c83b3 0x1622117c10f00fe 0x5a44724233956e 0x764025822f0152) (w 0xef400085af0d12 0x1b9a0ecc06900f2 0x54e35a86bb02a6 0x1a8c3478acb0ce1))))) (q (q (q (q (w 0x54a11bc8ff045f 0x5bc0ba80bf0326 0xef400081d907d2 0xaf403e41538a06) (w 0xf040ea86b5001e 0xef4000802f014e 0x20c3b5822e801f 0x29041ac408393a6)) (q (w 0x2fc49e800e845f 0x1e40ec8153005e 0x3e1de80690002 0x8dc302838503bd) (w 0x20e35882f70106 0x2fe351860314c5 0x2a6c02b833b15a5 0x8dc041868d0cb2))) (q (q (w 0x17ca041c6b1017e 0x1ac44e8841308a2 0xee0d7803a82a7 0x1a3c321820b11f5) (w 0xec0a9833b0c16 0xefc1e086b10caa 0xee1de800f035e 0x170c0e482630f49)) (q (w 0x277a11bc45f0f76 0x1be43dd83ff0406 0x92e46485fd030e 0x92c122c2450c85) (w 0x274451c860b049b 0x2392127c1af0a06 0x13da073c03b01ce 0x1440518a3113c2)))) (q (q (q (w 0xefc0678a23145e 0xef400781af0782 0x29ec051898684d7 0x15ba051c0cd077a) (w 0x1fc3c186b5148a 0x2a213cc3bf077a 0x28c0fc82790062 0x3c0d788e504d6)) (q (w 0x1ea2018c7db077a 0x6bc018823104f2 0x1a8a018c3bd001e 0x121432186710ff2) (w 0x1f6c33f80e70062 0x3c01d824f035e 0xc61e083bd077e 0x1eec147876900dd))) (q (q (w 0x1b940c382370c56 0x1b4c32d86430ce2 0x132451c84850c92 0x140c1f4824f0062) (w 0x3c0d783bf0782 0x1c143404031877a 0xffc27182030a3a 0x140c51c86cb0df2)) (q (w 0xd8c34040a38c7e 0x1e8405187db0d9e 0xf442ea85cf0b1e 0x195c31f838505ba) (w 0xc433686c30d8a 0x6bc1e083bf0076 0x1ca018c3bd001e 0xee32186e90436)))))) (q (q (q (q (q (w 0x10d420a8457019d 0x172c166864906fa 0x6bc46487210efe 0xee01d865a8147) (w 0x24ba051c1af0146 0x232c32180510052 0x192431b8a250e42 0x2a5435940e782aa)) (q (w 0x74c13881fd00a2 0x1dfc2e5837d086a 0x32c066803b1192 0x140c0738a390146) (w 0x19fa01dc24f035e 0x293c01d80a38fb6 0xef400783bf0782 0x192439040318062))) (q (q (w 0x239407283490826 0xc41de800f035e 0x91412585d28077 0x39635881af02a6) (w 0x16c20e9c4990c65 0x15c32685b306fa 0x192c31c82f70b5a 0x1ac40e980bb0c82)) (q (w 0xefc072803b0ca2 0xf041de800f035e 0x2a54369403b8062 0x196c358868f00ae) (w 0x54c125860a83a7 0xefc01d864303a6 0xc41de800f035e 0x82c039403b8782)))) (q (q (q (w 0x6bc32d868f0c86 0x18cc399864a82a7 0xb741be8ad51026 0x1c843bf82cd0c92) (w 0x54c07281f9835e 0xc4358803b0cfe 0xef400783bf0782 0x74c0fc86b08063)) (q (w 0xef40078031065e 0x19fa01dc3bf0782 0x8bc3ed83bf01ce 0xc419781af0076) (w 0xc61de800f0782 0x289454a8051125d 0x1b4c32181d30052 0xb044974029835e))) (q (q (w 0x2a542db805110e2 0xee27b8a250e42 0xec32c80370c81 0x196201dc029035e) (w 0x18e2072c68d0ad2 0x12642db8633075e 0xec07282f709ee 0x18fa014c1af0052)) (q (w 0xf043628657006e 0x1ca01bc00f077a 0x27441228aed0406 0x66401b8029065e) (w 0x6bc1df83c102aa 0xc40ba83bd001e 0x20fc0ee80ce8053 0xde0c8818d15da))))) (q (q (q (q (w 0x182c35881af0499 0xef419789d1006e 0x19fc018800f0782 0x145436540378052) (w 0x3c0d783c10d8a 0x1ba01dc037077a 0x1eec074876907f6 0x196c0e9862b07fe)) (q (w 0x6bc28a845f0da6 0x2514101828880df 0x1754028853d0b1e 0x1b6433083d30eea) (w 0x192401d806f0dca 0x3c0d783c1077e 0x19fc0188175077a 0x255a01dc0370052))) (q (q (w 0x2a6c06784c10416 0x80c3288a110d12 0x14740d781d30f76 0xef400783bf0782) (w 0x6340c8803702ea 0xc4014867f0076 0xc64b5819c8053 0x1c641f4826d135a)) (q (w 0xde014819314ca 0x67201dc64f0105 0xfa401481930e32 0x10ec0b383fc80df) (w 0xec13a806f12d6 0x3c1de83bf006e 0x64c28183c114ca 0x64c0dd40378052)))) (q (q (q (w 0x229405f406f8316 0x1954105895a8107 0x18ac06885290d12 0x234041806f0c0e) (w 0x3c1de85030152 0xa40c9802f0782 0x1e54338406f806e 0x193c3d181df0dd6)) (q (w 0x5d40c9803700de 0xa400783bd077e 0x77c18040378782 0x9b4018406f8f46) (w 0x2afc39780cf00de 0xf041df864f0076 0x140c0b7810f077a 0x78c3444031805e))) (q (q (w 0x43c054807f011a 0xee017850302de 0x274432889bd0465 0x1bc027823280df) (w 0x5c406883bf13a2 0xec1de864f005e 0xf040078029006e 0x2afc4dd404f8a06)) (q (w 0xc40088a41009e 0x140c1f480370076 0xa438c802f001e 0x4600783c100ce) (w 0x6a4315880913dd 0x3c04186b10d12 0x272018c3c1077a 0x193c128807f06fa))))))) (q (q (q (q (q (q (w 0x21542848a0d06ce 0xcfc19a860b100e 0x13dc2e282f7152a 0x1cf40d58a250b1e) (w 0x14a402b81f301ae 0xde35886890c56 0x1b4c4a587470db1 0xc432a820b006e)) (q (w 0xef427b87590d12 0xf04358800f077e 0x232a008c0110cfe 0x39419d81750e36) (w 0xc635886d31296 0x277c19180ff07f5 0x2a542db833b0be6 0xc435882f709ee))) (q (q (w 0xc620986b100ae 0x284417b81a90149 0x1e402586590ca6 0x3c1df83bd0062) (w 0x1a2400883c10d62 0x187424883ae8023 0x1cf42db86170da6 0x274427b862b152a)) (q (w 0x1952018c68900ae 0x443288031001e 0xefc1de83c10d62 0x1ccc35f4011801e) (w 0x13ac1ff83f48063 0xde01880bd0dd2 0xd9c37484a910e5 0xdc1be8adb0efe)))) (q (q (q (w 0x2a54438805500a6 0xde315861705ee 0x252c2c8837d0061 0x17142db80370da6) (w 0x24a4497403189ee 0x14414782c10b36 0x1644390838106fe 0x1ba454a8871017a)) (q (w 0xc410d82130dba 0x13dc51285b70eb2 0x200c374403193a2 0x168c56f8792806f) (w 0x141c37580bd1192 0xee31586170436 0xec37480370b21 0xc635889d10062))) (q (q (w 0x2af201bc221019d 0x7f40cf85b5094a 0xbdc19d890100a2 0xb3442988a28077) (w 0x1b4c19d80bd0e42 0x16dc01d86b48097 0x3c018804b09ee 0xef400885030782)) (q (w 0x13f201dca4f077e 0x944375845515b6 0x5fc2d185090a9a 0x29aa027c4530dca) (w 0xff408c86e501a2 0x1a8c02786e31472 0x15842c7800f0a06 0x132027c3bd144a))))) (q (q (q (q (w 0x193c128808d003e 0x42437285a30a12 0x3c512858f009e 0x13e06683bd0052) (w 0x94400f88070d91 0x1ce416a805500a6 0x2a542f385c506fe 0xbdc27b877f0e42)) (q (w 0x14e05e85a30676 0x293c025804f1472 0xf0400780290062 0xefc1de80110a06) (w 0x1b8a027c03b0406 0x193c36489ff086e 0x14c27b87bb0b8a 0x52c0d9814f029a))) (q (q (w 0x80c0278175032a 0x32402582f70076 0xa40088031019a 0xefc1e083bd001e) (w 0xda014ca4f0a06 0xcec35a4037844a 0x1c8454a88a28077 0x2af2025ca1915ae)) (q (w 0x13e02881fd15ea 0x16dc20b803b0096 0xdc5278a4109ee 0xef400780310052) (w 0x140c1e08011077e 0x4628e80108053 0x3c33f80290ca9 0x11ac282800f8022)))) (q (q (q (w 0x1ae2014c67f0023 0x1e0c50680318552 0xa1201bca8b00fe 0x13a42da403b841a) (w 0x6a417b88f11002 0x14e4dc87de8097 0x2732037c0570eb5 0xef44bb4079887e)) (q (w 0x83419c85bc8107 0x2fe2d186a8813b 0x6fa072c51309ed 0x227c311812f019a) (w 0x3fe3f0870881cf 0x1adc35c80d90af5 0x129c07f41098d12 0x29820a5c4d509b2))) (q (q (w 0x14c2f385c3061e 0xdf40ed40539056 0x3dc45d414d865e 0x20f20a7c2591172) (w 0x2abc1654153801e 0x65609c855482cf 0x25220cccaf508fd 0xe9c1b8419d88ce)) (q (w 0x2a5425288b2835f 0x1b6a0d9c5b50e7a 0x1c843bf88a30706 0x12ac20641bb8602) (w 0xf420e9c4d909ae 0x27442c841dd859e 0x77e1be86550786 0x78e4a583bd0da5)))))) (q (q (q (q (q (w 0x5c20fcc3bd14ad 0xef4281800103aa 0x3243b084e3020e 0x27720fec1f90456) (w 0x22bc17581bd135a 0xbc4ed8ac1007a 0x41158503001a 0x1ec0fc81fd06ae)) (q (w 0x360fc81fd06ae 0x4006818f00f5 0x360fc81fd06ae 0x5c408580a700f9) (w 0x324281876109c6 0x26b40de407d8456 0xda2085c001014f 0x8ac000810b01c6))) (q (q (w 0xcb43b686b481c7 0x1d743e48023005e 0x2324316810f0b96 0x277400686b30376) (w 0xabc03e832f0a06 0x1ad203ec00101c6 0x1924271832f0e42 0x1f40c8818f020e)) (q (w 0xef4000822b001a 0x1ad437886c080fb 0x1acc1e086b10caa 0xabc1de807d001a) (w 0x1f61058a9e801b 0x85c0bb81c50a4d 0x15a41a2873d0bce 0x184a071c0bd0416)))) (q (q (q (w 0x296435441078166 0x42e38186950e02 0x63e46485871541 0x146a0c8c19b0b45) (w 0x1aa20cdc02d0056 0x59408782350492 0x10c0e289230336 0x7cc0f78737033e)) (q (w 0x1a5448987011222 0x1d8c31585290322 0x6460c782510c5a 0x1b64007862f0ddd) (w 0x85c29341bb877e 0xe4c33081f9868a 0x1edc3b341fd8dca 0x236c34a853d055e))) (q (q (w 0x1542a980e0842f 0x2a541a2856911de 0x234538819f042e 0x4e438186a90cee) (w 0x99412a817704c6 0xfa433086cb0186 0x7c2061c5d304a2 0x236c34a853d00ea)) (q (w 0x19dc354808d158e 0x94c0e281cd039e 0x30c0fe821304be 0x198436583c30ba6) (w 0x73c563407584a2 0x23cc28c40c3838a 0x1bcc1b78a910366 0x1d7414a83190d22))))) (q (q (q (q (w 0x18b415a85d70b82 0x206c15483c514be 0x38617b83370672 0x6a426f84a5158d) (w 0x26b409386a5013e 0x197437686f30876 0x27e1e086b1001e 0x6ce1b383c50589)) (q (w 0x16c2e0875d100e 0x39452f862d00b2 0xce4197809f0526 0xbdc198833b066e) (w 0xf04358800f01c2 0x234406e409f8d12 0xfcc07a84050012 0x176c2f483e707da))) (q (q (w 0xa4c2ce859b0aa6 0x1d740d982a70552 0x18b407285c10bc2 0xcdc19c8a5f0c56) (w 0x1ac40aa82930662 0x10ea06ec09f0782 0x3439d83cd0e7e 0x4940de40f5877e)) (q (w 0x71639d83cd15ea 0x192415a850b0df9 0x7140b685450316 0x1cec22e81d715ea) (w 0x3407a82af079a 0xfa41de83bf0a06 0x62e1e086b10526 0x12244ed879f019d)))) (q (q (q (w 0xb340eb80230a8a 0xf3439d82cb0756 0x140c37d82a90bae 0xa4c1f483bd077e) (w 0x217a0e2c3c10d62 0x72412a808701e6 0x8ec29181f103ea 0x10ec34f819f021e)) (q (w 0xf041de89ad079a 0x18ac2948a5f0b7e 0x1d740c58699038a 0x37417c83170c5a) (w 0x27c1e086b10672 0xf0401f86b081bb 0x80c00281f2807f 0x174c0098021102a))) (q (q (w 0xf14246836d0c92 0xb1416582cd059e 0xcdc1de832f0e16 0xc5418b83bf001a) (w 0x18ac2948a5f0b82 0x123445e83c10d62 0xcbc01882c5059a 0x1ac418a83bf001a)) (q (w 0x86316875d0782 0x1f1c28d80850d5d 0x8c0098519019e 0x76c4be8a910a96) (w 0xf1c1e2829500fe 0x20140d9836f06fa 0x140c19782a91036 0x17041df800d066e))))))))) (q (q (q (q (q (q (q (q (w 0x1ae446485cb14be 0xf043588021155e 0x37435b809f007e 0x8604f803f01ea) (w 0x6344998757090d 0x12ec18040318a06 0x29940b6873b021e 0x140c06780310c92)) (q (w 0xb341df800d077a 0x175c16580231302 0x1b8c15486e10526 0x1ac41de862d0eba) (w 0x74424f40318782 0x5aa01fc4bd09be 0x2094321802f14ca 0xc04372890f021e))) (q (q (w 0xc401f82af1472 0x3407a862d0f42 0xc61de83bf0a06 0xad41b788cf0c91) (w 0x7cc0288319062e 0xaa41de88e501a2 0x7bc3f984d4807f 0x24d41fa80d107fe)) (q (w 0x14a430b8503005e 0xcc01a8288813f 0x1d7415482b50596 0x3ce512858f0c5a) (w 0x190c07983190d05 0x1ba4281803f013e 0x14a452f85c10dc6 0x25fa01fc3bd0c56)))) (q (q (q (w 0xdbc02380190472 0xa5418c83150e7a 0x230a023ca5f0b82 0x210c3c081c308de) (w 0x5bc345860f14ca 0xac401186430b92 0x11c15a82cb01e6 0x10a449c810f0276)) (q (w 0x1ba40aa83c10a06 0x297c2f686e30552 0x18b43ae862b0c2e 0x1c1c4214047877a) (w 0x10940b7868b02ea 0xf041de8503021e 0x149c0e78282813f 0x83c22184731452))) (q (q (w 0x16742cb85a905ce 0x190c04f870f0572 0x175c16580f30046 0x11c01f86e10526) (w 0x185c2f087a10eba 0x1b8c315862d0552 0xef43748333067a 0x1ac41de868f014e)) (q (w 0xcbc018877b0782 0x164a018c3bd0042 0xd9c1b78013111a 0xcf419988070b4a) (w 0x12042dd403f85ee 0x201c1a782cb06de 0x1a8c06188cc808f 0x8c39882830a36))))) (q (q (q (q (w 0x7ac06a815b0556 0xb1416481f701a2 0xa9415083ed07e2 0x1d7431585e10a06) (w 0x39402d80590c5a 0x27e17b86e10526 0x1b8c0cf89190d45 0x206c563895500fe)) (q (w 0x11c185830d1002 0x16402d803f013e 0x1ecc3ae80e500ae 0x297c31682930b82) (w 0xc417b800f0dc2 0x1ac41de80210d1e 0xd6c00640218782 0x15cc1ff85b70692))) (q (q (w 0x259414981f30ae2 0x15c10583bf0dc2 0x1ac41de868f0cb6 0x225437540318782) (w 0x10f4141825110b2 0x11f423c80d3146e 0x5fc2ec831103e6 0xd241ff84130dca)) (q (w 0xcd4018800f001a 0x1a3c32d820b00ae 0x1ac433f83bf065e 0xef4010883913a2) (w 0xcec56e40318782 0xf0435880210062 0x14ec36340219612 0xfe19c85108063)))) (q (q (q (w 0x1c3a04fc33b07a5 0x21c00c86ab04e6 0x1bd4339851b0026 0xdf440283850a32) (w 0x171450682f71036 0xa3c15485a71116 0x13dc2db86d510e2 0x6ca043c6c70dda)) (q (w 0xbdc02080870632 0x13dc2e28a0d0b4e 0x1b1c1de86e10552 0x2a42043c6ed0daa) (w 0xc41e2805f0c02 0x1b8404387bf01c2 0x1714506807f077a 0x13dc40d85a70b6e))) (q (q (w 0x1b5415486c705ee 0x1af42f340878dda 0x30e0aa87f0814f 0x7ca06ac83b03f1) (w 0x19fc4898a250aea 0x1fcc39e40e18d2a 0xef450740f58e3a 0x56e1de8a6c8277)) (q (w 0x1a4c3538a590df5 0x5f4551416b8dfa 0x62e55389f682df 0xc64447888d1465) (w 0x94c49341c380b2 0x1eec2e185fd01f6 0x14520e2c8c908be 0x6411e41cd8042)))))) (q (q (q (q (q (w 0x18240f341d18476 0x1eec1f082550e46 0x1f342e1862d0c56 0x8ea0edc6f70e6e) (w 0x14a429788e904fa 0x7ae0d4862b144a 0x1c3a0f8c12b0339 0x76405841fd887e)) (q (w 0x76602880570caa 0x1440ec89af0d61 0x18ac03f852903ea 0x1a740d4810f12b2) (w 0x11ac1fe816901a2 0x5a40ce813282d3 0x1bfc026416983ca 0x4cc23388e2809b))) (q (q (w 0x5a4344819d8fb6 0x5a40ce81bc82d3 0x1acc522881a82d3 0x1b041c5881a833b) (w 0x1acc335819d0292 0x524046804c8293 0x24ac4bd86b305ee 0x51435c80cd0fb6)) (q (w 0x5a43fd8129028e 0x4a649586b2809b 0x4bc0b481530ff5 0x25aa026c04d0fb6) (w 0x5261368a4103e2 0x119c3a880eb140d 0x4419541538256 0x5240a980cd025e)))) (q (q (q (w 0x6760b4804d0196 0x4bc0ce80110371 0x32c066814902a6 0xfe20a4c169009a) (w 0x4bc06480eb083e 0x1de2075c46b08c6 0x25241fa83fd024a 0x524026816902a7)) (q (w 0x67423380ea833b 0xdf41b640eb809a 0xaa40a2807f09fa 0x13dc09786230b8a) (w 0x54c35c89f108d6 0x290415781bf03e2 0x5a402686b301d6 0x3ae0b4892b0292))) (q (q (w 0x2522097c83302a5 0x1340b4812f0022 0x39c38787828023 0x39e36086b9087e) (w 0x91c1bd870f0d65 0x1aec21f80e7079a 0x119c23584630d72 0x3ac36080110a06)) (q (w 0x460878169009a 0x364011858103e9 0x18ac29485031106 0x1ae40fe86ba809b) (w 0x13433f89ad08ca 0x39e281837b0d66 0x100430a87c109a9 0x12944e786bb1192))))) (q (q (q (q (w 0xabc35f85030e76 0x67c12380e70d82 0x1adc3fd8689079a 0x19fa073c10f0022) (w 0x67c12380e7009a 0x43c3fd83cd0d12 0x2732073c0110d6e 0xf8451d4017802e)) (q (w 0x18b43e286b90212 0x11841fb40eb8d6e 0x36444188ef01d6 0x4435b810f03ca) (w 0xd6a075c0e70cfe 0x25ec359812f9082 0x5fc0b080231256 0x140c35b84610d76))) (q (q (w 0x4a615481288293 0x52435c83e1085e 0x1f143b184f70b6e 0x3ac34486b70c5a) (w 0x43c00880e70cfe 0xf8409484da81d7 0x39c07589ad0d72 0x39e00886b7021e)) (q (w 0xe7435a85431045 0x13f4359837d0732 0x172c26d86c10552 0x43c46483e100f2) (w 0x1aec35c80110d6e 0x4c40a2846513e2 0x1ad2075c0e708d2 0x13f412b87e7151a)))) (q (q (q (w 0x14bc360823b055e 0xf340cf8a2511ae 0x27c40a280eb037a 0x43c23484650262) (w 0x1aca075c0e70d3a 0x1ad41dc8a8d0986 0x1b0415784fd05c6 0x6f41e6819f11ae)) (q (w 0x242401c41298d3a 0x5bc0b0863d0046 0x1fc026413182fe 0x4c434481a912b2) (w 0x1aec094862d0ec6 0x3240a381450286 0x4cc096895f0862 0x39c34e80eb0cfe))) (q (q (w 0x4435b810f0a06 0x3264718132809b 0xf8444182c309b5 0x1a2408786b90212) (w 0x39e33f80110d6e 0x3ae32a833b0c5d 0x20e435986b50d62 0x42649583bd0782)) (q (w 0x12bc09e889b03f1 0x187c1c1882909e2 0x1a5a094c6551192 0x4b64958937074a) (w 0x1ad4094812f0ea5 0x227449586b3025a 0x23bc2db80230212 0x1d4436084f71106))))))) (q (q (q (q (q (q (w 0x10cc21e867f01b2 0x19fc0bf88ee8213 0x42435d867f01b2 0x1adc087868901ce) (w 0x39e02680c90022 0x25ec35980eb0d69 0x39c49583bd1072 0x13400886b70192)) (q (w 0x1952073c04d0a0a 0x20e435886b504b6 0x16dc28283c1077a 0x3243fd868909ee) (w 0x4435b80e7009a 0x39e4d881bc8193 0xce41d880030639 0x1b0415786bf070e))) (q (q (w 0x148c11d801304b2 0x14bc48d83cd033e 0x13dc51285b70eb2 0x1a7407386b10526) (w 0x1acc00886b7021e 0x109c49d848a81cf 0xb7435d863d0326 0x169c428843d059a)) (q (w 0x13dc154870f0bae 0x26b405086b90d62 0x1adc08780e70ff6 0x32435980230022) (w 0xef4026850481cf 0x39e07380eb8d6a 0x201c307850b0359 0xcc40d9859b057e)))) (q (q (q (w 0x1ad448d8339066e 0xd6c02880030e96 0x1ac4149862f05ee 0x16dc2d380231362) (w 0x18ac30484f70b8a 0x14941a286548213 0x7d435880db0eaa 0x297435a8a1d06b6)) (q (w 0x6a403f8013010a 0x1a74084868912b2 0x14a43d886b90256 0x18ac2e585b70f8a) (w 0x39c46484f70c5a 0x8c00886b7021e 0x1d6a042c0c90d66 0xf0435a86b101ba))) (q (q (w 0x37601180ad14ba 0x23434e89590379 0x43c34480dd00fe 0x32435980110d6e) (w 0x148c0cf83cc81bb 0xb141e586b481cf 0x39c03f836514ba 0x169c17b87fb0d3a)) (q (w 0xa4c3ad84f701ca 0x43c06e89b10d62 0x1acc01180110d6e 0x150c07540dd810a) (w 0x1a7206ec08501ba 0xf340cf82470a46 0x13dc2e286290c5e 0xef41e086b50d62))))) (q (q (q (q (w 0x14405480af00fe 0x4435b810f01ba 0x21604286b30046 0x23c33582570969) (w 0xefc087837b00fe 0x214054c92b0d3a 0x12d412e866a810b 0x59a06ec07f011e)) (q (w 0x28435840e78526 0x4435b82a901ce 0x3244d686b9010a 0x131a075c0a90d66) (w 0x49c04d8ac112a2 0x1ae435d863d134a 0xedc15482db05ba 0x214026897b01ce))) (q (q (w 0x2a435984f70b4e 0x6f400886b70192 0x404077410981d6 0x1ac40b889b1007a) (w 0xedc31e89a502ea 0x10f416d882508f6 0x1d4421986bb05d6 0x143201ec3c30d6e)) (q (w 0xf4360838310de 0x1f1408487b10d72 0x232431685a70bfa 0x43c075869d09ee) (w 0x21400886b7009a 0x4606480a90d66 0x134008877d0d69 0xf64c486948023)))) (q (q (q (w 0x724026c2a50f49 0x172c1438289138a 0xfac24b40858b0e 0x32653281708153) (w 0x11f423d81410109 0x243445182c881d7 0x40625283ac81df 0x12d408881170f55)) (q (w 0x426512852f047a 0xeea08bc3a107b5 0xdca093c3130fd6 0x1841e088dd0736) (w 0x2b2c0de4129936a 0x26c434e866b0d12 0x4a6094807f011e 0x1ad405e86791159))) (q (q (w 0x4a60948ab90252 0x226a095c26711e1 0x1f4435c412d80c2 0x1b0421c81a904b2) (w 0x26ba097c0110d3a 0x1952096c6b5025a 0x4b431e83530172 0x4ce345867e8263)) (q (w 0x1b0208bc3c1022d 0x2cc3fe866b0e9a 0x45c4d886bf0ca2 0x1954470832f06a2) (w 0x116409740b386a6 0x119c39d867f109e 0x263439584a508d6 0x26c42b186890d6e)))))) (q (q (q (q (q (w 0xf543f586bb10ea 0xba443f832f06a2 0x4a41a986550166 0x1c22059c131025a) (w 0x9f44e541298342 0xf04031412d91e2 0xcbc3fe80f480c7 0x82c1e08325024e)) (q (w 0x1b0402889a70caa 0x237404180110a7e 0x2aa041c0b306a6 0x193c03086b5047e) (w 0x18604180b30782 0x20c030890714ad 0x38c35940618166 0x2ce050867f0107))) (q (q (w 0x2ca097c3c106f5 0x1a24483865500a2 0x25dc046812f1362 0x19e2059c6b50782) (w 0x2bc41080510106 0x20d435c40838782 0x220c0bf81190d76 0x4be35b83c10c4e)) (q (w 0x1a7409780230105 0x26c40418688825f 0x71414e82c88107 0x25bc0bf82db0a2a) (w 0x2522098c4f70b4e 0x8c09886bb08c6 0x19fc09783e90106 0x26c434e868900c2)))) (q (q (q (w 0x15d44a081f28107 0x2894105856900a2 0x1f8c0178655015e 0x1ad434480110106) (w 0x20e05989b10782 0x2ce464858701a9 0x1d3c1978105127d 0x356101806109c6)) (q (w 0x432082c2071335 0x66c28f8a1b0222 0x824102827d129a 0x13aa086c5610502) (w 0x15ea097c721102e 0x136a003c005000e 0x293a00cc0190036 0x6e35a86550676))) (q (q (w 0x124a098c7c70cfd 0x3642c181f5033e 0x6e1de801a8287 0xa24142813d03a5) (w 0x1b84379821b0b7a 0x516438862f051e 0x3c05e862f0dc1 0x1b420a3c01b03c6)) (q (w 0x16b43bf821b0a66 0xf0436786c50d86 0x13dc2db81448293 0x3c46486150b0e) (w 0x1b7a0a2c01b0292 0x1b7425381df0e66 0x5240a2861d0da6 0xf0446486150036))))) (q (q (q (q (w 0x1a343178690828b 0x5140a386b08293 0x27220a2c3bf0782 0x954143414784aa) (w 0xb5407c875e82a7 0x4f40e782b7061e 0x1dfc39084eb0e3a 0x1afc10d87bb0bce)) (q (w 0x129439d41618036 0x51400d86e90e3a 0x59e0b086e90436 0xc7c1b580550131) (w 0x96425b82ef061e 0x1fec3514055839e 0x149c063861100aa 0x171407c813d039e))) (q (q (w 0x1c743dd85e70b6e 0x6c36984f709d6 0x86c1e086c5028a 0x19c202ac1610dd2) (w 0xefc02a413d873a 0x6c07a405595b2 0x58613788fc81eb 0x3d20b3c0bd02cd)) (q (w 0xf043588057028a 0x1a240b386e90422 0x15632a83bd00aa 0x290402a40f58ffe) (w 0x32c02787be828b 0xef427b85b7019a 0xf0452780550442 0x1efa027c00f0036)))) (q (q (q (w 0x13c358814900ae 0x3c00d84f70b6e 0x280a027c3bf0782 0x191416681bb0a56) (w 0x2ec39085150b5a 0x21c431786e1010e 0xf0427b85b7077a 0x3c527801b0d66)) (q (w 0x12fa027c3bf009e 0x38a05dc04f019a 0x48434d867f00ae 0x140c28a87210b5a) (w 0x1cf2065c0550036 0x15c105831f12ce 0x38e27b85b70d1e 0x38c1f480bb0195))) (q (q (w 0x15425e80f5001a 0x6c1de804f149e 0xb340ba88128177 0x145439085690db2) (w 0x3d405d86d30d1a 0xef402780550036 0x19fc38280748177 0x9440ba88df093a)) (q (w 0x17542c782850512 0xdf455e83cf0406 0xf0425d81510e92 0x2af203ac0550036) (w 0x32e02a83c10976 0x145416688530e05 0x16b402a80750e42 0x33c1de86b50036)))))))) (q (q (q (q (q (q (w 0x1c0a03ac055001a 0x215a071c5ad039a 0x1a8c1288975033e 0x82c03e85e70e7a) (w 0x38c34786eb00ae 0x1d411681450196 0x2ec1de8a4f0036 0x15e02a804f001a)) (q (w 0x15c369814514fd 0x54202bc01b077a 0x1d602a801b147a 0x1aba02bc3bf00ad) (w 0x19fc2d687fb0166 0x33c09a801b12f2 0x2ce02a800d0ffe 0x7c54780230071))) (q (q (w 0x27543d189f901ce 0x16b43bf87210dea 0x33c00d80b30d62 0x15400683c10ffe) (w 0x7e00d821f077a 0xe3416a87d30605 0x1c843b4875d111a 0xa4c315862d0efe)) (q (w 0x1b0c36a86df0073 0x1d400d83c1003e 0x343ff80cf00ae 0xefc114804f00aa) (w 0x2ce4c08054803f 0x1ac437a806f0d35 0xe436a40bb8782 0x2ca01cc0bb0b5a)))) (q (q (q (w 0x1d401c40b3809e 0x15c00f86b10036 0x341e080b3019e 0x1a3a01cc04f00aa) (w 0xef401c86e100de 0x7c35880570036 0x2b6200dc3bf0782 0x19fa00dc01b077a)) (q (w 0x6c32a401f9266 0xe613d80f68037 0x10ea027c05f11b1 0x88c41b40558022) (w 0x67c21140578036 0xce406786fb13ce 0x402b83c10d62 0x664417406f8036))) (q (q (w 0x1ac4317832f00de 0x297c3d9800100ae 0x1acc00d83c100be 0x42ef81e080af) (w 0x12943cc406f8036 0x67c06884950526 0x1bc113847f14d2 0x21c02f8057019a)) (q (w 0x18ac2f0801b0d62 0x3c02a83bf0782 0xedc40b83f080af 0x251a037c5030526) (w 0x1bc1f8802307fe 0x1ad2037c18d0526 0x13c000405780ae 0x1bc35b404f8036))))) (q (q (q (q (w 0x634092898301a2 0x169c2f08a4f009e 0x6c00084f70c56 0x2452027c00f00ae) (w 0x1a2a02bc7210c5e 0x8404380570022 0xf043588055077e 0x3c027801b0002)) (q (w 0x8431786d280af 0x13c037c6b1077e 0x3c02b86e10782 0x15e28a86ee809f) (w 0x275c37d82a910a1 0x6ea03ac3391086 0x106c27140b38a2a 0xf041978075044e))) (q (q (w 0x2ee00d8001146a 0x21c35d8a4f0a2a 0x169c00d83bf00be 0xf04007804f09ee) (w 0x75c53440cb80aa 0xffc11381fb09ba 0x15ec1f686e901a2 0x1b1400d82930fd2)) (q (w 0x33631585e10782 0x1ba4068822712d1 0x33414987e90af6 0x1b8c37086e503ee) (w 0x178400d80cb0d8a 0xf04007804f0c56 0x8405940cb80aa 0xf0406586b1009e)))) (q (q (q (w 0x1ecc01e81b4809f 0xf0403740b394be 0x32c027800f0dc2 0x140c0c98a00809f) (w 0x67c211876480df 0x3441ff820100de 0x1ac4000857b07da 0x21c1f0801b00be)) (q (w 0x1ae400783c1077e 0x21c3588293009e 0x1be00783c1077e 0x15ec01180d10c0d) (w 0xefc281829301de 0x1ae4358800100de 0xf041df80870036 0x2062037c055001e))) (q (q (w 0x49434580371456 0x8c55f8764806f 0x2ec14980ef0c5e 0x28d403788d9006e) (w 0x140c1df805f010e 0x1ac4007801b0002 0x178402a83c1009e 0x297c31585a70f66)) (q (w 0xa94023403789ee 0x24021830b0996 0x108c2bd83ed10f6 0xbdc1ad862f1036) (w 0x17841df86d30526 0x169c2db85c50f66 0x1a427b8a5f0c56 0x1b841e086b10036)))))) (q (q (q (q (w 0x3c02a81f70dc6 0xf0455d4037806e 0x1adc35980370042 0x53a007c00f077e) (w 0x297c2df88c90b0e 0x3a023c96d006f 0x3b4072400f877a 0x15600886cc809f)) (q (w 0x6f2029c25900a5 0x14740de406f801e 0x21e00d8001001e 0x3c00d805f036d) (w 0x177c263406f80de 0x6f40078055019e 0x3c043801b0002 0x264403a405580de))) (q (q (w 0x428183390de6 0x21c1e086b10036 0x140c4c8407580aa 0x1bec16d85d68177) (w 0x32e36e87010de6 0x32c35b87170d75 0x1d405d873b094a 0x3c02f8a35019e)) (q (w 0x1bc358801b0002 0x1541e084f70b4e 0x131c00781bd010e 0xbc0644075801e) (w 0x17f406889ab0c86 0x1b9420088c9136e 0x1bc03a86e10dd2 0x4281808700aa)))) (q (q (q (w 0x15600782af0036 0x1b0439d82590201 0x154007869d0d66 0x3c41940558d6a) (w 0x1d600787fa80df 0x842a18a451589 0x33a010c05500ea 0x131a03ac00f02c2)) (q (w 0x3400780110a7e 0x84037808d00ea 0x15400d8001001e 0x153c06f40018d6a) (w 0x61df8000801b 0x58a007c85b07cd 0x200dc16514ee 0x86c0834001877a))) (q (q (w 0x15600088308043 0x20d2037c0011325 0xa8c0e940758002 0x1b4c4eb88d3007e) (w 0x1d0a01fc6dd041a 0x11f2043c18705ca 0x20f2042c2db010a 0xe441e840bb8002)) (w 0x1bc33f40c9859e 0xdf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,223),(3,517972787932028935),(6,6287799533827022899667315317899304),(7,4206335084793312657414),(8,171),(11,307043890308155370335036063782),(12,58830448975883),(13,91282754872004453815599118),(15,1085462629361762350),(16,1441218405171699737),(20,15503089710),(24,8486511197880870289497),(27,37783175091508114692096032),(28,777461105199508220569635397678),(29,1441218405239021600),(30,8855274924974552252467),(31,281388759007465396295782325568666292221718630343475232),(35,37783175123059150875451424),(37,37783175023969513712836634),(38,36271648864110448331882540),(39,284752505976443478272754401286),(41,37783359595007339110293536),(42,1974503),(43,8855473039376483287072),(48,1761313),(49,118761685704857),(55,1925166),(57,30789479956497),(58,1974507),(59,1139540462795194525),(60,4612203994514123972650),(61,15033565217),(62,562982392705581081),(64,12765664862996902682643),(65,123159732002961),(66,8357263916845346266568618412441632),(67,15200662114420499152913),(68,503638508511097502809358146676074482122792),(72,1035949972367810657),(76,1824007880823758854),(77,16980517099),(78,4464621025927757226016),(79,12986944724889504055321),(80,14429937839),(81,15503646766),(82,134697892593714),(83,8855274910680699306016),(84,111829918476949987696984103),(89,4868357730336064831845895062315120),(91,1035951070067343393),(93,1925351),(95,8855274856800871374880),(97,1035928531555762223),(98,2312459644814519774913872125100079),(99,222104838832168),(100,1585335794821341216),(101,614090803668837668365634642007),(106,616566683673594429377723441176),(110,986373538934382634),(112,72544035498902454085812246),(114,47834259308566),(115,56630687907854),(117,68462706006797076615730139628048875552),(121,481935192605786129),(127,9298276029016866521177),(129,9298212975316300472413),(130,2454453844411180794473893188698150),(132,18136064257743956060880902),(133,792357796619945124310748626976),(134,1072150976874951602569067372562),(139,1013429777355898994),(142,1630361895557357579),(143,145657968840508864789447987494046799118346),(147,15101255800),(148,76171477274726773384159287),(149,76169189527141825707958298),(150,4243016879569996300310),(151,596759036515619265770166878240),(152,8781492447334156582958),(153,132502560841774),(155,96723216208173269390852128),(157,123707340308633),(158,9335061429124296605724),(161,886458763679773548573985464342),(163,50180425797706665224329715836525076522),(165,7626810007714493832351594782195768),(166,1139547602573566041),(169,1441184319573172256),(172,14429634649),(173,123706803437713),(181,792357796619918102712984354848),(182,71939572589096243238879400),(196,33851841631294956146851856),(197,517972787999858726),(199,9150666024530091565088),(200,9150666050926557913120),(202,32038784983802034270830602),(203,16911933499),(205,213858165866511),(210,16175194158),(215,1135030266299637916),(216,94909974701381909530165295),(220,102816485367922),(222,12483739762),(224,76473745542053789032669299),(225,826973266125254944301039149079),(232,1414163272303001611),(234,123157047533601),(237,4868357695575536308212293714706464),(238,1585320401323008032),(243,503677388511116232134092336718140674596908),(244,108203104088588605979025455),(245,4243016879570600337430),(251,8634112177563386011744),(266,517290348698313165347014245000251636678708),(288,130872972157213357795311663),(289,9335043359741414146080),(307,138550948626493),(308,37478951172067865624117276),(315,108203325476538537428312111),(321,4026990640),(322,175925887434784),(324,175925618933792),(325,563008783401017429),(326,220457719136328),(333,4243233078744349106190),(343,16980582514),(344,1630361895557537869),(345,826975986208353579167042306118),(346,58829979648070),(349,15200626076826045120544),(355,183623811153934),(357,183623408467982),(369,9150666050929243381857),(376,9150639005135377129515),(377,4612231007314721300560),(378,684626315781218328),(385,846853145309220565352855535686),(386,34457669766817254566592539),(398,6936809416135599331503817682403334),(400,1540279456911376406),(401,1540278906820018198),(403,14497276054),(404,8855491099955487432747),(416,846825948315481241548315213846),(422,36271058496239748084465688),(429,12618090917005437362198),(431,1117015867790123191),(438,1558296054712582170),(439,1558295504352788506),(442,67103500542355895671513130),(443,1139532766213546138),(455,1837521980522823709),(465,6369444173129812637842476311650351),(468,826976288808747869547623153681),(472,1585333595798052896),(473,100953940049995807582715918),(474,1558304301117038618),(475,1504258906229702670),(476,16980386011),(492,139103322177693),(494,544997683224977441),(495,123709555343453),(503,60152678570769512973785292020720164960),(518,33853797224871843798065196),(519,37480722275687667310362664),(524,1080990361923018823),(529,111829881547431942942285874),(534,9150422813660022513722),(546,91282533457032380684820518),(549,33853944816841031007174696),(550,37480722275694266527842348),(551,940931153109909574209830871072),(559,62129386946608),(571,1657393389933232205),(572,1657386792527921200),(573,1657386792527724592),(574,1657386792259289136),(575,1121496924475826326),(577,747786514375157185341655736334),(583,309521281765379585857793982512),(586,70730646931578211273465906),(602,32989308600346),(610,9298276029012705771609),(611,16913465458),(614,7708226811039945284971416212938800),(616,4464621025927287398432),(617,1693419988130267224),(618,1693419988130267192),(621,58830449360938),(624,1121523865060548665),(626,9187577554574884929689),(629,66527433523256),(630,4169450602748455542816),(631,1711436585662906428),(632,1711436585126035516),(633,96722330548270654896406560),(634,9150666008039900545056),(635,428),(640,109412398879118454434881627),(644,1441214007192518703),(645,563003285842821152),(646,68726725247035),(647,12322934006825852723217),(650,62128917250080),(651,1441214007192444960),(653,213856219643910),(655,213308745809960),(656,34456525915544702910005266),(658,224851335921670),(659,224853617901608),(660,3449143),(662,9298122867041077305433),(663,3547451),(666,3186967),(667,7464223873909382567510261274902572),(668,3186971),(671,139100771664029),(672,3350817),(673,10469777441),(675,220455571390504),(676,11585037196439035723823),(680,31133049948863736691679246),(683,15772377263),(684,164378196393990),(685,8782880098679301788278089671180343),(686,26391433494542),(687,32342123342433154566053902),(688,3547439),(689,544997684231733304),(690,1085498914118189206),(691,15101296721),(698,3547447),(699,36269877760486248263516184),(700,3350841),(701,517972787932479526),(702,32989308665882),(703,32340979549718945017839630),(705,13208332681419566800943),(706,1441220604195176496),(709,139104597278781),(711,3547457),(714,15973834795),(716,3318099),(717,222656742391880),(718,224306009833544),(719,15054128499941815549984),(720,7505115550093174195750185911320626),(721,62126165450784),(723,3514703),(725,544997684231667760),(726,563003285842886688),(731,3514711),(732,200666509836360),(734,4464621025927824343072),(737,4026925088),(738,3514715),(740,1824024375511933004),(744,4169450602750603026464),(747,481941791085092944),(752,3449191),(753,123617277250579845555224608),(754,563008783400542234),(755,4026990624),(757,59485386977857125768472550465236992038),(758,3416427),(759,8634085150470546735193),(762,31133418933302397962993670),(763,37783101318056363772248104),(765,4612231017761558331496),(767,8458391237142673787398800298926106),(769,7896044216647773003834),(772,3449203),(773,8855446079355061403737),(777,1441184320109936669),(780,7261399777570449922909246547361830),(781,6368825186185023938097789209231366),(786,62128917282904),(787,463901001410535438),(789,420),(790,424),(791,517970588104065111),(792,1117024664418975800),(804,131956428898385),(817,2176927492972508094490),(830,12282159128),(834,15089999668771979329568),(843,132506252443793),(847,9150593984536695742522),(870,1085468127255675049),(875,1135039055814598703),(898,1441214006924009504),(902,9150621011627119288416),(903,59380809293866),(904,1504255606821888014),(906,1657386792527863855),(907,544999334170386520),(910,66528238829624),(911,7505070978808051422927532427984912),(912,53332220182560),(913,3481959),(914,136349643120727),(915,1802459),(916,100615380738099),(917,136355549921511),(918,563012083009781840),(922,11142297321521979711530),(923,66524144861216),(925,1998962),(926,30790016974870),(928,11142315338119512449038),(930,1396182408629731366),(933,15100723342),(934,139103322112157),(940,3514721),(941,56630755123222),(942,3481935),(943,3099395317540793450536),(945,3481903),(951,126451555590243),(953,9150593984536427307062),(955,3416445),(957,1117015865104793657),(958,1949921),(959,53332488683552),(961,12550627418),(964,931005871798895180185370263648),(965,9150598492536249647256),(968,8486484121853924925523),(971,1035930179346415677),(976,3481969),(979,8486484158686758821927),(981,17833685210871661313736710),(982,1918659564040838266886),(983,32340684347767820887670790),(984,13355960682153648021546),(986,11142315338119445266446),(988,13208332681418425950255),(989,3758489632),(990,11437526324480443850790),(991,103371644061172647422779414),(992,16643465271),(993,1504317181419773966),(994,3481963),(996,1071952929991499918),(997,109412398870107955571154991),(998,68723436552224),(999,1794202),(1000,481918149437308975),(1002,15100723215),(1003,508963388580306958),(1004,8486466127797655748697),(1006,131951059410991),(1009,118209245290641),(1010,9298280541413661409395),(1012,108203325485551235583762519),(1014,7504798598752878679705123849388081),(1015,16711999600),(1018,16175030447),(1019,1139547610761887858),(1021,12550856818),(1022,563016481593032760),(1024,517964540790104090),(1029,53332488618016),(1030,16711950551),(1032,13356005721448725102666),(1034,27506272503542194532073478),(1037,58830046847058),(1038,13577312604388663763017),(1039,4237634337359640094458002761658449904707895325),(1041,1585329197751697440),(1043,7707625170669437038695704552898632),(1045,563013732679901244),(1046,563012083009724464),(1057,9150666047630171045977),(1058,61147003124512628533347499552801423432),(1059,8486340044054076768371),(1060,16175161563),(1061,12683968544),(1062,13208337187767973240879),(1063,1139544862251368668),(1064,12322934004627232448586),(1066,11806425144171730042905),(1072,837770147146154099),(1073,1504258905759424519),(1074,1441184319573041169),(1075,15101264080),(1076,12322934004627232448526),(1077,13577857559735456055400),(1078,15101296856),(1082,10201538617),(1083,13577366650333239771233),(1085,63779392733266),(1086,4464621029226963460152),(1087,1769687),(1088,1116994974383554617),(1089,463901001343385614),(1090,37480832969660159670714408),(1091,1053921485226065969),(1094,183624683593798),(1096,16175128795),(1097,14765744282),(1098,1139547610761625714),(1099,1630361895557636173),(1100,198465338834984),(1102,9664061455),(1104,15101263953),(1107,13356005721448725102683),(1108,981863889644036125),(1110,14698127510),(1112,1139547609687883890),(1114,12987070839973862924320),(1115,12987070831177098764368),(1116,1441220604195176480),(1120,17531343052985563827470346),(1122,121503216263250),(1123,15772475617),(1124,413),(1129,13872496536165609562167),(1130,12550627356),(1131,68723436568618),(1134,10470228001),(1137,130857655812270),(1139,13651153627726985224245),(1140,11437499272096421175318),(1141,224857711607857),(1142,13208413748962376736809),(1143,26391433527334),(1144,517946946456313882),(1146,205064556347464),(1147,14020088505352482938909),(1153,1504264404458881038),(1154,1072111691360620170398830813226),(1156,122058072858766),(1159,9298240005718076661856),(1160,1117024661197946937),(1161,8855473083357954695207),(1163,9664847919),(1165,1585320401255899168),(1166,14429134871),(1167,1441220608355901472),(1168,921139219441970303187357696050),(1169,213308745850927),(1170,13429788193594314203180),(1172,222104838873135),(1173,1794235),(1174,102816485294234),(1176,544988887400448032),(1179,123707608768654),(1183,8265118744350733107257),(1185,6125438744705404038538038238920710),(1188,130857387344046),(1190,130868396936808676827742222),(1191,126447528566823),(1196,517946396431958042),(1197,11437499272096421175334),(1198,12987052816778924843040),(1200,136905573990457),(1201,16980336797),(1206,563012079788089376),(1207,544997681010171936),(1208,62126433886240),(1213,1499222),(1218,481917599077490714),(1221,827016490278295077665666449422),(1226,1071953479747092526),(1227,1071953479746068495),(1228,15503966383),(1230,463903200903553035),(1232,481918149437284378),(1233,4612194978517769216032),(1235,1761334),(1236,544988887064903712),(1239,1761430),(1240,1761463),(1241,16175161514),(1248,136904298954905),(1250,1585329197751664672),(1251,13577348635934797389871),(1254,517973337956999210),(1255,16175055023),(1260,15772426415),(1262,76171514199768713148104873),(1266,1080963972637270070),(1268,12282159190),(1270,70730646787462470421659686),(1274,15503990959),(1275,13208386729564038815782),(1277,1558330689396105290),(1282,1504317181688242246),(1284,9298276032309361516649),(1285,123706803404945),(1286,12765664862997775466522),(1287,122058072866969),(1289,122057535963281),(1291,15101296848),(1293,117276946601783268303298598),(1295,7261682063565781206096727329161263),(1298,432),(1299,18438258805648117498970122),(1305,1837521980254511180),(1307,224307956056145),(1311,563003285104230429),(1312,16712081639),(1313,32438814507037),(1314,123159933321309),(1315,32438814482449),(1317,9150620988537844391975),(1318,563012079787966481),(1320,11437373171306787553299),(1322,76171182081785596146475040),(1327,416),(1329,8855446063957603205152),(1331,1837537373954220104),(1333,1360149213027319846),(1335,990463861641951598581708652594),(1337,8781686107067345354894),(1338,4243233054552609906714),(1340,1116994972370288697),(1342,1080966171660525626),(1344,801707261776560184),(1346,15099715599),(1347,61479310120983581885907971940762877992),(1348,343),(1352,1504261105521393678),(1355,175933739204664),(1356,13429788193594314154028),(1357,981868287690743863),(1358,1585388572453380128),(1359,68723436617760),(1362,8634112156672665083962),(1365,106394622792077815088644128),(1366,91277847448039477437923375),(1367,335),(1368,1071953479478657070),(1369,15772475558),(1370,1139534415615098913),(1377,1769558),(1379,522480784801194034),(1380,6125901788082387373775800200724527),(1382,792356586808438597562869219360),(1383,136343468826656),(1384,12483182647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577048 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32066c5fd0109 0x37e12a8253030a 0x3362c381530199 0xea071c95d1555) (w 0xd0c2cf403b81be 0x37e06483b10b3a 0x273a076c1150475 0x103427540ef8002)) (q (w 0x2444106812881eb 0x166c1c781dc81ef 0x40612f80c70a4e 0x17f41a183471089) (w 0xec41a18844820f 0x48616d85151046 0x1cdc106896f0075 0x161c37786910352))) (q (q (w 0xee31585291192 0xcbc07f80630989 0x24740a540ff8a2a 0x6a4106873d0b7a) (w 0x1c0c50480ff0d36 0x3fe46486150e12 0x8d42158a9909b5 0x149c2fc86111242)) (q (w 0x18ac304825304aa 0x45409f842a824b 0x3e4078818a822b 0xf842f387bb024a) (w 0x4fe0a0840e826b 0x1ac20a0c29d0b39 0x112406385c900c6 0x220453c8219088e)))) (q (q (q (w 0x185426a85fb123e 0x2324200832f0b0e 0x129c35286a90e2e 0x24941a185b880c7) (w 0x202c3bf82b10542 0x5263fa867e828b 0x90a09ec3990279 0x41c498414b865e)) (q (w 0x1b72083c8c90a2a 0x171a0a7c6f306b6 0xf720a8c397051a 0x54e03086b1067a) (w 0x26620b0c1850511 0x8240b041658002 0x22e41ff84e082c3 0x59e12c872d1056))) (q (q (w 0x79a0b2c1650cfd 0x5a61f08135022a 0x1bd20b7c0370df9 0x3ac2e1417191ae) (w 0x76a075c8c90bfa 0x1294427416982d2 0x1d0435c418b892e 0x417683da831b)) (q (w 0x66617088268327 0x1eba00bc079002d 0x6ac0d180170532 0x287c0fa89ed080a) (w 0x1a9c34386a501b2 0x5e31585e10a52 0x2a24352835b0d41 0x202c3f18648833b))))) (q (q (q (q (w 0xa4c15941a189ea 0xcdc19882db1046 0x6ce2ab867e835b 0x6d6531832f10fd) (w 0x22341568007009d 0x21a441183370386 0x298c53e829310a2 0x1d642d386a50d52)) (q (w 0x534405404f89ee 0x3741bd414d8a2a 0x23c0d740dd8002 0x23da0d7c00106f6) (w 0xf8c24d41b7872a 0x2be00080ae8377 0x2aa058c0010161 0x405640ab8002))) (q (q (w 0x6fe000835e815b 0x2420e1c0010f15 0x417140918002 0x7360008a0e838b) (w 0x284a0e7c00106ed 0x448441d38002 0x766000837483af 0x28fa000c0010889)) (q (w 0x1abc31d866905ba 0x256c05484d483bb 0x2002054c1a9094e 0x6a40c541df8bfe) (w 0x1a9413b86ac8317 0x16c00741e18d52 0x7c621e843883c7 0x7e603f80230159)))) (q (q (q (w 0x19fa0fdc4690cfd 0x3a433f417382e6 0xbe017867e81d3 0x211a0fec15511c5) (w 0x5544a4420182aa 0x83e505867e840f 0x19fa108c7c90cfd 0x3bc33f42138d9a)) (q (w 0x5b60b6867e81df 0x19fa10bc7e30cfd 0x29cc33f41d383a6 0x56e0ad867e8433) (w 0x19fa10fc55b0cfd 0x75433f40a18142 0x8864fa867e83ab 0x19fa070c15501c1))) (q (q (w 0x68433f415593b2 0x88e03086b08343 0x78a112ca4506d9 0x2aa0f1c583133a) (w 0x41a033c06100ce 0x1aa2083c87d0446 0x8a635186a510fa 0x2ac03f859512b1)) (q (w 0x6a4106873d00a2 0x3440ba8ab08457 0x28942ba895b0f76 0x1aa453e8106845b) (w 0x41e10686a30d4a 0x8be0f2819100dd 0x2da118c1d300f5 0x8bc11880d9115a)))))) (q (q (q (q (q (w 0x1d14106873d00a2 0x2de0d48a250aea 0x2ac3d3807f03bd 0x8bc111822b03f6) (w 0x15d40288745016e 0x6a45128a5f0e7a 0x10840f2820d020e 0x100c22640b789ce)) (q (w 0x170c22f847b04aa 0x2dc35f40398072 0x85c31d40b78136 0x1ac4043842d12de) (w 0x8a446485630446 0x1ab435486a50d46 0x57a043c1e51102 0x4142b0811102f2))) (q (q (w 0x41606c8401144a 0x1132083c1e50321 0x95438a8625061e 0x57e19c840b0a12) (w 0x244c0708a5103c5 0x15d42f0815f0dde 0x13ac38e85870bfa 0x21c4648a250c56)) (q (w 0x139c19c820d03ca 0x2dc037822f0446 0x41437240e18842 0x88c07086a30dc2) (w 0x1bc05b8421045e 0x2944007858281c3 0x289431585750bc2 0x88c2a8802d0056)))) (q (q (q (w 0x292c16d817f020e 0x1ab437487010de6 0x10840f2806f01c2 0x1bd2007c09b016e) (w 0x17f438186eb0242 0x179c46482590b96 0x3c210820d010e 0x88c19c8630816f)) (q (w 0x852070c0b7041a 0x11dc12c84b10966 0x1c34375878902a6 0x185430f80e10dca) (w 0x21c46485870bfa 0x21e00780b703ca 0x1afa05bca510219 0x20c34f4087810e))) (q (q (w 0x102431d84eb01c3 0x99c06f86850306 0x1cdc46485e70b96 0x37e10686a50d5e) (w 0x83454f800f0d81 0x1baa06fc00f01be 0x83406f86a3153e 0x8c44140df801e)) (q (w 0x2c603f82390162 0x1ee008813300f5 0x2c433182350211 0x1d140f9805100b6) (w 0x289427585750812 0x88c35786f501b2 0x5dc1414105841a 0x7cc021852104ca))))) (q (q (q (q (w 0x15d420484b30e8a 0x289427587fd0e3a 0x41e10686a501b2 0x14402d80b10211) (w 0x15d406c874503e6 0x834141817b144a 0x166417983028163 0x1034494829f0546)) (q (w 0x12c425981770162 0x1ff438e82830b6e 0x83419c84f709d6 0x3c082810704b2) (w 0x1ec111833908da 0x1afc35a808701be 0xf641cf814a801f 0x25bc0534087841a))) (q (q (w 0x3c04d8087041a 0x22e4360400f80de 0x23242c3820d0d3a 0x6a40f0400f801e) (w 0x7bc0de862b0bc2 0x3c11181e501b2 0x1bc1068a250aea 0x8c057400f8d6e)) (q (w 0x1afc03a800e810f 0x294402d8942801f 0x8d4053c0d903ea 0x1cd400a819481bf) (w 0x2a1a082c6a50c4e 0x4140d48255014e 0x25c40b085a30392 0x1584464858702fe)))) (q (q (q (w 0x18ac3048a250aea 0x117c09f8478814f 0x139c0f280d507fe 0x7240bf88c90bfa) (w 0x35405386b081ab 0x21544b881610b46 0x23242c384e70992 0x41e1aa887e81ab)) (q (w 0x2944084c05b0a35 0x82c33081070d62 0x256c0fa8a1b133a 0x1bbc3548913007a) (w 0x15d42b081e501aa 0x1bc21082af144a 0x10c2ac403d801e 0x5400181390246))) (q (q (w 0x1cd44ad81ef03e6 0x2a1a06ac0d90c4e 0x9544ad825301a6 0x142406a86a50352) (w 0x444543410782fe 0x354284410d8476 0x7c438a40d582fe 0x42428f41238d46)) (q (w 0x6a4528811103ea 0x35410482050246 0x189c39a8015021e 0x4260bf842101b2) (w 0x9f410482050219 0x42435281a9020e 0x139c00784c90842 0x2dc4ad41098446))))))) (q (q (q (q (q (q (w 0x42435480b79226 0x23242fe858703ca 0x289429785750ac2 0x88c037862b0c12) (w 0xf600782af007a 0x426053880d0d61 0x25c40b082050209 0x161c35480bf02fe)) (q (w 0x41651285611192 0x108435d84c90211 0x3c037803d09ce 0x7d4001851a807b) (w 0x147c06c862714a2 0x74411d8111150e 0x41c13e8209040a 0xe0d4822302fe))) (q (q (w 0xf4111869d016e 0x139c264842103ca 0x15d42b088c90b0e 0x18ac3048a250a5e) (w 0x7940de800f00de 0x7d40288326807b 0x193205bca250aea 0x1eec1168187005e)) (q (w 0x1454411830b0072 0x1bac37a870305b6 0x172c2fe852f006e 0xf421088c9144a) (w 0x2da01bc69d03f6 0x364358803986aa 0x1bd40538665016f 0x161c264896d10aa)))) (q (q (q (w 0x22a083c1a91192 0x10428681b70706 0x5ec10285390896 0x3244ce88f102ee) (w 0x1f3445c8a1b03ea 0x1c0c377891304b2 0x187c2b08575020e 0x28940d485870b96)) (q (w 0xdc52a81051192 0xf4007842103ca 0x43c0ea8218806f 0x6a40f286c111ae) (w 0xdc01e81fb0d3a 0x22dc20185f68117 0x81453e884d0e2a 0x1abc35480d50412))) (q (q (w 0xf421086a30d4a 0x172c2c380370446 0x15d42b088c90bfa 0x22c31585e1144a) (w 0x161c00187028213 0x14bc2ba85611192 0x4363158609144a 0x6ea091c0510155)) (q (w 0x147c28d85dd05f6 0x81406c80d70a4e 0x48c39e81f50412 0x23c40e8811100fe) (w 0x6a4086825911ae 0x15d429786090212 0x88c0458a250c56 0x3c2648421006e))))) (q (q (q (q (w 0xd443f24037807a 0x4261ad86b28117 0x146a088c07f0245 0x7d4528805b03a2) (w 0x96445c813f9436 0x22c38189130d62 0x23242c381e5020e 0x289429785750ac2)) (q (w 0xf421081050352 0x416007806f006e 0x111c25684030ebd 0x13c4277847d0892) (w 0x21b4433837d059a 0x824102865306ae 0x3540bf820b04fa 0x161c35286af0d52))) (q (q (w 0x1584464861f0bfa 0x7d20a5ca250aea 0x23c403f8123129e 0x52c0d4810d04b2) (w 0x1bc5128575020a 0x3c2648421006e 0x37a007cad1007a 0x1eec39a81c90412)) (q (w 0x28942ba85610b86 0x22b40e981dc806f 0x3e03a800e807b 0x3206fc5830d49) (w 0x256c12a825301e2 0x28942ba85e70f76 0x1fc0ad400d8352 0x416049815a81e3)))) (q (q (q (w 0x87a086c8a90cdd 0x25320a5c58f152e 0x15f44ac827f02ba 0x1644ad80ab00fe) (w 0x289439e857500a2 0x16120afc1a90446 0x163c2ba852f0746 0x35c0fa417984b2)) (q (w 0x94c07a418380b6 0x1cdc2f3884302ee 0x13aa07ac20d0b46 0x1b9442189a90546) (w 0x83435885a301ea 0x6460bf847881eb 0x10e2007c0bb001d 0x81404441958022))) (q (q (w 0x2262d1897102c2 0x1a9c02781b50d61 0x1bb2027c6a3001e 0x1b8c37b86fb0242) (w 0x48646485fd0b96 0x38e0d080e30d61 0x62e31586090315 0x2b320d0c03b0de5)) (q (w 0x62c1be839d01c6 0x79409081a107c2 0x139c46485cb0b0e 0x2b0a0dac00f009e) (w 0x1bb44e2832f035a 0x23242e586e30dee 0x6de1b084f70b4e 0x248418b81cb11d1)))))) (q (q (q (q (q (w 0x166c43f860f0d62 0x1dfc15882a1065e 0x62c184837d1016 0x28942ba849b092e) (w 0x18240d48a5f0bda 0x1dbc26484e70c56 0x290c10287ec8377 0x62c1ce813d09e6)) (q (w 0x6dc0dd86e503ee 0x23242c381b50992 0x3c31586090352 0x1eb209ec04f09ce) (w 0x36c022818104a6 0x256c47487bb0bce 0x161c0b08a250aea 0xa4415a40459192))) (q (q (w 0x133c10586dd069a 0x271416d811d008a 0x126c18488c90b96 0x6a43158609092e) (w 0xf8452f85ed112e 0x32a06dc1e50342 0x1d7a04ec0db013a 0x23b425583b1022a)) (q (w 0x225c04e870103b6 0x178446485cb01c6 0x126c1848a5f0bda 0x7940d083e1092e) (w 0x2760d4862b0c12 0x1b94065c11d0089 0xf8424d809d0ef6 0x18240f281210342)))) (q (q (q (w 0x6a452f85ed0c56 0x248419b88f4813b 0x11443f82050d62 0x208c08e832f112e) (w 0x126c24b8309138a 0x17b446485cb07c2 0x18ac30481a914be 0xdfc0a040db8992)) (q (w 0x208c475891b056a 0x33436a820505b6 0x172c06d800d00ae 0x36e35c84c91192) (w 0x17b42f081690ddd 0x38e315860914be 0x1ac4022893f10fd 0x7dc211849b023a))) (q (q (w 0x38c06d86e10da6 0x4f404e84c90d72 0x18ac30481e509ce 0x6a40078a5f0bda) (w 0x23c095409d809e 0xdf41bc40db80fe 0x684054812881c7 0x7942d080f701fe)) (q (w 0x28942ba88c90c2a 0x6a4007862b0c12 0xcbc4b080448153 0x23242e589c5023a) (w 0x129424d8a5f0bda 0x18ac30483e1092e 0x60402640ff8352 0x1bd4066820510ee))))) (q (q (q (q (w 0x17f407f800d00ae 0x136264816f1192 0x146c2cf82a110c5 0xc24024875f0312) (w 0x814104851f0a4e 0x126c24b811d11e2 0x96445c81150192 0x1bbc38181db07c2)) (q (w 0x172c2c380a9009a 0x17b427b85a71192 0x5bc315860914be 0x13c007809d0352) (w 0x1bac071850c809b 0x3c06d804d121e 0xfba02bc09d009e 0x27402b816f009a))) (q (q (w 0x3c52f85ed009e 0x1fc028812c809b 0x7543e780af009f 0x2bc02780ac80af) (w 0xbc32483b2809f 0x13dc2d3804f0046 0x13434e805700c2 0x15e1dc804d801e)) (q (w 0x230204ec261144d 0x179c2e182050302 0x1e4408801d013a 0x1aa40b080570d5e) (w 0x161c3528aa50d4e 0x3c52f85ed1192 0x1bd45268644803b 0x79407b80ca80f3)))) (q (q (q (w 0xf8424d8a5f0bda 0x6a4007862b0c12 0xdf422786c0813b 0x187c2c3835710da) (w 0x47410580448153 0x126c52f85ed0cca 0x6a4315860907c2 0x1f417a87cc8193)) (q (w 0x1e404e80a90192 0x36c0ad816f1192 0x740078057009a 0x1f405486608193) (w 0x15c06487030216 0x23242c381e5003a 0x212c27f401d809a 0xed4163837d08e6))) (q (q (w 0x129408f8019002a 0x126c24b830905fa 0x182427b85c50b4e 0x110c21e87b10c56) (w 0x17b415484290882 0xc1c51b405794be 0x541da836f058e 0x68c46085270032)) (q (w 0xaa4214844300ae 0x13dc2e285a70f62 0x2a943528a5f0bda 0x58400e86a10d4e) (w 0x3c46485870d52 0x5428086ae802b 0x1a9435386a90d42 0x740078a5f0bda)))))))) (q (q (q (q (q (q (q (w 0x6600786b8802b 0x1834490820d0195 0x58452f85ed0a8e 0xf8424d88c90b0e) (w 0x94c0d4862b0c12 0x7940d08acf04aa 0x2a6c1ff84e480af 0xa4c02283ed0406)) (q (w 0x20343588423023a 0xf8424d8497094a 0x17b431586090bc2 0x2312022c1a914be) (w 0x1ac41ab886d0f22 0x1b54105880d0cba 0x6402b8045001a 0x13400e801509ce))) (q (q (w 0x2740d040198d76 0x3c4025405783ca 0x1ac437a86d500f2 0x13402b808b008a) (w 0x3c00c801d02de 0x22c0854015802a 0x7400c80150166 0x3c464858703ca)) (q (w 0x7b44f64015809a 0x1a840ce82930846 0x6600786a50d4e 0xecc4c582df0e3d) (w 0x760278023005e 0xee405980190352 0x182427b85a703ca 0x184026800f0c56)))) (q (q (q (w 0x48a00cc0150446 0x79407b88e901b6 0x6434e8a250aea 0x1f5c323402f801e) (w 0x1f5c32640458dda 0x814022848f0dea 0x14435d88e90502 0x13c0ad80ab0046)) (q (w 0x15d401784c901b6 0x6434e804d144a 0x6600780150446 0x6a400c801d0165) (w 0x5403082230d3a 0x182427b85a703ca 0x29ba00ac00f0c56 0x1c3d785470356))) (q (q (w 0x81400d8a6b0272 0x36420084050a2e 0x287c35386a9017e 0x161c0f286a5154a) (w 0x178451285611192 0x54007862b0c12 0x197c05380b6800f 0x1c0d486f70dda)) (q (w 0x1bec264800f002a 0x161c37b896f10aa 0x6600780151192 0x364556827b12b5) (w 0x1e9a00ec1a90fa2 0x35c21e809900ee 0x5845358537018e 0xec3cb817f0b46))))) (q (q (q (q (w 0x94c12a801d0dde 0x46453a87d104a2 0x79400381a90032 0x158446485fd0b0e) (w 0x139c00a8a250aea 0x126c0e3887a800f 0x164535831b0f5e 0x3643dc840500b6)) (q (w 0x287c35386a9002e 0x15840f286a5154a 0x18ac30485e1144a 0x35200bc015001e) (w 0x1bdc3768003041a 0x15d42b088c90b0e 0x18ac3048a250a5e 0x5c2738015001e))) (q (q (w 0x7aa001c0070446 0x46400cca750222 0x1c11180170006 0xb0c00d4003802a) (w 0x1abc06c87b91022 0x1a9455286a70d52 0x18ac2f08a250ac2 0x540078a5f0bda)) (q (w 0x41c0b540078006 0x23242c381e50dee 0x1c0018015001e 0x46400e8170802f) (w 0x4fc111401b8352 0x5c0bc825901b2 0x6a400d86fd0dda 0x14bc00a8003000e)))) (q (q (q (w 0x3c51285610aea 0x13a003c1650007 0xe640ec401583aa 0x1bdc0bf8136802f) (w 0x25bc042877a805f 0x161c1f4817f0e0a 0x63c12a88c90bfa 0x20c3ee403b83ca)) (q (w 0x19dc380873701ea 0x7940c782570076 0x22437b403b87d2 0x18240d488c90b0e) (w 0x29427c40458c56 0x4c21e851b0092 0x1d0428f853701ae 0x5fc0b0870514d6))) (q (q (w 0x158446485fd0b0e 0x94453a8119144a 0x6a43e8825504a6 0xbc024c6bb12de) (w 0xbe464858703ca 0xbc26480490089 0x1c00183e909ce 0x1bf2017c69d001e)) (q (w 0x212022c6f7008e 0xfa452a803b0992 0x232438185fd0006 0x235c36b87d104aa) (w 0xbc02281a90232 0xe003800f0d3a 0x3dc332839b1381 0x35c04c86df0006)))))) (q (q (q (q (q (w 0x1c1442a8a6b018e 0x94c12a870302c2 0x29d43e881b111ae 0x6a401780450232) (w 0x23242c381e50d3a 0x1c512852f0ac2 0x34c3d64003801e 0x29ac129825500b2)) (q (w 0x29d43e8801303d6 0x158435c818d0232 0x28942ba81a90306 0x4e0bf8223001e) (w 0x4c37b83290031 0xc00780070d3a 0x1d6454e87f68007 0x145c276858d087a))) (q (q (w 0xdf421e85d0800f 0x1c12888b1112a 0xe0018ad0800f 0x2a02009c0590335) (w 0x14bc13f8549033e 0x4c39e4019944a 0x66a009c7ab0a3e 0x1afa017ca1b034e)) (q (w 0x19d201dc6bb12de 0x1912022c647016a 0x175c33940478bae 0x11e1118047016a) (w 0x4bc29a833900b9 0x1cdc12a81750a3e 0x15d43a28009159e 0xc0d4873d144a)))) (q (q (q (w 0x12607780028013 0x11c1668ab5142d 0x3c082810d008a 0xe7c34b40458772) (w 0x9a406c87bc808f 0x1fc055404b8d4a 0x256c028815712b2 0x179c273804b11d2)) (q (w 0x5dc5128575041a 0x254024873702f6 0x18ec070812e8097 0x258c01f404d8d46) (w 0x256404c89af0d62 0x14406b8157018e 0x13412988e912b6 0x11b402583e908c6))) (q (q (w 0x185427b875900e6 0x5d451285751192 0x12439b817b02ee 0xfe10680030bce) (w 0xe3c3d781451399 0x68c29384070016 0x19a450f89ed0086 0x7cc3a286a7154a)) (q (w 0x7943cb80d912b6 0x179c001846d001e 0x17845128575041a 0x5dc52f85ed0c56) (w 0x19a2005c73702f6 0x104004404b8202 0x12c12988e914ea 0x1ae41a58343068e))))) (q (q (q (q (w 0x13cc0058463025e 0x179c273800f007e 0x161c27b8759041a 0xc51285751192) (w 0x1cdc0bd817702ea 0x186a004cad10092 0x2674016892304a6 0x20c3588a510336)) (q (w 0x5dc37981e51496 0x2e0be864b02f6 0x95c309802f0fa1 0x292c3da800b0cf6) (w 0x1bec35681e51592 0x23242c3804905e2 0x289429785750ac2 0xc02a800f0012))) (q (q (w 0x2e55280de8013 0xbe007822302be 0x14843d7817711dd 0x7cc0e3804300b6) (w 0x36438e84090e8a 0x1a8c352869f11a6 0x15d44648615041a 0x64141403f944a)) (q (w 0x2c43704019841a 0x1ae411180190672 0xac06980128033 0x94c3a088ef000a) (w 0x88c00c827f04aa 0x4645128561041a 0x1784017803f0d72 0x1ae411180610c56)))) (q (q (q (w 0x834024800f0012 0x4e02a80028013 0x1902004c6bf0012 0x256404c866f008e) (w 0x35c0ab80c7002e 0x6f4512857512b6 0x5ec34e861304a6 0x1cc2f3858702ee)) (q (w 0x2402488c90e6e 0x1afc106800303ca 0x1240af81bc8013 0x834004869d03ca) (w 0x226420840098d7e 0x44c0bb8734802f 0x49407681e68033 0x1784512852f07c2))) (q (q (w 0x18240d48a5f0bda 0x256a01fc2090c56 0x1245128575129e 0x9ec0e840418d3a) (w 0x16c52880370a36 0x197c50d80390d62 0x158406c801d03ea 0x6a4512852f0aea)) (q (w 0x73c36a401d8416 0x1d0447780050132 0x95413d8797018e 0x4644c287d100fe) (w 0x814104801d0dda 0x158400781a90082 0x124004869d144a 0x11b43f78009055e))))))) (q (q (q (q (q (q (w 0x52002c0090006 0x1431585e1005e 0x1f4400a402f8d3a 0x1a740d4802f04fa) (w 0x56002800f0d72 0x1140a5839f0b15 0x12542528a2502be 0xee4111869d0352)) (q (w 0x3c0028003002a 0x1d3416683b2805f 0x6940b980450046 0x43c27b85a7001e) (w 0x8ec09181f501a2 0x9f4478807f0a5e 0xee434e81a9005e 0x15d4001801500c2))) (q (q (w 0x120a00ac005144a 0x48c0fa801502ba 0x9f4478823b00fe 0x1a740d4802f0502) (w 0x28942b085750a5e 0xabc002800f03ca 0x1600180550012 0x1434e8197159d)) (q (w 0x5601f86f48013 0x5d408789dd02d9 0x5600a87cd11ae 0x161c45c81350019) (w 0x5452f85ed1192 0x69434e81a902de 0x14001846d03ca 0x3600484c9001e)))) (q (q (q (w 0xa143dd82610bd5 0x18ac2f088c90b0e 0x8141048618802b 0x1abc06c8019002a) (w 0x11b43538aa50d4a 0x178451285610006 0xe00780050c56 0x1bf4376801d02f1)) (q (w 0x132400680030036 0x28942b085750012 0x2a001c00f000a 0x124007862b0bc2) (w 0x146a004c0030446 0x36450d81d114a2 0x1bf4376817904b2 0x240d481830036))) (q (q (w 0x14bc02480030446 0x1451285610aea 0xe0098ad1001e 0x1bdc37e81031345) (w 0x1bf444387cc800b 0x16b440e81988013 0x1a8421f83830a16 0x1aa435286af0d46)) (q (w 0x232430f85fd0d4e 0x158412981468017 0x5fc51289710b46 0x1ca43fe400d8232) (w 0x1a6a007c4a7158e 0xc343869512da 0x5600186888027 0x6600a80290389))))) (q (q (q (q (w 0x1b0428581ad0d6d 0x169c46485cb0e42 0x3a41fe401b89ee 0x7635882db0036) (w 0x11fa017c9b10029 0x74a01bc05f0382 0x1c9c32c403980be 0xdc2f780310bae)) (q (w 0xcbc16d86b10052 0x299c0c285e28063 0xc400d86c1105a 0x208c04f833706fa) (w 0x23242e582db0a2a 0x1bc01786b10052 0x1d6a00cc0150032 0x2184028805f0c16))) (q (q (w 0x1bc37b857b01a2 0x26c435886ef0832 0x1ad401480150032 0x1940ac85148033) (w 0x9542bb4029802a 0x3ec0e4869f0676 0x25c428a84d108be 0x1ac400182db0b46)) (q (w 0xc600c817f0052 0xb6c0bf84d101d5 0x10142bc821c806f 0x117c04f80eb1466) (w 0x72415d82db0a2a 0x5fc46485a312e2 0x132401fc4f70eb2 0xc01486b10062)))) (q (q (q (w 0x6635a86bb0032 0x1a64029814d0d35 0x279403786931352 0x1ac400c80030d0e) (w 0x5940e28029805e 0x10840fd801c8063 0xbc0148031055e 0x59c01e401d8032)) (q (w 0x1c8400d832f0d82 0x1ac446482db0b0e 0x640178031055e 0xcbc0b386c0807b) (w 0x2c00285870e42 0xabc26488c905b6 0xf400e80190062 0x180c0b3852c800b))) (q (q (w 0x161c390801b065e 0xabc35888c905b6 0x17c00c802f0062 0xa40518029000a) (w 0x4c0038772800b 0x6400189e50e42 0x1e0e2802f000a 0x1c2648003007d)) (q (w 0x1e002802f0d62 0x1c1f480370009 0x1aba002c6b50d76 0x1435680630772) (w 0x18b439187e8800f 0x192c52687088017 0xee403c80090016 0x1ac4002800700de)))))) (q (q (q (q (q (w 0x1d6a003c0151362 0xe402886b70e4a 0x26c43588007041e 0x21aa003c015000a) (w 0x1e8420081550fd2 0x1f5a005c62d0e46 0x2c32580138faa 0x1efa005c6b7041e)) (q (w 0xd04149814f0fb2 0x1ac4005805100be 0x1c27b85b7005e 0x203435d8015000a) (w 0x12440724007800a 0x1b04149857d1056 0x23c1dc86b904ce 0x83c0ad805100fe))) (q (q (w 0x661cd81928017 0x19342018471103d 0x6040c383ed0c6a 0x242e183e1030a) (w 0xa4c00c83b904ce 0x1434e81b30016 0x18b43e287230d62 0x1adc00388c90c3e)) (q (w 0x19408486b0800f 0x16dc002820f00a2 0x144009400989ee 0x26c435881090c7a) (w 0x13dc2db80150012 0x1aec35b8007000a 0x1b0402986b8800f 0x1c1dc84c68013)))) (q (q (q (w 0xee4004400b800a 0x1aec0d984c90d3a 0x2600380050016 0xb7c31e80390385) (w 0x1ae44d885d7059a 0x25ec35d86b70d66 0x54004800500de 0xabc02986c08013)) (q (w 0x132434e86bb0d72 0x1e004800700de 0x18bc2d582af0d7d 0xf643a6832f059a) (w 0x1acc4b882570cd6 0x25b435886c10772 0x1aec35b89b102fe 0x1400380150d3a))) (q (q (w 0x2ec00686b8800b 0x1a2434e86bb0146 0x16001800507d2 0x8c359855f0d71) (w 0x75c0bf88ad08ce 0x195433e80a30e56 0x2f42a181c505b6 0x1ada003c6bb0d6a)) (q (w 0x654559843d138e 0x9040b186b901a2 0x18b451287a10ec6 0xe40eb817f0046) (w 0x1a2435d869d00be 0x142405140098006 0x232431882590b0e 0x1c9443a83d90d82))))) (q (q (q (q (w 0x1aec030800906ba 0x1a7400382230d7e 0x2600280030d12 0x1e843bb843d0999) (w 0x18b452f8283032a 0xee42bf86c10d72 0x95c03f80930046 0xe40e681d702fe)) (q (w 0x1aec00488dd0cd6 0x1a2434e80070d7e 0x1ada003c0050006 0x8c48b87d70146) (w 0x18f405c865503ae 0x3442ae40098446 0x75c0bf81ff0046 0x2e113805f0072))) (q (q (w 0xcbc35c8a0510cd 0x23c3ad86b300de 0xa4c107815b00a2 0x23c1cd8892801b) (w 0x18bc036835a8027 0x1ac19040158446 0xabc360858500e2 0x161c006817f002a)) (q (w 0x13dc464875d0b6e 0x88c35b82930c5a 0x1ad400986b30012 0xffc0c8400d817a) (w 0x654233843d07ea 0x1d040fc8a0c802b 0x171400a86b90552 0x18b427b85fd0ec6)))) (q (q (q (w 0x17c200ac17f1192 0x3143e58203120a 0x1b0435c82590232 0x5fc00a82af118e) (w 0x1acc00683e90146 0x195405e86b50026 0x1aec00480070016 0x88c00186890d3a)) (q (w 0x1c00588dd000a 0x1434486bb0012 0x1e07780058006 0x1d6a004c1490009) (w 0x2e32a86b70676 0x2a006c0750009 0x26c4358805100be 0x6ba005c0030d12))) (q (q (w 0x1afc0058201055e 0x1a2400486b50122 0x5600288910006 0x1ae4360811911ad) (w 0x30c4d982af033e 0x2c35f80070402 0x1a7400880050122 0x1e00186890d6a)) (q (w 0x1cec04d800f0d81 0x13ac10d867d0d66 0x232430a84d3094a 0x118c1fa83ff002a) (w 0x290435f86b50672 0x26c43588005000e 0x19f400080030d12 0x13ac512821b0ac2))))))))) (q (q (q (q (q (q (w 0x1afc06883ff0672 0x290405183fd07ea 0x26c4358800708c6 0xc34480050d6a) (w 0x12244cb87c28003 0x18b4523875d02ea 0x1a7400880130cd6 0x1ac435b8001000a)) (q (w 0x1e00186891362 0x86c011867d0e95 0x1ae415480f301ce 0x18f400386b300de) (w 0x6941098133083a 0xa4c0008011000a 0xc34489b10d62 0x7f2003c6bf0d6e))) (q (q (w 0x26840cf86b90aca 0x19f409d807f0afa 0x23242c380210caa 0xee4009866b04ce) (w 0x1a24000869d000a 0x1e00386bf0006 0xb3401181d70385 0x1ae415485d701ce)) (q (w 0x400386b3001a 0x1a244d886b10d6e 0xc2c0a840078006 0xc7443287cd1036) (w 0xcc01280270752 0x39c16982d9006a 0x1bc35c82a90bae 0x4cc31e80090d66)))) (q (q (q (w 0xf0c34e8011000a 0x1a244d886b10526 0x1d7446485870006 0x427b85b70c5a) (w 0x46406e40098d6e 0xee442486c10d72 0x24000869d000a 0xd6c02882008017)) (q (w 0xc34489b10d62 0x2435b84f70b6e 0x39a006c00b0d66 0xaa412c84b5150a) (w 0xabc35c86c10232 0x2c359800d1366 0x26c435880070012 0x1a2400880050d6e))) (q (q (w 0xe000869d0006 0xc231877d0001 0xe0dc8001800a 0x2002c08d0001) (w 0x1e0c00040078492 0x2e3fd80008013 0x2006c9370001 0x2354000400f8262)) (q (w 0x5629f80008027 0x200cc92b0001 0x284000401b925a 0x4c2f280088003) (w 0x42435b400980fe 0x5cc07e80ce8027 0x3e00d800f132a 0x4e028801313d1))))) (q (q (q (q (w 0x220c07c8113002d 0x50c19140178c4e 0x125c0d587ae8037 0x220c00b84a711da) (w 0xa7c315860911ce 0x1c8c0f480d90af6 0x22d435a40178c5a 0x7635986c10d76)) (q (w 0x1afc344896f0d75 0xa623182068043 0x2635c80090d81 0x1ae41548aaf1205) (w 0x25bc093402f8176 0xc635d82230d62 0x215401d83570ca9 0x28942c786bb10ce))) (q (q (w 0xed404b85088067 0x23741ab837d0f82 0x544338a170cd6 0xd600880190d66) (w 0x176c060808107c9 0x1a408d85410a4a 0x19c3878a370b36 0x24453843f0516)) (q (w 0xa5401980350d82 0x143c16682d705a2 0x163c2f68a910596 0x289452f85a70b8a) (w 0xbc35a803109ee 0xaa41f486bb03ca 0x6435980bb0d72 0x2a442b386b4805f)))) (q (q (q (w 0x206c2d3837d1206 0x1ac400582f709ee 0x1aec01789a70d12 0x1acc05d86b90552) (w 0x54522402f8032 0x1ad416d880b003a 0x6427b87590d76 0x14112401d8022)) (q (w 0x1714019c0ad00fe 0x2ec35c82a909ee 0xbc01180190d66 0x840a98814806b) (w 0xdb415783890d7e 0x242e28a0d06de 0x19ac05684f700fe 0x79401a8031001a))) (q (q (w 0x2ec35c82a90d76 0xac01180190d66 0x2b2004c02f005a 0x13dc2e28a0d00fe) (w 0x269c34486b10016 0xaa401780230012 0x6435980bb0d72 0x240c01180328013)) (q (w 0x1ae415486bb0d6a 0x17142d386b30176 0x24110801909ee 0x2bc02885f48013) (w 0x88c4348023005a 0x1ad427b85a7003a 0x1acc00486b70d76 0x86018801d8032)))))) (q (q (q (q (q (w 0xae1db84750c4d 0x8c05780510035 0x8442682930056 0x13dc2db85a70d76) (w 0x18ac2f08a250aea 0xeda00dc0090d6e 0x18bc19780871142 0x1a24358800b0026)) (q (w 0x169c2db801b134e 0x2435b801d09ee 0xf7a005c0190d66 0x1fc3ad83b5065e) (w 0x18f4107815b00a2 0x214416682df0d6a 0xaa42eb85a70b8a 0x435c86b109ee))) (q (q (w 0x64359800b00de 0x2635d80090d6e 0x290423181bf040d 0xdb4182877e8017) (w 0x1adc522829b1036 0x88c358800b0106 0x2a4416782d50b8a 0x13dc2d387110c7a)) (q (w 0x1ae400c86b30552 0x2e35a800900ea 0x16b452280150d81 0x1d6400c86b312ba) (w 0x4435a833909ee 0x39c02a86b68027 0x1acc154800b002b 0x2403a86b90032)))) (q (q (q (w 0xc741e2881a8017 0xa4c2eb82d5102a 0x4c35f8a410d6e 0x16dc00c86b31236) (w 0x1d435c84f70eb2 0xed2009c6b50012 0x2b403f8005148a 0x64359800b0046)) (q (w 0x1d435c84f70b8a 0xac444240058012 0x1ef420480170852 0x15d423689f707c2) (w 0x17b431585e1144a 0x140938a9114be 0x1acc15482cb052e 0x36427b85a70032))) (q (q (w 0xa435b88830226 0x1d435c89a71362 0xb3400281170012 0x169c00c86b31522) (w 0x2403a86b909ee 0x2c00a86b08017 0x1ae400c86b30552 0x27ea005c00900ea)) (q (w 0x227434b80ad06fa 0x1714002800b0046 0x6435982a909ee 0x1600480750d72) (w 0x9c012807b0025 0x1acc15486b50e22 0x169c099863d0032 0x1400086b109ee))))) (q (q (w 0x4400480750d72 0x39c0b286b68017 0x1ac400c86b30552 0x1d435c80050002) (w 0x283400140138012 0x944007800700fe 0x33c33580b50b86 0x7c108800d02ea)) (q (w 0x2c0098023132e 0x18f435884f70b8a 0x140d281330002 0x1ae400c86b30552) (w 0x8800900ea 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h32 h39 h55 h59 h61 h79 h80 h95 h96 h97 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2577048 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1393 u95 95) u123 123),Z2652,Z3830⟩,⟨Z625,(R u32 Z1623 32),Z2897,Z4023⟩,⟨(R u82 Z999 82),(R Z2088 u33 33),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4163⟩,⟨(R u32 Z1197 32),Z2331,Z3596,(R u32 Z1197 32)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1424,Z2700,Z3874⟩,⟨(R u79 Z761 79),(R u34 Z1810 34),(R (R (R Z2961 u105 105) u123 123) u125 125),Z4055⟩,⟨(R Z1046 u17 17),(R Z2195 u59 59),Z3324,(R Z1046 u17 17)⟩,⟨Z1236,(R (R Z2376 u102 102) u106 106),Z3670,Z1236⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1473 u31 31) u61 61),Z2756,Z3908⟩,⟨(R Z799 u15 15),(R u39 Z1965 39),Z3004,(R u97 Z4102 97)⟩,⟨(R u18 Z1094 18),Z2233,Z3475,(R u18 Z1094 18)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u127 (R u79 Z2427 79) 127),Z3735,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u79 Z545 79),(R u32 Z1513 32),(R u127 Z2834 127),Z3936⟩,⟨(R Z941 u17 17),Z2025,(R Z3121 u123 123),Z4135⟩,⟨(R (R Z1153 u31 31) u55 55),Z2276,Z3543,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u82 Z1334 82),Z2499,Z3787,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1399 32),Z2656,Z3837⟩,⟨(R Z639 u15 15),(R u32 (R Z1631 u31 31) 32),(R Z2910 u128 128),(R u97 Z4037 97)⟩,⟨(R u82 Z1011 82),(R u34 Z2125 34),(R u63 Z3266 63),Z4167⟩,⟨Z1205,Z2338,Z3616,Z1205⟩⟩,⟨⟨(R u39 Z310 39),Z1436,(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u39 Z1866 39),Z2968,Z4061⟩,⟨Z1058,(R (R (R Z2220 u99 99) u105 105) u123 123),Z3333,Z1058⟩,⟨Z1248,Z2382,Z3691,Z1248⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1495 u95 95) u125 125),Z2768,Z3914⟩,⟨(R u82 Z906 82),(R (R u39 Z1983 39) u55 55),Z3071,Z4119⟩,⟨(R u82 Z1109 82),Z2241,Z3493,(R u82 Z1109 82)⟩,⟨(R u18 Z1299 18),Z2450,Z3756,(R u18 Z1299 18)⟩⟩,⟨⟨Z565,Z1525,(R u127 Z2847 127),Z3945⟩,⟨Z961,Z2057,Z3196,Z4139⟩,⟨Z1167,Z2298,Z3560,Z1167⟩,⟨Z1344,Z2594,Z3799,Z1344⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1404,(R Z2673 u50 50),Z3849⟩,⟨(R u79 Z660 79),(R u39 Z1752 39),Z2922,Z4044⟩,⟨Z1025,(R u34 Z2137 34),(R u63 Z3270 63),Z1025⟩,⟨Z1215,Z2343,Z3620,Z1215⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R Z1446 u96 96),Z2730,Z3886⟩,⟨(R (R u79 Z776 79) u95 95),(R u34 Z1906 34),Z2977,(R u97 Z4082 97)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2224,Z3341,(R (R Z1074 u69 69) u81 81)⟩,⟨(R Z1259 u17 17),(R u63 (R u39 Z2390 39) 63),Z3716,(R Z1259 u17 17)⟩⟩,⟨⟨Z512,Z1500,Z2781,Z3923⟩,⟨Z917,(R u39 Z2014 39),Z3091,Z4123⟩,⟨(R u82 Z1120 82),Z2255,Z3505,(R u82 Z1120 82)⟩,⟨(R u82 Z1316 82),Z2459,Z3762,(R u82 Z1316 82)⟩⟩,⟨⟨Z584,Z1535,Z2872,Z3952⟩,⟨(R u18 Z971 18),Z2067,(R Z3201 u61 61),Z4155⟩,⟨(R Z1180 u95 95),(R (R (R Z2323 u101 101) u105 105) u125 125),Z3577,(R Z1180 u95 95)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3809,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u32 Z1412 32),Z2691,Z3861⟩,⟨Z694,Z1766,(R (R Z2935 u59 59) u61 61),Z4048⟩,⟨Z1038,Z2179,(R u63 (R u32 Z3274 32) 63),Z1038⟩,⟨(R Z1232 u96 96),Z2358,Z3637,(R Z1232 u96 96)⟩⟩,⟨⟨(R Z400 u80 80),Z1464,(R (R (R Z2751 u101 101) u113 113) u125 125),Z3901⟩,⟨(R u32 Z794 32),(R u34 Z1917 34),(R Z2991 u50 50),(R u97 Z4094 97)⟩,⟨(R u18 Z1081 18),Z2229,Z3441,(R u18 Z1081 18)⟩,⟨Z1268,(R u127 Z2411 127),Z3724,Z1268⟩⟩,⟨⟨Z528,(R u32 Z1504 32),(R (R Z2800 u102 102) u114 114),Z3930⟩,⟨Z935,(R u39 Z2018 39),(R Z3096 u59 59),Z4129⟩,⟨Z1132,(R (R Z2270 u100 100) u106 106),Z3524,Z1132⟩,⟨(R u82 Z1325 82),(R (R Z2484 u80 80) u128 128),Z3769,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z613 u80 80),(R Z1552 u96 96),(R Z2881 u55 55),Z3958⟩,⟨(R u18 Z983 18),Z2077,(R (R Z3225 u125 125) u128 128),Z4159⟩,⟨Z1186,(R (R (R Z2327 u101 101) u105 105) u125 125),Z3587,Z1186⟩,⟨Z1381,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3817,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1394,Z2653,Z3831⟩,⟨Z628,(R u32 (R Z1628 u31 31) 32),(R Z2906 u128 128),Z4030⟩,⟨(R u82 Z1000 82),(R Z2089 u33 33),(R u127 Z3260 127),Z4164⟩,⟨(R u32 Z1199 32),Z2332,Z3602,(R u32 Z1199 32)⟩⟩,⟨⟨Z300,Z1428,Z2706,Z3875⟩,⟨(R u79 Z763 79),(R u34 Z1811 34),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z4056⟩,⟨(R Z1048 u17 17),(R Z2196 u59 59),Z3325,(R Z1048 u17 17)⟩,⟨Z1239,(R (R Z2377 u102 102) u106 106),Z3683,Z1239⟩⟩,⟨⟨(R u1 Z420 1),Z1478,Z2757,Z3909⟩,⟨(R u18 Z890 18),(R u39 Z1971 39),(R (R Z3015 u106 106) u114 114),Z4114⟩,⟨(R u82 Z1103 82),Z2235,Z3488,(R u82 Z1103 82)⟩,⟨Z1288,Z2435,Z3738,Z1288⟩⟩,⟨⟨Z548,(R u32 Z1514 32),(R u127 Z2837 127),Z3938⟩,⟨Z948,Z2028,(R (R Z3122 u123 123) u128 128),Z4136⟩,⟨(R (R Z1154 u31 31) u55 55),Z2281,Z3546,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1337,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3789,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1400 32),Z2664,Z3840⟩,⟨(R Z640 u15 15),(R u34 Z1719 34),(R Z2911 u128 128),Z4039⟩,⟨(R u82 Z1012 82),(R u34 Z2128 34),(R u63 Z3267 63),(R u82 Z1012 82)⟩,⟨Z1211,Z2339,Z3617,Z1211⟩⟩,⟨⟨(R u39 Z316 39),Z1440,(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u39 Z1867 39),Z2969,Z4062⟩,⟨Z1064,(R (R Z2221 u99 99) u123 123),Z3335,Z1064⟩,⟨Z1251,(R u39 Z2384 39),Z3697,Z1251⟩⟩,⟨⟨Z497,(R (R Z1496 u95 95) u125 125),(R Z2776 u50 50),Z3916⟩,⟨(R u82 Z907 82),(R (R u39 Z1984 39) u55 55),Z3085,Z4120⟩,⟨(R u82 Z1113 82),Z2242,Z3495,(R u82 Z1113 82)⟩,⟨(R u18 Z1303 18),Z2453,Z3758,(R u18 Z1303 18)⟩⟩,⟨⟨Z571,Z1532,(R u127 Z2850 127),(R u97 Z3948 97)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R (R Z2058 u100 100) u102 102) u103 103),(R Z3198 u61 61),Z4140⟩,⟨(R Z1176 u95 95),(R Z2299 u61 61),Z3561,(R Z1176 u95 95)⟩,⟨Z1349,Z2598,Z3800,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u32 Z1406 32),Z2678,Z3854⟩,⟨(R (R Z669 u69 69) u73 73),(R u39 Z1763 39),Z2932,Z4045⟩,⟨Z1027,Z2170,(R u63 (R u32 Z3271 32) 63),Z1027⟩,⟨Z1218,Z2344,Z3632,Z1218⟩⟩,⟨⟨Z362,Z1447,(R (R (R Z2747 u101 101) u113 113) u125 125),Z3895⟩,⟨(R u32 Z789 32),(R u34 Z1910 34),Z2978,(R u97 Z4084 97)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2226,Z3397,(R (R Z1075 u69 69) u81 81)⟩,⟨(R Z1260 u17 17),(R u63 Z2394 63),Z3719,(R Z1260 u17 17)⟩⟩,⟨⟨Z516,(R u32 Z1501 32),Z2783,Z3924⟩,⟨Z922,(R u39 Z2015 39),(R Z3092 u59 59),Z4124⟩,⟨(R u82 Z1121 82),Z2256,Z3506,(R u82 Z1121 82)⟩,⟨(R u82 Z1319 82),Z2460,Z3763,(R u82 Z1319 82)⟩⟩,⟨⟨Z585,Z1536,Z2875,Z3955⟩,⟨(R u18 Z972 18),Z2070,Z3220,Z4156⟩,⟨(R Z1181 u95 95),(R (R Z2324 u101 101) u105 105),Z3578,(R Z1181 u95 95)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3810,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u32 Z1413 32),(R (R Z2696 u100 100) u114 114),Z3866⟩,⟨(R Z718 u80 80),(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z4049⟩,⟨Z1039,Z2185,Z3317,Z1039⟩,⟨(R Z1233 u96 96),Z2359,Z3639,(R Z1233 u96 96)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z1469 u31 31) u61 61),(R (R (R Z2752 u101 101) u113 113) u125 125),Z3902⟩,⟨Z795,(R u34 Z1922 34),Z2992,(R u97 Z4096 97)⟩,⟨(R u18 Z1083 18),Z2230,Z3445,(R u18 Z1083 18)⟩,⟨Z1274,(R u127 Z2414 127),Z3725,Z1274⟩⟩,⟨⟨Z532,Z1507,(R (R Z2802 u102 102) u114 114),Z3931⟩,⟨Z937,(R u39 Z2019 39),(R (R Z3118 u123 123) u128 128),Z4130⟩,⟨Z1135,(R (R Z2271 u100 100) u106 106),Z3536,Z1135⟩,⟨(R u82 Z1328 82),(R (R Z2485 u80 80) u128 128),Z3773,(R u82 Z1328 82)⟩⟩,⟨⟨(R Z614 u80 80),(R u32 Z1617 32),(R Z2883 u55 55),Z3959⟩,⟨(R u18 Z985 18),Z2080,(R (R Z3226 u125 125) u128 128),Z4160⟩,⟨(R u32 Z1187 32),(R (R (R Z2328 u101 101) u105 105) u125 125),Z3589,(R u32 Z1187 32)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2645 u99 99) u123 123),Z3823,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u32 Z1395 32),Z2654,Z3833⟩,⟨Z637,(R u32 (R Z1629 u31 31) 32),(R Z2907 u128 128),Z4032⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4165⟩,⟨(R u32 Z1200 32),Z2333,Z3613,(R u32 Z1200 32)⟩⟩,⟨⟨(R u39 Z304 39),Z1429,Z2707,Z3880⟩,⟨(R u79 Z765 79),(R u34 Z1813 34),Z2965,Z4059⟩,⟨Z1051,(R (R (R Z2217 u99 99) u105 105) u123 123),Z3327,Z1051⟩,⟨Z1245,(R (R Z2380 u102 102) u106 106),Z3684,Z1245⟩⟩,⟨⟨(R u1 Z421 1),Z1479,Z2761,Z3912⟩,⟨(R u18 Z891 18),(R (R u39 Z1979 39) u55 55),(R (R Z3016 u106 106) u114 114),Z4115⟩,⟨(R u82 Z1107 82),Z2236,Z3489,(R u82 Z1107 82)⟩,⟨(R u18 Z1293 18),Z2446,Z3739,(R u18 Z1293 18)⟩⟩,⟨⟨(R u79 Z557 79),(R u32 Z1515 32),(R u127 Z2841 127),Z3939⟩,⟨Z950,Z2031,(R Z3123 u128 128),Z4137⟩,⟨(R (R Z1155 u31 31) u55 55),Z2294,Z3553,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1341,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3791,Z1341⟩⟩⟩,⟨⟨⟨Z184,(R u32 Z1401 32),(R Z2670 u50 50),Z3847⟩,⟨(R u79 Z647 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2912,Z4040⟩,⟨Z1021,(R u34 Z2131 34),(R u63 (R u32 Z3268 32) 63),Z1021⟩,⟨Z1212,Z2341,Z3618,Z1212⟩⟩,⟨⟨(R u39 Z319 39),(R Z1441 u96 96),(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u39 Z1868 39),Z2971,Z4063⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2222 u99 99) u105 105) u123 123),Z3337,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1254,(R u63 Z2385 63),Z3704,Z1254⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R Z1497 u95 95) u125 125),(R Z2778 u50 50),Z3917⟩,⟨(R u82 Z910 82),Z2011,Z3086,Z4121⟩,⟨(R u82 Z1114 82),Z2247,Z3496,(R u82 Z1114 82)⟩,⟨(R u18 Z1305 18),Z2456,Z3760,(R u18 Z1305 18)⟩⟩,⟨⟨Z572,Z1533,Z2859,Z3950⟩,⟨(R (R Z966 u67 67) u81 81),(R (R (R Z2060 u100 100) u102 102) u103 103),(R Z3199 u61 61),Z4153⟩,⟨(R Z1177 u95 95),(R Z2300 u61 61),Z3572,(R Z1177 u95 95)⟩,⟨Z1355,(R (R Z2615 u55 55) u59 59),Z3803,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u32 Z1407 32),Z2680,Z3858⟩,⟨Z671,(R u39 Z1764 39),(R (R Z2933 u59 59) u61 61),Z4046⟩,⟨Z1032,Z2172,(R u63 Z3272 63),Z1032⟩,⟨Z1224,Z2345,Z3633,Z1224⟩⟩,⟨⟨Z363,Z1452,(R (R Z2748 u113 113) u125 125),Z3896⟩,⟨(R u32 Z791 32),(R u34 Z1911 34),(R Z2989 u50 50),(R u97 Z4086 97)⟩,⟨Z1076,Z2227,Z3422,Z1076⟩,⟨Z1262,(R u63 (R u39 Z2396 39) 63),Z3721,Z1262⟩⟩,⟨⟨Z521,(R u32 Z1502 32),Z2788,(R u97 Z3927 97)⟩,⟨Z926,(R u39 Z2016 39),(R Z3093 u59 59),Z4127⟩,⟨Z1129,Z2259,Z3517,Z1129⟩,⟨(R u82 Z1322 82),Z2472,Z3764,(R u82 Z1322 82)⟩⟩,⟨⟨Z588,Z1545,Z2878,Z3956⟩,⟨(R u18 Z974 18),Z2074,Z3221,Z4157⟩,⟨Z1182,(R (R Z2325 u105 105) u125 125),Z3579,Z1182⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3813,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1418,(R (R Z2697 u100 100) u114 114),Z3868⟩,⟨(R Z720 u80 80),(R u34 Z1801 34),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),(R u97 Z4052 97)⟩,⟨Z1043,(R Z2191 u59 59),Z3318,Z1043⟩,⟨(R Z1234 u96 96),Z2365,Z3641,(R Z1234 u96 96)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z1470 u31 31) u61 61),Z2753,(R u97 Z3905 97)⟩,⟨(R u32 Z796 32),(R u39 Z1959 39),Z2995,(R u97 Z4098 97)⟩,⟨(R u18 Z1087 18),Z2231,Z3449,(R u18 Z1087 18)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u127 (R u79 Z2418 79) 127),Z3726,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R Z534 u15 15),Z1510,(R (R Z2804 u102 102) u114 114),Z3934⟩,⟨(R Z938 u17 17),(R u39 Z2020 39),(R (R Z3119 u123 123) u128 128),Z4131⟩,⟨Z1141,(R (R Z2273 u100 100) u106 106),Z3540,Z1141⟩,⟨(R u82 Z1329 82),(R (R Z2486 u80 80) u128 128),Z3774,(R u82 Z1329 82)⟩⟩,⟨⟨(R Z616 u80 80),(R u32 Z1618 32),(R Z2884 u55 55),Z3960⟩,⟨(R u82 Z997 82),Z2083,(R (R Z3227 u125 125) u128 128),Z4161⟩,⟨(R u32 Z1190 32),Z2329,Z3591,(R u32 Z1190 32)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3826,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1398,Z2655,Z3835⟩,⟨Z638,(R u32 (R Z1630 u31 31) 32),(R Z2909 u128 128),Z4034⟩,⟨(R u82 Z1009 82),(R u34 Z2122 34),(R u63 Z3265 63),Z4166⟩,⟨(R u32 Z1202 32),Z2335,Z3614,(R u32 Z1202 32)⟩⟩,⟨⟨(R u39 Z307 39),Z1430,Z2719,Z3881⟩,⟨(R u79 Z768 79),(R u39 Z1854 39),Z2966,Z4060⟩,⟨Z1053,(R (R Z2219 u105 105) u123 123),Z3328,Z1053⟩,⟨Z1247,(R (R Z2381 u102 102) u106 106),Z3686,Z1247⟩⟩,⟨⟨(R u1 Z423 1),Z1490,Z2767,Z3913⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u39 Z1982 39) u55 55),(R (R Z3017 u106 106) u114 114),Z4118⟩,⟨(R u82 Z1108 82),Z2240,Z3491,(R u82 Z1108 82)⟩,⟨(R u18 Z1297 18),Z2448,Z3746,(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u32 Z1516 32),(R u127 Z2843 127),Z3944⟩,⟨Z952,Z2037,Z3177,Z4138⟩,⟨Z1156,(R Z2297 u61 61),Z3559,Z1156⟩,⟨Z1343,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3794,Z1343⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1403,(R Z2671 u50 50),Z3848⟩,⟨(R u79 Z648 79),(R u39 Z1751 39),Z2921,Z4041⟩,⟨Z1023,(R u34 Z2134 34),(R u63 Z3269 63),Z1023⟩,⟨Z1214,Z2342,Z3619,Z1214⟩⟩,⟨⟨(R u79 Z334 79),(R Z1442 u96 96),(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R Z1877 u33 33),Z2972,Z4064⟩,⟨(R (R Z1072 u69 69) u81 81),Z2223,Z3339,(R (R Z1072 u69 69) u81 81)⟩,⟨(R Z1256 u17 17),(R u63 Z2388 63),Z3706,(R Z1256 u17 17)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R Z1499 u95 95) u125 125),(R Z2779 u50 50),Z3918⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z2013 39),Z3087,Z4122⟩,⟨(R u82 Z1115 82),Z2249,Z3498,(R u82 Z1115 82)⟩,⟨(R u18 Z1306 18),Z2458,Z3761,(R u18 Z1306 18)⟩⟩,⟨⟨Z575,Z1534,Z2871,Z3951⟩,⟨(R (R Z967 u67 67) u81 81),Z2065,(R Z3200 u61 61),Z4154⟩,⟨(R Z1179 u95 95),(R Z2302 u61 61),Z3575,(R Z1179 u95 95)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3806,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u32 Z1411 32),Z2682,Z3860⟩,⟨Z674,(R u39 Z1765 39),(R (R Z2934 u59 59) u61 61),Z4047⟩,⟨Z1037,Z2174,(R u63 (R u32 Z3273 32) 63),Z1037⟩,⟨Z1227,Z2355,Z3635,Z1227⟩⟩,⟨⟨Z378,Z1455,(R (R Z2750 u101 101) u125 125),Z3900⟩,⟨(R u32 Z793 32),(R u34 Z1916 34),(R Z2990 u50 50),(R u97 Z4092 97)⟩,⟨(R u18 Z1077 18),Z2228,Z3432,(R u18 Z1077 18)⟩,⟨Z1265,(R u63 (R u39 Z2399 39) 63),Z3722,Z1265⟩⟩,⟨⟨Z522,(R u32 Z1503 32),Z2794,Z3929⟩,⟨Z934,(R u39 Z2017 39),(R Z3094 u59 59),Z4128⟩,⟨Z1130,Z2268,Z3521,Z1130⟩,⟨(R u82 Z1323 82),(R Z2482 u128 128),Z3765,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z612 u80 80),Z1546,(R Z2880 u55 55),Z3957⟩,⟨(R u18 Z981 18),Z2076,(R (R Z3224 u125 125) u128 128),Z4158⟩,⟨(R u32 Z1184 32),(R (R Z2326 u101 101) u125 125),Z3582,(R u32 Z1184 32)⟩,⟨Z1370,(R (R Z2642 u113 113) u123 123),Z3816,Z1370⟩⟩⟩,⟨⟨⟨Z287,Z1423,(R (R Z2699 u100 100) u114 114),Z3873⟩,⟨(R Z721 u80 80),(R u34 Z1802 34),(R (R (R Z2960 u113 113) u123 123) u125 125),Z4054⟩,⟨(R Z1044 u17 17),(R Z2193 u59 59),Z3321,(R Z1044 u17 17)⟩,⟨Z1235,Z2371,Z3661,Z1235⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1471 u31 31) u61 61),Z2755,Z3907⟩,⟨(R u32 Z797 32),(R u39 Z1962 39),Z2998,(R u97 Z4100 97)⟩,⟨(R u18 Z1089 18),Z2232,Z3452,(R u18 Z1089 18)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u127 (R u79 Z2424 79) 127),Z3733,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u79 Z544 79),(R u32 Z1512 32),(R (R Z2805 u102 102) u114 114),Z3935⟩,⟨(R Z940 u17 17),(R u39 Z2021 39),(R (R Z3120 u123 123) u128 128),Z4132⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2275 u100 100) u106 106),Z3542,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u82 Z1332 82),(R (R Z2487 u80 80) u128 128),Z3786,(R u82 Z1332 82)⟩⟩,⟨⟨Z618,(R u32 Z1620 32),Z2888,(R u97 Z4021 97)⟩,⟨(R u82 Z998 82),(R Z2086 u33 33),(R Z3229 u128 128),Z4162⟩,⟨(R u32 Z1191 32),Z2330,Z3594,(R u32 Z1191 32)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2647,Z3829,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
