import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568373 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133055269191766) (lf 90119) (lf 90119)) (lf 1482921) (lf 5436416071) (lf 1085498367650955440)) (node (lf 43433863553039) (lf 7315234829) (lf 7583965263) (lf 3211529)) (node (lf 15944596496403) (lf 133603213615283) (lf 999917878962176150) (lf 3359055)) (node (lf 87421711769739) (lf 136902151184553) (lf 66527500755017) (lf 100065759117336))) (node (node (lf 13355786375) (lf 127005338427527) (lf 15638012041) (lf 1675403390463148084)) (node (lf 96217938911371) (lf 97318524477583) (lf 941365585509941392) (lf 3490079)) (node (lf 30238650327047) (lf 12148170901) (lf 136903762043081) (lf 3473761)) (node (lf 10478164998020038606860) (lf 102816351084699) (lf 1117020816129196200) (lf 131951865233436))) (node (node (lf 110512261177481) (lf 12416524455) (lf 14832738507) (lf 1693419988130136120)) (node (lf 10035389090457605750792) (lf 106114751783085) (lf 6241853525) (lf 3457327)) (node (lf 118208171532423) (lf 101167352135846) (lf 14967038111) (lf 3285391)) (node (lf 157232243326990) (lf 175926222979120) (lf 1974509) (lf 1425454))) (node (node (lf 13624369291) (lf 11745468587) (lf 122609573945543) (lf 16376496348)) (node (lf 1812111379) (lf 7084346957107568115856) (lf 1761367) (lf 3440961)) (node (lf 119307280490633) (lf 66524816023577) (lf 1612345848116297766) (lf 3219847)) (node (lf 88521357631641) (lf 47834057990151) (lf 16040911023) (lf 136351925076026)))) (node (node (node (node (lf 1204363) (lf 1982578) (lf 1204363) (lf 1204363)) (lf 30239724216359) (lf 7047159881) (lf 64329148424243)) (node (lf 25840603750407) (lf 15906250925) (lf 5436448785) (lf 3490065)) (node (lf 117108525703317) (lf 133602945163411) (lf 1777753) (lf 3539279)) (node (lf 102815008776339) (lf 9150449853405433594024) (lf 136905372803303) (lf 117657945423896))) (node (node (lf 11208417415) (lf 1035927981128999046) (lf 13893214411) (lf 16443662549)) (node (lf 113810124955783) (lf 1071952929991475342) (lf 1728595) (lf 3227941)) (node (lf 100615582834835) (lf 1098979476296319124) (lf 136903761928345) (lf 3162467)) (node (lf 121506572230797) (lf 102816283967642) (lf 15906660555) (lf 102265185058846))) (node (node (lf 1812062219) (lf 11879653513) (lf 14027432077) (lf 136905641107641)) (node (lf 114909770817679) (lf 97318524493969) (lf 7852433429) (lf 3309875)) (node (lf 7895918115861830975622) (lf 100617260679318) (lf 193520221225040) (lf 3482023)) (node (lf 122606352326811) (lf 12953452704) (lf 16175177933) (lf 113261912113206))) (node (node (lf 24740957921293) (lf 102816082649227) (lf 122609439662223) (lf 3187075)) (node (lf 5570224147) (lf 8855301943827497287824) (lf 1540278906820018198) (lf 3547567)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 128108608643271) (lf 86871082516496)) (node (lf 106113677910169) (lf 118211393167559) (lf 1657386792527921232) (lf 126456722931776)))) (node (node (node (node (lf 1543626759) (lf 136354877866086) (lf 1543626759) (lf 1543626759)) (lf 100617059377319) (lf 14564270279) (lf 134706483716275)) (node (lf 87420906365067) (lf 26941189316623) (lf 132505178595533) (lf 3244315)) (node (lf 1237015) (lf 1089973376486105234) (lf 5973401625) (lf 3473751)) (node (lf 837756402512576650) (lf 4094124083) (lf 136904835915945) (lf 136349643374616))) (node (node (lf 1122313) (lf 3825541159) (lf 6241755211) (lf 136905641074869)) (node (lf 7600770206283894702214) (lf 35737416622097) (lf 1522279351851835410) (lf 3211559)) (node (lf 118208171548823) (lf 1396146674501828646) (lf 1810525) (lf 3424615)) (node (lf 990879889489084564) (lf 35738222026781) (lf 15235375275) (lf 1294366))) (node (node (lf 5033385995) (lf 15637749897) (lf 8707854109071898132620) (lf 136904768684216)) (node (lf 6493974569610265067656) (lf 132503030849681) (lf 14295916693) (lf 3473719)) (node (lf 48932092846089) (lf 35737953558553) (lf 23623041104) (lf 3342709)) (node (lf 122606218076311) (lf 1679561) (lf 1974511) (lf 131953610063926))) (node (node (lf 95118293082253) (lf 837765199746654346) (lf 8781587041621250719886) (lf 3293443)) (node (lf 10403094675) (lf 63225610018867) (lf 122610110881991) (lf 3260741)) (node (lf 1269787) (lf 136902151184567) (lf 131407143526567) (lf 105562780467216)) (node (lf 106113677893777) (lf 127008023109831) (lf 132507191877809) (lf 1687630)))) (node (node (node (lf 4764917767) (lf 127005875314855) (lf 15638077641) (lf 134156727894194)) (node (lf 96216999387271) (lf 1360113478899384334) (lf 132505178595473) (lf 3359007)) (node (lf 47830836387863) (lf 7852171315) (lf 8120901657) (lf 3244381)) (node (lf 33537051025421) (lf 3959840811) (lf 132506789159081) (lf 113260167282716))) (node (node (lf 92919001325703) (lf 3825541129) (lf 7315628109) (lf 66528306077753)) (node (lf 7600842271574514024582) (lf 62125695672337) (lf 117661972979858) (lf 3244331)) (node (lf 100615985488019) (lf 101717107957927) (lf 14832803997) (lf 3342697)) (node (lf 1302559) (lf 1581121) (lf 129757540335786) (lf 136350046027806))) (node (node (lf 10403045515) (lf 32438747488267) (lf 1504246261309030414) (lf 16376496348)) (node (lf 7674638256168252850312) (lf 106114751733905) (lf 16443482325) (lf 3391803)) (node (lf 101715094462613) (lf 66524816023605) (lf 16309346531) (lf 3449251)) (node (lf 999887088878043286) (lf 1630279) (lf 1958119) (lf 117660227125306))) (node (node (lf 918828892453707914) (lf 4094042157) (lf 1712209) (lf 3482023)) (node (lf 14161207443) (lf 102816619602099) (lf 118211661586583) (lf 3211591)) (node (lf 32437673615379) (lf 106115288703129) (lf 1071984270166769830) (lf 126453501706256)) (node (lf 864779649745649808) (lf 963883583378350214) (lf 132506789224625) (lf 136353267253326))))) (node (node (node (node (node (lf 141838208024582) (lf 136353804124246) (lf 141838208024582) (lf 141838208024582)) (lf 1482925) (lf 5973286983) (lf 1085497268139327664)) (node (lf 25840603750411) (lf 11879686315) (lf 5436465169) (lf 3326217)) (node (lf 29139004497941) (lf 133602810945683) (lf 972895731106496662) (lf 3440975)) (node (lf 102815008792731) (lf 136902151184537) (lf 66528037642313) (lf 102264782405656))) (node (node (lf 10134610055) (lf 127005875298439) (lf 8560262142083443769480) (lf 16712114419)) (node (lf 113810124955787) (lf 1071953480082866342) (lf 1080978823360118928) (lf 3522847)) (node (lf 47830836371463) (lf 16443154611) (lf 119311441666201) (lf 3490145)) (node (lf 121506840682651) (lf 12550815914) (lf 1117024664621220008) (lf 136349911810076))) (node (node (lf 900812294115631238) (lf 11342766217) (lf 15906480331) (lf 1693419987324829752)) (node (lf 88520417992841) (lf 97318524526737) (lf 7852466261) (lf 3506479)) (node (lf 118209782210711) (lf 101167352135830) (lf 14966972575) (lf 3375473)) (node (lf 1288046537603203086) (lf 106115288670369) (lf 16175177933) (lf 131953073193006))) (node (node (lf 13624500363) (lf 102815948431499) (lf 114912858267791) (lf 1958111)) (node (lf 3422724115) (lf 8855301943827497320616) (lf 1540279456911474758) (lf 3473729)) (node (lf 101715631349897) (lf 66524279021593) (lf 1612345848116068390) (lf 3416479)) (node (lf 88521357631633) (lf 56630151012359) (lf 16040714415) (lf 113262583201856)))) (node (node (node (node (lf 9799024774) (lf 2031736) (lf 9799024774) (lf 9799024774)) (lf 30239724199943) (lf 5973286921) (lf 7718330419)) (node (lf 43432789794823) (lf 15906218125) (lf 7583965257) (lf 3522833)) (node (lf 117110136316053) (lf 133603213598867) (lf 5973401685) (lf 3342675)) (node (lf 102815008776331) (lf 9150418326558640242840) (lf 132506789404873) (lf 1245208))) (node (node (lf 13355901063) (lf 1035927981531652230) (lf 13893197963) (lf 16443662517)) (node (lf 113811198697607) (lf 1450033) (lf 63227757764691) (lf 3260709)) (node (lf 118207768879251) (lf 1499191) (lf 1117012018962530504) (lf 3309923)) (node (lf 121506840682645) (lf 102816283967642) (lf 15906660523) (lf 105563719991326))) (node (node (lf 2885804043) (lf 15637815465) (lf 15906611405) (lf 136905574121688)) (node (lf 114910844559501) (lf 132503030849705) (lf 14564368595) (lf 3326259)) (node (lf 7896026202252887867526) (lf 1515577) (lf 193520221225040) (lf 3506545)) (node (lf 122606352326807) (lf 106115221553312) (lf 16175177901) (lf 117659958689846))) (node (node (lf 9887797121270329483274) (lf 12550791339) (lf 131405532684431) (lf 3195139)) (node (lf 3422773267) (lf 8855301943827363070096) (lf 122610110882003) (lf 3178821)) (node (lf 7969822186296669536392) (lf 136901614297269) (lf 131407277777063) (lf 95667175669776)) (node (lf 106113677910161) (lf 113812943986823) (lf 1657386792527921200) (lf 131954281152576)))) (node (node (node (node (lf 2617368583) (lf 133057014022256) (lf 2617368583) (lf 2617368583)) (lf 96218610196615) (lf 15638012103) (lf 134706483585203)) (node (lf 96216999387275) (lf 11142049619144025096206) (lf 114912858316945) (lf 3326235)) (node (lf 17044108140563) (lf 1482805) (lf 66526426882073) (lf 3490135)) (node (lf 1286173) (lf 33539064422427) (lf 128108608430249) (lf 86871887822876))) (node (node (lf 9740205152083657170950) (lf 2751782921) (lf 7315497035) (lf 16443416757)) (node (lf 7600842263877932630150) (lf 62126769446959) (lf 133605092925651) (lf 3309863)) (node (lf 100615582834823) (lf 1396146674501828630) (lf 6241820701) (lf 3457383)) (node (lf 990879889489084556) (lf 35738221977629) (lf 130857723248842) (lf 126454441230366))) (node (node (lf 5033517067) (lf 8560118009301034123400) (lf 1695823) (lf 1121530463204868280)) (node (lf 7674566190327676371080) (lf 106114751766673) (lf 14832836821) (lf 3506487)) (node (lf 10330573028832560988180) (lf 66524816023607) (lf 193520221225040) (lf 3252619)) (node (lf 122606218076303) (lf 1745097) (lf 16175194343) (lf 136351656640566))) (node (node (lf 112710479126669) (lf 1417261) (lf 8781650092566125297806) (lf 3326211)) (node (lf 12013707411) (lf 32439284424723) (lf 122610110881943) (lf 3293509)) (node (lf 17044376608787) (lf 101717107875993) (lf 1071984270166999238) (lf 113259361976336)) (node (lf 106113677861009) (lf 118211393151111) (lf 132507057856721) (lf 126457662455886)))) (node (node (node (lf 9597689991) (lf 127004935774343) (lf 14027399305) (lf 134156727763122)) (node (lf 113809185431687) (lf 1360112928808026126) (lf 132505178579089) (lf 3408159)) (node (lf 47832447000599) (lf 4094107701) (lf 103972048106303450790821912) (lf 3318163)) (node (lf 51131384569883) (lf 3959840795) (lf 136904835670185) (lf 117658213859356))) (node (node (lf 110512261111943) (lf 7046897705) (lf 6241755149) (lf 66527500640313)) (node (lf 1187857) (lf 35737416572945) (lf 133055135768722) (lf 3309867)) (node (lf 118208171532435) (lf 101717107957911) (lf 14832738461) (lf 3244397)) (node (lf 17044242358287) (lf 35738222010417) (lf 130857051963562) (lf 100067235512366))) (node (node (lf 11476787339) (lf 1342104577746755594) (lf 1504245711217672206) (lf 1999084)) (node (lf 7674638256168252833928) (lf 132504104607913) (lf 14832803989) (lf 3277117)) (node (lf 119307280507029) (lf 66524279119897) (lf 16242229475) (lf 3473785)) (node (lf 999887088878043278) (lf 47834058006599) (lf 1958095) (lf 1523770))) (node (node (lf 1171471) (lf 7315267629) (lf 5436465229) (lf 3514795)) (node (lf 12013756563) (lf 100617462112403) (lf 122609976533143) (lf 3342663)) (node (lf 32437673615371) (lf 136902151184565) (lf 1071983720075411622) (lf 131951059927056)) (node (lf 864779649745617040) (lf 1035941177416278150) (lf 1085498367919587536) (lf 1753174))))) (node (node (node (node (node (lf 1138823) (lf 1884262) (lf 1138823) (lf 1138823)) (lf 12081004712) (lf 4899528713) (lf 1990771)) (node (lf 43432789794827) (lf 15906218155) (lf 62127843434513) (lf 3293453)) (node (lf 86321931657363) (lf 102816619585683) (lf 999917878962077846) (lf 3457359)) (node (lf 102814874558611) (lf 136901614182553) (lf 66528037642281) (lf 105563317338136))) (node (node (lf 11208351879) (lf 819750800968704134) (lf 1663051) (lf 136905641320661)) (node (lf 113811198697611) (lf 1071953480082866318) (lf 1080978823360086160) (lf 3178789)) (node (lf 47832447049751) (lf 16443187381) (lf 136903762043033) (lf 3514795)) (node (lf 86322065875085) (lf 12550815898) (lf 16040960227) (lf 95668115193886))) (node (node (lf 900812294652502150) (lf 15637749927) (lf 14832771277) (lf 136905641238745)) (node (lf 97316511015049) (lf 132503030849709) (lf 7852499029) (lf 3522863)) (node (lf 118209782145159) (lf 828762948696850582) (lf 122609909481630) (lf 3441009)) (node (lf 88521357615255) (lf 12953518256) (lf 1941709) (lf 102266795671606))) (node (node (lf 1155085) (lf 12550774955) (lf 122609573945487) (lf 1949918)) (node (lf 1812127763) (lf 8855234388183685070992) (lf 1540279456911474710) (lf 3506497)) (node (lf 6789122479188201341064) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 3383707)) (node (lf 106113677910173) (lf 12027736546106405347334) (lf 1974385) (lf 117660629778496)))) (node (node (node (node (lf 1006706695) (lf 131956831289446) (lf 1006706695) (lf 1006706695)) (lf 56628540203047) (lf 7047028745) (lf 7718199347)) (node (lf 43433863536647) (lf 1062946280693907596) (lf 5436416017) (lf 3424537)) (node (lf 954862087250813074) (lf 837769598330101906) (lf 5973401673) (lf 3359063)) (node (lf 711654513434574986) (lf 9150449853405299277976) (lf 132506789404841) (lf 126454038577176))) (node (node (lf 13356032135) (lf 1384489) (lf 113263389532298) (lf 16712114389)) (node (lf 113811198828687) (lf 35737416622125) (lf 47834460741651) (lf 3309861)) (node (lf 87421443301511) (lf 31339772698647) (lf 977398781112287384) (lf 3342691)) (node (lf 720662262378037388) (lf 35738222026805) (lf 15906463915) (lf 113260301500446))) (node (node (lf 5033287691) (lf 12416524425) (lf 14832738445) (lf 136905574121656)) (node (lf 97317584773257) (lf 106114751783057) (lf 14832804051) (lf 3359031)) (node (lf 7896026205551422750854) (lf 35737953558581) (lf 23623073880) (lf 3539313)) (node (lf 122606352326799) (lf 696397) (lf 132507057627309) (lf 1490998))) (node (node (lf 86321394720907) (lf 11745452171) (lf 8781650092566125297862) (lf 3227907)) (node (lf 5570256915) (lf 1466419) (lf 119311441748167) (lf 3195205)) (node (lf 7969822190145161576584) (lf 106115288719529) (lf 128108608413863) (lf 100065222246416)) (node (lf 88521223381137) (lf 127008023060679) (lf 1657386792527724592) (lf 136352327729216)))) (node (node (node (node (lf 4764852231) (lf 136355548954736) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 13490512009) (lf 133605898215603)) (node (lf 113809185431691) (lf 1360113478899417126) (lf 132505178595529) (lf 3391773)) (node (lf 17044108140551) (lf 3825639475) (lf 8120901717) (lf 3539287)) (node (lf 33537051025429) (lf 4094124075) (lf 136905372803273) (lf 100066027552796))) (node (node (lf 84122371432583) (lf 3825606697) (lf 6241787981) (lf 1117027414004367540)) (node (lf 7600842271574581174410) (lf 62125695688721) (lf 118211795902611) (lf 3326247)) (node (lf 118207768879239) (lf 1396146674501730326) (lf 6241755165) (lf 3506535)) (node (lf 990878240020267148) (lf 35738221912093) (lf 130857723248810) (lf 131951999451166))) (node (node (lf 10403029131) (lf 1400875) (lf 1504246261309063238) (lf 942139)) (node (lf 7674638247921714299016) (lf 132504104607917) (lf 16443449557) (lf 3522871)) (node (lf 10330573028832560988168) (lf 66524279136281) (lf 1859683) (lf 3375481)) (node (lf 122606218043535) (lf 1745101) (lf 16175194319) (lf 105565599039546))) (node (node (lf 918820095555379338) (lf 4094009387) (lf 8781650092566125265038) (lf 3350935)) (node (lf 10403111059) (lf 63225610002451) (lf 122609976631495) (lf 3342661)) (node (lf 17044376608779) (lf 136901614297257) (lf 1071984270166999206) (lf 117657408552976)) (node (lf 725166411895472272) (lf 127007486173319) (lf 132507057856689) (lf 131955220676686)))) (node (node (node (lf 10134560903) (lf 100617059360903) (lf 15638143177) (lf 133605831098546)) (node (lf 96217938927759) (lf 97318524510375) (lf 132505178546321) (lf 3440927)) (node (lf 30238650327059) (lf 7852204085) (lf 136903762043093) (lf 3375457)) (node (lf 10478020865789331144716) (lf 3959775259) (lf 1117024664621465768) (lf 1277980))) (node (node (lf 92919001391241) (lf 7046766601) (lf 7315496973) (lf 1693419988130267224)) (node (lf 10035244958226898321416) (lf 62126769446953) (lf 6241820755) (lf 3359023)) (node (lf 118209782145171) (lf 100617327796375) (lf 121510263619740) (lf 3309933)) (node (lf 157232243359766) (lf 175926223011896) (lf 1941613) (lf 105564793733166))) (node (node (lf 13624270987) (lf 102816082665643) (lf 122609573945547) (lf 1999068)) (node (lf 1204243) (lf 132503030800529) (lf 16443416725) (lf 3350935)) (node (lf 101715631349911) (lf 35737953443865) (lf 1892455) (lf 3539321)) (node (lf 999887088878010510) (lf 56630687899719) (lf 1958063) (lf 126456320278586))) (node (node (lf 25840603766799) (lf 4094009357) (lf 62127843434573) (lf 3547567)) (node (lf 14161240211) (lf 133602945179827) (lf 999917878962176198) (lf 3162443)) (node (lf 10404224881745549475850) (lf 136901614280857) (lf 1908841) (lf 136349106503696)) (node (lf 160532187676712) (lf 1035945575462789254) (lf 1085498367919587504) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 1966192) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 7047094345) (lf 7852679219)) (node (lf 43433863536651) (lf 11879686285) (lf 7583965261) (lf 3457297)) (node (lf 99516339658901) (lf 133603213631667) (lf 999917328870719638) (lf 3490127)) (node (lf 102814874558603) (lf 7084382990303170461848) (lf 13282196222757367775272) (lf 113259898847256))) (node (node (lf 13355835527) (lf 1035923583082487942) (lf 181424519471114) (lf 136905641320629)) (node (lf 96217938911367) (lf 1071953480082833550) (lf 1080978823225868432) (lf 3195173)) (node (lf 87421443301523) (lf 16443154581) (lf 136903762026649) (lf 3539297)) (node (lf 121506572230805) (lf 12550750362) (lf 16040960171) (lf 100066161770526))) (node (node (lf 1138699) (lf 12416589993) (lf 15906513101) (lf 136905641238713)) (node (lf 97317584773263) (lf 106114751783081) (lf 6241820693) (lf 3277107)) (node (lf 6715326495144419672198) (lf 101167352037526) (lf 6241853521) (lf 3457393)) (node (lf 88521357615247) (lf 12953518240) (lf 1941677) (lf 105565330604086))) (node (node (lf 15944059559947) (lf 11611234443) (lf 122609439694991) (lf 3162371)) (node (lf 3422740499) (lf 8855301943827497320592) (lf 1540279456911376406) (lf 3522881)) (node (lf 7969714099905612644488) (lf 106115288719541) (lf 131407277777123) (lf 83572547584016)) (node (lf 88521357598865) (lf 12027736550504451858438) (lf 62129454063665) (lf 1572928)))) (node (node (node (node (lf 2617319431) (lf 133056342933606) (lf 2617319431) (lf 2617319431)) (lf 10847144912192706764806) (lf 14027399367) (lf 134706483716307)) (node (lf 43433863667727) (lf 1433647) (lf 7583965201) (lf 3522841)) (node (lf 954862087519248530) (lf 1089971177462849682) (lf 8120901719) (lf 3424599)) (node (lf 837755303000948874) (lf 1531963) (lf 136904835915977) (lf 131951596797976))) (node (node (lf 7305658333200028598407) (lf 3288670247) (lf 1679437) (lf 16712114357)) (node (lf 6420178585566483398790) (lf 35737416622121) (lf 63227757748243) (lf 3326245)) (node (lf 100615985504407) (lf 30239992635415) (lf 1117012018828214424) (lf 3359079)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 16040878251) (lf 117658348077086))) (node (node (lf 2885902347) (lf 15637881001) (lf 15906480269) (lf 136905573990584)) (node (lf 114910844690577) (lf 132504104607919) (lf 16443416787) (lf 3424567)) (node (lf 1253401) (lf 35737953558569) (lf 23623073872) (lf 3309941)) (node (lf 87421577519247) (lf 178126521466952) (lf 15906480301) (lf 126456051843126))) (node (node (lf 112710479093899) (lf 12550758539) (lf 8191291231262545068174) (lf 3285391)) (node (lf 10134659219) (lf 32439284441139) (lf 119311441748119) (lf 3227973)) (node (lf 7969822190145161560200) (lf 106115288719513) (lf 131407143526599) (lf 102264245534736)) (node (lf 106113677893785) (lf 118210990497927) (lf 1657386792259289136) (lf 117661569302606)))) (node (node (node (node (lf 2617434119) (lf 136355683172466) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 14564335817) (lf 134156727894226)) (node (lf 87420906365063) (lf 1360113478899417102) (lf 114912858284177) (lf 3522845)) (node (lf 30238650343447) (lf 4094074931) (lf 8120901705) (lf 3277145)) (node (lf 51129237069845) (lf 4094124059) (lf 136905372803241) (lf 102265050841116))) (node (node (lf 110510650499207) (lf 7046832169) (lf 7315529805) (lf 2039929)) (node (lf 7600842271574581174406) (lf 62126769446957) (lf 133605092909203) (lf 3162411)) (node (lf 118209782161559) (lf 1396146124410372118) (lf 1567303803253391388) (lf 3539303)) (node (lf 990879889489035404) (lf 11658617006051033448476) (lf 130857723052202) (lf 133051511095326))) (node (node (lf 13624254603) (lf 32438747504683) (lf 1504246261309063182) (lf 16443613405)) (node (lf 7674638256168252850316) (lf 132503030833297) (lf 14564368533) (lf 3211577)) (node (lf 88520954929301) (lf 35737953542169) (lf 23757471843) (lf 3424633)) (node (lf 720663361889681550) (lf 14228750536) (lf 16175194287) (lf 113262180548666))) (node (node (lf 918828891648401546) (lf 7315234859) (lf 8781650092016033906830) (lf 3449251)) (node (lf 12013723795) (lf 11289920815357093109778) (lf 122609976631447) (lf 3162439)) (node (lf 32437673631771) (lf 136901614297241) (lf 8781695141208057757862) (lf 1179664)) (node (lf 864779649745649816) (lf 127008023044231) (lf 132507057660081) (lf 133054732320846)))) (node (node (node (lf 11208302727) (lf 127005875364007) (lf 14564270217) (lf 2007157)) (node (lf 113811198713999) (lf 97318524510351) (lf 1080978823360118984) (lf 3473695)) (node (lf 47830836371475) (lf 12416622771) (lf 119311441764505) (lf 3440993)) (node (lf 10478164998020038606868) (lf 11584825526706189451290) (lf 1080992019110232232) (lf 126454307012636))) (node (node (lf 110511187435657) (lf 11879653543) (lf 14027432139) (lf 1693419988130267192)) (node (lf 10035389090457605750796) (lf 62126769446929) (lf 7852433491) (lf 3440943)) (node (lf 100615985488007) (lf 828762948696850582) (lf 14967038159) (lf 3342701)) (node (lf 157232243359758) (lf 175926223011888) (lf 200118431744044) (lf 113261375242286))) (node (node (lf 11476885643) (lf 96218878664843) (lf 114912858300559) (lf 1933532)) (node (lf 1543675923) (lf 132504104607889) (lf 9003002018649834406036) (lf 3375425)) (node (lf 119307817394327) (lf 66524816023593) (lf 1612345848116297798) (lf 3187075)) (node (lf 999886538786652302) (lf 56630687948871) (lf 16040911055) (lf 131953878499386))) (node (node (lf 43432789811215) (lf 7315365933) (lf 5436465225) (lf 3383707)) (node (lf 14161436819) (lf 102816485367955) (lf 8191327264458147414166) (lf 3342667)) (node (lf 87421711769747) (lf 106115288604825) (lf 66528037642343) (lf 86871619387416)) (node (lf 1417385) (lf 1646665) (lf 1085498367919390896) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ef615a82bf0f79 0x1ef43b582b30ee1 0x1ef624084548ed7 0x11ca40cc41707ad) (w 0x17ba40dc477081e 0x1f414b481d8ed6 0x20863b2872e903f 0x1b7c411c7650d31)) (q (w 0x1afa413c1bd104b 0x20ae39888298eb2 0x15fc416c5190f19 0x20c63b286de905f) (w 0x20ce40a85190f1d 0xe9241ac05b015d 0x124c239483781ea 0x1b9a41dc09f1073))) (q (q (w 0x20f61e086e78cfa 0x1b92416c82d1021 0x20fe35083c10cf6 0x1d5a420c1710749) (w 0x211637088438eb2 0x1d12423c3c10c7e 0x17bc424c7570eb2 0x21362ac85729097)) (q (w 0x1af2427c52307ad 0x1d6438f48518eca 0x15443abc75710a7 0x18f242bc64110ab) (w 0x208c38e48598afe 0x1d5242ec1c110b7 0x20843aa485f8eca 0x2034247877890c3)))) (q (q (q (w 0x1ed4247876890c7 0x1bcc38d86ac90cb 0x1cca433c3cf03fa 0x9041a148698cf2) (w 0x1af2436c34910d7 0x217c36648319062 0x21c612285a290df 0x21ce23a843f1031)) (q (w 0xf5a43ac7650e85 0xba43bc493092e 0x1a8a43cc45f0836 0x1d4c39d46a38cfa) (w 0x7f42df86a90e77 0x16fc39d86ee90f7 0x1c94344473b879e 0x21f613582a88d13))) (q (q (w 0xe9a43fc20d0529 0xa5c0b8888184aa 0x19fc34c86bd037e 0x123c42588588cff) (w 0xd1a34cc57f057e 0x16ca35ec133043a 0x21443a1484b8c1e 0x221618383a29107)) (q (w 0x1a7a443c2b30781 0xe92444c6c10e92 0x2236185888b8312 0x1542447c1290685) (w 0x4d42824891891e 0x21ce43984769127 0x1fea40ec57f1039 0x225e2a888958a1e))))) (q (q (q (q (w 0xf042a8863b0bdd 0x18ee36f871d0e86 0x201244cc30b0015 0x77a44dc7fb07e2) (w 0xd4c198489d8286 0x103c20b8504913f 0xb41f682269143 0x1cbe43a872e9147)) (q (w 0x212632188490bd5 0xa6c43ac889037d 0x6fa452c395072e 0x1b0433c869f1082) (w 0x229e18f830c9083 0x17ea454c2850cb5 0x149432848ab8b82 0x22be311861a915b))) (q (q (w 0x22c61df88250381 0x1c8a459c3790409 0x22de37288b58e4a 0x1d2438248b98a9e) (w 0x1c1e39287069177 0x19dc36748bd8d86 0x230642d854e917f 0x2a36cc7630db1)) (q (w 0x23160c288c3830e 0x22e41df48c78fb6 0x197c14483c89193 0x23361bf88b29197) (w 0xefa427c51f109d 0x28c3f848cf916e 0x19e436048d18016 0x234e37182990d83)))) (q (q (q (w 0x1902366c7650d99 0x1b3436f48d5908a 0x1b4a46cc33511af 0x1a8419a88db8cf6) (w 0x237e3ac870e91bb 0x238e27388e18d3a 0x1d54386c7650e19 0x239e45f869c91cb)) (q (w 0x23a62f7867d0e99 0x23ae35088db066d 0x1b12476c0f50299 0x237c381467d8cfa) (w 0xf22477c45909ce 0x87c1a448f18582 0x1f2c28787d291e7 0x23de386871c91eb))) (q (q (w 0x193a350c67b0d41 0x1d8435348f98a4a 0x153a353c1fd0dae 0x76a33dc67b0e46) (w 0x1b1a36bc18b0146 0x19be35582f70cde 0x1aba363c6eb079d 0xaa233ac1fd0cea)) (q (w 0x49c0ec46af80b2 0x188c32748fb8312 0xf1414183a291fb 0xe9402f83a291ff) (w 0x240e428871c9203 0x62400549058532 0xa8a484c18b120f 0x9ac2db490b84d6)))))) (q (q (q (q (q (w 0x243e16783c4921b 0xefa488c5590b69 0x1d94380491391a6 0x116448ac71d0ecb) (w 0x24661f48474922f 0x1a7a48dc6230c95 0x15e248ec4591176 0x1c4248fc2150b1a)) (q (w 0x20a4367492190d2 0x20a616a83c88d9f 0x1c0a491c8e30381 0x23bc3d647038eb2) (w 0x15fc2b148ef8f5e 0x249e41f81c0924b 0x1c1427384590fdd 0x1a7c33b86790e1e))) (q (q (w 0x19de47781c10d3a 0xe9a1b2c6a706c9 0x1a9e33182690d5e 0x3c426d81a7021d) (w 0x1c16190810e8d5f 0x23be14c88890381 0x12d628f84b50a01 0x17fc2fe84190b41)) (q (w 0x4a418283429253 0x105c20e86009257 0x24be33c8746925b 0x129a498c0610b6d) (w 0x11d2253c3d307aa 0x80c1c5493387ea 0xac41e0493583fe 0x24e612382e0926f)))) (q (q (q (w 0x1f3449dc20d1009 0x95417683a2927b 0x25063ab8552927f 0xa6a4a1c31f0749) (w 0x1d7c33349458d9e 0x7f400186a5128f 0x252e2be863e9293 0x253648480970eed)) (q (w 0x43a4a7c5190c81 0x20c41df495189ae 0x199c0014953852e 0x103c1fe46678cd2) (w 0x255601584748cd3 0x21be19a886f0c85 0x19a623b866908e5 0x255e1a883530f21))) (q (q (w 0x19024acc49507ad 0xd544a7495b86aa 0x250628c8941129f 0x1b424aec20d0ac9) (w 0x1842dd495f8cf2 0x1064250496180be 0x16ea4b1c5fd0bfe 0xf024b2c05b00ba)) (q (w 0x1d5c321496786a6 0xad42f745538aa6 0x17042da4969891e 0x19e633c86e292d7) (w 0x197c4b6c4d90a79 0x19e633c874692df 0x25bc32d47478782 0x25c630f865c92df))))) (q (q (q (q (w 0x19624b9c48f0bdd 0xd4c3d549758b82 0x25e626a863492ef 0xef44bdc8d70665) (w 0x25fe191865c92fb 0xa924c0c53112e1 0x257c3994983847e 0x257e30f865a8e67)) (q (w 0x125423a49858b7a 0x26262de865e930f 0xa5a4c5c58b0bf5 0x136432f498d9106) (w 0x123c2bf8552931f 0x26462be855e8aa7 0x197237ec75f0df9 0xaac2f649938c5a))) (q (q (w 0x1f0c158877a932b 0x265e14782b30f87 0x1d0a3e1c76b0f85 0xd543f649998e1a) (w 0x26761f485049337 0x141a4cfc7590e61 0xf5a4d0c029005a 0x228428089a389a6)) (q (w 0x217c38049a5888a 0x17fc12585a08e03 0xfcc283485f8bf6 0x1b3e3678294934f) (w 0xf5a4d4c1ff0719 0x144c32049ab899a 0xba40ff82e6935b 0xba617683aa85cf)))) (q (q (q (w 0x26be2b187330669 0x192c327824f0b3d 0x26364c685ec9363 0x1b124d9c6c1052d) (w 0x90411346c591d2 0x26d61a488e98686 0xf224dbc8bf0665 0x26e6100820305ca)) (q (w 0x35c16c804501a5 0x251c37540458122 0xf1a375c3cf0006 0x91c1c54947914e) (w 0x76a4ddc3c9078e 0x155430c49bd8122 0x27061838348937f 0xd024e1c3070755))) (q (q (w 0x27161008367044e 0xcda4e3c4d50cb1 0x1041eb46cf8d9e 0x233e467854c8083) (w 0xe92392c7250e95 0x213c449474b860e 0x272626c86169127 0x192a4e5c5110a99)) (q (w 0x193a4e6c59b0a42 0x14024e7c64b049e 0x1db24e8c5070822 0x7f24e9c7bb00fa) (w 0x19be18c86070cde 0x2756222844d01a9 0x1392488c5d91221 0x219a4ebc1bd11c2))))))) (q (q (q (q (q (q (w 0x216c2a649d98502 0x6f24eec1bd13b7 0xc1c30e49df8232 0x278e17d834293c3) (w 0x7024f2c5590c2d 0x18d24f3c33311ce 0xef24f4c3230c26 0x162430048d591aa)) (q (w 0x15424f6c66313d7 0xf1a4f7c4e711ee 0xc8c1d149f183de 0x27d642d855093e7) (w 0x5dc0de49f7837e 0x146442a864293f3 0x144447148558afe 0x141a4fdc9df0232))) (q (q (w 0xaa24fec53f07e2 0x27fe2f189839306 0x280621485c50b65 0x1c8a501c1e703b9) (w 0x9bc1d347238e4a 0xccc46d87128e4b 0x236e47383328e27 0x214c2a648e7837a)) (q (w 0x23840e0470f8e1e 0x27d40de485389ca 0x281624085e891c3 0x238e09288e30379) (w 0x281e10c858d0ae9 0xf1a504c47f0aa1 0x16ac1d14a0b86de 0x85c1b98346941b)))) (q (q (q (w 0x153439185e8941f 0x1bd637a83ce9423 0x15542dd4a1388f6 0x285e2ed8664942b) (w 0x22622f9c5f30c95 0x1ba436a4a1984de 0x13f401585008dab 0x77400d81669437)) (q (w 0xb6c1e24a1d825a 0x288636a8336943f 0x288e50d83fb09f9 0x17b2512c85b037d) (w 0x14242a64a278902 0xd0c01482269453 0x17141eb4a2b8682 0x28be09281bc945b))) (q (q (w 0xd1a518c57f0abd 0x9043284a33848e 0x15d251ac5910aea 0x1bbc1e74a378432) (w 0x15d401683f88ddf 0x21c42bd4a398ae6 0x162432548718ae6 0x28f6311865a9477)) (q (w 0x167a32cc6230cb1 0x23dc2a44a3f848a 0x1bcc1e748f789ce 0x196c30883a28de7) (w 0x290e13d873a9483 0x1992522c7570c79 0x245c2a84a478ba2 0x292e09283329493))))) (q (q (q (q (w 0x137a526c5d110bd 0x18c2164a4f8212 0xef2528c5b50b66 0x1cc2529c643108a) (w 0x60c1d247038e06 0x29561ef87bc8e63 0x17ea52bc4790aa1 0x1640ee4a598b12)) (q (w 0x29763318a5b83b2 0x6fa46ac36111a9 0xf6422c4a5f80fe 0x298e1a883c094c3) (w 0x29961a180290681 0x247603f891d037d 0x1c12533c3710c9d 0xee43e1470581e6))) (q (q (w 0x12d609584b48f87 0x20ea4d3c53f134d 0x4cc507483b8bc6 0x21e61f58878941f) (w 0xa338c6710005 0x19ac00146738ce6 0xe33680028cd7 0x7f2336c6a503f9)) (q (w 0x1aac0fe46a58d52 0x7f635681fc8d53 0xf3a355c6ed079d 0x1d8c34a43cf8de2) (w 0x1a363ac868c8d2b 0x1a2a343c7490d0d 0x1ba4347468b8dd2 0x1a5e37486968d1f)))) (q (q (q (w 0x1bda356c75f0e51 0x1d7c35b46e98ebe 0x19ae3b0866a8d6f 0xa355c7610d55) (w 0x1d4c35240038ea6 0x1bb63a986ee8d4b 0xf3a354c7410d51 0x1c6c34243cf8e82)) (q (w 0x19c638d86708d0b 0x1a0a377c71b0de5 0x1b7434946838dba 0x1ad636e86b48d27) (w 0x19ca365c6dd0d95 0x133c4f446738dba 0x1bc602f89308dbb 0x89a379c33b114d))) (q (q (w 0x9c1fd46f7803e 0x1ca622585fe8e37 0x1d0600380f91369 0xe923a4c05f0319) (w 0x3f41d24753831a 0x1b2633886c88eb3 0x1d7e32088e509c9 0x217a3b0c6d50665)) (q (w 0x13344e447638b92 0x1864267861c91cb 0x27262e986649263 0x704091811f0ce5) (w 0x4fc09c800a93d3 0x29ae49785ec94d3 0x12e2536c0f90971 0x19cc3964a6f81fe)))))) (q (q (q (q (q (w 0x2116422864294e3 0xaac2be8a738782 0x26fa53ac5ff0bf6 0x4e41a149bf85da) (w 0x4644eb4a778612 0x1d7e08d875e94f3 0x265253dc8cd078d 0xd2c1e249958b7a)) (q (w 0x46c2724a7d8556 0x2a06012800a94ff 0x214a3afc3550ebd 0x2942429c5130232) (w 0x25c43204a838b82 0x2a1e04b81dc950b 0x2a260b582190085 0x18e41e582ab0bdd))) (q (q (w 0x1d0c3aa86430696 0x17ba31cc7550c7a 0xb92545c3c10cf2 0x3fc3a04a8d86da) (w 0x2a3e1b789f08e83 0x16ca548c0270a0d 0x14c432f4a938882 0x5600a83e6952b)) (q (w 0x2a5e29c853b07ad 0x12cc5274a998cbe 0x8d443d4a4f8c52 0x190c2f7827b063a) (w 0x8d642c857f1422 0x12ea4e3c4d3138d 0x2a6e28284fd01f2 0xfb42e9858b0ae5)))) (q (q (q (w 0x2a7e16f83c8953b 0x17ea550c5591539 0x17f2551c413081e 0x1412552c5ff0832) (w 0x5422a4aa78262 0x1764426401588ae 0x2aa62e483d6909b 0x1764555c5590b65)) (q (w 0x190c18e8620955b 0x18a42598616863b 0xc7618e863c955f 0x1862558c3ed0af1) (w 0x2ad617e8ab38c56 0x115402680110ce5 0x3a42584ab788b2 0x1c2a55cc4e309ce))) (q (q (w 0x139c07484b1156e 0xf6442640e989c6 0x1bb438c85369577 0x115402684268a6f) (w 0x1744455445588b2 0x17bc21c8a428ddb 0x141238cc57f0bd2 0x19d439c48ab87b2)) (q (w 0x290e45b854c8e73 0x17643324abd877a 0x2b0646689f0957f 0x2ade22a8ab70dfd) (w 0x2132561c42508ad 0x104c2ba4ac58afa 0x170432f4ac78af6 0x2b2e1d888ce9593))))) (q (q (q (q (w 0x17442e0884b12e9 0x2aac2208a509097 0xfdc2824aab8ab2 0x2b3e55184fc959b) (w 0x1bb2568c8c10379 0x2b3c569c417083a 0x1862567c5d10b82 0x196a56ac62b0602)) (q (w 0x2b3c56bca510c1e 0x2b6e0c383a695b3 0x1b7c1e04add84de 0x2b8607d834295bf) (w 0xe9a571c3df09c5 0xfb454d4ae584ca 0xc1c1a04a9b87a6 0x2b1656285ee95cf))) (q (q (w 0x1b1a566c1411599 0xf1222ac4550dfa 0xb41124ae986e2 0xc42575c5750ae6) (w 0x2bb61a48347063e 0x13a2577c13f0446 0xf5a578c4af023e 0x14741eb4af38b2a)) (q (w 0x104451c4af58a42 0x149c1eb4af78ae6 0xe0c1e54af98a52 0x134c222881895f7) (w 0x2bf62e3865e9033 0xc3a57fc62f0cb9 0xe8c580c3a701f6 0x2c162ec855a9607)))) (q (q (q (w 0xd22583c6730dfd 0x15f42b14b09860a 0x2c3623c89ec9617 0xd1c267856d0a05) (w 0xddc09b86510c9e 0x2c4617c83a4961f 0x2c4e2c883750ca1 0x165c2fe82470ca1)) (q (w 0x1bb258ac5c10ba2 0x173c32f4b178afa 0x2c6e13283a29633 0x6f258ec8b70aa1) (w 0x4442834b1f822e 0x2c8e45a85509643 0x186a592c44507ad 0x196a313c6270602))) (q (q (w 0x2c1c2134b278b8a 0x13400883cd095a 0x1ef422c80e909c6 0x23dc38e87650e1a) (w 0x196a008c4810a92 0x170432d404d8b96 0x186247bc6230f7b 0x28aa537c61714de)) (q (w 0x92c2cf4b07860e 0x2cae21483d69653 0x2cb61e9862d1361 0x2cbe04d80950015) (w 0x29fa598c5c70cb5 0x264c1eb4a7f8a22 0x2cce2ef86649327 0x27a259ac6570c95)))))))) (q (q (q (q (q (q (q (w 0x5aa4f4c1bf02ea 0xff61fe802b0042 0x153c59bc7230bd9 0x2cee02d84729673) (w 0x2cf62ed842b0b76 0x170456989c70a55 0x1d5e3ab854c967f 0xf1a5a0c3d30a79)) (q (w 0xaf433a4b4383e6 0x5c40df4b45856e 0x2d2609281c0968f 0xf1a58bc479162d) (w 0xdc41e34b4b83e2 0x2d3e22089a2969b 0x23325a8c57d0af1 0x2d4e1e383c905a6))) (q (q (w 0x14025aac41308d9 0x20e25abc4b7027a 0x12444ac48398852 0x2d6625b850092b3) (w 0x170456989c707ad 0x2d6e18583aa95a7 0x1d3a5aec3d909cd 0x2cc41024b5f8dde)) (q (w 0x2d8e391855096c3 0x143c2a84b658bd2 0x88c1fa857896cf 0x2dae26584ba96d3) (w 0x27f25b6c53f0cc9 0x2a525b7c0fd01ea 0x10744384b718b82 0x29142a84b738ae6)))) (q (q (q (w 0x2dd62e4865e948b 0x2dde2c883850ca1 0xf5a5bcc23f0449 0x9d433a4b7b888e) (w 0x2dfe39185ee96fb 0x2a9a5c0c48f1122 0x12dc27e4aa7909e 0x22641d24b8387d2)) (q (w 0x2e1e09c81d8970b 0x19325c4c62f0c9d 0x45c4f34b8b8c5e 0x2e3e315865c971b) (w 0x22425c8c62b0cb5 0x17ba5c9c48f166e 0x15644384b958afa 0xa407c800a972f))) (q (q (w 0x2e6e0a081de9733 0x96a5cec3f30a09 0x16da5cfc66d0d6e 0xd843e94ba184da) (w 0x2e96393854e9747 0x14125d3c26b0755 0x2a530c76514c2 0x132c4394ba980be)) (q (w 0x2eae4d383f30a0a 0x2af25d6c26f0755 0xa5a55ec51906c2 0x5ec3394baf9062) (w 0xabc3364bb182f2 0xabc0fe4bb3855a 0x10a441d4bb5855a 0x941508b789077))))) (q (q (q (q (w 0x135426586168543 0x2ede04c82a696f3 0xa925dcc26b074d 0x132c25c4bbb858a) (w 0x27fc11482a8977b 0x248e08c892293ff 0x29b25dfc2150ae9 0xc041d14bc18996)) (q (w 0x16d4221842c9787 0x2d7c18e4bc58b76 0xb641bf83ca863b 0x2f1e1bc83c696bf) (w 0xe925e4c2d30791 0x15fc5394bcb8616 0x3c40db4a738566 0x9141144bcd8366))) (q (q (w 0x2f4610a82a2979f 0x2f4e1d380fb0745 0x1d3e18c874f0c41 0x2f561f9809b08e9) (w 0xc3a5ebc2070531 0x16f42f64bd98646 0x1cbe397856097b7 0x2e6627e8b990a09)) (q (w 0x15ec2be820710dd 0x8c0054bdd8ae6 0x1ccc2b24bdf81ee 0x7fc16289288e67) (w 0x2f8e33e829697c3 0x1282362c6c50531 0x23641e04be5887e 0x2f9e5b5850491b3)))) (q (q (q (w 0xc325f4c0f70015 0x2fae30e86170646 0x141c280841107f5 0x2fbe13a894897db) (w 0x154a15cc2b903f9 0x87c1a345538a32 0x23661a888d897e3 0x2fce0a0813b0015)) (q (w 0x15cc2bd82450449 0x201c24c877697eb 0xefa5fbc2b30562 0x132c2824bf98762) (w 0x24ca1f9c3f3134e 0xfb45fa49338bbe 0x2ff609d81d897f7 0x15925ffc3f10af5))) (q (q (w 0xc441a14c0187b2 0x2bb411382010482 0x3016225853c9807 0xba2603c65d0cb6) (w 0x1b3414a833704aa 0xd542a942e990a2 0x1ade35b866c8aa7 0xa52604c2b311b1)) (q (w 0xc8c32d4c0b8cfa 0x298e1598a62981b 0x13b626584ed10e5 0xf12439c8310529) (w 0x104c2824c0f85aa 0x1b341984c11883a 0x945764c138dbe 0x14244554aed9806)))))) (q (q (q (q (q (w 0x169c36e865a9157 0x15ea601c3a7074a 0x52a60ac025004e 0x2fa20a5c0050012) (w 0x305e1a38341027e 0x261e2ea83eb130d 0x3066093812d0015 0x83a60dc56d044d)) (q (w 0x2522358c66b0d62 0x29ba033c06700d2 0x2de43118b2715ea 0x273c18f8b6080d3) (w 0x188c30c80690c9e 0x16d422185ba80d3 0x20404787688887 0x1eb403e8772983b))) (q (q (w 0xf7c22c4c1d983a 0x308624285ee983f 0x13925b2c48116c9 0x5dc3cc4c23824a) (w 0x249a612c7d70f5a 0x4944f34c27822e 0x30ae24084569853 0x17ac24082b30fc5)) (q (w 0x23c3d54c2d8bd2 0x16f454a4c2f8fc6 0xb1c16082049863 0xa8c02c8a809867) (w 0x298438e4a81854a 0x30d60c583a694c3 0x2a061d38bd31501 0x133425d4c3784ba)))) (q (q (q (w 0x196c26c86349873 0xd2261ec65f1877 0x2a61fc21d0266 0x175c1514c41814e) (w 0x49c0c481de9887 0x311e0508c40988b 0x175c153825f1881 0x190212fc2c51886)) (q (w 0xce41c447578eae 0xba620c241063e 0x2b1c1fc4c4987ea 0x31362ac857a9897) (w 0x313e3f483df0fc9 0xa8a628c5590ae9 0x2bf2629c2470482 0x2a1a61dc5c71876))) (q (q (w 0x24542a84a8783ce 0x315626684b8922b 0xd224c7c98f0c69 0x175c5f04c5781f6) (w 0x171c2da4be18b96 0x177462dc26118b3 0x317e12e83a698bb 0xe8a630c5d90af1)) (q (w 0x123c3fa4c63863e 0x14643c54c658906 0x1992634c80b18cf 0x123c42a4c6b8bc2) (w 0x31be2e085fc98db 0x2ff2638c4b717d9 0x2f9a5fec5410312 0x2f124d0c9a1005a))))) (q (q (q (q (w 0x25c0054c738bba 0x2cc0ef4c758122 0x98c1d34c7797d2 0x76c02d83a698f3) (w 0x16ac32d4c7b8316 0x76c5ef83a498fb 0x364224807897bf 0x31ec5ef444981a2)) (q (w 0x5b44a8816497bf 0x31fe096803912a3 0x75a640c26b18c5 0x31ca641c189024e) (w 0x177443e4c7384d6 0x32161358c5290fb 0x2f2e5e580fd0c35 0x2e4a640cc81078d))) (q (q (w 0x286c0a34c878a32 0x8841534c898a02 0x84c5db4c8b982a 0xa5c12a85b6976f) (w 0xa9a646c7a50102 0x198c647c0230052 0xd1c1a08be91923 0x2c9626c8b249927)) (q (w 0x3256142865f1152 0x28fa5ddc5dd1775 0x28fe326864f083a 0x3e205800f0065) (w 0x129264bc62d0c9d 0xe92251c4a307a2 0x129619189f300be 0x17aa64cc4810a9d)))) (q (q (q (w 0x32761598c9b8afe 0x17b264fc03f02cd 0x1c8449789899312 0x174c4c54ca18aa2) (w 0x328e222853c9317 0x2c9632d8b250cbd 0x32962c485d30bf9 0x19f43b28ac31919)) (q (w 0x30742a787270e3a 0xaac16285f10f4a 0x1da424a87ad08f2 0x174455245f1893a) (w 0x197c29885f10f4b 0x17c62e58b250b96 0x17fc30185d30b41 0x2b0e317865a8c07))) (q (q (w 0x20643764c8d8b82 0xf12653c597162a 0x329c5644ca98702 0xf5a653cc8d040a) (w 0xaac41e4cab893a 0x1074208884c995b 0x32c645e8298995f 0x1a23afc5130ebd)) (q (w 0x17c42ff4cb38ab2 0x32d603081908be3 0x11be237866308e1 0x142428786510f71) (w 0x32de2ea860088e3 0x1e4265cc3710ca1 0x1e2265dc50f0a22 0xdb41e54cbd8a32))))))) (q (q (q (q (q (q (w 0x4e462b8b86997f 0x184c07f831098af 0x32f44014cc18646 0x104c5114cbb9976) (w 0x21a42b04cc389fa 0x331e16083c4998b 0xc42664c05b0545 0x332e1a3834101ee)) (q (w 0xa9a666c5dd0cc9 0x113c03b4cc99992 0x6dc32f8055199f 0xb541024cd18362) (w 0x9141534cd385b6 0x242444e4cd58496 0x62417f83a499af 0x336e1c183c699b3))) (q (q (w 0x197a66ec5311311 0x12043e44cdf8b8a 0x18c41eb4ce18fa2 0x338e083816e8c63) (w 0x2322672c08f0f91 0xdf467148c98762 0x10840b74ce795f2 0x14b2674c5a1083a)) (q (w 0x2f02675c3d107aa 0x3f461c4bc189de 0x24362ee890c9873 0x227252cc5d314b1) (w 0x7bc5e3489d8a82 0x2d7e0f98b5e99db 0x3a65ec50f1979 0x7bc66d400f8466)))) (q (q (q (w 0x247e2e9891e8467 0x1d3a5eac53f17a9 0x14fc1f9474f8c0e 0x2f462f08bd087e7) (w 0x2eea543c12d150d 0x17446374cdb84c2 0x2ffe2ef8bfe98df 0x30ea527c51f149d)) (q (w 0x1c5774cef8406 0x27fe2f189fe95df 0x31fa553c541154d 0x140224c7f8402) (w 0x2c3e28e8b0e808b 0x2d605a8005016d 0x2e0a05bc539149d 0xc2c5e54a4f8a7e))) (q (q (w 0x13b627584ec9707 0x335a5e5c00718fd 0x7ac0224c7f8a82 0x2aae2ec8aaa808b) (w 0x2eaa5cbc5d9172d 0x20422c4bab8a7e 0xf1266bc3df0906 0x8c5484935926a)) (q (w 0x33c625686ee9523 0x1282679c5c10fa1 0x128630085fd088e 0x81267ac3670789) (w 0x33e61b68cf786ce 0x278a67dc36b0685 0x93c6374cfd8272 0x340621f842c99ff))))) (q (q (q (q (w 0x175c10f82111251 0x3416311864c9a07 0x28fa683c623147d 0xc241a44a3f843e) (w 0x28fc1a34d098272 0x342e3818458947f 0x168e2ba8ac70b45 0x2e1a686c0f90c39)) (q (w 0x29ba09cc13915c2 0x18c13848e591ca 0x9c2570c5b50b66 0x244455680630506) (w 0x343e0f283c6970f 0x261a2c3c7390b0d 0x15fc40b47398152 0xd6c6364d11901e))) (q (q (w 0x312e625857a9a27 0x19a6002842b0cd1 0x17c268ac26b1501 0x3d40c645f18b96) (w 0x346607a81469a2f 0xcfa03cc44f00f1 0x113e00380f5044e 0xd0a68dc5c11879)) (q (w 0x16ac2fe4d1d826e 0x17fc3148ca29a3f 0x34862e5865e9947 0x348e2e5898f0099) (w 0x2b9a692c2850745 0x812583cb07047e 0x1aa436d4d2785f2 0x1b6e16383c48d53)))) (q (q (q (w 0x2f4c1d380610319 0x167c20c8b549a53 0x34ae2bf863e96ab 0x34b613585dd1501) (w 0x19a59bc48f166d 0x6840cf81010206 0x5d40b9867280cf 0x40e16882a48203)) (q (w 0x16e2697c0990551 0x349a582c5b7160a 0xd1a698c2d305b2 0xa41a14d338056) (w 0xd0a69ac30715ce 0x34de01482171a4e 0x34e636e8c390cb9 0x140428384111345))) (q (q (w 0x9944428cee9a77 0x18b4269864e9a7b 0x9401183469a7f 0x106420b86509a83) (w 0x35161f5846e9a87 0x16ea6a3c3050745 0xad43b44d498bba 0x353610f83409a97)) (q (w 0xd0c1a382191a4d 0x354610c8c4a9a9f 0x1eb26a9c23f0789 0xf7c0744d5587be) (w 0x28a6514865081d3 0xd54289811b10dd 0xdac1ba820490df 0x35661c3864e9aaf)))))) (q (q (q (q (q (w 0x8e4205850b10cd 0x15442a7843b04fa 0x2fc06083bf0782 0x208c34386df0e3a) (w 0x8441a3427d8d3e 0x9745e9440b86e6 0x357629f87f09ab7 0x357e3f9820d0f91)) (q (w 0xa626b0cb250bfd 0x20ac2b04d639056 0x35960bb879c9057 0x17d43264d67837e) (w 0x8126b4c3c50cb6 0xb5450f8d690c5e 0x2be43294a1f878a 0x25ae2e8896a9ad3))) (q (q (w 0x287c1c0837b0409 0x26ae4d58a1a9ad7 0x1e2609281170f11 0x287c32d864718dd) (w 0x35ae2e08d6b05aa 0x1da4d7c20d135d 0x1de0db81b100aa 0x1e243c081190f95)) (q (w 0x1e2648182968363 0x45c03e820d11dd 0x1e0c3b787dd0f52 0xa5c45e84569adb) (w 0x1f4c1068810917b 0x35c624c8cb69adf 0x35ce64c808f10b9 0xf7c6bac08f08b5)))) (q (q (q (w 0x35e609283349aef 0xa6414a804b17dd 0x35f60f583c89af7 0x1d1e15987471939) (w 0x227c2b0861f137d 0x210c45f899f0c7e 0x31661328c58937f 0xefa6bfc2651109)) (q (w 0xd441de4d818566 0x361669b83469b07 0xa425288370015 0xc8c19283410686) (w 0x362604788ee9b0f 0x362e158807d124d 0x1faa365c6cb0ea1 0xb8a4cbc9970ed6))) (q (q (w 0x9241714d8d848e 0xf226c7c0d701a6 0xce41514d91859a 0xc1c30d4d938746) (w 0xd444bd8a629b2b 0x40e04e810292f7 0x6f24d4c2031351 0xa2406b4d979046)) (q (w 0x4b40eb4d998516 0x2f7c0ec412d814e 0x2d143a84bdf8306 0x12c12d47518c42) (w 0xb0c16482048097 0xa540258298968b 0x282628b8a088097 0xa5414b8013041d))))) (q (q (q (q (w 0x366e13b85be8027 0x36762ba8cd50b45 0xf5a6cfc1850015 0x8342b04da1958e) (w 0x1cf46cd80129b47 0x10e437a86ef0d6a 0x153c2c285830a2a 0x22d42f785ed0aa2)) (q (w 0x4e37186e5125e 0x1cea2c1c09b1265 0x9b415246b58872 0x153c0b88a248e77) (w 0x289660a8c4a8e7b 0x366e055821d054d 0x199a4dec1811379 0x16243264da582f6))) (q (q (w 0x1e6e0bb879a9b4f 0x170c6d4c4290b6d 0x49c0bf81d69b57 0x187449884b8824f) (w 0x36b611f822882ff 0x19926d7c07b054d 0x7bc1e44db18bae 0x36d620783f89b67)) (q (w 0x243a6dbc1210ccd 0x16346374db9863e 0x197c5528a969b77 0x11a42bd4dbd8b96) (w 0x30c42a74469854e 0x1b9449788b50bda 0x187c4a54c318dc6 0x108420d86009297)))) (q (q (q (w 0x36fe28a86f48837 0x2f3a6e0c4cd0a79 0x208c0df4bcf804a 0x208c1cd81bc9b87) (w 0x1a741c889b69b8b 0x371e1cb89b7837a 0x1b7a6e4c5c515f1 0x19544004dcb9b8a)) (q (w 0x37362e08ca49003 0x17b2400c8010fb1 0x188c32e4dcf891e 0x24b459a8aa49ba3) (w 0xc9432e4b358b2a 0x375624088549ba7 0x28f26b0caa51ac1 0x126c5284dd78b8e))) (q (q (w 0x376e19681c09bb3 0x377614d81bb066d 0x19b42ab82370ac1 0x22433986670e5a) (w 0x83414a829b0106 0x199e0bc8da4846f 0x15226d2c11d1b6d 0xab414a4db78a2e)) (q (w 0xbbc1798399046e 0x21443668821113e 0x8341de86550dbe 0xbbe3168958846f) (w 0x158c2ab801914e1 0xaac14c40198ac2 0x22404186709bbf 0x378e07f830c9bc3))))))))) (q (q (q (q (q (q (q (q (w 0x9c402d856908dd 0x37962e885fe80b7 0x1d0c64e4de78b82 0x18a46d04de990a2) (w 0x1eba6d0c5d90ab2 0x222414b4deb8362 0x312e2ac8c4a9bdb 0x37be14182890b6d)) (q (w 0x17fc30085cd15e5 0x2bce24d8caa8b9b 0x2f5c1a34cab8b9a 0x1b7c088885117af) (w 0x8126f8c3bf1162 0x37d616e8df385ae 0xd046648c8f17d1 0x196a5f8c21f17e2))) (q (q (w 0x13345364c8f864a 0xbf4315861b0686 0x324e6648c9294db 0x30c26fbcaa51649) (w 0x4a40054df9891e 0x341420e8b289bf7 0x107454b4b2991fa 0x37f647e8d051ba2)) (q (w 0x37fe284857d0ca1 0x2ad251bc24f146d 0x12744c54e018ab2 0x36862e28da09317) (w 0x162e2c5849d0c01 0x17ac29885bd0cb1 0x3414284857d119e 0x18ac1024e0391fa)))) (q (q (q (w 0x262e4c58a989c0b 0xddc2c785290ca1 0x381e12785fc9533 0x7041038111068d) (w 0x34c0b081b69c13 0x382e1a983bc82c3 0x5aa364c6c905ed 0x333c0da4e0d803e)) (q (w 0x259e1588966999f 0xa4a707c85d0aa1 0xe9c1a38255040e 0x6fc0e081710222) (w 0x2b6a149c67d0d46 0xa0c1d34adb84d2 0xef2170c2e11c23 0x1b7c517854d0336))) (q (q (w 0x1b4c36686a1116a 0xc348817c9c27 0x1a46444829a8007 0xa9a444c285074d) (w 0x1f44774e158156 0x5f4349870a9c2f 0x1f020bec0ed0962 0x1ec1038291054e)) (q (w 0x3ac36444b18556 0x1b2603e87768d27 0x11ba70ccded1691 0x1b7c03d870d16ba) (w 0xf025aec3bf1162 0x28ba15dc34f0576 0xeda46dc12511b6 0x1f445843b78d52))))) (q (q (q (q (w 0x25761ef895c8d53 0x5aa70dc0fd1779 0xeec4d94e1d807a 0x9ac6974e1f8d3e) (w 0x185630a80689a5f 0x38861eb859b0ca1 0x23c4f38e1f1691 0x276c5a44e1f824a)) (q (w 0x143423f89ee93b7 0x13c14d43db87b6 0x389642d8b489c47 0x1aa2713c0ab0551) (w 0x143c4ed46a98562 0x1df24edc80b0d92 0x12043bd4e298a1e 0xf12632cc650ee6))) (q (q (w 0x95450a4e2b9c22 0x35dc14d8565084a 0x2d2250ac20d07be 0x143c4054d778962) (w 0xe92717c54d1c5b 0x10742964e318346 0x1076327864d09a6 0x2012719c52d0ca1)) (q (w 0x18026d3c8071b4e 0x38d624c859705ba 0x225a672cce50f4d 0x2e8c3c04e37916e) (w 0x266c3c24ba392ae 0x46c3bf495792ae 0xa4cdc4e10362 0x23c0e040ed81da)))) (q (q (q (w 0xa9a71dc1191c73 0xa9a71ec2c90422 0xc3a519c2111466 0x6140d18aff1ba2) (w 0x1b241588e189c7f 0x1f043d887cd0eee 0x18bc1be864e9c33 0x1f4446d87b49c83)) (q (w 0x153c39386e7110e 0x13414480d508f2 0x14c41a58163040a 0x28f404a8055139e) (w 0x6343118dd111fa 0x3ec71f830f03f2 0x3904176854302e2 0x240828cce82c7))) (q (q (w 0x374432f830f050a 0x391613282049c87 0x7b41d382551c31 0x1c1407b816a9c33) (w 0x273c47e862d061e 0x391e720803d070a 0x1f9a724ce45074d 0x38662a18e3f1c32)) (q (w 0x1f1c47e834b11b5 0x3ec0b1830f0f56 0x7e47238e4902e2 0xbb42a187c11c32) (w 0x301a70cc5091c82 0x238c3d84e4b8c46 0x124c23783d90f9a 0x7e4694809515f2)))))) (q (q (q (q (q (w 0x3ec71f8163031a 0x58e2a181710742 0x1534726c4bd0a6d 0x1c7424684891846) (w 0x1a74411827d11be 0x1aa45a48c290636 0x1ddc36481250562 0x2a5c57f4e4f8f9a)) (q (w 0x64c0f68e4e9ca3 0x812727c2ed0f82 0x3892723ce411c8e 0x14c40fe854d1bc2) (w 0x2d7432f83b50766 0x2be424984290b8a 0x201c159830f01ba 0x198c102822d1c6a))) (q (q (w 0x2d763e681250f82 0x2d7457f8c051585 0x99472385271c96 0x36a25aec79d074e) (w 0x198c57c8da98b8a 0x393c5ae81f89c4b 0x150c3e08e1902c6 0x58e3f385430f62)) (q (w 0x388270cc59b07ad 0x171457c8e21870a 0x1974142862d040a 0x38c41d18aff0cbe) (w 0xf41c2816a9c9f 0x3d40788e451ca7 0xe941d18901031a 0x1424722ce410a86)))) (q (q (q (w 0x395e4e782049cab 0x2cac2d94e598c46 0x396e087816a9657 0x1c9c3518a2f0f99) (w 0x171432f85310a9a 0xe940b88e4515f2 0x7e472a85430f62 0x58e0b18e4f0a86)) (q (w 0x16f42e585eb100d 0x17fc4034e458cbe 0x153c1708479091e 0x391429881a30cae) (w 0xb863bb866303fe 0x349c2cb8973100d 0xa4c393874d05c2 0x1f9c3bb86c90562))) (q (q (w 0x19442be864f0f82 0xe9c0d18afc85c3 0x7b4170497384ca 0x14243d882e186ee) (w 0x32da722c1630a86 0x172c3228d27047e 0x11e4403865f0cba 0x15342a888910a62)) (q (w 0x1b2415882930e4e 0x57c1a387e70eee 0x7b41bb87c105c2 0x150c3d881631c8a) (w 0x32de480800a85c3 0x24ac1708e4594ca 0x16da170c16306ee 0x198c13285c71a52))))) (q (q (q (q (w 0x17142db4e4f8a86 0x2c1eb842904de 0x393c6938a0f0b36 0x193c316892b0cc6) (w 0x2caa72ec3770ca2 0x37245954e5f945a 0xc1c3318d4f0ab6 0xddc72e85270a52)) (q (w 0xb8472e815f1c9e 0xddc4958e4502c6 0x2dd41eb416382c6 0x18b42ca8a9705c3) (w 0x1b1a730c64f0ca2 0x392a731c0831b4a 0x1fea732c8fd0a4e 0x39120b1c53f02c6))) (q (q (w 0x7b43ce4e459256 0x30a419986c91c26 0x1f9c2878353024a 0x399e3d8880b0f9a) (w 0xedc3608275052d 0x19044c0854c9cd3 0x1b843728843116a 0x39ae1da81fc9303)) (q (w 0x221c1df835f06b2 0x399c3e04e6d8566 0x399e17681630a86 0x1b9c149834b126d) (w 0x17044034e6f8562 0x1ddc28782b11726 0x39c62de87c11016 0x30f2739c5c10ef5)))) (q (q (q (w 0x39d60f687e71ce2 0x12ac36f86ef1cd9 0x275c41184870916 0x353c08881bd11c2) (w 0xe9c2dd81710ab6 0x283c005826f0856 0x1704693880706e6 0x2024182866319de)) (q (w 0x1f04405850f060e 0x39de21585b69cdb 0xbe43ce8e6d1879 0xbe473a87e7060e) (w 0x1ec40b18e67060e 0x143c5c94e678a86 0x16f44058777100e 0x39d62e08e6d932e))) (q (q (w 0x1f040f68e310cbe 0x198c24c8a749cf3 0x1a8c6bb83c09cf7 0x2d426bbc6630dce) (w 0x1d74273864307b2 0x8344028d770e2a 0xd4c7098d79040e 0x1f9c3ce81250a1e)) (q (w 0x198c3d8880b0f9a 0x384e73583be96a3 0x150c3e08e7916a1 0x197a735ce6702c6) (w 0x39e60f68e311ce2 0x39f61b983690409 0x39da73fcd251c8a 0xa5273bc66304de))))))) (q (q (q (q (q (q (w 0xe8c36f825510a2 0x201c10382b3110e 0xd2c0ae8e7b0692 0x39e40fc8e7f1c8a) (w 0x1f0440587e70a1e 0x39ac73381630a86 0x58e6c3865a82bb 0x1fea722ce7d0685)) (q (w 0xe920aec53f02ba 0xa145804e439c86 0x12046504b018406 0x5742a24e678566) (w 0x273a73cc4e11cd7 0x188c18082051b92 0x201c040898c9cfb 0x31944cb87f10eee))) (q (q (w 0x16f41d382550b82 0x1e242a74e7f8f82 0xe9c29882551d03 0x302c3934e838cbe) (w 0x265c2a682071817 0x164452c850918c2 0xfe42d9855b16ee 0x14f41e884450882)) (q (w 0x81429884d904aa 0x198c32f865b074e 0x1c2708ac30f82 0x2b0c5728a3d061e) (w 0x7840ae83a51cfe 0x39fe73c81e70392 0xa0c3168df70b99 0x198c44483a7009a)))) (q (q (q (w 0x1fd461889668b9b 0x31943e487f90ee6 0x120c58e89669bef 0x202c3e687770a1e) (w 0x39d673a87c0963b 0x3a163be83530ed9 0x1f044cb8b1d1bed 0x217c2c68a389bef)) (q (w 0x81430883d1088a 0x136419186350a7a 0x198c1d2865f0cb6 0x1f9c2708e751bee) (w 0x7840e481e715ca 0x39fc270815d0a8a 0x37de535869e9473 0xacc2408c31110d))) (q (q (w 0x289e1598a269ceb 0xacc51382930e99 0x37fc2a84e7f811e 0x1b9449788b50bde) (w 0xacc24083bf0dc6 0xddc0998d849bff 0x265c60585509d0f 0x142429484a118ca)) (q (w 0x198c11f82450ca2 0x3a2610383770f82 0x31944cb8c0b0a9d 0x222432f85310b9a) (w 0xe9c12a8e891a4e 0xd0c1a382070f82 0x39e40e481cb03ce 0x302e51c815d06ee))))) (q (q (q (q (w 0x39b661e8e6d0f81 0x12841e9892d1cb5 0x90c11f82451cda 0x198c61e8889040a) (w 0xd0c17c83071256 0x222461e4e5b868e 0x22261d28205060e 0x396c736c37306d2)) (q (w 0x7840e481cb03ce 0x28e4270815d0a8a 0x1c9c2a84a399816 0x396e3918c989817) (w 0x1c8c5024e79944e 0x137408747239932 0x2dfc64c4e8981e2 0x18442dd4e8b8902))) (q (q (w 0xe8c5e98d29061e 0xacc7454e8d8cc6 0x3a4626e87049d1f 0x1f0463289971d01) (w 0x22e624188b89d03 0x221a749c0590319 0xa6245bcc99116e 0x19f435189371bb6)) (q (w 0x140a6edc2b10dce 0x1a8c5a34e9587f6 0x153c12a8727074e 0x1fea740cc651d02) (w 0x376c5d24e979472 0x3a663bb8ba58906 0xc6c13a8231076d 0xefc14b82991d37)))) (q (q (q (w 0x1c9c373867d126e 0x1db424182b10a9e 0x3a6674c87c09d3b 0xd3474fc275076d) (w 0x24dc15d83bf052e 0x153c39386e70cfa 0x3a643b484830562 0x1f0460e838f1d3a)) (q (w 0x173458a82049d33 0x1c9c35181bf02e2 0x1dc474084830a9e 0x1f0460e8e990f56) (w 0x146c1e787168b9b 0x154421884c10806 0x1c24393845708b2 0xe9a1e7c4831bb6))) (q (q (w 0x3864456451b9c86 0x349410285c5070a 0x197c316851b1c7e 0x35742e685310cba) (w 0x150472081f90326 0x146e0ae8e970a4a 0x39cc376894b0cb5 0x1c9c3ae854f08f2)) (q (w 0x2ac425045cd8bca 0x1de46de82050b1a 0xc5c44f8207041a 0xab415783b70626) (w 0x1b541e083bd0556 0x1df41a985cd0dce 0xe3c3318e9d174a 0x1f0474087e70326)))))) (q (q (q (q (q (w 0x1da445c89668627 0xc4c3d587a70f72 0x1f042a28d5d183a 0x130420185368627) (w 0x115c22c85510862 0x120c6ed87090e4e 0xd4c73a8e728943 0x14c432f84a10efa)) (q (w 0x1d345138cf28943 0xd6474f45cd8b7a 0x24dc1df829706be 0xac42e686e70cfa) (w 0x197c250876d0fa6 0xc4c3d887e70a62 0x30740c985451aba 0xc4e3e0838f03f2))) (q (q (w 0x200c2418e3712cd 0x1f943f787cb0eea 0x57428d83130a82 0x1b7a189c7c11472) (w 0x19f46bd44a18cfe 0x1c9c08e8121065a 0x146e240854f1ae6 0x197c0df85bd1bed)) (q (w 0xefc28d85310336 0x39d4618834d069e 0x146e1598481011e 0x171c1328e8d0cb5) (w 0x4ac0788e528b9b 0x24041d2818d040a 0x3c62928e411c8e 0x18b42ff849b0a79)))) (q (q (q (w 0x348402685cb05ae 0x1734078467f8cc6 0x1514078c5251c82 0xf0238bc1e703da) (w 0x11ec6df44a18942 0x153c2a681010f97 0x208c45a81bf1412 0x109a080c6df0dca)) (q (w 0x289c6158c990872 0x14d429986f48fcb 0x153c3e5854c9173 0xd4c28d87a28f97) (w 0x25b23d1c7cd1cea 0x379c32f865b0936 0x12841558ab18b82 0x1f04047880b06a6))) (q (q (w 0x1f043d188070f9a 0x16da3d1c7e70f62 0x30ac51384250b7a 0x1b8c12a8765125e) (w 0xacc1df89530dbe 0x402513c08f0cc6 0x1e740ba86731172 0x70450480e50242)) (q (w 0x1b9441188b5037e 0x33ce1a983bd0dbe 0x1c5c2a287a31ab9 0x57418981ed03ce) (w 0x42470682268627 0xd1c1228525161e 0x1c5e1bb88ad026e 0x15126dfc5310a9d))))) (q (q (q (q (w 0x39842cf4df783c2 0x12ec28188a30ada 0xc1c1a382450e2e 0x149409b88ad03f2) (w 0x28e43fd85411a3a 0x1c5e18983771256 0x228e38b81e71cd5 0x15b62b684bb0a05)) (q (w 0x5ac01a8227161e 0x193c1a382451d22 0x149409b88ad060e 0x1c5c0f688a31a3a) (w 0x1c5e18983771256 0x19d43938a090f95 0x12841a5835f0526 0x1f2e04783b3076a))) (q (q (w 0x40442880170531 0x1f2c1df88b10dbe 0x282445c4101811e 0xd7c41186750e3a) (w 0xed40cd84a1037e 0x22e23e5c08f0766 0x3940ba80170ce6 0x22d40df82991412)) (q (w 0x1b7c372882310a2 0x23c3e583bf1162 0x228e0f385448f97 0x210412a82070535) (w 0x210618388851382 0x153c61e84831ce5 0x3474393830705f2 0xa4e250834b0526)))) (q (q (q (w 0x1dda420c1371081 0x17941498a398562 0x150460e8d5d1d02 0x2a241fd42938f82) (w 0x140c1e98109005a 0xbe436e89790c6a 0x18d609b8d1d068e 0x128410285cb0f85)) (q (w 0x18d41a5837306d2 0xa4c298865f0cba 0x1f042a08c1d1082 0x1c5c18985410f62) (w 0x57474b854103f2 0x2ac440342938fce 0x1e7408082ab0566 0xfec26885028203))) (q (q (w 0x213c24e816b07ae 0xd1c6a782450c02 0x349c01e8373141e 0x201c6908b751c8a) (w 0x1e743e582ab0566 0x4dc08085310cc6 0x3912080c7c11016 0x391231ac3071afe)) (q (w 0x4043d847cb9a4e 0x150438b815d1aba 0xa4c0f683131d2e 0x37bc6f341018fce) (w 0x1a7c1ca89b282bb 0x2d2415886a90527 0x1f343bb86c9024a 0xc4e3fd87c10fb6)))))))) (q (q (q (q (q (q (q (w 0x1c5e2a187b10202 0x368a4d9c5c114b1 0x201a544c5550afa 0xaac1598bf71bce) (w 0x208c36f83bf1563 0x1e7409283b113f2 0x1fec3e087db0f9a 0x1c5c0f687b1161f)) (q (w 0x25725bac1010a86 0x1b7c40285551042 0x20245fc8cb300d2 0xac432a87f10f3a) (w 0x7843e687c10eee 0x1fec5ba87db0a8a 0x32c460f4da38202 0x16245144cb1841a))) (q (q (w 0xd2c33a87dd1172 0x23bc4938209041a 0x153c58687dc9453 0x19d46bc88b9041a) (w 0x28a415582af0776 0xecc1da851b0fbe 0x1a7445f812507b6 0x23c5a488230e3a)) (q (w 0x153c2858a128a37 0xd3433a88b90a9a 0x22c41de82ad055e 0x208c36f871d0a36) (w 0x23c0928b4907b6 0x1f143eb87a90f2e 0x193454487f28a37 0x188c65980690696)))) (q (q (q (w 0x267c36f87f7077a 0x27e434e88230caa 0x387a3cbc7990762 0x28523ccc3950722) (w 0x1b0434e899f0cc6 0x23c5a4869f1176 0x23f424d8af88fef 0x203e406880f1bce)) (q (w 0x203c6598dcd1025 0xacc1a587f7101f 0x1e6445883bd0556 0x2d2432a88230dbe) (w 0x1e5e0928797011e 0xacc3da85f1194d 0x25723ccc6630556 0x32cc03487b30aaa))) (q (q (w 0x195436f87b71042 0x1eb41d88799077e 0x307a3cbc7970f26 0x19544078de708f2) (w 0xaac159834b0fa2 0x22ec36f83bf077a 0x5dc0df869f1046 0x1e9c3ca808f0762)) (q (w 0x1f0428d87970f92 0x2dd46d181e703da 0x362a28dc1010ff6 0x1e56405877706a6) (w 0x1f0438b8b1d0fe1 0x1f0238bc51b0ff6 0x79c3fd879796a2 0x1f9c28d871703da))))) (q (q (q (q (w 0x1c5e08087da8a37 0xecc1da823106c9 0x1b941df83c10532 0x37f440443658d86) (w 0x146c0fc83770caa 0x623ccc1b90e2e 0x34147018da70afa 0x81c32a88090c46)) (q (w 0x27e4088811f068e 0x1b8c4118821125e 0x661d883bf0dbe 0x623dbcab10f81) (w 0xec43db8df10106 0x7b400cc7c10f3a 0x146c1bb87fb0f32 0x1e660dc85450e2e))) (q (q (w 0x3414284857d1701 0x150c3d847b791fa 0xd942848b228fef 0xac4241808111fa) (w 0x1e743f887771012 0x53c32a854503c2 0xddc3fb86370656 0x1f0428d87170f32)) (q (w 0x329c16b85f0901f 0x1eb41d88dff0f6a 0x203c0f681e70f26 0x198c38b87990fee) (w 0x17c628d83770f82 0x4c0df8397077d 0x18ec2bf882310a2 0x2f8a009c48f1702)))) (q (q (q (w 0x2dc47178727072a 0x1b7c1ce8dc28f33 0x201c3cc83bf12a6 0x1b243bb850f0026) (w 0x4e51c832b1016 0x1c2c45c84011571 0x48c08f80830ce6 0x22d44fc81bf0aa2)) (q (w 0x1b7c37288230e1a 0x2b2c1df85330caa 0x1e7428783b102ee 0x17042ff470b9016) (w 0xaac3318bf7100e 0x7b438587998566 0x1fec3e087170026 0x153228dc5f10a36))) (q (q (w 0xd1c45c811110ba 0xd2c1af82070cea 0xf0414c83b3076a 0xe5c0df4717877e) (w 0x1bbc5da480f8526 0x6e428d854490bb 0x1e72509c7f70a37 0x225c39386e717f2)) (q (w 0x37dc3bb84831016 0x17c450987db0fe2 0x2c5c18e48978202 0x399c50485510f6a) (w 0x14d42998843116a 0x195437086e50a62 0xec428783bf119e 0x7b40f387930f72)))))) (q (q (q (q (q (w 0x284c3ed87f1112e 0x1f043fd85f10a36 0x228c3bb451b8202 0x1f04509851b0562) (w 0x2a945f2451b8fce 0x198c2e085b71bce 0x18dc1e78ba48be3 0x35743bb814f0f9a)) (q (w 0x150429f8c1d09c2 0x140c0168c1a879f 0x193c1a38cc1048a 0x4dc1bb8d1d115a) (w 0xf3e3e08525079e 0x10c43c9c5150a6d 0x1c9c22b8a090aa2 0x1f345d28ddb0e12))) (q (q (w 0x35743bb84831016 0x10c62a0853f183a 0x81c44bc34b068d 0x154421d87929147) (w 0x10ee05f8a090a9e 0x1a7c41186870e3a 0x22d421d47938906 0xa5a21dc4830d12)) (q (w 0x1b9436183bf0726 0x202c3c981bf0876 0x228c1e043938562 0xe4c3bb443b8532) (w 0x30743ed83cf1aba 0x64c08087c10a7e 0xe4e28d854103f2 0x20221e7c08f1ab9)))) (q (q (q (w 0xef41a5865511fa 0x149436f879d0762 0x1f041e78d671046 0x96423d806a8f27) (w 0x22e41cf854f0342 0x2ed433a82ed0d0a 0xabc1a583591a3a 0xefc1de87cd055a)) (q (w 0x28241d8817719e6 0x1a544058d5d0f3a 0x1c7436f869b0db2 0x1ae1e78d671046) (w 0x4043e087db0f26 0xe4c0f680bb0a36 0x1b0436f843a8203 0x1ec20d0c69f1046))) (q (q (w 0x1f9c28d85410202 0xe4e2c486508203 0xe7e1838d35196d 0x208c36f83b7077d) (w 0xefc11882750636 0x1b7c14c8297126e 0x64c34f88230d82 0x1f321e7c07d0562)) (q (w 0x70428dc7fb024a 0x1ddc03e838f079e 0x2d1c57243cf8f82 0x2c0998e870342) (w 0xac41bb892b15ba 0xac46f8468580fa 0x1a143bb46d980fa 0x1e521e7c7c1079e))))) (q (q (q (q (w 0x2a52342c7cd0a36 0x39bc3938e2f1ce2 0x1f2a3c9c7c100fa 0x1e560998a0f19de) (w 0x1fec3e087930d09 0x1e4e6bf82048d0b 0xf3e1e786850eed 0x22e4377850b0a99)) (q (w 0x19d40fe8489091a 0xecc1da834f04fa 0x376c3548d8b0e4e 0x1e743e6851b1692) (w 0xf3c3e0807d0562 0xca13ec7fb0eee 0x2f4340848d0472 0x5d4091866b017e))) (q (q (w 0x70425081730332 0x1b6434486a1037e 0xcac0a7879d06ca 0x18dc3e0807d0562) (w 0x1c5a019c7fb06ee 0x1a7c41186c10dbe 0x154424688b913d2 0x1e744058e2f0a1e)) (q (w 0x1c9c3e0807d0562 0x1fec3e0807d1cde 0x2ef46ca40338066 0x1dda05ec62311fa) (w 0xce1e7827d0066 0x812091cd250409 0x35e2091c1231602 0x8e6443819991ae)))) (q (q (q (w 0x1c3451780ed1845 0x1534393871d0d46 0x1cc710820481db 0x1bbc0fe82731b1e) (w 0x9f62f28479090e 0x15f413e8b7f0a9d 0xd2c1a6834f0ca2 0x17941598239165a)) (q (w 0x3904285850d00f6 0x22404180ed0a12 0x8342ae838f0326 0x379a13ec7c10f9a) (w 0x12641b2ce351be6 0x3904331827d100e 0x22404180ed0a12 0xe3c0c987cd0f82))) (q (q (w 0x8141328b0284fb 0x2ddc244ccb3079f 0x1424720827d100a 0x1f04044808301da) (w 0x9f63e68193071e 0x22fc14d893f066d 0x2d2434f86c10d3a 0xd345be86f48d03)) (q (w 0x221c24388b1052e 0xd2c49346858566 0x16244f686510556 0x8344028685100e) (w 0x142c23c86810412 0x15342a785090a1a 0x208c36086df0e3a 0x1f0413e8b490d3e))))))) (q (q (q (q (q (q (w 0x35ea13ec51b0f9a 0xefc517833701d6 0x1b9c33e86a30daa 0x8e41a7834d0566) (w 0x151c5ca865081d7 0x10d429b450b8a12 0x139c2a884bd07ba 0x1c9c3a6850b1846)) (q (w 0x8e41a580eb0e2a 0x48a075c20d0566 0x2bfc1eec65f1ba2 0x3ac4038e350a17) (w 0x14c40c986630112 0x182c2ab40eb8f9a 0x15f45d985610d5a 0x35e419b8d71069a))) (q (q (w 0xacc45f899f100e 0x2d24477869d0556 0x3ae3e6820d01d6 0x14247208b7707b9) (w 0x1cc57c43dd900a 0x48c6c78b770a1b 0x374432f84791b32 0x1ec1ee8aff1942)) (q (w 0x1f0415985e5100a 0x8241a68e6887bb 0x23bc45889270d3e 0xe3c15983dd1692) (w 0x3ac29887cd0326 0x14340db43dd8f82 0x8141be81070ca2 0x38d42c489ed05ae)))) (q (q (q (w 0x20141ee88070932 0x146c13e853101d6 0x2bfa075c7c10cc6 0x3904244427d8a62) (w 0x171c10243dd96ee 0x3ae07587fa8913 0x1b0419b893f0529 0x143634e869f117e)) (q (w 0xed41df82e90dbd 0x5c40b98de103fa 0xd341a7850d145e 0x5ce15981250472) (w 0x2bc44eb840307c9 0x37847328809095e 0xed433a81fd0df6 0x221c1df834b069a))) (q (q (w 0x1a7441188df0dbe 0x1e740928089145e 0x14245ae42e98566 0x39521f2c3a507ba) (w 0xf92201c5091c8e 0x82440282e902e2 0x1f043ce8173041a 0x194071819c82e7)) (q (w 0xaac5da80d71bc2 0x143419b834d0776 0x1a54092807b1af2 0x28bc34e88bf0d36) (w 0x8344d9880480cb 0x1963ce87c100ca 0x19fc2018b5d0749 0x201c24c806502e2))))) (q (q (q (q (w 0x1963e6810102e6 0x1ae40c6804704b5 0x9543528bd3074e 0xa5c1a6834f076a) (w 0x6e415988871162 0x15320b9c79d071e 0x19fc201820504fa 0x198c0b988071c6a)) (q (w 0x1b7c34f86c10f82 0x4945a488230e3a 0xcc08080eb00ca 0xf02032c7fb0f9a) (w 0x18240be40eb8332 0x19045178333097a 0x1d7441186cd1846 0x221c6bb86df0e2a))) (q (q (w 0xd4c28781250472 0x201c2e08e7a82e7 0x143c1a980ed02e6 0x64c1c787c11016) (w 0x3b63e080890106 0x12f421a831910b9 0x279c4938641080e 0x190c611854d0aa2)) (q (w 0x494405850f06a6 0x1c7434e88df1086 0x1f040768b491046 0x5ce2e0898a81db) (w 0x19401980ed0f99 0x5f624c8de681db 0x1e5a076c0ed0ff5 0x19407687fb0372)))) (q (q (q (w 0x2a032c1b90a8a 0x124c06940ed9a6a 0x3a1c0b6807115f2 0x26c1bb80350266) (w 0x67656e800a8333 0x6661bb892b0332 0x2be45898e410409 0x39dc2dd85c50ab6)) (q (w 0x17c03086631c9e 0x6e41bb892b031a 0xeac57c8e5c8413 0x2c73b826f0b8a) (w 0x393c74383771256 0x24ac0cc80bd0412 0x194019810106ee 0xdcc1b48792817b))) (q (q (w 0x6160c2818701da 0x23120ccc47901a5 0x33bc69342098f2a 0x6160c282088473) (w 0xe9450783050339 0x6160c28b111112 0x67600280070319 0x8267278d271201)) (q (w 0x92c2bc855b0b75 0x34c0688461047e 0x1841cf8209007a 0x63404a805f00aa) (w 0x8260dc86631256 0xdcc1b48e4f0409 0x19405e81850412 0x1c12104c1010066)))))) (q (q (q (q (q (w 0x9f60b6816509ae 0xba601a813314ca 0x2a1cfcd270749 0x24ac17483bb8e4a) (w 0x2f41048e6d030a 0x151403280330202 0xc8c10240338372 0xd1c00f827c80cb)) (q (w 0x151205ec13314ca 0xce0dc803308a6 0x61600280070321 0x35c0b08b4f1bdd) (w 0x198c2948af90926 0x3664228416180e2 0x1abc1eb8cb50926 0x5a401f8109020a))) (q (q (w 0x23b4038816102da 0x2f32084c1b9030a 0x5a4284854d0a62 0x64441181050e3a) (w 0x42403d8095037e 0x614476817100e2 0x2546c741098372 0x69457c81910926)) (q (w 0xf40b2816d020a 0x198c08482051c6a 0x4260dc818511da 0x193a0b0c6631bdd) (w 0x339c57c803f0c62 0x2540b080d6834b 0x35e0dc8191196a 0x14ec54b8af9193d)))) (q (q (q (w 0x8260388105179a 0x125c2498a971325 0xc4c104807101ae 0x35e0dc818511da) (w 0x4240c2c3850409 0x69429d865c8213 0x4220d2c37d0c5e 0x35e18981a501ae)) (q (w 0x36c069846702c1 0x6cc54b8497007e 0x166c102407180e2 0x1944327862d07ae) (w 0x363a084caf901b7 0x4260848073165e 0x2be454b8073035d 0x81401e816f0a52))) (q (q (w 0x325a084c109020a 0x125c24983d715f2 0x5841b2810882c3 0x6940c281a50cc6) (w 0x151418980d700e2 0x1c601981b90202 0xf40398af902dd 0x1ce0828205035e)) (q (w 0x5b206bc0fb111d 0x2a642108a2b067a 0x1944327862d07ae 0x2c62084c37715f2) (w 0x42466541618a76 0x80c0ff81611bfa 0x390406d410986ee 0x332a06dc37715f2))))) (q (q (q (q (w 0x6ce32888fd048a 0x64402f82051c4a 0x35e0dc837701ae 0x8120c8c10719a1) (w 0x91468241b38366 0x56c1a183470622 0x283c005806f035e 0x14ec1bb81b3040a)) (q (w 0xd1c121816480df 0x1bc0828129040a 0x36c29d819101ae 0x1ba0adc3770212) (w 0x36c29d80d700e6 0x56c0848377034a 0xcc0dc81010a8a 0x90c1a3406f80e2))) (q (q (w 0xcc0378b0e80e3 0x1f6a039c1b90a8a 0x1cc2a283770032 0xcc3fd81b900de) (w 0xf046e5897c8033 0x2ac440583531b8e 0x1f043ed87cd024a 0x1be0dc85450ff6)) (q (w 0x1532039c9810781 0x33c46f040d78e4e 0x238414984870916 0x36e1cb89d7037a) (w 0x47c6f081a1037d 0xd7c0fe80db0222 0xebc1d6839700e6 0x2aec40240db8a1e)))) (q (q (q (w 0x18f442c84e30afa 0x122c29b84c5097a 0x1c344218ca1090e 0x233c36f86e10a62) (w 0x195440480db077e 0x41c67440db8a1e 0xb745c3834b040a 0x1bb44048e7b05ae)) (q (w 0x126432a85c11bce 0x1c2c0c980db100e 0x1e6428787c10026 0x4043ed880b0f82) (w 0xcc00c806f0ff6 0x3574009c1b90a8a 0x6fc0b88e488033 0x1b0c0b686a104a2))) (q (q (w 0x8346c482990222 0xd2c45683dd100a 0x39043e6808f0942 0xfea019c7c10a4a) (w 0x17046ec406f800a 0x23f42c4855b1bce 0x149429f8663115a 0x142c59a8a9681b7)) (q (w 0x36c1c2866301e2 0xaac0dc88070eee 0x6401982b10566 0x663e081010026) (w 0x188c4e78dd70409 0x24fc14d40339c82 0x1a7c45f86c10662 0x15b411340db8d3a)))))))))) (q (q (q (q (w 0x91400f830709ba 0x22b4327816d02d2 0xddc1a383431256 0x4042928019026e) (w 0x2dc1eb40198026 0x6600c880a81e3 0x1282083c5c11649 0x262a084c353011e)) (q (w 0x47e331858b1552 0x6fc3608e230005 0xe3c44f80db0da2 0xd4c4f38121023a) (w 0x8340b9880481b7 0x64c1db831701b6 0x23c1c781b90f46 0x201c1588777055a))) (q (q (w 0x1f3408482af0566 0x6431b87c11aba 0x145432140db8026 0x15e437c857d0d56) (w 0xf641f3847b100a 0x116c22b8207041a 0xc02780510536 0x70450480e50242)) (q (w 0x1d9442188b5037e 0x1b84372882310a2 0x33cc1de81930dbe 0x198c3e6835301b6) (w 0x3574047838f09c2 0x36e3e080130032 0x47a084c5c11ac1 0x16f473f411f816e)))) (q (w 0xdcc68d8c3d100e 0x33bc72287cb05f2 0x1f0404788410c6e 0x646ae80db026e) (w 0xcc40440198026 0x202c29287db0caa 0x67 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2139948428184489377798),(7,1188999232510689289),(8,34458555237557139906617414),(9,67405510514765920412901407),(10,827042477460455760500823244872),(12,67404698835508679055777823),(25,118209983488120),(32,954875282531164297),(34,515043509754858294182025461899),(37,91284893901607603404111910),(38,16376537261),(45,38718451175941767950235793873742168235),(50,134702188298408),(51,5760432126539666074735619711574022),(52,16712098018),(53,41210591379035377027197500819813687312),(55,1035941177416278155),(56,828762948092739721),(57,544983937785987120),(59,66498447125093785481150608),(60,1067447680156934282),(90,927837191354318991),(91,1094492921246490777),(94,6789226065828324253831),(107,28991783000),(116,6937411062853300203674309803769935),(117,26296534905579585715617823),(118,8965959894120512241802),(120,8966086005906335834265),(128,1004408281698148505),(129,8892402596457995296913),(131,16174948552),(132,16175186096),(143,4929222290609985765284080184926353),(145,8929291587603662274728),(147,5903674262249740066958),(150,6457081089160232771719),(156,8191183131674529751187),(165,963870386017198219),(174,1085498366040293549),(176,13758734493),(177,129754922934453),(190,132505044123793),(191,1094498968627724434),(194,1121498024121827481),(204,5903611203607747166289),(206,86871888846983),(208,86747179741256302436147214),(216,963870386016215063),(254,222104838832168),(281,136902150955161),(282,7627097171416117590711028192772172),(283,2454426597337203353403983892176927),(284,9150675034486380847272),(303,8892118868581690892434),(336,100067437764751),(348,14905478146905801555985),(349,1441187618577784849),(368,132505916833992),(371,1080969475564880016),(375,1121531013564604623),(398,930967483754975380807849967688),(457,1121528813870317752),(463,842273747176325274),(475,2250764014361208225820),(477,102814673158278),(487,1089973926376145064),(493,47834058006550),(505,968391031765778567),(510,569517707961641409315949715604),(517,824254950418882710),(525,1085498365570318473),(526,9187577548526832779416),(536,5030589767949613612424755369205788),(541,792372905794208187097280798734),(545,130857051988138),(548,435806883542358030672054009992),(551,569508035411287266775788642451),(554,100948405351157325292437574),(564,589329282504856493531709431974),(567,936862535504150670),(568,8560117999400060117022),(580,15906275496),(593,131955422773392),(594,134702725243019),(595,131955691233424),(600,130845172359183),(602,999917329071677587),(630,8781627578416547618958),(653,117659958239255),(681,36574175471424533738758161),(705,8523395675534191108231),(707,36271648864101102147436584),(721,74962256325246109491724454),(742,67404514345553243701231772),(760,8892335059506417713296),(761,9187577559523492823249),(769,74962293209714411527602344),(778,136905506840755),(787,1121529911972421813),(794,1094477526070403222),(796,1020120928945452853645913292880),(797,15200662114419358572592),(812,136905507045596),(819,1751932692720738310),(820,71939572769261121201881227),(821,216055242899462),(822,213308745809960),(823,4316799350066922192914),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,529900602323420399103912361998),(828,3023169),(829,28790456400),(830,3547439),(833,3350793),(835,3481873),(836,3514641),(837,3547409),(838,3449113),(839,3547417),(840,1292558934397468686),(841,34456525915544701768908806),(843,3547421),(844,36574286196931021798645777),(848,3514655),(849,3547423),(851,1004405532986228875),(855,121508115734677),(856,30829600828698431366184966),(858,490943492311810092),(859,164380478373928),(862,828762948495417479),(864,3481903),(866,34155991687194967395319822),(867,213310893555784),(868,79167991570447),(869,3055923),(870,3383607),(871,16624574910307145563291670),(874,3547447),(875,8191286716664982528139),(877,106115221545129),(878,136355885244595),(883,3547457),(884,3187015),(885,3099395317538511470598),(886,16175136976),(887,222656742391880),(888,130857722667147),(889,837771247530205330),(891,1035923583082487945),(894,3187019),(896,3088719),(897,2941263),(898,116560246309013),(899,3514703),(902,3383639),(903,23019094104),(905,1544765462205054998),(908,911160443089511307411196608584),(909,1035941177416278159),(913,508966138500841551),(914,12550619275),(916,8892402621749313249456),(919,1661885444017373222),(920,102816283877533),(921,1400676115538296870),(924,8892330556458223788167),(925,1071953480082636939),(926,698108525146267662),(928,1035943925054292115),(931,36574175493948579860906031),(932,770202408169201810),(933,133603213631642),(935,222109201236019),(936,35365286590329650881658929),(937,6899884011172933025930),(939,544999332760977464),(940,116011027546259),(943,4464634531228745654297),(944,1950089428668399638),(945,74962293218733705947357384),(946,3383631),(949,864786795631353905),(964,1589797059895312398),(969,1094477526070624424),(973,7895909072372517560347),(978,132506990485680),(987,9187573024579461185553),(990,1999089),(993,1080959577744744497),(997,6899906536868456636566),(1010,61151628041330302333636565511079837706),(1019,14966972446),(1024,133055269781590),(1031,2250768515762013593614),(1036,14832836817),(1037,8781650092016033931406),(1038,911181903773496907051444265040),(1039,11142049619144025038865),(1040,3383655),(1041,3383583),(1042,2629919),(1043,176473696845846),(1044,132504104575136),(1045,1364647868610920486),(1046,1117019161626460249),(1047,8486186887577791701081),(1048,2629935),(1049,1117024659184681049),(1050,6420237140058287759494),(1051,102816283811987),(1052,8781650092016234799246),(1053,999912930488475793),(1054,238048629948464),(1055,157784281120816),(1057,3449209),(1058,1445722007819452472),(1059,4464634540573453647920),(1060,36574175493949131160223792),(1061,1094507215367856330),(1062,133606233923782),(1063,119311441690777),(1064,3383599),(1065,4464503924087350042638),(1066,4464621029225822355481),(1067,544999332492476472),(1068,13872496542763753201752),(1069,2892063),(1071,74962293218737005958660296),(1072,3088743),(1073,1080990364070625361),(1074,1080950781651853342),(1075,3099395317540793450536),(1076,3481959),(1077,824256599686439062),(1078,100617260703894),(1079,4464580488031405129753),(1080,74962256325246109491986630),(1081,1445681871819456550),(1082,166578092195854),(1083,116562259992721),(1084,63174011941252126548869255),(1085,490934144315260968),(1086,102816082608270),(1087,11142297321521979711530),(1088,12550619179),(1089,3023151),(1090,133603213631658),(1091,1441214007528063023),(1093,102816283877523),(1094,133603213435027),(1096,193521630511121),(1097,8191322754810400415879),(1098,14362288217),(1099,100616455241785),(1100,1094477525801844870),(1101,113812808974422),(1102,968374535870169230),(1103,11437526296992653131814),(1104,999917328803635350),(1106,2250768515211653799950),(1107,837771247731761298),(1108,16375980203),(1109,999917324843294791),(1110,1121523864993988761),(1111,136905506832562),(1112,2398346971950243561486),(1113,869296444452176025),(1114,3514721),(1115,4169378535259148582959),(1116,224306613780509),(1117,3481935),(1118,24181431311148993462222862),(1119,3449143),(1120,19260997712),(1121,842259452384133254),(1122,102814874558598),(1123,86322065752122),(1124,3394561233270834855965),(1125,120959232483488),(1126,106115288629401),(1127,414379548592275504),(1128,716152614698401870),(1129,1445681871819423758),(1130,4464634531777360658457),(1132,2398324453952576495638),(1133,3209985700644520189978),(1134,1292563883072208918),(1135,3449175),(1136,396360749754302486),(1137,3247018808627060531226),(1138,1099011914909589718),(1139,2066283061724846440470),(1140,69519986937908557633470598),(1141,1292563332980850710),(1143,1771099121151404851214),(1144,106114617548960),(1145,1040432131183337622),(1146,1117010367546597430),(1147,16712098033),(1148,1121530462063755417),(1149,8191196629828960985235),(1150,136905506881720),(1151,869297544769192109),(1152,12550815883),(1153,2892079),(1154,1589797059895279630),(1155,842260551895695494),(1156,102815008776326),(1157,1071959527463968934),(1158,129755929600175),(1159,132504104665263),(1160,133606502359210),(1161,2398346971951317434382),(1162,22482190416),(1163,1589814654229069838),(1164,71939277589827445923061902),(1165,136905507012824),(1166,2951834874649078087697),(1167,1085494517078286505),(1168,2941271),(1169,3247018808625449869326),(1170,13208413754460270542886),(1171,2398328957551734079502),(1172,74962293218737005958398120),(1173,842274297670213779),(1174,1085498366644265136),(1175,3481969),(1176,133605831123122),(1177,8523395675534191083655),(1178,9150454355355390812312),(1179,1441187618644942865),(1180,7084382987553988771984),(1181,126447528566823),(1182,126456051392551),(1183,12549775403),(1184,4464634533977390506009),(1185,102816753819802),(1186,1400645325454360590),(1187,7121280982050149761170),(1188,1918659564040838266886),(1189,1693488165703065656),(1190,842260551895736336),(1191,1693419988129865753),(1192,455616342022563348727372857480),(1193,2398346971951317467150),(1194,71939277558301695017074823),(1195,1116998270905163831),(1196,132505379938511),(1197,13872496542762075086873),(1198,108202661326189092844003375),(1199,1933429),(1200,130857051578507),(1201,72846562344923268971364496),(1202,130857051480203),(1203,11806461178466844139537),(1204,1657386792259018769),(1205,16175087786),(1206,134705007132828),(1207,15839363228),(1208,1802357),(1209,102815948349597),(1210,16376537308),(1211,7084261359569871495198),(1212,1117027414004408500),(1213,34154552728568326877552662),(1214,2398346976349900914710),(1215,14765433011),(1217,1071952929991499918),(1218,958573),(1219,8892330556458223648903),(1220,1657445616735354928),(1221,1085497268071800977),(1222,34156139261147557071765518),(1223,1117027414004564148),(1224,1612416766616289350),(1226,1657454966879428688),(1227,8855301942176215605295),(1228,3023191),(1229,6715326495140123959319),(1230,8191327264457946112150),(1231,3449191),(1232,73148203409419531283742855),(1233,121510599164104),(1234,8191349782456284356758),(1235,968389382498336903),(1236,1116998273120706712),(1237,67103537422388229521866887),(1238,13872496542762007986201),(1239,31435871654542306642878486),(1240,9187577558973267247304),(1242,8486326530506415587462),(1243,18438295717155610424459286),(1244,8855306449626147848336),(1245,9150454355355659141272),(1246,8191075032089131884683),(1247,8539496118570289373311757392994342),(1248,1094477526070509718),(1249,1094477526070542490),(1250,69520355895311878990446726),(1251,15839469781),(1252,16175128798),(1253,193520221216793),(1254,1121530462063894697),(1255,136905573990569),(1256,999917328870744214),(1257,6715398548333900587023),(1258,8154384215269987958920),(1259,3247018815222519644182),(1260,32946327979816185804161037),(1261,74958713892779235347914783),(1262,414379546310295574),(1263,1288077324264357913),(1264,1094498968359362743),(1265,828762948898046099),(1266,134156727935186),(1267,2066283061724846407694),(1269,9187564047074940551344),(1271,396364601333694486),(1272,106115221397657),(1273,134702725243050),(1274,19260964944),(1275,396360749754302478),(1276,1288061931101593622),(1277,391851652568793113),(1278,1040449725517127830),(1279,69520872399639044158505094),(1280,130857052004557),(1281,8191070525190499868814),(1282,1657386792527921231),(1283,8892402627248079167657),(1284,193522167308361),(1285,106115154313369),(1286,130307363135666),(1287,100616656593031),(1288,4169450606598894059600),(1291,1818831),(1292,1094477525802115206),(1293,999917878962176135),(1294,67103352702715123545047175),(1295,136905372475576),(1296,1950088878576943126),(1297,69521425955105635693084872),(1298,71939609680763667063554191),(1299,67401783763496343565623327),(1301,8486331036855090659496),(1302,15906537672),(1303,1288077325875011610),(1304,13208413754460270772294),(1305,8781474434036165427342),(1306,9187550532427432263849),(1307,8781690634856899731625),(1309,1121530463808970968),(1310,16712098028),(1311,75264635363083714307678358),(1312,1094504467058352298),(1313,21542699096),(1314,544999333566283856),(1315,1974494),(1316,396360752975888398),(1317,11437373169657520209951),(1318,9150670557827942711496),(1319,8966090515553747280019),(1320,1071986468854546636),(1321,4464580488581832212536),(1322,12322934004626561294410),(1323,23624032344),(1324,1121528814205984976),(1325,999887088878010507),(1326,1076448282543308939),(1327,1288072926217846801),(1328,874052771088428882229130289166),(1329,11806425149669825175577),(1330,101167352135815),(1331,1121530462130938039),(1332,100615985488010),(1333,1914091971287842864),(1334,8966113033000584667317),(1335,1099011914909532372),(1336,195164521971718),(1337,36574175471422335386845231),(1338,596759038729620380977033912376),(1339,1094475876803010707),(1340,3247018815222519644185),(1341,106114416115865),(1342,12952477745),(1343,1540278906819895321),(1344,1071959527463968938),(1345,1085498367248285900),(1346,1693474414291255352),(1347,999886538719502471),(1349,4169432579004432842800),(1350,594269556353898501132059508880),(1351,106115154288793),(1352,999917328870269063),(1353,1071986468854669517),(1355,14832697501),(1357,8929264585249633525961),(1358,1085494518957662409),(1359,132504104468625),(1360,1094507216106086601),(1361,1085498367919333575),(1362,1085498367919333552),(1363,968386083359547545),(1365,1094504467327066318),(1366,133606502359242),(1367,133605831139541),(1369,133605830860978),(1370,133605830877365),(1371,100948257772699486318157842),(1374,544986136809275417),(1375,1892574),(1376,106114416091289),(1377,16712040629),(1378,111230141562606080072745008),(1379,1071983720075436198),(1380,1974492),(1381,3394597262067853819933),(1382,8523395679932774604935),(1383,1085489570417098953),(1384,414375148263784470),(1385,16175014092),(1386,133605830910133),(1387,8966189606290689999052),(1388,4929222292726085596502238846091465),(1389,102816082534539),(1390,12550643851),(1391,226503757856816),(1392,8781713152855103619244),(1393,12618036865563303231567),(1394,12550774938),(1395,1094477526137757862),(1396,136902151168176),(1397,71939646596776408078729384),(1398,599232499111764944048062873743),(1399,8929264565456209174663),(1401,132505379938449),(1402,136903762043084),(1403,71939646596776410427867342),(1404,136903761952921),(1405,1121502421899804825),(1406,1802413),(1407,16711909557),(1409,1089973926376145066),(1410,133056746307754),(1411,73450729886136926427553966),(1412,842273746773524627),(1413,1612416766616059942),(1417,1121523315305275561),(1418,136905372663977),(1420,14765629613),(1421,12550815917),(1423,1288059732078313497),(1424,999917328870719511),(1426,15839404232),(1427,1999053),(1428,9187573055373639614641),(1429,8781713152856848720072),(1430,1121528264047395029),(1432,1999021),(1433,15503966415),(1435,1589832798116904977),(1436,508966137695436848),(1437,71939277558301698439864459),(1438,1017935575536754827),(1439,136355616858326),(1440,121509726724252),(1441,106115221364881),(1442,98967926202513),(1444,1288077325875011598),(1445,106115221397649),(1446,136902151168160),(1449,106113610752145),(1450,594283158540468290710104785064),(1451,8966117537701804040339),(1452,8966117537701803770003),(1453,1094477525197996179),(1455,106114214731921),(1456,16376037544),(1457,24763891792),(1458,508966138500808783),(1459,193522167373904),(1460,8781695141206782566535),(1461,133055471313042),(1462,15973671119),(1463,1040449725315375251),(1464,1974365),(1465,74962256325246109492125894),(1467,1121523315305160857),(1468,133605831155925),(1469,130306356682952),(1472,508963938403483665),(1473,134156727574675),(1474,1094477524124123270),(1475,8966180596340978229422),(1476,136903694680245),(1477,136904768422069),(1478,2066283061724846432270),(1479,16309256373),(1480,16309387445),(1481,508966137426739217),(1483,9150679567226287751366),(1484,8191327264457341853834),(1485,8191322730068435910791),(1486,8191327264457945694343),(1487,2140056523923073073162),(1488,1071986467243679883),(1489,1116992773347090489),(1491,102816284008602),(1492,94018647244934),(1493,8781618566815152193671),(1494,102816283836555),(1495,1445681871819456526),(1496,1842004685268148230),(1499,8781442908838773792903),(1500,12550791322),(1501,1085463729074946190),(1503,8781695141208057569449),(1504,14564352151),(1505,133603213615274),(1506,1071980969953935498),(1507,106115020095641),(1508,106114483224721),(1509,55616823422433217888854151),(1511,1049465169229701263),(1512,1040428282691272873),(1513,12550750355),(1514,8781618567368733237383),(1515,91280688606964826207805454),(1516,1103514961828012178),(1517,1657454962584191024),(1518,4827785482278861670450123736801302),(1519,999901932352168093),(1520,1117025214175502509),(1521,1950085030084952078),(1523,73148203409443723760812178),(1524,98416425255046),(1525,8966135548799832473746),(1526,69521425950599287017750662),(1527,18438037404183536125165574),(1528,8781690611767021273263),(1529,118208171532426),(1530,71939609680754869359984774),(1533,589329282504820461436558229638),(1534,968376734960574611),(1535,1040455773166624934),(1536,1612398074918617126),(1537,1117024113388904602),(1538,130306960687260),(1539,16376299676),(1540,34154552728566677006131222),(1541,28991750224),(1542,15839174835),(1543,132504104665261),(1544,1049460773398061206),(1545,1445686270402904102),(1546,1071983720074961031),(1547,828762947891486858),(1548,87421443301514),(1550,927828394320977935),(1551,12322888959833724805134),(1552,13577312602188029493265),(1553,12617969311018801094687),(1554,7600896314770914394139),(1555,19647110851798349423779854),(1556,3209985700644520189966),(1557,1504264403250921486),(1558,111228776327857510518947887),(1559,7600923336362504347663),(1560,176479200215088),(1561,106114953126063),(1562,102815747006603),(1563,1071959527463968941),(1564,133055739748507),(1565,136355683664045),(1566,136355684122804),(1567,824256600088977543),(1568,1116998273120755879),(1569,1085464278964977830),(1570,8191196629278802469006),(1571,96217938935951),(1572,69823103782471361639809159),(1573,73451025232216983602512006),(1574,1094505566838505638),(1575,8486466149785069477952),(1576,1094505566905884838),(1577,1071958427885191337),(1578,121510397894802),(1579,8191178618729053544595),(1580,130857051840685),(1581,130857051742381),(1582,15168037037),(1583,102816082665626),(1584,127558852591782),(1585,102816753819818),(1586,131955220938833),(1587,10201538649),(1588,16644243545),(1589,15503966383),(1590,4464621029224211488785),(1591,16175136944),(1592,601708380518645410685210747014),(1593,1017926778034184330),(1594,87420973490319),(1595,4503205017412707021638867528794246),(1596,102815948292235),(1597,999901932352168075),(1598,16376422571),(1599,7932942225441410891910),(1600,869297544567840928),(1601,6899802946929194852494),(1602,1071959528067948713),(1603,4464621031972453687313),(1604,549710667370013839713662861458),(1605,8781690634856295686279),(1606,16712081589),(1607,15839207605),(1608,1004399485672153223),(1609,71939314343690258917744806),(1610,114912388292779),(1612,193521630543951),(1613,13577348635934797389872),(1614,111225640025577860217970735),(1617,606664070385780553419456905372),(1618,1121528814205984944),(1620,136902151110825),(1621,75264524673627465488638097),(1622,238056146214968),(1623,133606166700233),(1624,255041945181199821217651351566),(1625,16712098023),(1627,102816283771014),(1628,1121523865061171383),(1629,136353804386393),(1630,117657945710681),(1631,869295345208991904),(1632,134704335896755),(1633,70428415494743934782554318),(1634,1914087023150120998),(1635,106115221545133),(1636,1071953480082833547),(1637,8929061902373466046630),(1638,1818799),(1639,586850075887736166076705276042),(1641,132504104632497),(1642,1071984816164249742),(1643,12322888959833657434129),(1644,102816485204115),(1645,132502896615566),(1646,1657386791521091632),(1647,1802445),(1648,1080977172481056822),(1649,65288783476248604570755208),(1650,7600878300365559554063),(1653,119311374590104),(1654,106115020071065),(1655,16644980909),(1657,386273865177960318911989932046),(1658,106115154485424),(1659,869296445190406312),(1660,106115288719532),(1661,1121496924677357718),(1662,828762948898119827),(1663,132503567728809),(1664,114912791191690),(1665,74962293209700666021634215),(1666,136905507012792),(1667,9187573055373639614631),(1668,1094475325906346131),(1669,1616836251993292814),(1670,1094498966211584147),(1671,106115221414045),(1672,9150675058121249792105),(1673,4464621029224010162193),(1674,130854434504879),(1675,711654513434615946),(1676,6715326496793754263686),(1678,968375087236792473),(1679,8892402627797902033067),(1680,16175038637),(1681,1117025764669554861),(1682,130304678707373),(1683,842273747646120104),(1684,914333540103209116),(1685,13872496542763753201720),(1686,12550799535),(1687,8781492448434473541767),(1688,7121285486199533084817),(1689,896317493198766215),(1690,1094477526137757831),(1691,6899911046515666509959),(1692,1117025762656280731),(1693,8191349782456284315798),(1694,136351992701101),(1695,136904030462136),(1696,101167351849095),(1697,136903225057464),(1698,7674777890850203615367),(1699,102816619511955),(1700,124258371362986),(1701,5829819707764255350814),(1702,1040432681274720431),(1703,8523238036351483216022),(1704,589329282504815960585776996486),(1705,106115221495975),(1706,7600770183740147687454),(1707,136901614297260),(1708,616567892008974100318041473176),(1709,102816082665619),(1710,14967038030),(1711,8486430115490425069607),(1712,132507124990128),(1713,1616818657659502606),(1714,85765866643483),(1715,1288115259294605326),(1716,9187577554573475643545),(1717,16712081601),(1718,4665414770292676692496626244517935),(1719,9150620988537844391975),(1721,4169378535257940418582),(1722,12322780866295170981919),(1724,11437373169657520111647),(1726,106114684543121),(1727,133603213631661),(1728,1441214007528095791),(1729,1441187618913443865),(1730,6899911046515666370695),(1731,134702725259445),(1732,2914801762269296582678),(1733,2398328957001978265617),(1734,8855301948225745174700),(1736,106114617442449),(1737,71937986182620551457398954),(1738,1099011913835569335),(1739,227051231723542),(1741,8781582524825738797191),(1742,614090803816416128956676489358),(1743,842259452384067718),(1744,1103515515275239590),(1746,1751930493697449994),(1748,130855776919722),(1749,1085498365973209258),(1750,1035927981732978822),(1751,1071953480082833423),(1752,16175055023),(1753,106114684526745),(1754,963885233048445062),(1755,1585333595462565961),(1756,1085473625216540847),(1757,132506654736553),(1758,1085498363892572317),(1759,23624130640),(1760,121510196510876),(1762,1860019085119840278),(1764,136905104236697),(1767,1657386792527462417),(1768,16712098012),(1769,14765465781),(1770,4464621029225755246617),(1771,16712097965),(1774,6288294709540321106910483858055195),(1775,1360184397399375886),(1776,1823983689688825871),(1777,950361788171845811),(1778,132506990543024),(1779,16174940336),(1780,91580595456840136128995375),(1781,7896026205551489368087),(1782,1292559484488859662),(1783,130855441146029),(1786,132503232192657),(1788,176479199952913),(1789,824242854582894726),(1790,136905506619549),(1792,133606166421685),(1794,134706483265704),(1795,8892402629994106716329),(1796,10552366373101231136782),(1797,1441218405574606903),(1799,396360749754269710),(1800,102816216883354),(1801,122113313990047287061315613),(1802,8781582520977380917383),(1803,1771099121151404851217),(1805,119311374639259),(1806,65288783422201560281809041),(1811,8781582520427289559175),(1812,1116971878398484496),(1813,869297544769151130),(1814,16643727447),(1816,995398333932773533),(1817,75264192524147749270519960),(1820,1288072927291629590),(1821,10551929466763308425241),(1822,8781474434036165386382),(1824,136903694655641),(1826,824256599887650966),(1828,102816418168986),(1829,136905506848924),(1830,418880400178872348),(1831,1004416528907870364),(1832,136902620913821),(1835,1121530462130831532),(1836,1121529912375017644),(1837,202867479380047),(1839,1071980970356891848),(1841,207996898847095434571656912911),(1842,1121529910227337369),(1843,8117076347573909332015),(1850,508950192964698159),(1852,4169450600000951689263),(1854,75264598456086417005445273),(1857,71333523133145014981746702),(1858,9150404794861318774800),(1859,9187320822454532907143),(1860,1103480875222524053),(1861,508963938672173104),(1863,4169432585602442207279),(1865,711654513434574991),(1866,569517707998579937309006938246),(1869,2250764017109920178204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568373,get4 s2568373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e1b482fd1a39 0xce00c80330025 0xaac403811f1009 0x39d410684310f3a) (w 0x1f3445283b1101e 0x19544048d5d011e 0x17044c58430823f 0x33cc40388050326)) (q (w 0xd4c08f8a27046e 0x1f6c6ae87cd011e 0x81208fc7c10c6e 0xd1c40383731b7a) (w 0x81c3ce82ab0566 0x198c45283b1101e 0x5ce1ce81be82b7 0x3c20c8c1a112a6))) (q (q (w 0x2a943bb806b0936 0x64415582b11bce 0x56c51388070b82 0x3574404808f01b6) (w 0x47c09b87db0caa 0x4c00c80330c6e 0xcda009c7c10cc6 0x15646a84019928a)) (q (w 0x10b42db40338cc6 0x198c0b082650b8e 0x9042ba406b8a7e 0x1fc2078c663049e) (w 0x30640eb411f8fee 0x5920adc18315ba 0x198c5124191807a 0x6963318bc48343)))) (q (q (q (w 0x202c287835300e5 0x16ac73e83a2835f 0x6ce51e80690b8e 0x8265618dc91c81) (w 0x242410283851795 0xc3c1d183a504ca 0x2ca0adcc8302b6 0x1c07983850322)) (q (w 0x2b94187826f040a 0x74c0ea83a5074e 0x6bc0d9820902b6 0x1fdc3e687b10ff6) (w 0x1ca0adc1010026 0x335c40840738a1e 0x6be6068c3c8323 0x171457c8e411cad))) (q (q (w 0x6ce3118a3d0b8e 0x2a0adc15b0fb5 0x24ac0c1818b017a 0x9bc743800a817b) (w 0x24ac05e83a715ca 0x40400987b106ee 0xc1405e83ba8413 0x1f2c7228373141e)) (q (w 0x4bc104863519de 0x2f608080130f62 0x1f6a104cdfd1cc9 0x36da05ec15b017a) (w 0x15043d8415b88fe 0x2f600980bd046f 0x3a63b2870d01d1 0x9f61a9850f0c85))))) (q (q (q (q (w 0x2c92149c2b3100d 0x31bc6f385c10832 0xaac3e0829305d3 0x42414940bd817a) (w 0xa4e1a9880a8213 0xd4c3fc43138f9a 0x14c473343658f92 0x4c3d843bb916e)) (q (w 0x19540d9880887bb 0x2b1440241b3817a 0x1c841ec83df125e 0x120440485490022) (w 0x426155810887cb 0x6cc405831300e6 0x6ce3fd87c10cc6 0x1c3407484bd09c5))) (q (q (w 0x15fc00885ef0e86 0x461ef850f0902 0xddc32a82091011 0x197c10c84888413) (w 0xf940088531100a 0xc4e40482fd0a1e 0x5b455582430ded 0x201c2e08b3f0cbe)) (q (w 0xd2c1a383430626 0x2024405811f00e6 0x4bc10486550212 0x198c0d983dd0a86) (w 0x1fec08080130f82 0x378c30c4073817a 0x8dc03940bd8c2e 0x1c40b640138026)))) (q (q (q (w 0x4e00987e680e3 0x5fa039c66318b1 0x2902080c61d0eb2 0x110a084c5b10b52) (w 0x12ac37541b39432 0xc4e308864c8413 0x197a1eec1e9078d 0xa0c10243e58a7a)) (q (w 0x1eca218c24b0807 0x30f2228c7ad183e 0x23c6b341238246 0x116e3ed87f10f62) (w 0x1f743ef8d2b0fc1 0xde4414820488ff 0x1eba244c3c706fe 0x1a8c3b281bf08a2))) (q (q (w 0x1ed2228c7270e3a 0xa640df84939a96 0x197224bc67d0d46 0xb92250c62b14da) (w 0x197a255c2010406 0x142e45a84c59b7e 0x14363eb808f0f51 0xf7229bc23f068d)) (q (w 0xf14009454786de 0x15e61e380128adb 0x162636186a108b5 0x11042db8255052e) (w 0x196c10286330a7a 0xaac16d82d50cbe 0x307433185c1078a 0x7a40f981ef0f82)))))) (q (q (q (q (q (w 0x201a2c5c0130af2 0x1c742a785311312 0x18c634f8823125e 0x1f040f481ef08b6) (w 0x4c15581f318ca 0x15b62bc858b0ada 0x17c46f38aa51929 0x12240f983c3040a)) (q (w 0xde41bf86630b82 0xf22244c0130ada 0xf222bcc01303d2 0x116a2c5c01303e6) (w 0x19fe2a787270d46 0x171c32f853118ca 0xdfc1e481ef040a 0x15b424487c106f2))) (q (q (w 0x15e62c585790026 0x1740d6815903ad 0x58421641818302 0x37bc14383c30302) (w 0x15b41bf8379040a 0x60633185790026 0x75e32d844112d9 0x37bc0c0858b9196)) (q (w 0xdfc33182050512 0x15b42bc83c306f2 0xb4c10241818026 0x22f41ce891c8d03) (w 0x115a342c7f10eee 0x1a143eb847f0e02 0x56428183d90f62 0x1564030884f035a)))) (q (q (q (w 0x263c2168ad70a8a 0xd2c32d81610c3e 0x60460e83c30556 0xa2414185b5050e) (w 0x198c1728def084a 0xde42bc868118ca 0x1f042b6838306fe 0x37bc2c584890026)) (q (w 0xf0c34082e50512 0xdfc1bc84890af2 0x56600986630ada 0x17c20c0c1f3153d) (w 0x6041e288cd04ca 0x7a45e38204835b 0x35e5f180d6850f 0x20dc021816b0a12))) (q (q (w 0x67429e818d07a2 0xc9c1918255074a 0x14c44f984a50c66 0x170432f865b040a) (w 0xb541438c1d0556 0x27c40c081ad05b6 0x22cc00987c102b2 0x4c0d682db05aa)) (q (w 0x34a46f741ad82b2 0xf140f982e504ca 0x198c4f883dd078e 0x11fe0d681590026) (w 0x2c0c6f781090349 0x9941e4818b0913 0x198c0f4828715ca 0x23341328488850f))))) (q (q (q (q (w 0xde43318add1b66 0x1226009815908fe 0x122446683790b99 0x4c23f8379050e) (w 0xdfc1ee428782b2 0x26321eec013050e 0xe9c74182550b7a 0x18c40df8171100e)) (q (w 0x307463287b108ff 0xf745af83c50556 0x5640d6828706fe 0x196a0acc0130f82) (w 0x19616a85c100ca 0xa246f781d70cbd 0x151468e806505ca 0x7cc4f885470cc6))) (q (q (w 0x5641b783c5078e 0x1e6c3ec40658026 0xad42c48298835b 0x75e60e8777100e) (w 0x1ebc3dc850f1701 0xa1e24987b50ed2 0xdbc09b8d53068d 0x56403285470a8a)) (q (w 0x16c6d540658026 0x18ac29e855b0852 0xb54570820519da 0x13644ac8de70dda) (w 0x198c2e0865f0cb6 0x1f3202dc0650026 0x232c0acc53113b6 0xf243fb820505a6)))) (q (q (q (w 0xe0c1eec53f0ff6 0x19467681ef13e2 0x25b2244c0130f82 0x37bc32f865b0852) (w 0xf140f982e50512 0x197a252c663078e 0x1ec410285c702b2 0x7cc29f87fb0a86)) (q (w 0x1f041bc838307ba 0x19402d8489094a 0x56456443dd8026 0x35ac3e087f70302) (w 0x14fc3fd801300ca 0x424039415980ca 0x36cc09188cd1bde 0x198c676823313e2))) (q (q (w 0x393c46684a480e7 0x4c032815900e6 0xad43db407387ba 0x195440387771012) (w 0x2d7c1bf87c10fb6 0x42600980731ad6 0x5dc287848f11c1 0x201c28d880b0eee)) (q (w 0x5643d887db0f3a 0x27c429f87fb0212 0x4c0398b5f06fe 0x11fa084c0650a86) (w 0x48e3bb86c9091e 0x201a0acc8070fee 0xb6c0ac41238246 0x1f0408483c50556))))))) (q (q (q (q (q (q (w 0x4c0398b5f06fe 0x4cc65b407380ca 0x16c49587cb1a4e 0x1cc1b783c505aa) (w 0x24040c6405b8026 0x16c2524109874a 0x1cc1b7806513e2 0xdbc1e2405b8026)) (q (w 0x4c02d807305b6 0x224442d8d668267 0x6060af834682b3 0xf1c125823f1972) (w 0x562119c36f078a 0x202c3bb86c90a1e 0x48a0acc7db100e 0x8cc0ac83c50556))) (q (q (w 0xdbc4f88b5f0fee 0x4cc009807300b6 0x14fc3fd87c100ca 0x107432e401380ca) (w 0x2022032c62f00b7 0x3742039c7db0caa 0x2242091c623083a 0x1ddc40381c110b6)) (q (w 0x14fc3fd85110d92 0x4cc08c87fa8267 0xf1c0f8878b0a7e 0xa3c0098371143e) (w 0xb4c16c8cf68267 0x5660f883c9078e 0x1234119c4351c99 0x208c38e85510a9a)))) (q (q (q (w 0x1b243bb88530382 0x64c40581590232 0xa3c0098cbb0ff6 0xa3c00981330f16) (w 0x812099c7f70a7e 0x7d416c82d300ca 0x2012032cae9078e 0x1bb442688070afe)) (q (w 0x12f429a831d0afa 0x11e403986550a9a 0x210c38e83d90802 0x208c4fd88e114f2) (w 0x1f6c4fc81770d3a 0x5663c5880b0f3a 0x1fec0ac81190f15 0x345c1a141599976))) (q (q (w 0x7d469883a51202 0x8120bbc3c5078e 0xd9c1b6831d9a7a 0x5660ac817707bb) (w 0x4c0ac837100c9 0x196099853f051e 0x1ec2099c36d0409 0xb7c0fa406580ca)) (q (w 0x1f9a0acc3c7078a 0x12044fa406580ca 0x195440942df9c76 0x11fe1ef880c886b) (w 0x1fe2244c4510aa1 0xc72252c7870a32 0x1204403431d86ce 0x208c38e8551097b))))) (q (q (q (q (w 0x8122a3cd5d08b6 0x1c742a685311a42 0x31a42a3845b1046 0x1514147801307ba) (w 0x18c22a3c36d06ce 0xaac6ae845b097a 0x4c0ac83c502ee 0x5662a38545051e)) (q (w 0x197432d851d1809 0xb64102862f14ce 0xf1c1e281f505a6 0x4c2a2815906e2) (w 0xa442b14159851e 0x232c0f88c6482ef 0xdb41b8831c8523 0x15442988290863b))) (q (q (w 0x7c45e442918a9a 0xa642c286b088b7 0x202c42a82b50bde 0x4540288777100e) (w 0x7040df84570226 0x1a8c3b2892f0f16 0x1c9c38e87210cfa 0x4c22d829118ca)) (q (w 0x3574102808f051e 0xb544b140518a8a 0x198c0b0845b0b96 0x14602882050523) (w 0x1422a3c5190fc1 0xd9c1b8836d18d2 0xa3c009832b0696 0x382414c405182b2)))) (q (q (q (w 0x13122b1c67d0d46 0xa44262c28918ca 0x1df428c87668523 0x15342a784a50906) (w 0xb946b58b710adb 0x1c9c148828f0026 0x15e61e283c703e2 0x194432f8bdb1065)) (q (w 0x15442a785090a62 0x15e416d824b18ca 0x30742b187270e9a 0xf1c1e281f10556) (w 0x564147801300a2 0x15fc5c040518f62 0x19402887e682b3 0x1961b58b8880a3))) (q (q (w 0xb546918ca30cbd 0x158e33185cb009a 0x202c320861f1661 0xdc41a5871f1086) (w 0x16261698d7c8af3 0xf140e582ab17ad 0x32ec2bc458b878e 0xa3c009858b06e2)) (q (w 0x15e6393867d0a82 0x16242c5c0810eed 0xf222bcc2050af2 0x16242a181e50522) (w 0x158c63285508523 0x131457445639976 0xa442b18371143e 0x8142a185410b12)))))) (q (q (q (q (q (w 0x47c14780130af2 0xbe403942918372 0x12841e381cb0686 0xa462a0829106ce) (w 0xf1c1e281cb0a6d 0x1443f3829106da 0xa462a3878280a3 0x20ca250c39d0535)) (q (w 0x15342a784a50902 0x14de2c587f0898b 0x1ddc29b82b50531 0x6444014547900e) (w 0x319470741918efa 0x291c4034563983a 0x14428887f105be 0xee40288a170772))) (q (q (w 0x15e61018d2285bf 0x28aa2c5c0231381 0xb45f645cd9a62 0x30922f8c3470a0e) (w 0x18c60e081bd011e 0x299c32685210b3d 0xad4403468586e2 0x1c9c33e82990eee)) (q (w 0x1a5660e8c650aa2 0x17c41228cc10c99 0x2a326c343068e 0x1a1234dc13d028a) (w 0x21c2342cabf148e 0x1a961f88b731536 0x1aa604784811c1d 0xf12355c7ff0fde)))) (q (q (q (w 0x23fc10246ad9a62 0xf12356c6ad0d63 0x1544393867d1bbe 0x16ea35ccc1d18ca) (w 0x14452346d984de 0x25fc18846f58772 0xd1c5e086168def 0x341447e856b0ace)) (q (w 0x12043f8456b8c46 0x1c742a886fb900e 0x158c5a586311046 0x23c3f846318222) (w 0x2abc29747018382 0x140428384110ade 0xee40288abe8adf 0x14450b86308e17))) (q (q (w 0x169432f47178772 0x108c66f83d68eb3 0x187449884ef09f2 0xc429884790eb2) (w 0x1c740aa854d0aa2 0x1c0434e88230d1a 0x285c2ce81110d56 0xd2c1b8836d0676)) (q (w 0x199437a82df0e2e 0xc638583b900a2 0x33045988d530409 0x14416f87fb0be2) (w 0xbf41a3870b0772 0x14ba277c0310686 0x13e628085070822 0xee40288a1709dd))))) (q (q (q (q (w 0x1fbc6ea880289df 0xf92380c7fd0ffe 0xf4410285c708b6 0xb434a8b990a5e) (w 0xd244da8207000a 0xf9614783b900a2 0xf941028cc11661 0xd9c018814f0966)) (q (w 0xd2c1b8870106da 0xb7c37a870b09de 0x171c4e3852e87cb 0x140428382050822) (w 0xb7c0a7870107ca 0x1c2c1dc80510dea 0xdc41b3834b0062 0x1dba018c4ef06da))) (q (q (w 0x1f843ee87df18da 0x14450b803087cb 0x23f463440318772 0xdc463444ef8a12) (w 0xc60a7803109de 0x28ac34283230621 0x18c432685f10e82 0x13be1dc8051051e)) (q (w 0x17ac28686551a21 0x201c33e892f0532 0x15342de87270e42 0x33d4298865b0556) (w 0x1d0466083110dee 0xd0c1a385f1040e 0xa3c1dc80510c62 0x30ec10244ef89de)))) (q (q (q (w 0x13bc1b3837106da 0x1c18844ef9002 0x332c12282271456 0x18c665c864f0c5e) (w 0x19361488655102d 0x146432683710c61 0x53c14784ef0a12 0x1c2c01886f505be)) (q (w 0xee40288a168063 0x3b2018c03109df 0x2784102874106da 0x17c6bf85af156a) (w 0x18c64428307074a 0x144332828f0e16 0x1ae2326c0310772 0xd0c1a38d31040e))) (q (q (w 0x34c44e286ac8d0b 0x1aac2b1814505b2 0xdc457486850222 0xb642e64695851e) (w 0xf1434281110ac6 0x1a546778cf9051e 0x25cc0fa45cd8e16 0x92c5158d311a4e)) (q (w 0xdc45748b4d1972 0xd1c11f8d268d0b 0x31a234ac3c50686 0x1c2c2e685090d0a) (w 0x1bd416f814f051e 0x1ec4277864d0062 0xd0c07a8ba88063 0xc1c69a83a50746)))))))) (q (q (q (q (q (q (q (w 0x13be227818c85bf 0x278a2e6c28905c9 0x15fc4b4464d8252 0x1aae01682268d0b) (w 0x1e2a356c7430bdd 0x1e2a35cc031151e 0x60457d46f78062 0xdbc47e8b291a0e)) (q (w 0x149c2928a6e8303 0x23f431181810ace 0x291c405836f1a0a 0xee402886650dee) (w 0x159e28789148303 0x2d0c6328c1d0911 0x2d0c2b14489984a 0x114433e84a08ac7))) (q (q (w 0x3192250c5510e4e 0xd1c10384a11686 0x122404785630222 0x1bd437b836f0d72) (w 0x24bc38c44898e16 0x11440df8c990d3e 0x1fbc3fe8481011e 0x145c28781ad0ffe)) (q (w 0x60435c84890a2a 0x14450b870b0dea 0xd411341ad8772 0x7cc1e5816505b2) (w 0x81c259870503ae 0x4dc68e83470be2 0x307a0ebc36f051e 0x1f743ec84810ace)))) (q (q (q (w 0x6b43ef87d70a1a 0xee40288a1703ae 0x1bd40c086f70d72 0xad45c041818e16) (w 0x1ec40c08072835b 0x86412585748303 0x114643a829683af 0x2c1c2b88ab30d61)) (q (w 0xf14332830715ce 0xe9c298873c8913 0x319460e82830cbe 0x272459982e50b9a) (w 0xf141dc8051051e 0x113c3a444a18302 0x303c69383a3074a 0xa0c6948b048a1b))) (q (q (w 0x14342b1c2e50b9a 0x14414784890942 0x1bdc4f883c50772 0x29ac40344898302) (w 0x30740b881bf0d3e 0x169c50b83a718ca 0x57c65c8c3d0b7a 0xf1c15586650d2a)) (q (w 0x2b9c12581ff0402 0xee402886f7047e 0x6041e2848905b6 0x9bc55f84ee8913) (w 0xb6469883a3074a 0xa3c1e284891696 0xc740c083b900a2 0xdbc5a1431d8302))))) (q (q (q (q (w 0x272416d850c8913 0x57c34a44a1878a 0x13be1b783c71972 0x15fc14381370d29) (w 0x7fc12584ef0f72 0x1ed438587b30ac6 0x12241e289f10942 0xc743bf836f05be)) (q (w 0x14414780310302 0xf943c140318772 0x2cc5b7800a8303 0x89c62b40b380b2) (w 0x2bb40ee4287800e 0x1fe216fc143050e 0x1e218ec77d0102 0xc9c74440798516))) (q (q (w 0xf962a187388517 0x281a244c28f132d 0xcac4cd44a18ba6 0x14360c38c7889df) (w 0x20e2081c5d70205 0x176c6d545638bb6 0x49e0f081268acf 0x28ca358c5e31c4d)) (q (w 0x78c4de46b98cc6 0x1bde07b88368deb 0x2fc2334c5db0cd1 0x198c64947018bc2) (w 0x1ae286806a8e0b 0xb7a227c0fb089d 0x14fc35242df8a82 0x1c2e2ee8d2e8d4b)))) (q (q (q (w 0x1fe216bc2d71955 0x268463f41918322 0x2f9a38bc143038e 0x199239cca91004e) (w 0xe9417c8c3d0b4e 0x1cf61dc8051074e 0x1cf40e28d3d0d29 0x9bc60b473d8062)) (q (w 0xe9c7158205047e 0x11045824749878a 0xa0c32f8d3f0a7a 0x1d240e286950512) (w 0xf1439e8d6b0956 0xc40f581e5051e 0x1d2614282048e7b 0x30f43a482390745))) (q (q (w 0x1cf41b6836706e2 0xf1c5a683dc8473 0xad40ac42398472 0x1f7c3ee87e10ede) (w 0x8e611c807287bb 0x33d239ec48f0eed 0x16bc0bf47598956 0xc1c44283a50312)) (q (w 0xf7c0bb80108f2b 0x1de43b9857f183e 0x4663287750ef6 0xf841ca839d00cd) (w 0x197c22c82970a62 0x1e7c3f985bd0102 0x6b42c28b930f1a 0x1c9c34b867d0d0a)))))) (q (q (q (q (q (w 0x1c84497871d0eca 0x335c3fa40678aa2 0x1d940338177901a 0x1ff2033c5510e3a) (w 0x19a1f0c7ff0d0a 0x441f08177056a 0x1d94410892f0322 0x31942a8871d0e42)) (q (w 0x2afc50b8a4707ba 0x7ac0f286051976 0x144332879503d2 0x4601882390772) (w 0x7a400883710245 0x32ea008c2390062 0xb6465f40679416 0x5de1b383c68247))) (q (q (w 0x1d9442186410321 0x187c2a4871d0e3e 0xb9457e8b310a62 0xf1c1a5836d0792) (w 0x19c55f8a1718ca 0xee40288011148e 0x48c1024067851e 0xc403381238b12)) (q (w 0x2ca2033c01102ee 0xdc46b583cb0ad6 0x8e4332801100ce 0x1a52008c3b900a2) (w 0x1a1440340678266 0x4ce40287771016 0x31942a88721125e 0x14450b8abf18d2)))) (q (q (q (w 0xc40f481eb0772 0x6461dc8051148e 0x1a5418287171c55 0x8e60a183470686) (w 0x31dc283846b0cc9 0x2407d80ff113a 0xd0c11c8311000e 0x35ac3ac814306e2)) (q (w 0x15ac683423983d6 0x35ac1a382390cca 0x144147819106e2 0xc400881430772) (w 0xa2463a8a8c8323 0x30f45fe83c70792 0xdb409c423982ee 0x50c0ee82df15da))) (q (q (w 0x2bbc09180b285bf 0x7740bb823905be 0x2a059c14303b2 0x16409c81239a82) (w 0x4e60a181d903ba 0x184c32d85cd0791 0x2c54880250692 0x7640ee805918ea)) (q (w 0x8e609c836d0286 0x8e425b856f050d 0xdb40a180b30cca 0xdc4523813906de) (w 0xc400881910272 0x461dc828f00a2 0x10b2059cd550f65 0x4e658285b50bb6))))) (q (q (q (q (w 0x6461d38bd31185 0x242a11ccd270745 0x1d4a143c2110bba 0x168a16fc33f0252) (w 0x10a188c21f0bc2 0x54431e40438836 0x1a2c42180c10c7e 0x1214610874d0e8a)) (q (w 0x203415a877882a3 0x5462bf815087bb 0x17742db829f08e5 0x76452e818e853f) (w 0x106e2ef86a487c3 0x11ae1b682c70e01 0x2d922b5c0110f81 0x33342b5456f8afe))) (q (q (w 0x1da40a887ac8b0b 0x1ed43dc87b30efe 0x1f720a8cc1d0926 0x16263f087df02b2) (w 0x5663dc81590ed1 0x8121e5c2c70795 0xf64518463d998e 0x1a5612e82048d17)) (q (w 0x16263b782910b11 0x13e2049c0930e75 0xc2409e861b09aa 0x29ca26ac4b716ae) (w 0x1b40fb44f986c2 0x89a036c0d901aa 0x23a44e040d98486 0x4f44da41f7860e)))) (q (q (q (w 0x79c47d46a5860a 0x1d1604e8a028e77 0x2c223a9c0950cd1 0x38723acc30511d2) (w 0x98c1cf476f86e6 0x16143f34263874e 0x29cc1b0878a873f 0xe7c3e088050eeb)) (q (w 0x18ec41181c08f2b 0x1e5e1598481011e 0x1e6600583050749 0x1e6e22c87650c75) (w 0x1e523cfc481011e 0x1c943cc479598ce 0x11e459e87f08e4b 0x156c3d8879711c2))) (q (q (w 0x1fc23d1c111110a 0x34e42f847a98cd2 0x16f45b287a90bb6 0x29cc1a585bb160a) (w 0x16403087c10afe 0x201402f83a30ab6 0x62c02f87a303ee 0x1c940b8839f0f82)) (q (w 0xa542de8de88be3 0x9541008207187a 0xc146a3844f05be 0xd2c46382b3031a) (w 0x7dc1c787c114e6 0x17c448488051bf6 0xb7e3ca839f0e4a 0x7e2227c897110d))))))) (q (q (q (q (q (q (w 0x1c61b980710ede 0x1ebc3cb8a170fdd 0x1d1a0fcc111026e 0x1c42de8227112e) (w 0x30e436e84d10cc2 0x1fec4da85010976 0x61c0fc81f7100a 0x1f042c280090316)) (q (w 0x2c35287fa80e3 0x1424287872500e2 0x201c3ca839f05be 0x7e643983be80e3) (w 0x1f9c4028c690ee9 0x1dda113c7c10b0a 0x1ec43cb87f10ea6 0x143c402857f035a))) (q (q (w 0x4bc09b87fb0fce 0x1f042c28111044e 0x1d34373844e844f 0x81c40287c1103a) (w 0x1f9c31d88510532 0x31943b5807b0f82 0x16140ef80910146 0xb7e5b185ee8147)) (q (w 0x25421585db08e5 0x11e424087f1012b 0xacc0d6877705be 0x2543bb444f8afe) (w 0x16ca2f8c479091e 0x20845188555145a 0x176c1f485f10c76 0x1fc22f8c3d90856)))) (q (q (q (w 0x1ec425985f10f3e 0x140428283d900e6 0x113c284850f0ff6 0x1f9c40286a58566) (w 0x89c05187c10b0a 0x2d5c00540a380e2 0x4140f68164844f 0x14cc12b8866820b)) (q (w 0x1e741d88acb03f2 0x81c06c81050fb6 0x2c1848129068a 0x1f0403987770f16) (w 0xd7c1ac84870916 0x6b416f834b06c2 0x15fc15980d994e6 0x89c03942578f82))) (q (q (w 0x95c284850f0ff6 0xe7c0518071100a 0x3194040879a8147 0x17c40f387f10eee) (w 0x14140ee84b307b2 0x1e2c09b86a50a02 0x142428785190ff6 0xacc0398805089e)) (q (w 0x28c3f387c100b2 0x1fea113c58500e2 0x364284850f0a02 0x201407a80fd0afe) (w 0x89c3e082b30016 0x161403880a30fce 0x186a038cccd100e 0x177404940a38966))))) (q (q (q (q (w 0x1c6038880a8127 0xf5a031c0631675 0x291c03840d98ec6 0xb2c10882a2844f) (w 0x313c3f142578bae 0x16640208422868b 0x1de0fd80768083 0x18720fdc05f1109)) (q (w 0x1bb21afc0fb01fa 0xe7e2e880d91822 0x1dfa104c4af0411 0x1a52227c7b509f2) (w 0x14ce15382a9048e 0x269a2ccc02d0a09 0x17c600383f30976 0x28a352c0070e71))) (q (q (w 0x12dc30e40a38c52 0x221c15988d28dbb 0x13be2778dea8e4b 0x227a39cc5bd0e8d) (w 0x1d4e3e8880d041a 0x27fa09dc13b16b1 0x255c3e3476384d2 0x9c01185048ed7)) (q (w 0x227428283fb0edf 0xd545ee47758286 0x360c08b88268f2b 0x264184800a8f2f) (w 0x120c4608a5e8133 0x1ca622287288f37 0x1e7e222844b1499 0x1ca62208def0e51)))) (q (q (q (w 0x2b32379c0f70de5 0x15a430b47a38a82 0x45c6b945698c96 0x1ebe2b484fc8f53) (w 0x50c44e81a303b9 0xf2e1bf83ca8f6f 0x14123ecc3ef1125 0x1dd40a1818f00de)) (q (w 0x2fac07b861c80df 0x23740de418f8a02 0x198c1688aa48eeb 0x1e962e087a48fdf) (w 0x15642258aaf0a79 0x174406c47ff9556 0x20061e88b4081b3 0x22d41cf8c99100d))) (q (q (w 0xef43c586e50262 0x1f341d88353157a 0x1fc440587e70f3a 0xe3c298813b00de) (w 0x288c266853d088a 0x2752037c7ff1002 0x359c1fd807b006a 0xaac08886a30a0a)) (q (w 0x15fc7458ad10e4e 0x36440384811932 0x1e6c55e87770f16 0x20143d883b11aca) (w 0x1fc440587e70f3a 0x133429e844500de 0x14c43ff88011446 0xe7c3b7807080df)))))) (q (q (q (q (q (w 0x14e40a187b71142 0x17042e88ad881b3 0x1ede66687c0873f 0xe7c401c807116e) (w 0x1fc43e6880b06a6 0x2afc54b80d90fce 0x366037853b0a62 0x199c1de83590cd9)) (q (w 0x14140888ad1072e 0x155451883d907c6 0x1f042de85dd14a2 0xacc15e82b70bd2) (w 0x3a2c3738821125e 0x15fc393871d0e42 0xe7c40384811932 0x202c3f388050f62))) (q (q (w 0x14ec2988a970fe2 0x1be03780d9157e 0x3662e08b251499 0x22c04280df1291) (w 0xef46b3819f06b2 0xadc37386a30d2e 0x23245688727057a 0x36440384811932)) (q (w 0x1e743d883b11aca 0x14c43f8880b0fce 0x37e40087ff0a82 0x24bc3f88a05100d) (w 0xc840b584c50e42 0x15f421084f7040a 0x279430c82451882 0x171c32b8ac7109a)))) (q (q (q (w 0x156455083ed0b7a 0x14e41eb85311556 0x1bc06f853b0cc6 0x4c634854c833f) (w 0x1ddc41182d10e3a 0x1dda1acc79b037a 0x31a403f80130fde 0xd641cb88cf1162)) (q (w 0x2b5c28143598556 0x1e9455183590222 0x1ec43f886630b82 0x1cfc2df43598a82) (w 0x30ac0df84331762 0x157c2b083e30962 0x28142de8a510aaa 0x1d94410892f056e))) (q (q (w 0x1c743908e8b0d46 0x201c64c857f0e4e 0x1f9c40287b106b2 0xf5c0cf87f11016) (w 0x150406f853b0a72 0x1be298806f0cc6 0x37e511879f1b81 0x17042e88ad907ad)) (q (w 0xade2668e4a833f 0xd2c3f888030fcd 0x330c15b8a970b2a 0x192c47e8531157e) (w 0x22ba15bc06f0c46 0x140a1acc4f70de6 0x19e4616439f8ad2 0x23dc4d843e3910e))))) (q (q (q (q (w 0x108631188010ffe 0x24bc50285bd15ad 0x1fc44038c990e42 0x140c311864b0afa) (w 0x14ec54b85950826 0xadc33183590842 0x1bc31188fd0c96 0x59a037c38f0a62)) (q (w 0x2a9c0ec8415034e 0x14ec0f289bb0262 0x200406f4167952e 0x2fd206fc5c11556) (w 0xfb456385050052 0x151a0ecc5d90ab2 0x2fca099c1331106 0x7ac1f08131008a))) (q (q (w 0x834099867f0cca 0x201c3e688050902 0x14f4222844d0fe2 0x1ffc51184b7099a) (w 0x1f0429880df1002 0x1161c7806f199a 0x59c00586f51371 0x28c206fc13b03ca)) (q (w 0x201404784811a16 0x1fc440588070f62 0x63c1ec855501be 0xe3c3e084fd1436) (w 0x14e41eb81d9033e 0x1bc66680450a76 0x323c2d28ab281bf 0x343c0b38665128e)))) (q (q (q (w 0x1d0c502413b83ca 0x158432d88210b7a 0x338a0b3c5550c1e 0x8120c7c30d114e) (w 0xf241e3845b048e 0xfc0b3818f1566 0x15fc3c5813303de 0x1f3440287a9041a)) (q (w 0x1fc440588070f62 0x76406f84b70276 0x14ec29c819f07ae 0x33343e08531008a) (w 0x1bc2c2838f00de 0x20043ff80d8808b 0x4ce478820481bf 0x4ee0f98b5f178e))) (q (q (w 0x2b443bb81170f16 0x1f342408d650f36 0x15043f888070f62 0x1ea43c541678a62) (w 0x201c3d887cd031f 0x59c3e080130fe2 0x1504037853101be 0xb547024167808a)) (q (w 0x17043d2865b05b6 0xb566e28760856f 0xd541acc7270e3a 0x202c3c584c5022e) (w 0xdfc10243e18f62 0x7bc4f88ced11e2 0x4c0c743e187c2 0x1ec43e683e10f82))))))))) (q (q (q (q (q (q (q (q (w 0x2a5c15b87f1100e 0x1504037853102ce 0x102c31e4167808a 0x63e09b836f01b6) (w 0x9ec1ad83631291 0x44c08a8855010a 0x24bc3c58d670bd2 0x1c84745818f0d46)) (q (w 0x15fc3e08ad10e4e 0x442408c991aca 0x202c40387b1100a 0x14c406f87ff0fe2) (w 0x59c022854100de 0x9ee15b8a9681bf 0x364215bc0df00de 0x11ac188435b83e2))) (q (q (w 0xd8c15c43118ab2 0x15fc42a8d131d16 0x19ac33886f907ce 0x11640bd8179022a) (w 0x1ddc03f8a5f0382 0x1c741ad86a30eca 0x15241ff87c10e4e 0x1e2c54b80110902)) (q (w 0x202c40387b118d2 0x37c54782b70fe2 0x1384022854102ce 0x2d82022c06f0a62) (w 0x188c47e89cf06f6 0x1e7a022c06f008a 0xf02037c8010ffe 0x14ec03740df9746)))) (q (q (q (w 0x10bc11a416795a6 0x24bc3ff853d100a 0x152438f88430e42 0x8d629887f10902) (w 0x15fc42c89851421 0x8d454b8caf100a 0x12042a4871f1086 0x1fc44058167100e)) (q (w 0x11426985090a62 0x8d62698c0682cf 0x2a5c02281670c46 0x11602281670a42) (w 0x59e4e0859903ed 0x214424282b50d59 0x201c3f885470eee 0x1de4106876c856f))) (q (q (w 0xd8e18086948573 0xe921f0cadb1709 0x27021b1c3a706c6 0x367a1ffc223028a) (w 0x17e442874b00be 0x15ea20ac1e517bd 0x10862f083f70442 0xf8656d8d9f07c1)) (q (w 0x1f243c38a4314c5 0xd02219c7e30fea 0x11361838d570432 0x8121ffc3ff00bd) (w 0x45c71c445b8a1a 0x11ae3e887b50f1e 0x1052258c1ef0715 0x60c5cd44158a82))))) (q (q (q (q (w 0x357c6ee87c88a1b 0x15a61558a808a93 0x166622584411219 0x288a2dfc353137d) (w 0xa5a2f4c4cd09a6 0x13646ca460f983a 0x1bdc005464b899a 0x60c28681df0ccf)) (q (w 0x203410687d08a1b 0x189c4e78d588cd7 0x1ca233cc4cd09b2 0x240c64c467f8ba2) (w 0x76665781d88d2b 0x35cc64c811114c1 0x1143ed46978902 0x1bce46e8e388d5b))) (q (q (w 0x1baa346c68d0dc1 0x23404380e70a2a 0x227c19a85810a9a 0x1b342df88b50532) (w 0x1b7c37086e510a2 0x21e1a9820d0782 0x357c44385bf0dc1 0x2363f9857f0f92)) (q (w 0x122424280810d89 0x1fd22c0c7eb0ee2 0x2363fc8365011a 0x56c1d9851510cd) (w 0x1b8438f83bd0a9a 0x843b789d482b7 0x19021d9c50507f6 0x39c1d985090cde)))) (q (q (q (w 0x22fc3a983350222 0xabc156815b1086 0x83404382ab0912 0x20543d0880d06a6) (w 0x21e046842f0a62 0x280a073c353116d 0x39c405415b8262 0x20040228531010e)) (q (w 0x15fc7474087811a 0x1f4c156c7cf0fa2 0x1f04037808d010e 0x14c42f48ccd0a7a) (w 0x362037c8010ffe 0x15a41e040879002 0x21f438d8502855f 0x227c19982070222))) (q (q (w 0xd4c15786df0d9a 0x134c176880b04d6 0x166429e84cd0146 0x201a157c6631002) (w 0x1f040098957116e 0x21c3e68531055e 0x1ffc356806f0fe2 0x2a44286406f8fce)) (q (w 0x2b743328a191806 0x21e0c183a7074a 0xbb42ab87330ea5 0x61c33883a90e56) (w 0x2c1ec804704de 0x12dc29187d90a0a 0x48408e8d3b0f1e 0x8343798111022e)))))) (q (q (q (q (q (w 0xd4c073880d0f6a 0x2412157c6050a62 0x1ee41598c99011e 0xab21d9c8151ade) (w 0x23404383b3055e 0x67c66687c103b2 0x2a5c29c853b0a62 0x1e120ecc06f0d5a)) (q (w 0x30bc3d486970a46 0x67c04387eb0f56 0x1f8c29c853b0a62 0x1ab466687c1152e) (w 0x21e03781d90f8e 0x67e39386a308d5 0x14242918a4301bd 0x92c12484a30846))) (q (q (w 0xaac18082050592 0x2a041d183ef0b82 0x76613583e1121a 0x213456a85930409) (w 0x2362156c3ed0ab2 0x1e1c3d281170556 0x1f240468d5f0f5a 0xb74428860e811b)) (q (w 0x95406f82050dbe 0x196c2db82ab0c56 0xabe33185c10f4a 0xecc073819f0989) (w 0x39c45b87d081cf 0xab45d1808d055e 0x10b40ec87c10026 0x14ec2988add00d6)))) (q (q (q (w 0x21c54b85410cc6 0x1be3f3806f0d5a 0x2902043cc6910ad 0x1dca046c5af0b4a) (w 0x1fcc3fa87870aa6 0x245a073c7f90f92 0x67e0f584c518ca 0x1d9c63289410ed9)) (q (w 0x39c0cf8081063a 0x300c0e2850507b2 0x26ec29781eb1446 0x7a453d419f948e) (w 0x184c084419f833e 0x307406b41d9896e 0x23341e282ab05b2 0x76451185090a5e))) (q (q (w 0x9541328205033e 0x112c220861f0b72 0x2abc400853d180e 0x33343e0808d15aa) (w 0x1ab433285310ffe 0xa0c0c840d780de 0x27c43ec83c9119a 0x1c742b6419183de)) (q (w 0x4440a88e391046 0x39c30b8d3b0c3e 0x26ec0d181f11806 0x291c04687c115aa) (w 0x2a5c0c885d9199a 0x199406b853b082a 0x236356806f0a62 0x243c1678c371199))))) (q (q (q (q (w 0x39e163820481af 0xe8c54083011865 0x3a520c8c66304d6 0x14bc0ce84b70dee) (w 0x67e05183a50212 0x3520ecc2d90d01 0x16dc02c844b093e 0xe9c694818d00aa)) (q (w 0x184463e40559002 0x110422585b281ab 0x152156caaf0a7a 0x2d840ec83c5049a) (w 0x26ec30880d503ea 0x15040cf83010616 0x4c33182ad1002 0x20043ff80d90322))) (q (q (w 0x15604686ad00de 0xe8c540830101cd 0x16ac64740e784d6 0xf1c4dd819195aa) (w 0xba0cfc3a31c62 0x13ac27b8423048a 0x35452886570c2e 0x7c41d384a3016a)) (q (w 0x26ec1f7803b0346 0x67c1808899040a 0x9ec54b853b0a82 0x15403580e715ba) (w 0x1ab4037808d0cc6 0x15403580e70026 0x1bc356808d0cc6 0x1561238b288077)))) (q (q (q (w 0x1ae60384d30cf1 0x1be01d86230d5a 0xec31185e9180d 0x1334603408d9002) (w 0x1bc292808d0f5e 0x1aa037c03b0c46 0xa24540406b8c46 0x273c102825d147a)) (q (w 0x1ac2928e410026 0x188c356806f0cc6 0x6740a3406b8076 0x13343d7839f0a82) (w 0x2f4c4008c071362 0xdec1c18749074e 0x112c57a88fd139e 0x1ab40358d6b0cb6))) (q (q (w 0x812035c03b0c46 0x1a42e385ab18c6 0x2a5c3118dfd139a 0x1ab401d806b147a) (w 0x1ae0fd874a8077 0x14bc0b381450016 0xdcc102406f89aa 0x166403780db1a3a)) (q (w 0xc1c40087ff0a7a 0xec3568d7f0c96 0x1ecc0ac87b480df 0x34460e848908a2) (w 0x363400f80250a12 0x9543e089c102ce 0x68c0d481451a6a 0x17c44281710306))))))) (q (q (q (q (q (q (w 0x1bc66683ff0e96 0xec3568d7f148e 0x270410b81f680df 0x58c13782050d36) (w 0x112c22085990b6e 0x35fc32587ff0a7a 0xe32046c6630076 0x270431a82170322)) (q (w 0x17c44281451a6a 0xec356806f011a 0x340c67c870480df 0x3462e082cf17c2) (w 0xd2c15582070e09 0x15fc42a85ef0ac2 0x1f7406887df0902 0x1f5c15687ff0aaa))) (q (q (w 0x24bc38e88210cc6 0x1e0c148854d0e42 0x1f8402887c1031e 0xec03785850772) (w 0x602068c531008a 0xc441ad858914fa 0x1f040c780d104f6 0xee4022858500a2)) (q (w 0x18c2022c03b00de 0xe8c1358665157e 0x51403340d1860e 0x234718805f02ee) (w 0x1141838d7f01a2 0xd0a022c03b00de 0x35fc6ab88fd1782 0x1ab431183071b2a)))) (q (q (q (w 0xd0a01dc03b008a 0x1161028d2718c6 0xcf400580230551 0x14cc3e0405f860a) (w 0x6c427787a680cf 0x2366b687c480df 0x62068c02d1a65 0x23c4914019841a)) (q (w 0x36e31289ce81ab 0x39e013801b0845 0x1ff43d98c290f9d 0x606012822882cf) (w 0x63e6218bcf0549 0x161a0c8cb8d0f99 0x67e2f785ed04fe 0x28ea0d8c07d0381))) (q (q (w 0x172465241d98c5a 0x9ee41281be83f7 0x1d0c2a784390bd9 0x2e72148c4870e3a) (w 0x1162156c53f028a 0x34740fa42af811e 0xc4624780c085bb 0x7021cfcc310781)) (q (w 0xffe03e83b39bda 0x105600280090291 0x10be443868d02a5 0x13c00b823117dd) (w 0x6fc14c829701ca 0xc6c351867d0382 0x112e2e989ea8873 0x39400b804f0ce5))))) (q (q (q (q (w 0x38e40df8299052e 0x5e047882310a2 0x39652c82890895 0x112e003874117d9) (w 0xefa26ac23b0b0d 0x10e637383c10872 0x44c0a980e10379 0x1b9c33e843a89df)) (q (w 0x14360d480d28877 0x2eb2065c0cb036d 0x1a8c0e041b78316 0x210c4b889ac8a67) (w 0x2a1229dc3610d3a 0xefa2a9c69d1086 0x1b7c14c83c11d36 0x114434f88230d82))) (q (q (w 0x15a6159808f037e 0x29222b6c5c51609 0x1b2c17b45878902 0x36ec2ad42f78c42) (w 0x15b6214856c8b13 0x164e34e88bf1af1 0x207a2f4c0130cc9 0x17c1a3460f856a)) (q (w 0x177413582110682 0x189610e887c8c43 0x18c635880a50015 0xd0c18280f50755) (w 0x260c10243ab860a 0xd0a31ac26918be 0x1c5c1a3464b86ea 0x5040c485411a6a)))) (q (q (q (w 0xda61b483428cdf 0x19a33cc0131c65 0x19e331807b011e 0x812216c4410859) (w 0x323c102468199b6 0x25643168653048e 0x17de14185f90bee 0x17e61c2837d0409)) (q (w 0x1f1a346cc631605 0x1daa34bc7850236 0x18b432946ad9746 0x24dc28586e48d97) (w 0x11e43b982c50f7e 0x172c07282d7194a 0x174c0ec87e3040a 0xd2c51d862f162a))) (q (q (w 0x39410242d78726 0x2c5431782d712b2 0x812072ca3b03b2 0x98a0ecc6ed0b2e) (w 0x156c4b542d78316 0x7642ff8283147a 0x39464685d50b82 0x18b42f98b2481cb)) (q (w 0x396072849512b2 0x7662d9843f14a1 0x2362072c0e50fe1 0x318c3274393822e) (w 0x142e30684e8887f 0x17ce1ba82110e09 0x10b2327c2b31515 0x37bc57e8ae500c2)))))) (q (q (q (q (q (w 0xd943f140618cc6 0x68466a857486cb 0x1b6a0d0c6630b46 0x10b432f46eb86da) (w 0xf0418d887a8deb 0x17542ff42818502 0x66456846f98932 0x6fa0ccc1110046)) (q (w 0x174c3004717907e 0x179c2a845d38b1a 0x1b7c38e86430782 0x179e34e88231086) (w 0xeda38dc9430409 0x43a117c279045e 0x80c171427989b6 0x9c1fc44db8402))) (q (q (w 0x14b6009852c87f3 0x1ca647e8af90839 0xacc443808f175d 0x1cce07e84b88e57) (w 0x60615281810545 0xe4a39fc26b1785 0x2be447e43938566 0x103426089d88e83)) (q (w 0x17b42a780bf047a 0xa4418888910d8a 0x1b0c45a8689091e 0xad414c88510e86) (w 0xa46247854e847b 0xa0c1448a3d0d19 0x103624085508623 0xa42362c2031605)))) (q (q (q (w 0x11ba3a9c48f19ba 0x27cc32d4761894e 0x1dbe6478c3c8ed7 0xa9c2bb840f07f1) (w 0x175c2c682150ba6 0xaac2be884687f3 0x2c52207c5ff0bf6 0x170432f8c3d1032)) (q (w 0x156c2c686ed0402 0x1e0e319865a8aef 0xf123cdc5c1191d 0x31523cfc2db19fe) (w 0x1e8632e861b1706 0x22e23d4c3010c56 0x133439946838d06 0x1ebe13583a28e67))) (q (q (w 0x1ada3dfc379121d 0x8341e0804b069e 0xf1c12384028faf 0x14442a847d98792) (w 0xaa44c182288fbb 0xf342568ab68453 0x1d9438680e909c6 0xf361ef85510e3a)) (q (w 0x6921aec35d1c25 0x209c1de44ad8ab2 0xaa402c805e8fdf 0x146c3d8405f867a) (w 0xd4c3ea47fd89ce 0x172c49447ff8fc2 0xacc14a480383fe 0x190430484e4901b))))) (q (q (q (q (w 0x2c7c34e884311be 0x1826289811711b6 0x364a407c2cb17a1 0x198c66382c104ba) (w 0x205e56980e49027 0x352240ec5c114e9 0x254a40fc42b04da 0xefa412c451072e)) (q (w 0x20941ca839d04f6 0xe5c4be4395811e 0x45c1a887750736 0xe561598394904f) (w 0x20de6f3824b0dd9 0x79468789430fb1 0xffa0f2c183074e 0x20e63bb87b10a36))) (q (q (w 0x196c41fc01117b1 0x211e1a88c269083 0x1774152823f10f9 0x285c3f8485384d6) (w 0x21760c183a690b7 0xb2c162876b0409 0x219e039826b0b82 0x14c42de8b370521)) (q (w 0x1ddc438c97f0ed6 0x201c15582cd1866 0x17741d180d71a2a 0x64c29e40d784d6) (w 0x8ec32d83b709b2 0x17b42f785bd04fe 0x16641488721125e 0xc6c247838f0a62)))) (q (q (q (w 0x8fc02f83468477 0x2bf432e82eb17b2 0xe7c1df834b0476 0x35c3f3848f1862) (w 0x9ac5e983a31772 0x345443388070556 0x17e05d80730bba 0x6a40b281990f61)) (q (w 0xfc42e81ed118e 0x5c4039838f1002 0x12046ae403f8a62 0x674568814d199a) (w 0x5ac0f381110f62 0x201c0b88bd302de 0x2a5c2988d2710ce 0xc8401f83d709a6))) (q (q (w 0x25fc2cc8bb918c6 0x1ddc16482c3040a 0xe8c2ee8d1500be 0x1dd20b7c07304d6) (w 0x4443d888f90526 0x5a4484814d040e 0x314066803510fa 0xfc1eb84d302de)) (q (w 0x27cc19087cd0b32 0x814693897f18c6 0x17c3bb82c90586 0x2ee41d18bd302e2) (w 0x1f9c13585dd1a2a 0x345201ac07301ae 0xfe03985dd0556 0x17741358c530c41)))))))) (q (q (q (q (q (q (w 0x214c5dc80591606 0x17e039826b0402 0x1f34693806118d5 0x1ec463988470ab6) (w 0x16400580a70156 0xfc01a878b00f6 0xe8c5dc85dd1a2a 0x1cc135805f17a6)) (q (w 0x87c2ad8c5a818b 0x2b7a066c5dd1a4e 0x1f341a883310d9a 0x31443e8207019a) (w 0x9ac02f83a305da 0xfc01a878b00e6 0x134c3298c6880bf 0x301c400859f1726))) (q (q (w 0x68c40389090442 0xb343bb82c703ea 0x25fc0d189f318c6 0x16f41678c81074e) (w 0x34541d18c330ed6 0x632062c26b0bba 0x3141548059188e 0x30cc640897f0346)) (q (w 0xe9c1d18d1517a6 0xd401f805f0fce 0xd603985dd04d6 0xd1a01fc0fb1d25) (w 0x45c3e68d2706da 0x12ac187405f8766 0x31642080110b82 0x23341e283c703e6)))) (q (q (q (w 0x2c011805f0f16 0x95403d80350f82 0x1e2a066c07304de 0x20d402f87d903e6) (w 0x33400386f705fe 0xfc57283a704aa 0x1cc03d80350f82 0x443e6405f8f62)) (q (w 0x2b043c583b3022e 0x1f041d38ae504aa 0x112066c073006a 0x1a341b8836d19de) (w 0x20fc32e40d780e6 0x8c06b83c70346 0x33407d83a1118e 0x1f041c787b100be))) (q (q (w 0x17e039807b006a 0xbfc6698753100d 0x214445a8743018a 0xe9c12a82970d86) (w 0xf1c0f581c70eee 0x1ec01a87c1078a 0x321c40340cd80e6 0x202c61e8c6f0b7a)) (q (w 0x2b941028381049e 0x71c1e187770f16 0x53603981eb03d2 0x1f641d381cf01ad) (w 0x17c066831f029a 0x33fc403405f80e6 0x1ddc57282b5040a 0xd43e08d7d038e))))) (q (q (q (q (w 0x1cc15583c50792 0x1e2c1b68190829b 0x5be1a588cd040a 0x2b9457e81a3007d) (w 0xc7c0a687b102de 0x17c15583c9078a 0x17e039807b05da 0x16ac40280f1157d)) (q (w 0xe043e68c3d041a 0xd43e0820506da 0x253a0a6c07304ca 0x1f344058b8d0c0e) (w 0xa6c0a68cf506f6 0x1a7434f88430d82 0x1f0440483c3037e 0xe940b88255006a))) (q (q (w 0x994466878b0696 0x11420a6c0730746 0x1f040a683c90556 0x5c412a807b006a) (w 0x64603983a3074a 0x2ec123879b05c9 0x71c4a683c90fb2 0xe9401a81910f62)) (q (w 0x2ee03983a304ca 0xaac0e384510f61 0x5c405d83c5078e 0x1f041d183a504aa) (w 0x2ee039807b006a 0x2bc1d38187007d 0xaac06380cd106a 0x1cc01a83c5078e)))) (q (q (q (w 0x31e05d805f004a 0x33612083390449 0x2ec02f8025018e 0x94066405f806a) (w 0x31e72480728177 0x83428d89fd1009 0x3363e6872513ce 0xd43e087b10172)) (q (w 0x61e02f87e700f6 0x46c55f85410ff5 0x2afa0c8c7cd0f16 0x201419981910026) (w 0x1c9436f820d0d9a 0xacc3e6807b0782 0x61c3e0805f0fce 0x91c1278c6f100e))) (q (q (w 0x3dc01a80fb018e 0xc3c003800901fe 0x31e176834b063e 0x2c58280a90de9) (w 0x81416b82650b8e 0x1cc0638305063e 0x6462bf8a8a81f7 0x1fc46308485100a)) (q (w 0x25c05480270eee 0x1f0402f87e70566 0x1d342f64199806a 0x2c1421d84850b7a) (w 0x9bc048805d0eee 0xacc0cc800b11a2 0x1f9c03d80350f82 0x176405807300be)))))) (q (q (q (q (w 0x1740cccc6f100d 0x3ec1ba8247049e 0xc1401a80bb0696 0x176063833b00e6) (w 0x83c12d82771939 0x13c33886b30d76 0x208c42881bf052e 0x1b7c3a681150226)) (q (w 0x221c392843b124e 0x202c63788070566 0x8b41ba8247049e 0x2a5a05dc32b0696) (w 0x10b422f800b01ce 0x16401f86470c92 0xe9c32f865b160a 0x8141c682650b8e))) (q (q (w 0x1f041c7878b0176 0x17c3f3807b006a 0xcec0398305063e 0x39e02e87b1018e) (w 0x201c0b8827b110d 0x8141328579074e 0x1ec4073837706e6 0xd2c18f80c700ba)) (q (w 0x1ec01a87c100e6 0x48a02ec05f0fce 0x1cc18283a700b2 0x9bc09140c780ba) (w 0x1cc02e80c7060a 0x22c41968912818f 0x3363e682b3019a 0x1dda073cbd300e5)))) (q (q (w 0xe9a07dc1ed1122 0x5ac28480fb007e 0x10e43c5872702ca 0x17403d8073108e) (w 0xc3c19087b10f9a 0xacc00d8023018e 0xd43e0805f0fce 0x48e1a88b8c81f7)) (w 0x5940b4841f1345 0x16407d800a83db 0x2f643de8807074e 0x2cc0c700e6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2139948428184489377798),(7,1188999232510689289),(8,12953509935),(9,14966702233),(10,827042477460455760500823244872),(11,15238852620565615075359),(12,31131869222130632009891854),(24,106115154296879),(25,601708682786989298892510929030),(26,1982639),(29,133605495595214),(31,806231205188165775),(32,4888595568657767060404891605606545),(33,72846562074686396581355654),(34,6899906536868590977174),(37,91284893901607603404111910),(38,16376537261),(40,122607827943471),(42,9187573055373639557289),(44,8929030369477815058575),(45,1121530461996646552),(46,133053323567247),(47,16241926287),(48,1004415979152089261),(49,8781650092566125043851),(50,136903694672053),(51,552177781629452632989154664463),(52,16712098018),(53,133603213631627),(54,4219216619733198953004432920502408),(55,963870386419859479),(56,9150666050929243381894),(57,1982650),(59,4462635250374181661539173586337936),(60,130302598029450),(67,9150269674231536681016),(70,4665414777546453007189362027659311),(73,96768768483467),(74,999913480378261643),(76,73448995856160250357997706),(81,133605092925618),(89,8486430102296889712670),(90,927837191354318991),(91,1094492921246490777),(93,30742109501952718211620166327156809742),(94,9003105606937009897652),(98,599221316289652070098230444079),(99,133053189349519),(101,66498631615052520713519249),(102,285871585679749208038388438577564537315342),(104,109413756493959),(106,26599578120813523929128985),(107,1089977225112273046),(108,136355616964808),(109,1121529912375287977),(111,11807033199947460124720),(114,1121528812863488078),(115,16241737875),(116,1022572930636008767783925579855),(117,26296534905579585715617823),(118,8965959894120512241802),(120,1040455773703315625),(128,1094498968627798194),(129,1085463728873529489),(130,55616380669045303061651592),(131,16174948552),(132,842270997457633426),(143,14965915678),(145,2398324455051618361358),(147,716158662683549838),(150,6457081089160232771719),(153,869293695874433184),(156,8929287105445987958922),(157,106114617385105),(165,963870386017198219),(166,73147133363161315359842318),(168,41210936217151952041760599673294675998),(172,614066017368594650819365044254),(173,8191322730068368826510),(174,1085498366040293549),(176,13758734493),(177,129754922934453),(179,569517102317950776764696772622),(183,58337496902455624496046094),(185,1288061931906916366),(187,106115154485408),(190,132505044123793),(191,1094498968627724434),(192,71939572589096243238879400),(194,1121498024121827481),(195,329428227106147568931223168178650268237874),(199,596759038619039029267589882026),(200,36574175471417937340334128),(204,15570698352),(206,86871888846983),(207,61146921975063847792725458119500890152),(208,5030631862748276263157399928823974),(210,1017936125158047882),(214,508963938403475473),(215,136355684122803),(216,1288055334031769617),(217,73451025209694036388372614),(219,102816283877515),(235,8781690634856765464745),(236,1071986468854571214),(242,106115422740637),(246,66800678634040638034854036),(251,73450729886136376067539078),(252,2398346971951317467174),(253,1121528813870227632),(254,222104838832168),(260,34759827421229969580310534),(275,1117019166324744326),(276,71939572589095693147291782),(279,2250764014361543761948),(281,418880400514416668),(282,134155251425436),(283,14967037982),(284,842273747176341672),(286,4169198373680055459854),(299,1085468127255675049),(303,8892118868581690892434),(305,842273746907775115),(316,995394484165582994),(318,13872496536164938293303),(320,792314571175425741298407374861),(323,842273747444818089),(325,134700644655253),(329,136343804387383),(335,71334814648494383852560559),(336,100067437764751),(342,972895730905047175),(343,12322785372643577421855),(347,8855364976075640004646),(348,8486322008206566809616),(349,1441187618577784849),(362,130881457249631660283256854),(366,532369834232725851381318254736),(367,508963938403745840),(368,132505916833992),(371,1080969475564880016),(372,1974448),(375,1121531013564604623),(379,35365286459710967164330002),(392,9187320823554715820205),(393,9187573050975391776947),(398,9150512881256066572303),(418,8486466157489234174016),(428,13023667059206975119382),(429,106114617417873),(430,1000352268206489895803994480665),(431,133605830647955),(433,1094477525533655194),(434,9150512907648506642489),(436,824258249557745814),(457,34154552728566677006180377),(458,4169319980767008645151),(463,508950742720512048),(469,842274297670353043),(473,1771099123350428106766),(475,2250764014361208225820),(477,4169360520860639100975),(485,869290946692645017),(486,34458186284660716980527127),(487,1089973926376145064),(493,47834058006550),(494,8855473062466562695215),(496,1094477525533565062),(497,510089328794368782055906934831),(498,1085481323139948679),(505,968391031765778567),(508,596756922740528242234702028969),(510,569517707961641409315949715604),(511,1771099123350428106769),(513,98967926169768),(517,824254950418882710),(518,193521630511183),(519,596759038729620380978912960568),(522,963857191877664907),(525,74962330121229603585056975),(526,9187577548526832779416),(528,1040455773166362759),(534,121509860958346),(535,279801047644856420970621222932),(536,128105185681579),(537,4868288394207741119363356211920943),(538,133057014005819),(540,15975173128199684218894),(541,130872972157190267312922638),(543,9187577545776241746090),(545,130857051988138),(548,435806883542358030672054009992),(549,569519521387291332208130965651),(550,75264598429064819509657769),(551,4868169539872460803255099275468830),(552,1771099123350428139534),(554,100948405351157325292437574),(557,842272097640358027),(564,589329282504856493531709431974),(565,708174244735740890134583304239),(567,936862535504150670),(568,8560117999400060117022),(575,8855473044873370263623),(580,1080969473349263407),(585,8855148803289835233310),(587,1072128615400135867292757213198),(592,1085494518957400233),(593,131955422773392),(594,1117005967486820430),(595,131955691233424),(597,1080963428250927248),(598,8966158073946136985738),(600,614076596982460083579682824349),(602,999917329071677587),(606,16106790991),(610,12987624852554333225052),(618,36271648864101102483046444),(621,1080969475833340078),(630,8781627578416547618958),(631,86448526675474818955157523),(636,36574175471422335386771481),(645,12618090908207934758934),(646,547232367410423296172934414472),(653,117659958239255),(662,8228225255655572308142),(665,238046347968526),(667,113259361722383),(669,10589421956753596620825),(675,11142914397690499817510),(676,422000318004268870413859115859993249964059),(681,1292654047455281208),(689,999912930488230030),(691,132505044361386),(692,279798327561771295254635577370),(693,12953510062),(694,133054800175274),(695,4464621031976145190991),(699,133057082056873),(704,594269252609454745176567570470),(705,8523395675534191108231),(706,14899749047),(707,508955141706661902),(708,1090003616209961129),(709,8965959893569615552647),(713,10588822942266880737311),(721,74962256325246109491724454),(735,1042418959786412277015595376678),(742,8855504605810728960144),(745,1085494517749383337),(755,10588976095992507539512),(756,15973335193),(760,1089989321216409735),(761,9187482952041386860713),(763,75264524574546626499453099),(764,136901614207129),(769,74962293209714411527602344),(772,299616249334361647757605945369),(775,11142342353119804121105),(778,136905506840755),(786,842273747377438855),(787,1121529911972421813),(792,7637740269920173834383),(794,71937986160098153797369995),(796,1020120928945452853645913292880),(797,15200662114419358572592),(798,869295895233290408),(805,1121496924475957398),(806,828762948898070675),(807,4169432579004432842799),(812,136905507045596),(819,102814471766150),(820,8486502190685306863755),(821,8855473083357954695207),(822,213308745809960),(823,532370740964006568498822340743),(825,224851335921670),(826,224853617901608),(827,529900602323420399103912361998),(828,616564265489868769148269953198),(829,28790456400),(830,3547439),(831,132505983885485),(832,1085466477988216974),(833,145691532394525),(834,13577348635934461386769),(835,3481873),(836,3514641),(837,13208765039629923311714),(838,1089973926577488042),(839,3547417),(840,1292558934397468686),(841,34456525915544701768908806),(842,166583595663439),(843,7084369463005371957271),(844,36574286196931021798645777),(845,118209782145162),(848,3514655),(849,3547423),(850,8929224049000266719367),(851,1004405532986228875),(852,4169360520859430936598),(853,1035937327380496551),(854,1116998272919207993),(855,121508115734677),(856,932341341542989959),(858,490943492311810092),(859,164380478373928),(860,8228072111824878878862),(862,828762948495417479),(864,3481903),(866,1089973926376087722),(867,213310893555784),(868,79167991570447),(869,1121523865061335224),(870,3383607),(871,16624574910307145563291670),(874,3547447),(875,8191286716664982528139),(876,1071980969685639307),(877,106115221545129),(878,1094498968694833299),(883,3547457),(884,3187015),(885,106115154436265),(886,16175136976),(887,222656742391880),(888,130857722667147),(889,23878351220449002249248790),(890,129756198166666),(891,12550594707),(892,1085497266461343889),(893,16107814993),(894,3187019),(896,1040432681274704047),(897,2941263),(898,8228076619823022727334),(899,3514703),(901,842269348726972551),(902,3383639),(903,23019094104),(905,1544765462205054998),(907,2398328957551734112270),(908,911160443089511307411196608584),(909,842274846687953050),(913,508966138500841551),(914,4169256925423617753102),(916,75264635376614856235516088),(917,34155069282441685553725471),(919,1661885444017373222),(920,102816283877533),(921,121510397894811),(924,71633319433196003417063471),(925,8191196629278802469009),(926,9664602193),(927,133603213615279),(928,1121529911569744025),(930,8191142586083274047633),(931,36574175493948579860906031),(932,130304208887976),(933,133603213631642),(935,222109201236019),(936,35365286590329650881658929),(937,1657518184502525969),(939,544999332760977464),(940,69520134534379144305860742),(943,4464634531228745654297),(944,72543408422209337580191886),(945,569514986882342018429739950214),(946,3383631),(951,136355684122809),(954,2066283055127776673814),(961,15839436981),(964,1589797059895312398),(969,1094477526070624424),(970,4827785482278861670450123669446678),(971,2398346975798534291481),(972,842273745968119942),(973,16174751925),(975,16174817449),(976,1099011914104004786),(977,1040450275608092807),(978,16174882992),(980,133605025603765),(983,12550815919),(987,1818670),(990,1999089),(991,1085473625216508057),(993,1080959577744744497),(997,6899906536868456636566),(1003,53175245374132232998047427954748022828),(1004,106114953076896),(1006,193519885615129),(1010,61151628041330302333636565511079837706),(1015,2398346976348290105366),(1019,14966972446),(1022,103371053603256341631787078),(1023,9150449853946866901047),(1024,14832705692),(1025,9150670558927454077101),(1030,11142342363015744405542),(1031,1085494515534741673),(1033,8228117154419162079405),(1035,1121528812058181710),(1036,14832836817),(1037,8781650092016033931406),(1038,72846562218775742375272504),(1039,124258706907275),(1040,3383655),(1041,3383583),(1042,19647221500737045271928846),(1043,2398342472199376723993),(1044,132504104575136),(1045,1364647868610920486),(1046,1117019161626460249),(1047,8486186887577791701081),(1048,2629935),(1049,1117024659184681049),(1050,6420237140058287759494),(1051,16174940329),(1052,64684246675873400306917418),(1053,999912930488475793),(1054,238048629948464),(1057,3449209),(1058,1445722007819452472),(1060,36574175493949131160223792),(1061,1094507215367856330),(1062,133606233923782),(1063,119311441690777),(1064,3383599),(1065,102816082632846),(1066,4464621029225822355481),(1067,544999332492476472),(1068,13872496542763753201752),(1069,1818702),(1070,102815747006621),(1071,74962293218737005958660296),(1072,3088743),(1073,1080990364070625361),(1074,1080950781651853342),(1076,3481959),(1077,824256599686439062),(1078,100617260703894),(1079,4464580488031405129753),(1080,56523960594576396146573329),(1083,116562259992721),(1084,63174011941252126548869255),(1087,11142297321521979711530),(1088,12550619179),(1090,133603213631658),(1091,1441214007528063023),(1093,102816283877523),(1094,133603213435027),(1096,193521630511121),(1098,14362288217),(1099,100616455241785),(1100,1094477525801844870),(1101,113812808974422),(1108,16375980203),(1109,999917324843294791),(1110,1121523864993988761),(1111,136905506832562),(1112,2398346971950243561486),(1114,3514721),(1116,224306613780509),(1117,3481935),(1119,3449143),(1122,102814874558598),(1123,86322065752122),(1125,120959232483488),(1126,106115288629401),(1129,1445681871819423758),(1130,4464634531777360658457),(1132,2398324453952576495638),(1133,3209985700644520189978),(1136,396360749754302486),(1137,3247018808627060531226),(1138,1099011914909589718),(1139,2066283061724846440470),(1141,1292563332980850710),(1143,1771099121151404851214),(1144,106114617548960),(1145,1040432131183337622),(1146,1117010367546597430),(1150,136905506881720),(1151,869297544769192109),(1152,12550815883),(1155,842260551895695494),(1156,102815008776326),(1157,1071959527463968934),(1159,132504104665263),(1160,133606502359210),(1164,71939277589827445923061902),(1165,136905507012824),(1167,1085494517078286505),(1168,2941271),(1170,13208413754460270542886),(1171,2398328957551734079502),(1172,74962293218737005958398120),(1174,1085498366644265136),(1175,3481969),(1177,8523395675534191083655),(1178,9150454355355390812312),(1179,1441187618644942865),(1180,7084382987553988771984),(1181,126447528566823),(1182,126456051392551),(1183,12549775403),(1185,102816753819802),(1189,1693488165703065656),(1190,842260551895736336),(1192,455616342022563348727372857480),(1193,2398346971951317467150),(1194,71939277558301695017074823),(1196,132505379938511),(1197,13872496542762075086873),(1198,108202661326189092844003375),(1199,1933429),(1200,130857051578507),(1202,130857051480203),(1203,11806461178466844139537),(1205,16175087786),(1207,15839363228),(1208,1802357),(1210,16376537308),(1211,7084261359569871495198),(1212,1117027414004408500),(1213,34154552728568326877552662),(1214,2398346976349900914710),(1215,14765433011),(1217,1071952929991499918),(1218,958573),(1219,8892330556458223648903),(1223,1117027414004564148),(1224,1612416766616289350),(1226,1657454966879428688),(1228,3023191),(1230,8191327264457946112150),(1231,3449191),(1234,8191349782456284356758),(1235,968389382498336903),(1236,1116998273120706712),(1237,67103537422388229521866887),(1239,31435871654542306642878486),(1240,9187577558973267247304),(1242,8486326530506415587462),(1243,18438295717155610424459286),(1245,9150454355355659141272),(1248,1094477526070509718),(1249,1094477526070542490),(1251,15839469781),(1252,16175128798),(1253,193520221216793),(1254,1121530462063894697),(1255,136905573990569),(1256,999917328870744214),(1257,6715398548333900587023),(1259,3247018815222519644182),(1262,414379546310295574),(1263,1288077324264357913),(1264,1094498968359362743),(1266,134156727935186),(1267,2066283061724846407694),(1271,396364601333694486),(1272,106115221397657),(1273,134702725243050),(1275,396360749754302478),(1280,130857052004557),(1282,1657386792527921231),(1284,193522167308361),(1286,130307363135666),(1287,100616656593031),(1291,1818831),(1292,1094477525802115206),(1294,67103352702715123545047175),(1296,1950088878576943126),(1301,8486331036855090659496),(1302,15906537672),(1303,1288077325875011610),(1304,13208413754460270772294),(1306,9187550532427432263849),(1307,8781690634856899731625),(1310,16712098028),(1311,75264635363083714307678358),(1314,544999333566283856),(1315,1974494),(1317,11437373169657520209951),(1318,9150670557827942711496),(1319,8966090515553747280019),(1320,1071986468854546636),(1321,4464580488581832212536),(1322,12322934004626561294410),(1323,23624032344),(1324,1121528814205984976),(1325,999887088878010507),(1329,11806425149669825175577),(1330,101167352135815),(1332,100615985488010),(1335,1099011914909532372),(1336,195164521971718),(1337,36574175471422335386845231),(1338,596759038729620380977033912376),(1339,1094475876803010707),(1342,12952477745),(1343,1540278906819895321),(1344,1071959527463968938),(1345,1085498367248285900),(1347,999886538719502471),(1349,4169432579004432842800),(1353,1071986468854669517),(1355,14832697501),(1358,1085494518957662409),(1366,133606502359242),(1367,133605831139541),(1370,133605830877365),(1375,1892574),(1376,106114416091289),(1377,16712040629),(1379,1071983720075436198),(1380,1974492),(1383,1085489570417098953),(1384,414375148263784470),(1385,16175014092),(1386,133605830910133),(1392,8781713152855103619244),(1393,12618036865563303231567),(1394,12550774938),(1395,1094477526137757862),(1397,71939646596776408078729384),(1401,132505379938449),(1403,71939646596776410427867342),(1404,136903761952921),(1406,1802413),(1407,16711909557),(1409,1089973926376145066),(1410,133056746307754),(1412,842273746773524627),(1413,1612416766616059942),(1417,1121523315305275561),(1420,14765629613),(1421,12550815917),(1424,999917328870719511),(1427,1999053),(1429,8781713152856848720072),(1430,1121528264047395029),(1433,15503966415),(1436,508966137695436848),(1438,1017935575536754827),(1442,98967926202513),(1444,1288077325875011598),(1445,106115221397649),(1449,106113610752145),(1450,594283158540468290710104785064),(1453,1094477525197996179),(1458,508966138500808783),(1459,193522167373904),(1460,8781695141206782566535),(1461,133055471313042),(1462,15973671119),(1465,74962256325246109492125894),(1467,1121523315305160857),(1468,133605831155925),(1469,130306356682952),(1472,508963938403483665),(1473,134156727574675),(1475,8966180596340978229422),(1476,136903694680245),(1477,136904768422069),(1478,2066283061724846432270),(1479,16309256373),(1480,16309387445),(1481,508966137426739217),(1483,9150679567226287751366),(1484,8191327264457341853834),(1487,2140056523923073073162),(1488,1071986467243679883),(1489,1116992773347090489),(1491,102816284008602),(1493,8781618566815152193671),(1496,1842004685268148230),(1499,8781442908838773792903),(1500,12550791322),(1501,1085463729074946190),(1503,8781695141208057569449),(1505,133603213615274),(1507,106115020095641),(1513,12550750355),(1514,8781618567368733237383),(1516,1103514961828012178),(1518,4827785482278861670450123736801302),(1520,1117025214175502509),(1521,1950085030084952078),(1524,98416425255046),(1525,8966135548799832473746),(1529,118208171532426),(1530,71939609680754869359984774),(1533,589329282504820461436558229638),(1535,1040455773166624934),(1536,1612398074918617126),(1539,16376299676),(1540,34154552728566677006131222),(1541,28991750224),(1543,132504104665261),(1545,1445686270402904102),(1546,1071983720074961031),(1547,828762947891486858),(1548,87421443301514),(1550,927828394320977935),(1551,12322888959833724805134),(1553,12617969311018801094687),(1562,102815747006603),(1563,1071959527463968941),(1566,136355684122804),(1567,824256600088977543),(1569,1085464278964977830),(1570,8191196629278802469006),(1572,69823103782471361639809159),(1573,73451025232216983602512006),(1574,1094505566838505638),(1576,1094505566905884838),(1577,1071958427885191337),(1578,121510397894802),(1580,130857051840685),(1582,15168037037),(1584,127558852591782),(1585,102816753819818),(1586,131955220938833),(1588,16644243545),(1590,4464621029224211488785),(1591,16175136944),(1592,601708380518645410685210747014),(1593,1017926778034184330),(1594,87420973490319),(1597,999901932352168075),(1598,16376422571),(1602,1071959528067948713),(1604,549710667370013839713662861458),(1605,8781690634856295686279),(1607,15839207605),(1608,1004399485672153223),(1612,193521630543951),(1613,13577348635934797389872),(1618,1121528814205984944),(1620,136902151110825),(1622,238056146214968),(1623,133606166700233),(1624,255041945181199821217651351566),(1625,16712098023),(1627,102816283771014),(1629,136353804386393),(1630,117657945710681),(1632,134704335896755),(1634,1914087023150120998),(1635,106115221545133),(1636,1071953480082833547),(1638,1818799),(1639,586850075887736166076705276042),(1641,132504104632497),(1642,1071984816164249742),(1644,102816485204115),(1647,1802445),(1648,1080977172481056822),(1650,7600878300365559554063),(1653,119311374590104),(1654,106115020071065),(1658,106115154485424),(1660,106115288719532),(1661,1121496924677357718),(1662,828762948898119827),(1664,114912791191690),(1666,136905507012792),(1667,9187573055373639614631),(1668,1094475325906346131),(1670,1094498966211584147),(1671,106115221414045),(1675,711654513434615946),(1676,6715326496793754263686),(1678,968375087236792473),(1679,8892402627797902033067),(1680,16175038637),(1682,130304678707373),(1683,842273747646120104),(1684,914333540103209116),(1685,13872496542763753201720),(1686,12550799535),(1688,7121285486199533084817),(1690,1094477526137757831),(1691,6899911046515666509959),(1695,136904030462136),(1696,101167351849095),(1697,136903225057464),(1698,7674777890850203615367),(1700,124258371362986),(1702,1040432681274720431),(1703,8523238036351483216022),(1707,136901614297260),(1709,102816082665619),(1710,14967038030),(1711,8486430115490425069607),(1712,132507124990128),(1713,1616818657659502606),(1714,85765866643483),(1715,1288115259294605326),(1716,9187577554573475643545),(1717,16712081601),(1719,9150620988537844391975),(1722,12322780866295170981919),(1724,11437373169657520111647),(1728,1441214007528095791),(1730,6899911046515666370695),(1731,134702725259445),(1732,2914801762269296582678),(1733,2398328957001978265617),(1734,8855301948225745174700),(1738,1099011913835569335),(1739,227051231723542),(1741,8781582524825738797191),(1742,614090803816416128956676489358),(1744,1103515515275239590),(1746,1751930493697449994),(1748,130855776919722),(1750,1035927981732978822),(1751,1071953480082833423),(1752,16175055023),(1754,963885233048445062),(1756,1085473625216540847),(1767,1657386792527462417),(1768,16712098012),(1769,14765465781),(1770,4464621029225755246617),(1771,16712097965),(1776,1823983689688825871),(1778,132506990543024),(1779,16174940336),(1783,130855441146029),(1786,132503232192657),(1788,176479199952913),(1790,136905506619549),(1792,133606166421685),(1794,134706483265704),(1795,8892402629994106716329),(1797,1441218405574606903),(1800,102816216883354),(1802,8781582520977380917383),(1803,1771099121151404851217),(1805,119311374639259),(1812,1116971878398484496),(1814,16643727447),(1820,1288072927291629590),(1822,8781474434036165386382),(1824,136903694655641),(1826,824256599887650966),(1831,1004416528907870364),(1832,136902620913821),(1836,1121529912375017644),(1837,202867479380047),(1839,1071980970356891848),(1841,207996898847095434571656912911),(1850,508950192964698159),(1852,4169450600000951689263),(1858,9150404794861318774800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30e0b580c302d1 0x201c4058353030d 0x15b40618ad315f2 0x3dc07980af0172) (w 0x164003800901fe 0xd43d881230f16 0xbb402f87e700f6 0x16606387cd00ba)) (q (w 0x1fec3c5811b12f5 0x201c00d86a502ca 0x24240e381d3039e 0x2f641d383210f7a) (w 0x1cc02c80e7061e 0x17c3f380350f82 0x31c3e6805d05da 0x17b421e828080b3))) (q (q (w 0x1b7c3a180bf0576 0x121436188510d12 0x12243f88953052e 0x25c05488070eee) (w 0x1f045ec800b0f7a 0x17c3f3807b006a 0x9bc12a80c70f9a 0x8f2057c07300b2)) (q (w 0x1cec3bb8abf1276 0x221c3c5834d0026 0xa5c42886df14c6 0x1f9c03d87c10566) (w 0x2bc12a80c70f9a 0xd402f807300b2 0x30f417781d8817f 0x17042bb88370f7a)))) (q (q (q (w 0x81405f88070ba2 0x16413280af05fe 0x66c2a640af80e6 0x33421c84510e4e) (w 0x32441b88070566 0x142408281650f3a 0x20d405c80c3007a 0x3fc07b80f3040a)) (q (w 0xd43e0800705fe 0x994137825500ba 0x48c3c5807300b2 0x31c3e680af0f62) (w 0x1ec02f87e705da 0x149414988868173 0xecc428851b0dbe 0x201c0b582b3052e))) (q (q (w 0xc843de80230036 0x2e41878bd90016 0x2bc3d881230f16 0x1f3402c825504de) (w 0x1cc176805d018e 0x1f9c03d80350f82 0x954228405980be 0x1761d283a302e2)) (q (w 0x1ec402c807b00e6 0x1f0402f87e70566 0x256405a40af806a 0xaac02e40b995e6) (w 0x1ef426c80b91bce 0xd43e080730cbe 0x17043d8805900f6 0x172057c0af100e))))) (q (q (q (q (w 0x149c60340b98566 0x5940b6880b0516 0x2c00d834b06a6 0x17c3f38c191116) (w 0x60c0e38059036e 0x3a00dc073015e 0x153c2a884050d06 0x22d414c84590182)) (q (w 0x1b9442887650d0e 0x3e24186df0dc6 0x6c05fc33f0f99 0x53c00783c10696) (w 0x1e7405487f1004a 0x1ddc15883a50306 0x3064445800b012e 0x1ec01a87c1036e))) (q (q (w 0x2bc02f87e700b2 0xd4405f401b80e6 0x214436f83c10696 0x95401282b1052e) (w 0xe8c484894d039e 0x6c3c5807b074a 0x17c3f38059015e 0x6e01a87c100e6)) (q (w 0x16f42e085ed100d 0x16622b8425160a 0xacc403858912d5 0x4c0ef405f8556) (w 0x9bc61a40979832 0x120c21d8c0a815f 0xa32040c2b10102 0x283c17382050b8e)))) (q (q (q (w 0x1fc42b68075148e 0x1f9c04b81830102 0x1f0460c81dd03d2 0x2bc0058a870eee) (w 0xd4009801b188a 0x1d603983a305f2 0x285c2be8207056d 0xddc3288347148e)) (q (w 0xd2c00789368103 0x17c433787f10a6e 0x204405850f0ff6 0x1e740a780750a12) (w 0x1f9c15880970306 0x1f0460c81dd03d2 0x2bc0058a870eee 0x4c039801b188a))) (q (q (w 0x21c4403400f806a 0x3c1878bd90f7a 0x7a43f382b10746 0x1ddc3e08c1903ba) (w 0x3114057800b150e 0xd400980730036 0x202c27f8894801f 0x18cc31780210976)) (q (w 0x86284832902d6 0x84145810b180d 0xa2c13c865c8043 0x84102803902d6) (w 0x37e440340218a12 0x17e43b789370b82 0xd43e082b10696 0x24ca03ac07304ca)))))) (q (q (q (q (q (w 0x154429b880508f2 0x214445a829710fe 0x22e2040c6df0dca 0x22d42a68551091a) (w 0x2afc40287d70d86 0xaec1a683b50cea 0xac404083c1077e 0x1d401040818eee)) (q (w 0x60c3ce838f0102 0x30640ee81e90fce 0x2c54387770f82 0x99412a8013188a) (w 0x2bc04b800f0742 0x8601a801b00e6 0xe840108e450f99 0x25c60c800f04ca))) (q (q (w 0x1cc057801b006a 0xd46938a2a801f 0x9940578a691a9e 0x85c484402180e6) (w 0x305a03ac3a5067e 0xe843cc8081842e 0x2bc534802100ea 0x204005402180e6)) (q (w 0x1cc057802117a6 0x4e42208afc80eb 0x2c1460b82230ab6 0x2c03a82050b8e) (w 0x841d18bd305f2 0x298a010c073015e 0xb9203ac3511826 0x2061e283c703d6)))) (q (q (q (w 0x1e8c1fb8b6b1641 0x8343fd88050a82 0x1f9c4bd80750236 0x80c3de88070102) (w 0xbb45ec89090402 0xe8c1d38bd31606 0x1e2c03980350f82 0x1d601087cd001e)) (q (w 0x14f4405844514b1 0x2f6426c87570e62 0x197c3de85310c3e 0xd4473a88070b82) (w 0x1f3401a87c100e6 0x1e2c28881b9023e 0x25e2a087fb001e 0x72405fc0c50749))) (q (q (w 0x1f9c1e283c703d6 0x1cc01a87c1012e 0x187c3ab40978042 0x181c306875e8183) (w 0x25e04b8abe8187 0x31e53188311019 0x136421683e51655 0x170432f87bd0b66)) (q (w 0x25ba064c0af0ba2 0x1fdc21481df0306 0x1bd403981b90036 0x151a066c073015e) (w 0x31c3f381eb0d2a 0x77432f87f10a62 0x3342d986630bb6 0x954007878b0036))))) (q (q (q (q (w 0xd43e0820d00ea 0x32440380210f9a 0x1d0c6e740cd80e6 0xb6414a877710a2) (w 0x1f9c1e280810556 0x201c06685bd018e 0x156c402820d0192 0x1e2c01a87c1012e)) (q (w 0x95401087cd001e 0x2bc005807504ca 0x1c3453f40c780e6 0x298c4bd86df0c1a) (w 0xb640e280be819b 0x1f9c1e28081078e 0xd43e08807019a 0x843e6800f0f16))) (q (q (w 0x1fec088807504ca 0x1cc05780c717e6 0x25c2ad40819012 0x2bc00580810192) (w 0x1e24448408180e6 0xb6c3bb8537100e 0x25e1e282d90556 0x20dc0d78d43020d)) (q (w 0x1f9c4bd88070b82 0x1fec288811b012e 0xbb43fb8541040a 0x1bdc1d281df19b2) (w 0x95413280810312 0x1f0401087cd00ea 0x1cc0dc801b006a 0x201a010c00f0f16)))) (q (q (q (w 0x93c1238c6f1cea 0x77c1328205023e 0x62437b8bd31286 0x47a03ac34b0372) (w 0x39d442d40819cea 0x841a587e70102 0x201c01a87c10372 0x114c6808dee812f)) (q (w 0x39452c8ca5040a 0x1dbc324855b0aee 0x17043de80c9191e 0x2c04b80af0ba2) (w 0xd43e087e700ea 0x8403980af0036 0x1fc408f8a1680eb 0x21c40540978372))) (q (q (w 0x187c19282050702 0x120c010834b001e 0x25c03a81eb0eee 0xad472d85ec810f) (w 0x197440385bd0a62 0x120c04387bd0cb6 0xd43e081eb0eee 0x127a043c09700ea)) (q (w 0x1e432e80d31002 0xc94255801d0b8a 0x1f64484879b191e 0x21c0ee81db0792) (w 0x2bc00d803504ca 0x1cc03a81e50042 0x35a03cc09708a6 0x2fe1d1868d0676))))))) (q (q (q (q (q (q (w 0x31e03a802100e6 0x15f42bf8aeb1009 0x16f42d5880b16ca 0xd9c1bd8c69100e) (w 0x1f64123879b191e 0x1e404386630792 0x1d404b80c704ca 0xd4039800f0042)) (q (w 0x8663489dc801f 0xdec32e81710a62 0x45c03ac3251286 0x21bc6ae87fa80f3) (w 0x20142bf820d0de6 0x1dbc40385ab01e2 0xe041238c6f1016 0x45c03c8205049e))) (q (q (w 0x3c3d880350f82 0x994466878b0696 0x15fc4d7407980e6 0x30c38987fc810f) (w 0x201444d841b0a26 0x1f0423b83d9010e 0x1f3408b801b006a 0x201c405800f0f62)) (q (w 0xbb40b740879012 0x21c3f8808f029a 0x1dbc2d685ab0b4e 0x93c1c0824718de) (w 0xd43e082050fb2 0x1e2c1a5800f0f62 0x33e43e68079119a 0x45c03a807304ca)))) (q (q (q (w 0x23343c58cf90f9a 0x1cc132800f0f62 0x197c3c1853c80eb 0x176c23985630b5a) (w 0x25fc29889ca80f3 0x5c436983a5116a 0x1fec06186090666 0x1fc410280791aba)) (q (w 0x23c5a582d9019e 0xd541ff83b30eee 0xd43e08809022e 0x95400787b10036) (w 0xf1c1e282ab04ca 0x334a03cc07300ea 0x1a14062880705fe 0x21440b88743074a))) (q (q (w 0x2afc14b8451100a 0x7cc009877700fa 0xd43e080790f16 0xaac12a800f0f62) (w 0x1cc03a83c7078a 0x45c3c540798f9a 0x1ddc41c83ff115a 0xd43e0824b05b2)) (q (w 0xaac12a800f0f62 0x202c3e68075078a 0x34fc603408780f2 0xb943178aff1696) (w 0x202c6b58087040a 0xf14132803500f2 0x1f04008807300ea 0x3143e04011806a))))) (q (q (q (q (w 0x445e983a3006a 0x4405f407580e6 0x2e24010407980e6 0x25fc603853109a6) (w 0x1f345818bd9022e 0x2d2c0f98d310f16 0x1e41e283c700ea 0xe8c1d38bd302e2)) (q (w 0x3c3d880730022 0x863de84da8023 0xe8c5e98b0317b2 0x2f64010830e80eb) (w 0x1e608b897a8043 0x1e2c0b581050469 0x197440382e700f2 0x1ec401a87c10f7a))) (q (q (w 0x21e00887e7001e 0x146c2b186a90fe1 0x25e44568af90026 0x1e43c5816b0a12) (w 0xd43e0880705ce 0x3c3d887cd0036 0x17da04bc0110fce 0x15dc61e81d91032)) (q (w 0x17442e0865f106e 0x92c1248087012e 0x1bdc17f80f30806 0x1d43e682ed0042) (w 0x8603980350022 0x2b0c4058353081d 0x1ddc3f88df50932 0x1cc02e807d011e)))) (q (q (q (w 0x3c3d880350f82 0x174415580110fce 0x2fe3de861f0b82 0x19e2061c1a30a19) (w 0x200429e85631aba 0x23c3f888770186 0x197c61e84d900ba 0x1ec400d87c10cb6)) (q (w 0x136c1d282ab001e 0xb8c124824b05ce 0x9943e68021017e 0x44039803500ea) (w 0x1b7c1978d96818b 0x7f41da83bf03f2 0x21c063cde105e2 0x1e740c68d1701ba))) (q (q (w 0x1ec401a87c11012 0xaac00887e7001e 0x5c4039826f04aa 0x14e443b80c2810f) (w 0x17404787f1010e 0x6c3e086570d5e 0xe94155800f0f62 0x92411682e709b6)) (q (w 0x99401a80bf05c6 0x32a043c01100e6 0x18b463440c3819e 0x1fec1eb801311c6) (w 0x11bc5ea8d4507b2 0x137406140c988e6 0x1fc2061c0c910ee 0x64c46380c30ad2)))))) (q (q (q (q (q (w 0xd43e08073071e 0x1f9c00787b10036 0x19740b887cd0022 0x37406380968187) (w 0x63468b828b00ba 0x21c32e80c30f3a 0x3142e285ad0b4e 0xb8c116824b0492)) (q (w 0x2fc40384db05ce 0x1f0401083a502e2 0x1f343f3800f0f62 0x9bc12a82ab1012) (w 0xd4008807504ca 0x1e6c6fa402180e6 0x9940108d8d1272 0x1cc01a801100ea))) (q (q (w 0x1c243a680588043 0x1f0404784810872 0x1f9c00787b1006a 0x14c21340598022) (w 0x35d423e872b0dfe 0x385c3bb4017802e 0x94c456803d0a36 0x2e2c1024053870a)) (q (w 0xbd46f081fd04e6 0x23bc19b834d069e 0x22b43fd851b1af2 0x3164102837d0f9a) (w 0x15c216405d8bb6 0x171c57e828d160a 0x17146b4407584ca 0x21e1be8ac30c5e)))) (q (q (q (w 0x156c02e80750409 0x1e2c04382b30aba 0x8463788070726 0x1f04106800f0f62) (w 0x1f3400887e7006a 0x257202ec0731012 0x1d6106808f1ac6 0x158c43b8af90d95)) (q (w 0x4c04bc5db08ea 0x23bc03e8777017f 0xcdc30580750fe2 0xe1445687fb0a36) (w 0xacc1c9878b00ba 0x1ec400d8c6f100e 0x8400887e7001e 0x1f3401a87c1041a))) (q (q (w 0x2cb41eb405d9012 0x10a420c881715f2 0x114c2ae847708ea 0xcd203ac0130bb6) (w 0x1cda061c11706a2 0xcdc30585610a66 0x4c28240c5841a 0x146c064c525018f)) (q (w 0x1fc404780c50222 0x15f4061878b00ea 0x3c3d8801b00ba 0x1f0410680110fce) (w 0x17640487cd006a 0x146c08b80c90f15 0x3c3d880350222 0x61404b40c38f9a))))) (q (q (q (q (w 0x1d43bb8c59010e 0x7043f8807d0bb6 0x1f0403980131c72 0x3c3d8801b006a) (w 0x1a842ae855b0022 0x1d6061805d0da6 0x25e403817d0fe1 0x1d43c583931c72)) (q (w 0x1a8406181b10eee 0x3c3d8805d0da6 0x83401080110fce 0x1763e680350f82) (w 0x1ddc71c8887012d 0x1ec401a87c11b16 0x1b7c00887e7001e 0xcd436986cd0d42))) (q (q (w 0xd43e0820d0042 0x1f3400887e706a6 0x1f4469893680eb 0x15fc0cc40978562) (w 0x1be452840c38afa 0x17442e08de70936 0x145421b8e62818b 0x1d1c3928a8b0a2e)) (q (w 0x31440382b314e6 0x8341a980970eee 0x17440580750186 0xd43e0855d0ab6) (w 0x443f3800f0f62 0xe7a02ec0210f9a 0x2bfc10240758566 0xd4c3c5880b16ee)))) (q (q (q (w 0x14c457e807506a2 0x443f380350f82 0x10240cf40758a12 0x17bc1a68353069e) (w 0x1b9c49783c11b02 0x1d42a787270e42 0x1f043f382b3100a 0x33203ac011006a)) (q (w 0x35743c587fb0a36 0x12043f884750026 0x6c01a87c108f2 0x17643e687e70f62) (w 0x44007805d100a 0x2fc40540979012 0xd4c3c587770fe2 0x298c03e808f0696))) (q (q (w 0x15f437384390782 0x1d42a882df0e4e 0x3c3d8801b012e 0x1f0400887e70566) (w 0x1763e6805d006a 0x8402e82e9100d 0x1d601082e880bb 0x202c61e83530e71)) (q (w 0x2fe2ed8e5e812f 0x25c05f85271659 0x804402855b100e 0x14c39b8b0a817f) (w 0x23c0168439012e 0x80405f87f107f6 0xacc02e83d90042 0x1f0410683930f16)))))))) (q (q (q (q (q (q (q (w 0x201c00787b1006a 0x1f3400887e700ea 0x20f439b4097900a 0x1741ec8353124a) (w 0xd43e0820d0566 0x443f38075100e 0x166c45640bf8f9a 0x39041e78097070a)) (q (w 0xe4c3c580730a4a 0x1ec401a87c1041a 0x1f9c03a8807001e 0x2fc40587cd0022) (w 0x14c1e740c5900a 0x104c1f580870456 0x1e2c02e802100e6 0x1fc405f880b0726))) (q (q (w 0x834062851b1b12 0x201c15987cd100a 0x1f0400887e700ea 0x8600787b1006a) (w 0x25c2cf8087079d 0x8341c9878b00e6 0x3c3d880350f82 0x443f38075100e)) (q (w 0x201405f880b0f9a 0x5c15740218042 0xacc1e086df0eca 0x146c2858a4a802f) (w 0x5c3f883f11136 0xf0436f86cd0e1a 0xf643e6800f0f62 0x1d440382b300ba)))) (q (q (q (w 0x1f0400887e71012 0x5e010855d006a 0x10e43848481055d 0xf6400787b1011e) (w 0x1d440382b300ba 0x443f380350f82 0x39045bb83ce80a7 0x27bc2b1873c810f)) (q (w 0x4c043850915f2 0x1fc41f8889b0a36 0xd4c3c5880b00a6 0x842ae801706a2) (w 0x1741ec8075100e 0x6c01a80730f9a 0x443f3800f0f62 0xf7c0478586802f))) (q (q (w 0x285c40288070fe2 0x14b43fd8abf148e 0x142429385250a52 0x3c3d880350f82) (w 0x10e43a685ee8043 0x14e159808f0902 0x291c50b88070fe2 0x1ec401a87c10026)) (q (w 0x15f400887e7001e 0x5c1bb80210ca2 0x17600989c88043 0x17203ac0350ab6) (w 0x261c216405d806a 0x4c11380d90cbe 0x5c010801b006a 0x9bc2e085d10b66))))) (q (q (q (q (w 0x174039807512d6 0x15fc029885a80bb 0x1ec40098abf100a 0x201c010880b001e) (w 0x1f0400887e700ba 0xc6c5cf4021806a 0x22c4493823104ea 0x632029c3b311de)) (q (w 0x11c1d383b70326 0x95411882750636 0x23bc458892700a6 0x3612023c38f0766) (w 0xe9c39582650696 0x64c2b48171009e 0x22042284053871e 0x14c3ce819d02ea))) (q (q (w 0x2e418280470222 0x1f92029c2b3011e 0x2c02986730dfe 0x10e43a687270e12) (w 0xc140238113022a 0x1f9c159808f0172 0x1cc01a87c10022 0x843c5800f0f62)) (q (w 0x9bc02c4053802e 0x1f9c159807300a6 0x14e01a87c10022 0x3184364846100d9) (w 0x91c05d824d049e 0x156c0228d4f0432 0x2c1436c8a170b8e 0x1f041c7826f0856)))) (q (q (q (w 0x1cc00b801b006a 0x3c3d880210f16 0x1662ed80110fce 0x2c241268c490015) (w 0x1760ff82191a9e 0x88c43c803701a5 0x2c5828a970346 0x171c57e8e4f0352)) (q (w 0x17402283a717a6 0x5c50b80590036 0x85c005403780e6 0xdd41a383ab00db) (w 0x316427c80451016 0x1f0401b855b100a 0x176c00887e7006a 0x35743fd851100b2))) (q (q (w 0x5c02987f1142e 0xde010878b00e6 0x192c1a3830500d9 0x33ec102404586ea) (w 0x1c6a022c0451a4e 0x6f402e8d4f02e2 0xd8427c85e7100a 0x11a022c0451016)) (q (w 0x9945e980370d92 0x1fec08c8511008a 0x5c00d8a171aba 0x1ec4010878b00e6) (w 0x443f382b3001e 0x1fc402c80350f82 0x65c4e5403780a6 0x1b940708003116a)))))) (q (q (q (q (q (w 0x144415983c1085e 0xac2d6846e808b 0x11e41d387990cbe 0x14444e585510a62) (w 0x37841ae800280b3 0x1b9c38684e5095e 0xd5c02c87270e3a 0xacc1c78171008a)) (q (w 0x22404185110222 0x122c2438208808b 0x22402288e113ae 0x11628881110106) (w 0x11405c8305008d 0x357408887fb082a 0x14c3f88a17006e 0xd43e088090566))) (q (q (w 0x1e2c03980170036 0x1f9c00787b10042 0x20dc102401b8022 0x1544298847915fa) (w 0x843c585111396 0x81201bc01b100e 0x11641b8de700c2 0x1cc00b8163006d)) (q (w 0x1c7400d88070b82 0x3c3d881c11046 0x1be40b18df4806f 0x1f404787770fe2) (w 0x1ec401a87c100e6 0x201c2e08017001e 0x1bc413140538036 0x2c023826f00be)))) (q (q (q (w 0xdc3fd8145027a 0x5c01a87c10222 0x1f9c00787b100e6 0x201c2e085d10022) (w 0x3292023c0530036 0x31a45828b130806 0x115c2a884250a12 0x1a7c41188bb0e3a)) (q (w 0x11e46ae80530042 0x58c02281d90ab6 0x1cc00b8a470a7e 0x6c40385c10ba2) (w 0x81405d8d4e80b3 0x1640df817115ca 0x58c02281d90ab6 0x1f041c78a470a7e))) (q (q (w 0x1e2c0398017006a 0x1f9c00787b10042 0x201c2e085d10022 0x4602380530036) (w 0x443fd8119006d 0x1ec4010878b00a6 0xf7c06a400f801e 0x5e183800e8023)) (q (w 0x1de200dc08f0f65 0x199a010c7b307fe 0x5c1a18a651202 0xd9c4098204806b) (w 0x724018403786da 0xd9c1d283a30fb2 0xdc3e08035002e 0x156c2da4031806a))))) (q (q (q (q (w 0xc8c1a08d4d053a 0x198c3158c8f19ea 0x2db401d40358cb6 0xd2c06040378cc6) (w 0xdbc01b8cbb0c7a 0x14c401a898f0c7a 0xd6375865b0cbe 0xb1c108836d0e09)) (q (w 0x11e17e800e808b 0x2ce2029c3670682 0x195c667405998ca 0x7d407a80ef0652) (w 0xbec67e864d0686 0x6d416e405d8016 0x258440f854500ae 0x18ac193855b1a92))) (q (q (w 0xd0c0e586630cba 0x6ac0ab81f480af 0x72c02b86570652 0x207c02c40578686) (w 0xbf44bf855b0a62 0x17410f82ab00ae 0x14c10e890f053a 0x5dc1b38cf5059a)) (q (w 0xd42de86eb040a 0x15c17e843480b3 0xa7402e80590fbe 0xb34029821d043e) (w 0x5dc1b38cf5121e 0xc401a86eb040a 0xc640580350b8e 0x331a01ac2fd06d1)))) (q (q (q (w 0xc2029c03106e2 0xd0c6dc8323147e 0x57c02d405786ce 0xc4032862f09e6) (w 0xc60bb805706ce 0xc402980450409 0x91463740318ad6 0x14e2428458808b)) (q (w 0x139a02bc40709a9 0x17628880598236 0x11d2018c0310b09 0xac4e0405f813e) (w 0x318c3c9402b805a 0x96012858a80c3 0xd7c2ee857103ed 0x1c37b83490e96))) (q (q (w 0x16bc0304065860e 0xd241a182410cca 0x9043c94061860e 0xd0c30c83250692) (w 0x402030c061060e 0x51444283070b5e 0x1994030806b0cce 0x1ae287885880c3)) (q (w 0x221a036c89714e5 0x175c30040739826 0x21e287854c80eb 0x1d204bc0170681) (w 0xdd404b40758b2e 0x4c1c640b9842e 0x340ca80028177 0x5540a983970092))))))) (q (q (q (q (q (q (w 0x1a3c1de81c109de 0x139438a86e70d46 0x3142006c11913ae 0xdc47240bf8bb2) (w 0x3162a0815a8183 0x1d62064c5e1177d 0x17440ae40cb800e 0x33e2eb818e819b)) (q (w 0xf8a020c3d30081 0x62c31a40d38772 0x35e16583f881ab 0x36613585dd0549) (w 0x2a0a06ec637044d 0x127402040e18ba2 0x39609e844a8083 0xbda06ac0a101a9))) (q (q (w 0xccc18c84c901c6 0x46c1aa895b02a6 0x1c5436a868f0a26 0x21ba071c70d0eaa) (w 0x3be10680e78afe 0xba07dc50f0ead 0x25dc3d340ff816a 0x12044b888568203)) (q (w 0xf0418b822e8227 0x48e1558dae822b 0x22fc36f81150665 0x6f43ba869d1046) (w 0x11ca08ac1170f2e 0x214a09cc81b16f6 0x81209ecc7312ca 0x53e2ac814d98ba)))) (q (q (q (w 0x7642ff84310bf5 0x3840aac4430b86 0x1e2c08b87cc82af 0x6944b083a682b7) (w 0x36b4540415d8cc6 0x57e13486630d4e 0x6ca0b1c1ef11e1 0x146408941698cc6)) (q (w 0xf5c09e8bfa8227 0x198c62c8169040a 0x5a61838aaf0a7e 0x184c1f68b730a05) (w 0xdc331865d07ae 0xbb44758e3882df 0x81c29f87f1022e 0xc1c3e686630af6))) (q (q (w 0x4c3e083f70f16 0x15043d881690842 0x814692865e82d3 0x13d42b9857b048a) (w 0xdc33181690c3a 0x23cc05d834282d3 0x2bf410240bb8062 0x15cc2bd824502eb)) (q (w 0xdc331861d09ea 0xdc660865c82ef 0x5ba0bec17702d2 0x172c2e785a3067a) (w 0x188c32f81ff0cc6 0x13ec2bd4187806e 0x8140788219068e 0x5dc5578663030e))))) (q (q (q (q (w 0x202a0c3c17d0c2e 0x1e2c3e68b8d06aa 0x1ec45708cd500f6 0x814128816b1b42) (w 0x63e2ba862305da 0x63c0ff81550b45 0x55656383d70c46 0x5541278b190409)) (q (w 0x15d42bd83d709e2 0x150429f8663158e 0x3dc0798aaf006e 0x5dc0b4818717d6) (w 0xb820aac17d0c2e 0x9c4256418f953a 0x5ba0cac1ff042a 0x63c0ca82051632))) (q (q (w 0xdc29f862302aa 0x3dc0048617155e 0x5a40be818717d6 0x9840c0400982ee) (w 0x5a66b387da82ab 0x5be25b830b0c39 0x3ce08680f30db9 0x102a086c3150d25)) (q (w 0x1ee209bc013026e 0x1ffc3e241018202 0x1fac1a9881482ef 0x26541e2417d8fa2) (w 0x1b6c10241878cbe 0x23820c7c01318ba 0x12f46b2815b18d2 0x14fc3f8818f046e)))) (q (q (q (w 0x5cc14b418f8fb6 0x544046867d0d46 0x61c3e0874d183a 0x319415582c7100e) (w 0x27c45a58205078a 0x150429f818f15fa 0x2f430f8009006e 0x4c1bf814c811b)) (q (w 0x201442a880a829b 0x53440384bd0f16 0x243f8808d0696 0x15fc405408d8a7e) (w 0x201432f85bd140a 0x202a0a6c75b125e 0x1fc40a688051a56 0xd4c3e6414d900e))) (q (q (w 0x187c0a6880b0fce 0xdc29f808d017a 0x31a42b7408d8012 0x21520a6c7f1100e) (w 0x534402415186c2 0x81409b880b029b 0x55c52885bd0b8e 0x23466f86630a7e)) (q (w 0x14fc0ab8009006e 0x3742046c0690cc6 0x1e43c84173806e 0x1e63e988150fda) (w 0x4a0c3c0370cb9 0x198c29f808d027a 0x5bc2a08108831f 0x37543f54109811a)))))) (q (q (q (q (q (w 0x1f8c3f487ed0f0a 0x20544198552832b 0x23c39581bf032f 0x1f2408a87868333) (w 0x45635681950332 0xe3c08a813d0f81 0xf5c0208076822b 0x1ed2020c1ff0b92)) (q (w 0x1eb43dc877f0226 0x64c02086ad022a 0x9541d281710cbe 0xd5463640418746) (w 0x1ee43bf87b50ed2 0x3fa03bc7b30f4e 0x3fe163823f0492 0x44e25184231459))) (q (q (w 0xf14127824d18de 0x1044dd81f101fe 0x42432f89010016 0x1504331818f01e6) (w 0x14fc0048aaf006e 0x13dc0b9808d02de 0x1060c3861309ea 0x184c020886b1381)) (q (w 0x10604684f7030e 0x28b2079c26f02b9 0x2abc079889907de 0x23430e80f38a7e) (w 0x4264f387cc81ff 0x1fd43fc88550f0d 0x8dc08480670fe6 0x17141eb842308f2)))) (q (q (q (w 0x24046853f155e 0x55c0b981110696 0xbb429f8663026a 0x140c04689e10c3a) (w 0x2340b7800b01fe 0x1a9c009814680cf 0x3fc2818067000a 0x904127824d0cbe)) (q (w 0x27840b780370a82 0x232033c08d0082 0x4d40af861d1132 0x1044f080090026) (w 0x23c5c640ff811a 0x1ed43fa87d10f1e 0x16f40ab819501a6 0x1ab43e0857d0cbe))) (q (q (w 0x198c1e282a704a6 0x1874176853f006e 0xa4033800902e6 0x3fc0a3801d0046) (w 0x2340b7804113c2 0xe7c40340678a82 0xf5c211819508f2 0x2433181570b8a)) (q (w 0x197c1558aaf0a7e 0x34e0b986ad006e 0x34c16d82d90225 0x14fc55780370cbe) (w 0x3fc0a3801d09f6 0x92c046816f13c2 0x762a0804100ce 0x23429f86630279))))) (q (q (q (q (w 0x197c079808c80cf 0x74281861d006e 0x53403c401d8082 0x1e622787b88083) (w 0x1ab40ca80410f66 0x1f04009865f0b7a 0x12042a481be8083 0x201c33e86a30daa)) (q (w 0x34e32088570eba 0x20443c881170031 0x1ec11b80d30fa6 0xf141a58241005e) (w 0x57412a8a190082 0x142429f8663125a 0x187c17684f109e6 0x2404689e10c2e))) (q (q (w 0x13ac30e87c1006e 0x4c297841f0a82 0x740b98aaf00ce 0x1b7c06f81948083) (w 0xa5c16c88510d5a 0x2864017807b016a 0x1f04009815d04aa 0x104569823f0556)) (q (w 0x4c29783d1083e 0x13c430e89e100ce 0x150400e84eb09e6 0x23429f8009155e) (w 0x2601b817502e6 0x76102803715f9 0x38f434d80990691 0xbe00e86630422)))) (q (q (q (w 0x1061648663176d 0xa8c033c5ab0cbd 0xb2400480370cc6 0x21543f0408d803a) (w 0x1ab4403878b104e 0x26640287e70f9a 0x26205ac12b0209 0x26640387f10902)) (q (w 0x213c4028c010a05 0x197c34e85c5133e 0x2d609580b502d2 0x1ec32f85ab0549) (w 0x1ec42aa8099016a 0x150401b853f0cc6 0x81c020800b096e 0x9046828c6f0486))) (q (q (w 0x242ac808d048a 0x741648093005e 0xbe00e82c91a5a 0x379430085ab019d) (w 0x147406d40418cc6 0x2344e68a2c811b 0x7401b86230cb2 0xafc1a98190811b)) (q (w 0x1f3440288071016 0x2342ac87770fce 0x2b9a049c02f0012 0x2661088287048e) (w 0x17cc1a0824b0625 0x2d610881ff1aae 0x20143c581511015 0x201c0048559019f))))))))) (q (q (q (q (q (q (q (q (w 0x2d43f3853f18ca 0x14fc6328093026e 0x24e0178009003a 0x95c38285ab1c0d) (w 0x2d616586630422 0x140c2848a451015 0xdc4ba884b0c3e 0x17f464880270afa)) (q (w 0xa9c2d585b10162 0x14fc3318c431992 0x24c16580450a82 0x11e40178009003a) (w 0xb2c05a8041011a 0x242ac801d0126 0xbe01b8ac8804f 0x1e1c3fc84a509f1))) (q (q (w 0x33a020c7f30fea 0x65c23540458902 0x1ab40ca8041008a 0x156401b853f011a) (w 0x9c00987c10012 0x201a049c02f0a82 0x14429f8041008a 0xbc00980090ab2)) (q (w 0x23401387c10126 0x1ed404787f4804f 0x9c3cf801c805f 0x4c1bf86da808b) (w 0x1032028c027003a 0x24e411871d18d2 0x1b6c01340b182d2 0x19c62940cf803a)))) (q (q (q (w 0x7401b8663019e 0x23c058401d8012 0x14fc11b88070fe2 0x38e2033c04500a2) (w 0x1fc403b809302b6 0x19c4dd81f1100e 0x23402280510a7e 0xc43e080090ab2)) (q (w 0x7600e8541004e 0x197432f86111419 0x260048037003a 0x2e3a00ec3551ba9) (w 0x1972004c009006e 0x18c415440278c26 0x16cc3a485ba806f 0x11643818924808b))) (q (q (w 0x19e25384b880a3 0x246a046c47f0fe9 0xf44049c00f15a6 0x279459640b18b2a) (w 0x2a5c60384d3099a 0x33e0078623148e 0x34e457831f0409 0x46c2af892109d1)) (q (w 0xec3f887fb07be 0x15542d285a916aa 0xdf403487cd0f16 0x20142be8a4706d6) (w 0x34c25480cf0b1e 0x273c102800f0b8e 0x37e40080ce81b7 0x3ce2948e410309))))) (q (q (q (q (w 0x188c6fe80db1235 0x3c51e80df0b8e 0x21a44ae87b681b7 0x46c1ef84e70e22) (w 0x355c23687cd0fe2 0x29bc2aa85a50b52 0x105c20885210ff6 0x3cc3c580db0a12)) (q (w 0x37f455f85c7100a 0x3c3118a3d01be 0x1f8a067c0cf07a6 0x3ca06dc7eb0902) (w 0x37e1e887411bae 0x1f9c49e88270101 0x198c62983810f82 0xd2c3c585590fb6))) (q (q (w 0x30451e85ab0f9a 0x20600780cf0c46 0x34c254870f14fd 0x10746ab87cd0102) (w 0x2c406f88070f16 0x1fec2988a971bae 0x188c06785090012 0x188c2698c07001e)) (q (w 0x1c8c08f4081801e 0x1e2c3f38511001a 0x34c06f837b0952 0x171c4d888071cb2) (w 0xd2c51e87bd0b7a 0x246c47e89cf0afa 0x243fd85310102 0x33c31180c10ab2)))) (q (q (q (w 0xb2c03a400d801e 0x2063838a5480eb 0x36007800d1ba1 0x12043f98c9b0ff1) (w 0x3440540b18bda 0x1dfc1b087b8819f 0xd2c1a18d1d0286 0x37e69a81f681a7)) (q (w 0x1db43bc8cb10ee5 0xe9c01f83a281e7 0x3fe6b287da807f 0x26ea082c623139d) (w 0xd443f341098062 0x2463841138f16 0xc043ec4115800e 0x168a08bc3a5074e))) (q (q (w 0x147c2804137946e 0x2b1a09ec0090966 0x241f68caf1732 0x31320a3c5d90ab2) (w 0x22645d3414d8bb2 0x576004866482af 0x17442e08a9301c1 0x57e004800e81c3)) (q (w 0x2f0c10280551951 0x5a6311872880ab 0x1f9a0b9c5df16d1 0x18400741758062) (w 0x61e0558624830b 0x63e3bd807d0f69 0x47e3bb8d8b023d 0xfd40c8c14d001d)))))) (q (q (q (q (q (w 0xdac3c941978446 0x66605c800f1a6a 0x843bb83ff00f1 0x9542d585fd0f86) (w 0x4444428cbb0f82 0x5fc331838d10da 0x26a449c8007060e 0x34d401880130332)) (q (w 0x17f4033846e8043 0x361c2d585b11b2a 0x5fc49c802118c6 0x34d4183802b1352) (w 0x4c3318031004a 0x150c0c381970332 0x860038175030a 0x24a424a85a91a89))) (q (q (w 0x24e40bf85a10b3a 0xc1c01089a9049e 0x66400780251a6a 0x198c0c38013032e) (w 0x860038031030a 0x26c23785b11109 0x221c40340258056 0x12642a887270dce)) (q (w 0x5fc65d802508f2 0x34d418380130696 0x84003817500c2 0x1c2a012c00f0f82) (w 0x860108025043a 0x82012c0171635 0x19e006802b8332 0x285a011c02312a9)))) (q (q (q (w 0x19e03380798a7e 0x4a0c3c5e31b35 0xd2c1b0878b0d7a 0x12540834197819e) (w 0x3504068846f020f 0x9c405a820481a3 0x66414188028333 0x16dc55680d1191e)) (q (w 0x2401585c10b66 0x17540338005148e 0x32ec53a40d1801e 0x17540338be10026) (w 0xbf4532419982ea 0x2e1c0cc419b991e 0x379c0cd82050d02 0x344233845d106e))) (q (q (w 0x5d406781970b82 0x3c52380090056 0x34615982de8057 0x34415581870f81) (w 0x1544390892f0bde 0x15fc0b98804830f 0x33c0c381738afa 0xac2848175100e)) (q (w 0x5cc403419988f2 0x61a0b9c0cf0056 0x201c06781730a1e 0x5d63fd81750056) (w 0x6660cc82ad08f2 0x5d40c385090559 0xc43f3802b100e 0x2114443417582e6))))) (q (q (q (q (w 0x1f020c3c3610a26 0xbf4201406d80da 0x38543588e3d187e 0x3852036c09b00da) (w 0x190c3e0875d195a 0x1b43c58361030e 0x20143fd802d0a1e 0x26c2c18bd508ea)) (q (w 0x8c0ba848f0eee 0xac403800f0bb6 0x5cc01887e7019e 0xaac6cd40238332) (w 0x1b9c44383c10f82 0x1fec28786430eba 0x5cc0118009032e 0x3c40380cf0fce))) (q (q (w 0x8e2ed802b0062 0x269c1f980610975 0x8c010853f028a 0x1d2a010c067000e) (w 0xc1c4f0817f01fa 0x3d43d780ca8047 0x240118559060e 0xb665e88d48057)) (q (w 0x32dc030802b0e95 0xae0078021060e 0x81455a862b18f9 0xc2413083490422) (w 0x26d405d866480c3 0x176c015800d0042 0x18413881ff0406 0x2c007802b0612)))) (q (q (q (w 0x21b410240618042 0xc242e3862b00cf 0x9046e9820480db 0x16dc2e383490686) (w 0x18400583090bb6 0x22d4043409b8042 0xd2410385610e6a 0x14c40158805019e)) (q (w 0x186c25b87fb0136 0x1704403857f00da 0x155406785db0b6e 0x2c1848559100a) (w 0x1b6015802100c2 0x243fd895f01f5 0x14c41a1834b01ba 0x156401580cf0042))) (q (q (w 0x16a432f83090b52 0x1b6010800b00da 0x16d455a85c700cd 0x2c18485db00da) (w 0x186007802100c2 0x20142be8219017d 0x1e2c65d84f9030e 0x3400480130ff6)) (q (w 0xac3f380cf001e 0x1e2a033c7c10062 0x138c128851302d6 0x86451b870d017e) (w 0x19a43a184a909a2 0x2de42f686170ff6 0x11e41ec8629155e 0x19c59e84770272))))))) (q (q (q (q (q (q (w 0x16f42e088070566 0x25942d980450f82 0x1f9c0678ab5103e 0x176c007802b0062) (w 0x372022c0610856 0x1564036c0cf0042 0x26e015800f008a 0x201c08f84991039)) (q (w 0x1e2c08c836109f2 0x176c22987c10026 0x1fec28785430f62 0x2ee067800f0012) (w 0x15fc1a1834b1091 0x1704102880705fa 0x16dc15582890b7a 0x29435c826d054a))) (q (q (w 0x243fd850f0176 0x1142ac88050136 0x33c3f385db0856 0xac0188061001e) (w 0x81c3978c9a808b 0xa9415485550556 0x176c052826d103e 0xe5c4ef40618afe)) (q (w 0xb429d809b8fb6 0x186c3c5861f0cae 0x2c07b80f90252 0x11401085bd00c2) (w 0x243fd87b1019e 0x1f9c2a180bb001e 0x26a030c0310056 0x187c1b0802d0bce)))) (q (q (q (w 0x3e4094861b0f16 0xc43f3800b17d2 0x33c3fd850f001e 0x26e2158ba0805b) (w 0x1140108061005a 0x1ec400780090bb6 0xac3f385430176 0x176c04d40618062)) (q (w 0x186c05a8e048137 0x2c5f480f90c3a 0x201c5f085c10136 0x8440280bb00c2) (w 0x3c3f38045001a 0x180a030c0310056 0x2ab4201845d0f4a 0x15642e0896b0942))) (q (q (w 0x10ac016409b9c02 0x240228021155a 0x26c40385430f62 0xac006800f00c2) (w 0x8440eb8468805b 0xb42e3820500ce 0x1564700809b100e 0x3c015800d00c2)) (q (w 0x2664274402d8bb6 0x185c15984a90bd6 0x36842be87fb0f82 0x2fc5ff870107b2) (w 0x86451b81d7029a 0x4442ac8e01040a 0x3c01887e7008a 0x201c2e385bd0bb6))))) (q (q (q (q (w 0x33c01080dd0b82 0x16da030c02d0056 0x18e2ed842b00c6 0xae016802b00d9) (w 0x10ac0058be91a19 0x1840158559155a 0x860228021001e 0xae00280a50ec5)) (q (w 0x3672016c6ab018d 0xd1a022cc150442 0x9c2030c223026e 0x170c06685ff053e) (w 0x12442ea85670852 0x1b617e817e80cf 0x26e1ef850f09cd 0x162052c3550669))) (q (q (w 0x9ac4f940598a26 0x203c2c68d1e816b 0x2ee165866301ae 0x109a02fc5e300bd) (w 0x1bf41f380150002 0x1c6436384550dd2 0x153c50485150a6a 0x1d9449788b50aa2)) (q (w 0x120436f86e30dca 0x562ec8c4a8003 0x31e26c84cd0c35 0x1d4a066c069001d) (w 0x9a06bc7430e3a 0x1cfc10240278e66 0x3c69682c70582 0x3d6384845881bb)))) (q (q (q (w 0x3de01882650d89 0x22a414186231269 0xc444dd41198062 0x80c01883c70792) (w 0x37442e68934823f 0x4a60ff80310cbe 0x18a42958a1d1131 0x1abc1d1865b1002)) (q (w 0x45c3ec83830512 0x232c1e383c918f6 0x3dc10181e903ca 0x1ee209bc0dd0026) (w 0x4e607d87d311b6 0xe8c32d82ed0c3e 0xe0c14481710a62 0x45c46587d90696))) (q (q (w 0x80c3fd83c70792 0x45e09b803101ee 0x1a8c0a2c9d3037d 0x3484432875d11b6) (w 0x143c29888570c82 0xbb458d41398272 0x4dc06e87fb0272 0xe0c1a5811703e6)) (q (w 0x14c407d41398062 0x5c41d382850cbe 0x3ee1a587fb0272 0x1ed209cc8db0289) (w 0x124c3b481459726 0x143c39386a30272 0xbb41d38171010e 0x1e8445485bd0a62)))))) (q (q (q (q (q (w 0x187c32d865d009a 0x1f0407b87fb01f6 0x7cc09b80dd0062 0x2052026c34b022e) (w 0x9546b7860f1392 0x22fc36083a31af2 0x279c34e869f05da 0x1df4092807d0382)) (q (w 0xe0c02687d30f72 0x1f0400987fb0696 0x7cc09b80dd0062 0x18442dc404d822e) (w 0xa2407dc65b1a52 0x13447f83c50506 0x3dc09b811703de 0x14f422085b8809b))) (q (q (w 0x196c0d186290c22 0x303c16982890252 0xe9c08f80dd078a 0x3dc02681190746) (w 0x45c6eb838a822f 0x80c0ff80f7009a 0x16ac02a404d8062 0x13451e8cb300d2)) (q (w 0x1a600780559ad6 0x3de1d9893f13cd 0x1df415c80e70ef1 0x45e0c7807d0ece) (w 0x35bc10683550f19 0x3de08b88ef01ee 0x1ed43dc80ef0f65 0x35e2077c77f0f4e)))) (q (q (q (w 0xf1410688bf0696 0x70415583dd0d3a 0xc4077811701ee 0xc7c3d0800e81ef) (w 0xc41e389bb064a 0x357c073411780d2 0x1f243f987f90f0e 0x1ea400740e78fea)) (q (w 0x24f419b87cc8233 0x47e2a687270daa 0x1b343aa86411015 0xb641e2834b1496) (w 0x1f3401880ef01ee 0x47c298865d0c3e 0x4641028cbb05da 0x3743e0806f009a))) (q (q (w 0x3de01887fb00d2 0x2014405806b100d 0x1534298865d0c3e 0x1a7441188430e3a) (w 0x3dc1d28171037a 0x1f0465d806f01de 0xc43fd806901ba 0x1ac2a18a1680d7)) (q (w 0x1e3c08d87d081ef 0x1d9c342878c823f 0x1a143b641298f22 0x4a408d87d30f9e) (w 0x2614058411f823e 0x1f3c40883dd12b6 0x27bc04683df0252 0x1c7c4978843023e))))) (q (q (q (q (w 0x39c63285510e42 0x1f0403581eb01ee 0x45c65d80310ff6 0xba2034c0dd00d2) (w 0x1a400787a919a6 0x1ae01887cc80d3 0x2fa046c0bf001d 0x3c41e2823f0496)) (q (w 0x1ea41028abf0ab2 0x1a6034804d001e 0x39e03480dd0bd1 0x108c28489f70289) (w 0x185c079862907ae 0x171463284a3183a 0x1f042ec85db0b4a 0x3c60b887fb0b7a))) (q (q (w 0x1ecc3da847102b1 0x2b0407880fa81e7 0x92c07381e90556 0xe8c01382e50492) (w 0x37425580311606 0x23341e381f3078a 0x238a013c069009a 0x3c64e9807d1c52)) (q (w 0xa6433580d70571 0x6fc34f88230d82 0x1f0401880f301e2 0x1dca078c3c50556) (w 0x22ec15787f501ae 0x31940df869f1046 0x1eb4238858681e7 0x177c60e80f30f6a)))) (q (q (q (w 0x15401383d901e2 0xc43e087fb1606 0x39c0b881e90556 0x7cc172824b0956) (w 0x23341e280dd078e 0x152a013c04d00d2 0x14c4228872708e2 0x197c6328c1d17c6)) (q (w 0x9c12a85a70bb6 0x1f043fd82e50496 0x7cc1e282ab01ba 0x13446683c703d2) (w 0x1744073817100d2 0x214406b402781ce 0xae436740e78c1e 0x4941d98c1d0bbe))) (q (q (w 0x39c3e840f18eda 0xc407883ff024a 0x30742ef87b281cf 0x35c428829710fe) (w 0x39c3d387690f6a 0xaac3e086650062 0xe9417683a704aa 0x334c19187bc81af)) (q (w 0x4c01383a501ae 0xf141e381f303d2 0x3740268069119a 0x12c441440278ff6) (w 0xc410181ff181e 0x18ac007404d9ad6 0x35e457800e80d3 0x37639b82ed1441)))))))) (q (q (q (q (w 0x3a073cb5b001d 0x45400740f18602 0x3de010854481e7 0x1141ea85f514a1) (w 0x2fac05f86150972 0x1c645822102fe 0x1162ac80090cc6 0x30dc0b48013070d)) (q (w 0x197432d82890b9e 0x2402a8663040a 0x156488800e8013 0x3a05fc303001d) (w 0x186c00740fb8c32 0x45e2ac800e822b 0x3a08fc899001d 0x18a400741298c46))) (q (q (w 0x4e6259800e826f 0x3a0a2c613001d 0x2864007414d911a 0x5a632c800e82b3) (w 0x3a0b5c9c1001d 0x21340074173955e 0x2de05b800e82eb 0x3a0bfca77001d)) (q (w 0x2e5c0074187947a 0x65e527800e831f 0x3a0ccc885001d 0x189c007419b9a0a) (w 0x69656a800e833f 0x3a0d4cb83001d 0x23f400741ab9ba2 0x6c6700800e835f)))) (q (q (w 0x3a0d9ccb3001d 0x2f400740ed81da 0xce019800e817b 0x3a0dacd07001d) (w 0x28c00741c783ee 0xee01d800e8147 0x3a0e5c3e1001d 0x375c00741cf86c6)) (q (w 0x7662df800e83af 0x3a0f2c44d001d 0x30400741f59386 0x7de302800e8183) (w 0x3a0fcc74b001d 0x3964007406580ca 0x8265c7800e83fb 0xa7c14f001d))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11843354693004622946333),(1,2139948428184489377798),(4,616567893005237894635719131304),(6,2039994),(7,242),(8,31133086873890275574669337),(9,14966702233),(10,8966158068998334627974),(11,12550856883),(12,31131869222130632009891854),(13,8486213898727913283599),(14,4464621029225755238425),(16,1695927),(17,1094498968627798199),(18,12550856877),(19,14362878139),(21,8486434621845811880075),(22,569517707998417786829486104726),(23,8855364983772758269967),(24,1581239),(25,69823694294485291536556166),(26,1094475326912929942),(27,8781582520427289559186),(29,14832820430),(31,842266599411122319),(32,614090803521155593098198786095),(33,72846562074686396581355654),(34,601708682786953259100308627591),(35,12282405043),(37,91284893901607603404111910),(38,132504104575133),(40,299615645461855750389538013198),(41,12322933991431280402446),(42,15839584426),(43,36271648864106050285371436),(44,12618117929805699014681),(45,1121530461996646552),(46,1540278906014588953),(47,8191291231262276444305),(48,614090803816416128957213229191),(49,1062971571810459787),(50,131404190376083),(51,8892330556458492444810),(52,2007221),(53,1581110),(54,8966135550998654394514),(55,963870386419859479),(56,9150666050929243381894),(57,34154552733074675485499430),(58,1121528812326477993),(59,614090803521047510010643480606),(60,1761487),(64,15827815378631376101450),(67,193522167414871),(70,15571148966),(73,136905372795084),(74,999913480378261643),(75,102816686727334),(76,1094477526070583465),(77,12618117938602933084182),(81,14430150834),(82,11437526291493953937430),(87,12550660235),(88,111230326025547615587631152),(89,8486430102296889712670),(90,134702725243055),(91,118211795460249),(92,1121499123834757255),(93,72846304031963840062546089),(94,1099002566376079540),(95,12148170899),(96,134155587018973),(97,96765144277095),(98,968361341327909006),(99,133605495578802),(100,1044962122311000233),(101,8486344547653704138899),(102,2040034),(103,1523832),(104,4169432583403486060591),(105,74961333740315296645193758),(106,8781492451183856705675),(107,16711827634),(108,102816149790862),(109,1080977173152145472),(110,1616890676207992854),(111,73450729886136926427529366),(112,132506319560910),(113,103669853657478479611355161),(114,69521425950597086451187859),(115,102815746965651),(116,1022572930636008767783925579855),(117,26296534905579585715617823),(118,842274297670156426),(119,5030631862444421202007187568058398),(120,12550840499),(121,1035946125620854931),(122,1945599024791339022),(123,122609909293214),(125,16376414386),(127,102265050619931),(128,9150449851754554531870),(129,1085463728873529489),(130,136905506881705),(131,16174948559),(132,1116998822540869784),(134,34456525938062699905761286),(137,105563317280823),(138,16376283314),(139,1892579),(140,14362828981),(143,102816350814342),(145,1071952929722081295),(147,716158662683549838),(148,2040053),(150,6457081089160232771719),(153,869293695874433184),(155,2007253),(156,14430150867),(157,106114617385105),(158,1094492921246458006),(162,16443400371),(163,1094501717474091146),(165,963870386017198219),(166,12550660243),(167,127005674037416),(168,4464621029225822429209),(170,71939572589096243238903976),(171,8965959889170763694214),(172,102816351084678),(173,100065758928919),(174,16309403863),(175,1827031),(176,13758734493),(177,869290946961055897),(179,569517102317950776764696772622),(180,16712040668),(181,102816619479190),(183,1094498968694907027),(185,15168364757),(186,15571148998),(187,9150449853955188408377),(190,9150666030035837517881),(191,101167351980179),(192,71939572589096243238879400),(194,14899699895),(195,2040044),(199,1117024664487002310),(200,15503769766),(202,614090803521155615093397389368),(203,972895730905194643),(204,12550856874),(205,16712007864),(206,86871888846983),(207,136903292051637),(208,5030631862748276263157399928823974),(210,15168135349),(212,16376094867),(213,2040028),(214,508963938403475473),(215,16711876792),(216,15503646901),(217,2040039),(218,1121528264047132839),(219,102816283877515),(227,8486344547653704138886),(229,102816082534534),(231,102816082624666),(235,2039981),(236,127243907094936548807204902),(242,9187518983037898817705),(246,66800678634040638034854036),(250,102816619511962),(251,115),(252,12550856858),(253,1121528813870227632),(254,136903694647468),(260,1802421),(275,1117019166324744326),(276,71939572589095693147291782),(281,418880400514416668),(284,842273747176341672),(303,8892118868581690892434),(318,13872496536164938293303),(336,100067437764751),(348,8486322008206566809616),(362,130881457249631660283256854),(367,508963938403745840),(372,1974448),(398,9150512881256066572303),(418,8486466157489234174016),(428,13023667059206975119382),(429,106114617417873),(434,9150512907648506642489),(458,4169319980767008645151),(473,1771099123350428106766),(477,4169360520860639100975),(485,869290946692645017),(486,34458186284660716980527127),(493,47834058006550),(510,569517707961641409315949715604),(517,824254950418882710),(519,596759038729620380978912960568),(526,9187577548526832779416),(537,4868288394207741119363356211920943),(541,130872972157190267312922638),(543,9187577545776241746090),(545,130857051988138),(548,435806883542358030672054009992),(557,842272097640358027),(564,589329282504856493531709431974),(580,1080969473349263407),(587,1072128615400135867292757213198),(593,131955422773392),(602,999917329071677587),(610,12987624852554333225052),(630,8781627578416547618958),(653,117659958239255),(662,8228225255655572308142),(675,11142914397690499817510),(689,999912930488230030),(704,594269252609454745176567570470),(713,10588822942266880737311),(745,1085494517749383337),(755,10588976095992507539512),(775,11142342353119804121105),(796,1020120928945452853645913292880),(797,15200662114419358572592),(807,4169432579004432842799),(821,8855473083357954695207),(822,213308745809960),(827,529900602323420399103912361998),(829,28790456400),(831,132505983885485),(837,13208765039629923311714),(839,3547417),(840,1292558934397468686),(843,7084369463005371957271),(844,36574286196931021798645777),(848,3514655),(849,3547423),(852,4169360520859430936598),(854,1116998272919207993),(858,490943492311810092),(859,164380478373928),(864,3481903),(870,3383607),(874,3547447),(875,8191286716664982528139),(883,3547457),(886,16175136976),(887,222656742391880),(893,16107814993),(902,3383639),(905,1544765462205054998),(907,2398328957551734112270),(908,911160443089511307411196608584),(914,4169256925423617753102),(921,121510397894811),(925,8191196629278802469009),(930,8191142586083274047633),(932,130304208887976),(935,222109201236019),(936,35365286590329650881658929),(944,72543408422209337580191886),(946,3383631),(970,4827785482278861670450123669446678),(973,16174751925),(983,12550815919),(987,1818670),(990,1999089),(991,1085473625216508057),(997,6899906536868456636566),(1006,193519885615129),(1015,2398346976348290105366),(1024,14832705692),(1030,11142342363015744405542),(1040,3383655),(1041,3383583),(1042,19647221500737045271928846),(1045,1364647868610920486),(1046,1117019161626460249),(1047,8486186887577791701081),(1053,999912930488475793),(1057,3449209),(1063,119311441690777),(1064,3383599),(1065,102816082632846),(1070,102815747006621),(1071,74962293218737005958660296),(1072,3088743),(1073,1080990364070625361),(1078,100617260703894),(1083,116562259992721),(1087,11142297321521979711530),(1091,1441214007528063023),(1096,193521630511121),(1109,999917324843294791),(1112,2398346971950243561486),(1114,3514721),(1117,3481935),(1119,3449143),(1122,102814874558598),(1125,120959232483488),(1126,106115288629401),(1132,2398324453952576495638),(1133,3209985700644520189978),(1136,396360749754302486),(1137,3247018808627060531226),(1139,2066283061724846440470),(1141,1292563332980850710),(1143,1771099121151404851214),(1146,1117010367546597430),(1155,842260551895695494),(1157,1071959527463968934),(1164,71939277589827445923061902),(1167,1085494517078286505),(1171,2398328957551734079502),(1172,74962293218737005958398120),(1174,1085498366644265136),(1175,3481969),(1182,126456051392551),(1185,102816753819802),(1189,1693488165703065656),(1192,455616342022563348727372857480),(1196,132505379938511),(1197,13872496542762075086873),(1203,11806461178466844139537),(1214,2398346976349900914710),(1217,1071952929991499918),(1224,1612416766616289350),(1230,8191327264457946112150),(1231,3449191),(1234,8191349782456284356758),(1237,67103537422388229521866887),(1243,18438295717155610424459286),(1251,15839469781),(1252,16175128798),(1256,999917328870744214),(1267,2066283061724846407694),(1271,396364601333694486),(1275,396360749754302478),(1280,130857052004557),(1287,100616656593031),(1291,1818831),(1303,1288077325875011610),(1304,13208413754460270772294),(1306,9187550532427432263849),(1314,544999333566283856),(1315,1974494),(1318,9150670557827942711496),(1321,4464580488581832212536),(1323,23624032344),(1325,999887088878010507),(1332,100615985488010),(1336,195164521971718),(1337,36574175471422335386845231),(1338,596759038729620380977033912376),(1342,12952477745),(1347,999886538719502471),(1349,4169432579004432842800),(1355,14832697501),(1375,1892574),(1380,1974492),(1383,1085489570417098953),(1384,414375148263784470),(1385,16175014092),(1393,12618036865563303231567),(1403,71939646596776410427867342),(1404,136903761952921),(1406,1802413),(1427,1999053),(1433,15503966415),(1442,98967926202513),(1444,1288077325875011598),(1449,106113610752145),(1459,193522167373904),(1472,508963938403483665),(1480,16309387445),(1489,1116992773347090489),(1491,102816284008602),(1493,8781618566815152193671),(1496,1842004685268148230),(1500,12550791322),(1501,1085463729074946190),(1507,106115020095641),(1513,12550750355),(1514,8781618567368733237383),(1518,4827785482278861670450123736801302),(1520,1117025214175502509),(1530,71939609680754869359984774),(1539,16376299676),(1540,34154552728566677006131222),(1548,87421443301514),(1550,927828394320977935),(1551,12322888959833724805134),(1553,12617969311018801094687),(1567,824256600088977543),(1578,121510397894802),(1580,130857051840685),(1582,15168037037),(1586,131955220938833),(1588,16644243545),(1591,16175136944),(1594,87420973490319),(1602,1071959528067948713),(1604,549710667370013839713662861458),(1612,193521630543951),(1629,136353804386393),(1634,1914087023150120998),(1638,1818799),(1642,1071984816164249742),(1648,1080977172481056822),(1650,7600878300365559554063),(1653,119311374590104),(1654,106115020071065),(1668,1094475325906346131),(1671,106115221414045),(1676,6715326496793754263686),(1680,16175038637),(1691,6899911046515666509959),(1707,136901614297260),(1709,102816082665619),(1711,8486430115490425069607),(1712,132507124990128),(1717,16712081601),(1719,9150620988537844391975),(1724,11437373169657520111647),(1728,1441214007528095791),(1732,2914801762269296582678),(1733,2398328957001978265617),(1746,1751930493697449994),(1748,130855776919722),(1752,16175055023),(1754,963885233048445062),(1769,14765465781),(1770,4464621029225755246617),(1779,16174940336),(1797,1441218405574606903),(1800,102816216883354),(1803,1771099121151404851217),(1805,119311374639259),(1814,16643727447),(1820,1288072927291629590),(1824,136903694655641),(1832,136902620913821),(1852,4169450600000951689263),(1858,9150404794861318774800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568373 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3a082c105001d 0x37c007416f82de 0x26604c800e81bf 0x3a0aec15d001d) (w 0x1b40074147828e 0x55e0ab800e80db 0x3a09ec13d001d 0x342400740238046)) (q (w 0x5600a800e841f 0x3a063c0c7001d 0xd400742119722 0x116022800e806b) (w 0x1dc2004c009001d 0xd4c067400f9d0a 0x9dc43f42198f9a 0x2841368228843b))) (q (q (w 0x70a050c5dd000a 0x15c2f5422391d6 0x45c06040578bda 0x8ae2e58186844b) (w 0x103c37284790cf5 0x17443f383530782 0x8ac17482ab1016 0x196c30f865f0a62)) (q (w 0x1ef2026c04d0b96 0x348433f853d026e 0x1704108404d809a 0x57c50b803a8457) (w 0x3a425f8ae2845b 0x97a074c70d0902 0x8be00382050442 0xaa201cc03902c9)))) (q (q (q (w 0xf5a110c0a70442 0x19720fdc52b03f6 0x3e425c84cf18aa 0x150c36b40f980f2) (w 0x29608d80a48463 0x80c1b58d37012d 0x8de0af8026846b 0xba211dc15f0a89)) (q (w 0xd4c1e0823d8556 0x26940888ad08487 0x9360ae8026848f 0x91e2988479048d) (w 0x291a127c2cb054d 0xec0d5425182be 0xf0409181c084a7 0x93a091c6e70d46))) (q (q (w 0x812127c5e1042a 0x6c6af40b98172 0x5560ff81548037 0x7fc04b81e50369) (w 0x43204bc00d0bca 0x2d2419b8d790092 0x6d635186d5145e 0x79612282410335)) (q (w 0x3212120c5910119 0x24f460442458cc6 0x46c12287c10f9a 0xe143f387cd0f16) (w 0x66c122c38106ea 0x1fec00681e50482 0x37408a425782be 0x1e2c26585610236))))) (q (q (q (q (w 0x1f04009852d127a 0x1f34402815f0ff6 0x96e331890a81bb 0x1914066855501b9) (w 0x1fec1208245012e 0x96c2cd857d02be 0x340f282570496 0x25e0ff820103fa)) (q (w 0xaac45a8a570c01 0x46c19a88d90da6 0x198c3e6893d0226 0x3763c585110fce) (w 0x1fec06e83750335 0x201c6b5859702be 0x174a06ec7c1012e 0x8fc51a8af708c2))) (q (q (w 0x198c046811702ea 0x372089c59702be 0x25c40381130026 0x17f4223809281bb) (w 0x165c06e82cb00ea 0x1d63318097100e 0x49c109826d0015 0x24e33182a71306)) (q (w 0x112204bc1d302ad 0xf404e81e70126 0x2c9c57c403d83fe 0x6dc07640938252) (w 0x25a04ec17f002e 0x252c07d4097814e 0xbb41038117011a 0x22fc4218333066a)))) (q (q (q (w 0x334523818e81bb 0x57c00283f7028e 0x17640ae40ed822e 0x44e09c850081f7) (w 0x1eea093c1e9178d 0x15fc28c801d035a 0x4543998dd2828f 0x11e03480470686)) (q (w 0x2e2070c0e11591 0xa240c340b9846a 0x81433181b302aa 0x1e2c0098e4100ea) (w 0x1fec28785111016 0x2ee20aac5090a82 0x2520baca2f02e2 0x176c6d4417f90ee))) (q (q (w 0x66e10f820e831f 0x1992052c20d0149 0x57c07b406580ca 0x6b62ef846881ef) (w 0xda019c15f0065 0x144400840378bc6 0x170c03180668023 0xc7c08a40638922)) (q (w 0xe41024067864a 0x43a01cc135119a 0x1c01c88cd1a1e 0x43e49e85468073) (w 0xf5a09ac87708e5 0x13f20f2c15f13a2 0x13f20ffc15f0272 0x4ac079420f81f2)))))) (q (q (q (q (q (w 0x4ae43b803a81e7 0x57c28284ed0a0d 0x8d638c8c988427 0x8fe0af800d1975) (w 0x9061b587490331 0x244a18733033d 0x9060af865b0482 0x8fc0d581af0252)) (q (w 0x57c65d850900ea 0x9162aa8990847f 0x95e13580b5087d 0x29d212dce390f81) (w 0x11c1c6425f88f2 0x98e0af87fa808f 0x8142e3826700a9 0x1600281b10066))) (q (q (w 0x1843e0819b0015 0x3844038a690776 0x1fc43318117000a 0xf344f740058a86) (w 0x170453a84790067 0x20141ef8dd5100e 0x1fc43f38361000a 0x33c13180310cc6)) (q (w 0x8fc0fb80f70a86 0x7e44368046800b 0xc40db8a69013a 0x3dc002815f002e) (w 0x17040838a74800b 0x53a023c3610cc6 0x45c0af819b00da 0x1862a1815f0176)))) (q (q (q (w 0x150c0af81170342 0x37438f406d843e 0x1741cd8712813b 0x1e5434e83d9145e) (w 0x46c331811701ba 0xb543aa40bb86aa 0x15fc40341078eba 0x256c321861f0f7a)) (q (w 0x1f6c05d8805020e 0xd5408d823f0f62 0x66e08b8bdc8177 0x17404d83d9100a) (w 0xd5408d809b8cc6 0x1d3c23d86ee8363 0x1f742a6895b098e 0x1c743aa81530666))) (q (q (w 0x1c54386868f0daa 0x150c3f883db0362 0x1f3408d83550176 0x143fd823f019e) (w 0x45c07040bb82be 0x24a42328cd482a7 0x198c2e08de718de 0x66e331819a8363)) (q (w 0x1f0404f8b4501b1 0x1f0206cc0ef00ee 0x201c2f38a7302ea 0xf640cd880501b2) (w 0x38c023805d0232 0x8ec037880b0f9a 0x57c3fd81f7047e 0x145d180bb071e))))) (q (q (q (q (w 0x46c071809a808f 0x150c40587f10f9a 0x1fec0fb823f008e 0x2e8c05d838f02be) (w 0x9c3f34005800a 0x1600280bb02be 0x1e2a023c17504b5 0x81c19a4005800a)) (q (w 0x386c12b405d8246 0x57c078819f174e 0x1074120800c8137 0x140af81290356) (w 0x4a002c00500ea 0x1fba05dc0050f7e 0x236c09287db0722 0x3fc01082190f9a))) (q (q (w 0x8ec0af87fb0fce 0x17636a805c81b3 0x854064824b0359 0x32608b8c5d040a) (w 0x6c202ec66300b9 0x3be5f082050596 0x154404384010465 0x1c5439384e71846)) (q (w 0x202c716835300ba 0x4c3f387cd0a36 0x64c0af87fb000a 0x394202ec0f701b2) (w 0x21e0028e410a52 0x1d404381d70409 0x1763d880d900ba 0x21e10480690449)))) (q (q (q (w 0x14009823b0192 0x7bc1e582048193 0xa843b040d982c6 0x134c05f83fd006e) (w 0x16a42d5810b018e 0x7cc1e28211180e 0x2f1c03488010182 0xc4009815f0412)) (q (w 0x2ec002837919da 0x2ee02e80c90476 0x8ec00280ef0025 0x1dda05fc0bb0192) (w 0x201c470848f0276 0x14009851b1c5a 0xc407f80bf0ff6 0x2ec06c815f00ba))) (q (q (w 0x1ec402e80050026 0x30432e405d801a 0x85400a406980d2 0x1b40af814f008a) (w 0x150c0028013010e 0x4bc01a404580ba 0xb2c6b0406d800a 0x198c5f085c1040a)) (q (w 0x8ac02280050026 0x190c4308a30810f 0x201c10c857f07be 0x1f9c06787f1100a) (w 0x2ec2aa80688177 0x57c02285430ff6 0x1740368155010e 0x1094040873480d3))))))) (q (q (q (q (q (q (w 0xf7c2aa85b71462 0x201c62e82610b8e 0x198c06787f1100a 0x57c3fd80050026) (w 0x21c022805d0a86 0x4bc205820500db 0x1a402e80050026 0x1ddc5a2803c8103)) (q (w 0x201c10286990142 0x1b43f380cf100a 0x2f430f80050026 0x21c0aa80bb0aaa) (w 0x1fec02e8543008a 0xf6034808102be 0x1401e812700b9 0x7a400983cb0266))) (q (q (w 0x34002805d007a 0xf40af8118807b 0x24b426b81fa808b 0x7340ea816d02ca) (w 0xb140818bbb0086 0xe24102822f04ba 0x18401e815f0cc6 0x36d2021c0050026)) (q (w 0xb2c48f85d3014e 0x57c0228043049e 0x3242a180050026 0x2c0c480e68087) (w 0x354102825d0442 0x45c0d0405d8cc6 0x10c022805d042a 0xf4002801302be)))) (q (q (q (w 0x22021c0c90a86 0x10a004c0750252 0x1f2c01540438366 0x45407e80f9031a) (w 0x80c07880b5174e 0x662022c0050402 0x356c0c6405d84ba 0x17401581811c22)) (q (w 0x114331820504ba 0x9ac01f8852808b 0x14009823b008a 0x1eba01fc043007a) (w 0x241c0fa406181e2 0x1a60028017187e 0x8a4154801f12a1 0x6240e981d10392))) (q (q (w 0x1a41c481811c22 0x354002820504ba 0x214a00fc66300c2 0x7c33180d5012e) (w 0xf4021803f00c2 0x8ea00fc0050026 0xf40028013008a 0x3540348008807f)) (q (w 0x26c102825d007e 0x4c331801f00ea 0x7e021803d000a 0x197c0d381a303d9) (w 0xdc014800502c2 0x356c0e783890016 0x1740c0828908b6 0x81412e86630476))))) (q (q (q (q (w 0xf4021801f00c2 0x17400480050026 0x4c01e8061040a 0x23140ab4009800a) (w 0x26401588530156 0x10c00f823b0012 0x260028013007a 0x60c0e5812d0009)) (q (w 0x4c00f800903c2 0xf411b803d000a 0x262c98b48800b 0x291a009ca710aad) (w 0x144e4401f800a 0xae6d2866c8053 0x2cca01bc005157d 0x1643c2403d800a))) (q (q (w 0x445a8b66807f 0x1992000c4810dca 0x3743704043800a 0x17609081c0808b) (w 0x18626f83210619 0x2a02fc00500bd 0x2f540bf8523032e 0xec54b812b0bb6)) (q (w 0x1eda034c005016e 0x843f8806d872a 0x1d60028251100e 0x14242ab868b0a09) (w 0x210c5d886430e5a 0x1b8408881211042 0x864705897d0dbe 0x201c2bf80750f9a)))) (q (q (q (w 0x201406781f704a2 0x141cb839b006e 0x11e41e686768103 0x20941558de71c5a) (w 0x1fc43e083df011e 0xe740dc80211b62 0x25f2043c0050ff6 0x25e3e6851b0432)) (q (w 0xf7c71686fb0065 0x25c01080870fe2 0xe6c1cb80810ff6 0x7dc01b88050fb6) (w 0x24bc45a82348103 0x1b8c37285150a2e 0x12042bf8e0b14a6 0x123c15f8a8a810f))) (q (q (w 0x91c04a800a812f 0x200409c84b51356 0x1442780690a7a 0x21dc48c83d680d3) (w 0x12d40304095800a 0x25409c81370146 0x20ec04f884f00d2 0x1b82030c0050bb6)) (q (w 0x266443806983b2 0x1ddc03087c1041a 0x2b22030c57f012e 0x104c42f409b8076) (w 0x2b4c08983d6813f 0x1754109806307d2 0x27c37640a7800a 0x14666409f8b82)))))) (q (q (q (q (q (w 0x91437640ab8f82 0x1b440340b581c2 0x22ec60f8479016a 0x6fc34e869f133e) (w 0x201401087f107be 0x23c3db406d800a 0x1fc403a87fb00da 0x201a010c0050042)) (q (w 0x18fc26183ad0ea2 0x30c3218e0b0486 0x208c15588430dbe 0x33c0df87170d3a) (w 0x1d616882e880db 0xebc15e802b11cd 0x21c5458391075a 0x1d4403857f0df6))) (q (q (w 0x1fc04287c10eee 0x1b406787f1011e 0x201401087cd0432 0x7dc04087db006e) (w 0x444053851a8057 0x90c36f8823037a 0x31a4083864280eb 0x8643e6806102b6)) (q (w 0x1fba030c0cf0afe 0x184402407f936e 0x201c03f851b0042 0x1b403d802b00ea) (w 0x201401087cd0432 0x7dc01b87db019e 0x2b3c52640218102 0xf5a015c0050b82)))) (q (q (q (w 0x1f9a030c84f133a 0xaf41e040218042 0x22c02e406d869e 0x1d6006802080bb) (w 0x88c0e183990d21 0x2e0453e835880ff 0x146c3bb8e2d1122 0x15fc0ae835b0ff6)) (q (w 0x201440380ff019e 0x342ee80370062 0x1dda040c0310f9a 0x11e437d848f00be) (w 0x38b447188e107b2 0x201c0ae87fb0a36 0x1f3400685dd0062 0x25202fc0310102))) (q (q (w 0x20ac14d40818ac6 0x201c067893d0afe 0x4840dd8013100a 0x1b440098cc4810b) (w 0x642bf83370112 0x201440380cf127a 0x5e41cd839d010a 0x27da00cc65502f6)) (q (w 0x1bec04780511156 0x4a028c0050fe2 0x1b042b0829b04b2 0x6fc34e869f133e) (w 0x1f40408776810b 0x1442ed808500f6 0x56c49e857f027a 0x1fec4028807019e))))) (q (q (q (q (w 0x444092811d0242 0x17c3e080190caa 0x1460028031006e 0x22404182f30025) (w 0x15fc03f83370ac2 0x201440380cf127a 0x6f434e88bf133e 0x1f04018801900a2)) (q (w 0x1f3432a803700be 0x118c04f40138062 0x142e880a70a0a 0x358416d82048033) (w 0x1f3402685c10456 0x4e00985d10062 0x22419b810d0669 0x1f6a024c049041a))) (q (q (w 0x1403040138026 0xf5c1f4884f041e 0x28040b9804d800a 0x1240e040518bb6) (w 0x17e35186d5037a 0x296a030c005142d 0x4c3d8407d800a 0x1c5436a80a48027)) (q (w 0x4f401c800a80ff 0x3cc09888cb00fa 0x291201ccbc70076 0x1fec287863901d2) (w 0x15fc00e878b0072 0x1fc440388050902 0x33c03081f70026 0x1ac00f8005157e)))) (q (q (q (w 0xce1ef8032803b 0x20143c581470eed 0xc466687f11016 0x7400981eb03d2) (w 0x34403800500c2 0x4e0028a47006e 0x77200ec0050a0d 0x140ef4039800a)) (q (w 0x1f600281da80d7 0x2a1a040c0051911 0x142b14083800a 0x1c60028070810b) (w 0x89a043c0050e75 0x140724089800a 0x25600281848117 0x19204fc0050e89))) (q (q (w 0x140314065800a 0x16002813480c7 0x2fd2052c0ad0f81 0xa3c0e340a7851e) (w 0x2d614780ca815b 0x1f02045c28f0115 0xa3c06f409f813e 0xb6147802c816f)) (q (w 0x1ec2050c0a10f81 0x1f52010c0130042 0x4c19581770132 0x26610687e10afe) (w 0xe205dc0130fcd 0x1b540f183330222 0xe443bb875d0f3a 0x294c04b827d0762)))))))) (q (q (q (q (q (q (q (w 0x201c28783530afe 0x1f6c03c87fb100a 0xe601080a50176 0x24f4402857f03b1) (w 0xd4c44386e10656 0x33c01c80bb100e 0x306404f87768073 0x37542bf878b012e)) (q (w 0x2ec1a987f1100a 0x8401c832b0142 0xca010c0cf100e 0xe6403940398a1e) (w 0xacc106809910fe 0x201444386df10a2 0x2ec1a988070042 0x97c5b34021819e))) (q (q (w 0x28c4ac40738a1e 0x3e4199802b05da 0x18c56980190222 0xae03987fa8033) (w 0xd4c2e885c10032 0x1b9445a86df0d9a 0x6601080bb0486 0x64015809b0041)) (q (w 0x90c1a986e5116a 0x2ec01085c10ba2 0x4f40264019819e 0xae1a2803e8043) (w 0xfe0eb8e4103f9 0x6601b800d0031 0x15a031c1e70295 0x16f473c40578b7a)))) (q (q (q (w 0x1ce0d581870a62 0x1e63d587b50f5a 0x6aa04bc0190f99 0x5045d5409998aa) (w 0x1d43d8409b8152 0x10ec07a40758026 0xd2c0168346813f 0x3443278a0f0a12)) (q (w 0x12040a8857f0f16 0x1843f88805019e 0x25c0a180710176 0x18412980ab00ea) (w 0xcc03988f4805b 0x1f1c3e48ce10f9e 0x7dc03080190026 0x6601687fb0156))) (q (q (w 0x36c3f480390fd9 0x4e03080130fc6 0x15fc0418c6501a1 0x1fe402087f30a1e) (w 0x32ec041831c8073 0xf7c04f80330a1e 0x201424082b3027e 0x7dc03880130072)) (q (w 0xb43fd80610156 0xdc00680750032 0xe3c006c01f100e 0x66126800c8027) (w 0x32016c0f10019 0x47c006403384de 0x1ce0c5800c8073 0x3203ac1890019))))) (q (q (q (q (w 0xe9c00640978746 0x2861d4800c813f 0x32052c3a50019 0x5640064017802e) (w 0x2ee0b5800c8153 0x12a05ecbd30019 0x67c006404b8026 0x3060d2800c817f)) (q (w 0xa061c1a90019 0x2b400640038026 0x2d605a800c815b 0x32043c0870019) (w 0x217400640c7836e 0x2be057800c8193 0x3204ac0950019 0x4c07140cb98b2))) (q (q (w 0x3460b7800c819f 0x3205bc0b70019 0x9c00640238046 0x96012800c804f) (w 0x3206ac2310019 0x4c0da40b98172 0x37e11c800c81b3 0x32032c0650019)) (q (w 0x11c00640e1829a 0x11e0098048801b 0x162009c01300bd 0x1741b24049819e) (w 0x49436a8d7901b2 0xae01587ec80b3 0x203414b887f0035 0x4001401b8566)))) (q (q (q (w 0x357c105811d009e 0x221c39289270e2e 0x605582b306a6 0xe13a86b70095) (w 0x3602025c1f316a5 0xacc036880d0006 0x13e11e89268007 0x28202ec0db16cd)) (q (w 0x14444f7405f8b56 0xd143c2869701b6 0x18c03e406d89c2 0x196a031c09100d6) (w 0x4a4066803900be 0xe4019809e8073 0x221c1a5805a8073 0x6f441186df100e))) (q (q (w 0x1e4094803902e2 0x1bc3fd806d0156 0x1e0201cc1b304a6 0x23c4f381670022) (w 0x14c408285090866 0x16c32e834b070e 0x1bc05580790252 0x35c17680bf0ff6)) (q (w 0x1c04c81b304a6 0x2b2003c2530072 0x19412980b90292 0xe60558037004a) (w 0x2fc2d587330141 0x6ac1c3865b005a 0x33409481af020a 0x1c6758ad2805b)))))) (q (q (q (q (q (w 0x1e01c8253005a 0x176408b83ed014d 0x24bc05840398156 0x65415988870dc6) (w 0x16f42e283d70072 0x2ac32e865f026e 0x1c01d88070d5a 0x197c2de80b080b7)) (q (w 0x221c371892f0566 0xec05586ad032a 0x201c003805b01da 0x16467281c080b7) (w 0xf6427387150d46 0x1ec400a80a7040e 0x7dc05585d9022e 0x19ac00440158ff6))) (q (q (w 0xeec3da802f0fa2 0x2635681950082 0x1d5471c86430ff1 0x139c38a870d0d46) (w 0x2340c8857d07b2 0x30406582050436 0x176408b87b1002a 0x1fec0378cbb0012)) (q (w 0x1c35680ab00b6 0x1e1400887e88013 0x13a008c7ab0fc6 0x1ee200ac7f1011e) (w 0x1dfc3d380b30092 0x1bc0a98011002a 0x2ac00482510ff6 0x25400386ad03ee)))) (q (q (q (w 0x24bc02b8054800f 0x1a7c12a82750636 0x23c71c83b31162 0x2605582b30aba) (w 0x1fb400680dd0d39 0x363d887c70fc6 0xacc40a80dd0fa1 0x23c71c89270d3a)) (q (w 0x11444340118156 0x443fa87c90ff2 0x363d880ab001a 0x1e143f4807f0055) (w 0x7c01b81948023 0xae12986ad002b 0xac3fd81b300d9 0x27402e402f803e))) (q (q (w 0x1fb400880290fda 0x1fec34b802f0d5a 0x463e380ab0056 0x6cc6ab8a69016d) (w 0x5c06380ab004a 0x35c06180988053 0x94c00880170252 0xd0c1a580148057)) (q (w 0x4400b80070286 0x1e6c0ca40158056 0xd0c10b834b071a 0x45c53480890176) (w 0x1c06380150046 0x460158011002e 0x271c0b480c90a79 0xb42d285af19d6))))) (q (q (q (q (w 0x1c1298043019a 0x1ad410e87d2802b 0x20b42608409105e 0x12041dd80b11516) (w 0x1b7c42882b3098a 0x1b9445a86e3125e 0x201c01b8041110e 0x5435680110156)) (q (w 0x9544064015803e 0x85c36f80df10a2 0x2c05d8887040e 0x50c069808b100e) (w 0x5c06381b90156 0xae0148037004a 0x19c2d58c550cc1 0x85c1c680df064a))) (q (q (w 0x1c405d8343016a 0xdc015802314d2 0x2ac06380250052 0x5400b8011000e) (w 0x27da003c061003e 0x7c403b8c1d18ca 0x7942848d19033a 0x2f40b881450102)) (q (w 0x4dc084809f012e 0x197410485c50b4e 0x7c055803b0cbe 0x642ec802704a6) (w 0x62008c0070062 0x4600380110bb6 0x9c02185db04a5 0x51400e4015800e)))) (q (q (q (w 0x25c00583ef038a 0x4dc08483d7013e 0x197410485c50b4e 0x8b4070865f015e) (w 0x4400a80070032 0xfc003c007004e 0x1b7c1a680028023 0x562878a728007)) (q (w 0x1b3400ec047145d 0x4940fb80ab1046 0x1c04980108047 0x22fc350801c8023) (w 0x7dc05586bf0d86 0x143c354401d824a 0x1f8c07d87fb024a 0xf43e387b10156))) (q (q (w 0xa600887eb0fda 0x2c1eb80330885 0x3b406881730072 0x22015c5d9022e) (w 0x494006836506a6 0xac3fd803d0f62 0x2600880290f9a 0x1f440be81250019)) (q (w 0xf401587fb0012 0x1fe2004c7b10022 0xcd2006cd6f1b12 0x1b7c04786cd1abe) (w 0x341a98887124e 0x7fc026400d8566 0x159404283d9109e 0x23bc39b877d00f6))))))) (q (q (q (q (q (w 0x20446b780131c2e 0x4e0fb80070156 0xbb404280a30099 0x1b3419a83330572) (w 0x362c49386df00f6 0x15540098353110e 0xacc003800d00a2 0x23c000400d8156)) (q (w 0x214400d80ab0fe2 0x202c1a988870dbe 0x1415c40018156 0x203414b860f00f6) (w 0xd4c44386df10a2 0x63c21482551016 0x4f400085db0042 0x44003800d0222))) (q (q (w 0x2ac3f382b30012 0x8c00e80028003 0x20446b788ef01d6 0xe09280ab0566) (w 0x249c36f80231009 0x4940018353110e 0x4400480010ff6 0x1f3405587e70566)) (q (w 0x8342bf80688003 0x4043d987b9110e 0x4400087ab0f4e 0x25440380ab0012) (w 0x15fc2c04001803e 0x18c00540038fd6 0x21c63a80c4800b 0x12004c0070002)))) (q (q (q (w 0x1600380870106 0x2400280730015 0x40038083010e 0x1f8c1068002800b) (w 0xe3e387e90fda 0x202c31d8851021d 0xc6328489100e 0x1400880ab006e)) (q (w 0x21c06a800a8007 0x400381e70106 0x2c03a80a4800b 0x840c780330152) (w 0x176c00381310136 0x1f3c4b387788013 0xb7c393857f0dce 0x2e405850f16ce))) (q (q (w 0x123c3be800f0029 0x1fec244800b10c6 0x4400287e70012 0x400180370156) (w 0x812001c01f100e 0xd0c01a8373004a 0x40018017025e 0x232c4664001800e)) (q (w 0xe0008007078e 0x1d946af80530571 0xf643a68743092e 0x5c415584230bda) (w 0x27c1e2824b0492 0x2334102884f07ae 0x4dc2de85c50b4e 0x197432f8afd0412))))) (q (w 0x31942518807045a 0x9c00c8031003e 0x402580ab183a 0xa002c037000e) (w 0x1c00281e90076 0x308001004e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h45 h55 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u48 := (R (R (R Z4124 u45 45) u109 109) u112 112)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2568373 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4121,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z907 82),(R u34 Z1800 34),(R Z2910 u128 128)⟩,⟨Z310,(R u18 Z1095 18),(R u48 Z2019 48),Z3352⟩,⟨Z460,Z1268,(R Z2219 u123 123),Z3680⟩,⟨Z646,Z1438,Z2655,Z3923⟩⟩,⟨⟨(R u65 Z118 65),Z962,(R u98 Z1841 98),(R (R Z2990 u50 50) u62 62)⟩,⟨Z340,Z1161,(R Z2059 u112 112),Z3465⟩,⟨Z529,(R u82 Z1322 82),Z2257,Z3761⟩,⟨(R Z695 u16 16),Z1490,(R Z2697 u114 114),Z3957⟩⟩,⟨⟨Z186,(R u82 Z998 82),(R u98 Z1936 98),(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z378 u16 16),Z1210,(R u34 Z2128 34),Z3540⟩,⟨Z556,(R (R Z1389 u95 95) u123 123),(R u127 Z2427 127),Z3823⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u126 (R u117 Z2781 117) 126),(R (R Z4024 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z238 65),(R u117 Z1053 117),Z1989,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨(R u1 Z411 1),Z1229,Z2170,Z3616⟩,⟨Z606,Z1413,(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨Z804,Z1764,(R u127 Z2850 127),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4130 u45 45) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z922,(R u34 Z1813 34),Z2922⟩,⟨Z317,(R u82 Z1115 82),(R u48 Z2026 48),Z3397⟩,⟨Z498,Z1277,Z2223,Z3688⟩,⟨Z656,Z1442,Z2678,Z3929⟩⟩,⟨⟨(R u65 Z128 65),(R Z967 u81 81),(R u117 Z1881 117),(R u126 Z2997 126)⟩,⟨Z344,(R Z1181 u95 95),Z2064,Z3491⟩,⟨Z541,(R Z1337 u94 94),Z2269,Z3765⟩,⟨Z706,(R (R Z1498 u94 94) u125 125),(R u117 Z2732 117),Z3965⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1008 82),(R u98 Z1944 98),Z3113⟩,⟨Z388,Z1214,(R u34 Z2137 34),Z3560⟩,⟨Z560,(R (R Z1393 u95 95) u123 123),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3830⟩,⟨Z754,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u126 Z2793 126),Z4038⟩⟩,⟨⟨Z261,Z1063,Z2002,Z3318⟩,⟨(R u1 Z421 1),Z1233,(R (R Z2196 u47 47) u59 59),Z3620⟩,⟨Z614,Z1423,Z2623,Z3897⟩,⟨Z809,Z1777,(R (R Z2880 u55 55) u64 64),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4156,(R u1 Z99 1),(R u1 Z99 1)⟩,Z948,(R u98 Z1827 98),Z2947⟩,⟨Z328,Z1135,Z2040,Z3445⟩,⟨Z512,(R Z1286 u81 81),(R u48 Z2230 48),Z3721⟩,⟨(R Z670 u109 109),(R u61 Z1454 61),Z2682,Z3938⟩⟩,⟨⟨Z141,(R u18 Z972 18),(R u34 Z1910 34),Z3007⟩,⟨Z348,Z1190,(R (R Z2089 u33 33) u45 45),Z3500⟩,⟨Z545,(R (R Z1363 u31 31) u59 59),Z2329,Z3787⟩,⟨(R Z720 u94 94),Z1503,(R u117 Z2745 117),(R (R Z3971 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1012 82),Z1955,(R (R Z3122 u123 123) u128 128)⟩,⟨Z400,Z1218,(R u98 Z2152 98),Z3577⟩,⟨Z585,Z1400,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3849⟩,⟨Z763,(R u98 Z1735 98),(R u127 (R u117 Z2834 117) 127),Z4046⟩⟩,⟨⟨Z287,(R Z1070 u81 81),Z2007,Z3325⟩,⟨(R u65 Z437 65),Z1239,Z2201,Z3637⟩,⟨Z618,Z1427,Z2633,Z3903⟩,⟨Z817,Z1789,Z2895,(R (R Z4104 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z952,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z332,(R (R Z1154 u31 31) u55 55),Z2047,Z3460⟩,⟨Z519,(R u18 Z1297 18),(R u48 Z2242 48),Z3745⟩,⟨Z679,(R u61 Z1465 61),Z2692,Z3949⟩⟩,⟨⟨Z175,(R u18 Z984 18),(R u34 Z1922 34),Z3086⟩,⟨Z352,Z1198,(R (R Z2112 u97 97) u109 109),Z3521⟩,⟨Z550,Z1369,(R u126 Z2374 126),Z3800⟩,⟨Z724,Z1606,(R (R u117 Z2751 117) u125 125),Z3979⟩⟩,⟨⟨(R u65 Z231 65),Z1037,(R (R Z1983 u47 47) u55 55),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z404,Z1225,(R u98 Z2160 98),Z3591⟩,⟨Z594,Z1407,(R u117 Z2525 117),Z3861⟩,⟨(R Z773 u95 95),Z1746,(R u127 (R u117 Z2843 117) 127),Z4054⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1087 18),Z2011,Z3335⟩,⟨(R u65 Z447 65),Z1262,Z2211,Z3644⟩,⟨Z630,Z1432,(R Z2645 u123 123),Z3912⟩,⟨(R Z827 u112 112),(R Z1794 u97 97),Z2904,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4122,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z910 82),(R u34 Z1801 34),(R Z2911 u128 128)⟩,⟨Z314,(R u82 Z1103 82),(R u48 Z2020 48),Z3359⟩,⟨Z471,Z1271,(R Z2220 u123 123),Z3683⟩,⟨Z647,Z1439,Z2664,Z3924⟩⟩,⟨⟨(R u65 Z125 65),Z963,Z1850,(R u126 Z2992 126)⟩,⟨Z341,(R Z1177 u95 95),(R Z2061 u112 112),Z3467⟩,⟨Z530,(R u82 Z1323 82),Z2258,Z3762⟩,⟨Z701,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2699 u114 114),Z3959⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z999 82),(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z384,Z1211,(R u34 Z2131 34),Z3542⟩,⟨Z557,(R (R Z1390 u95 95) u123 123),(R u127 Z2428 127),Z3826⟩,⟨(R (R Z750 u31 31) u47 47),Z1649,(R u117 Z2782 117),Z4030⟩⟩,⟨⟨(R u65 Z239 65),Z1057,Z1991,(R u127 Z3260 127)⟩,⟨(R u1 Z414 1),Z1230,(R (R Z2191 u47 47) u59 59),Z3617⟩,⟨Z608,Z1414,(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z805,Z1765,(R u127 Z2852 127),Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4131 u45 45) u109 109),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z934,(R u34 Z1814 34),(R u61 Z2930 61)⟩,⟨Z318,(R u82 Z1121 82),(R u48 Z2028 48),Z3399⟩,⟨Z501,Z1280,(R u48 Z2224 48),Z3706⟩,⟨Z658,Z1444,Z2679,(R (R Z3930 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z129 65),(R Z969 u81 81),(R u117 Z1894 117),(R u126 Z2998 126)⟩,⟨Z345,Z1182,Z2067,Z3493⟩,⟨Z542,Z1341,(R Z2270 u112 112),Z3773⟩,⟨Z710,(R (R Z1499 u95 95) u125 125),(R u117 Z2733 117),Z3966⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1009 82),(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z395,Z1215,(R u98 Z2145 98),Z3561⟩,⟨Z562,Z1394,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3831⟩,⟨Z757,(R (R Z1657 u95 95) u128 128),(R u126 Z2794 126),Z4039⟩⟩,⟨⟨(R Z270 u2 2),(R u117 Z1064 117),Z2003,Z3319⟩,⟨(R u1 Z423 1),Z1234,Z2197,Z3632⟩,⟨Z615,Z1424,Z2627,Z3900⟩,⟨Z811,Z1779,(R (R Z2881 u55 55) u64 64),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4162,(R u1 Z100 1),(R u1 Z100 1)⟩,Z949,(R u98 Z1828 98),Z2948⟩,⟨Z329,(R Z1150 u31 31),Z2041,Z3449⟩,⟨Z513,Z1288,Z2233,Z3722⟩,⟨Z671,Z1455,Z2683,Z3940⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z973 18),(R u34 Z1911 34),(R u126 Z3010 126)⟩,⟨Z349,Z1191,Z2093,Z3505⟩,⟨Z546,(R (R Z1364 u31 31) u59 59),(R u48 Z2342 48),Z3789⟩,⟨(R Z721 u94 94),Z1512,(R (R u117 Z2747 117) u125 125),Z3975⟩⟩,⟨⟨(R u1 Z213 1),Z1021,Z1958,(R Z3123 u128 128)⟩,⟨Z401,Z1222,(R u98 Z2154 98),Z3578⟩,⟨(R Z588 u16 16),Z1401,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3854⟩,⟨Z765,(R u98 Z1736 98),(R u127 Z2837 127),Z4048⟩⟩,⟨⟨Z288,Z1076,Z2008,Z3327⟩,⟨(R u65 Z440 65),Z1247,Z2203,Z3639⟩,⟨Z619,Z1428,(R Z2641 u123 123),Z3906⟩,⟨Z820,Z1790,Z2897,Z4108⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z953,(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z333,(R (R Z1155 u31 31) u55 55),Z2053,Z3462⟩,⟨Z522,(R u18 Z1299 18),Z2247,Z3756⟩,⟨Z681,(R u61 Z1466 61),Z2693,Z3950⟩⟩,⟨⟨Z177,(R u18 Z985 18),(R u34 Z1923 34),Z3091⟩,⟨Z353,Z1199,(R (R Z2115 u97 97) u109 109),Z3524⟩,⟨Z551,Z1370,(R u126 Z2375 126),Z3813⟩,⟨Z735,Z1617,(R (R u117 Z2752 117) u125 125),Z4017⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1048 u17 17) u53 53),(R (R Z1984 u47 47) u55 55),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z405,Z1226,(R u98 Z2161 98),Z3602⟩,⟨Z595,Z1410,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3862⟩,⟨(R Z774 u95 95),Z1751,(R u127 (R u117 Z2846 117) 127),(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨Z300,(R u18 Z1089 18),(R u48 Z2013 48),Z3337⟩,⟨(R u65 Z449 65),Z1264,Z2214,Z3651⟩,⟨Z632,Z1433,(R Z2646 u123 123),Z3914⟩,⟨(R Z828 u112 112),(R Z1795 u97 97),(R Z2906 u128 128),(R (R Z4114 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4127 u45 45) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1803 34),Z2912⟩,⟨Z315,(R u82 Z1109 82),Z2021,Z3378⟩,⟨Z486,Z1273,(R Z2221 u123 123),Z3684⟩,⟨Z650,Z1440,Z2665,Z3925⟩⟩,⟨⟨(R u65 Z126 65),(R Z964 u81 81),Z1852,Z2994⟩,⟨Z342,(R Z1179 u95 95),(R Z2062 u112 112),Z3488⟩,⟨Z531,(R u82 Z1329 82),Z2259,Z3763⟩,⟨Z702,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u117 Z2727 117),Z3963⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1000 82),(R u98 Z1942 98),Z3111⟩,⟨Z385,Z1212,(R u34 Z2134 34),Z3543⟩,⟨Z558,(R Z1391 u123 123),(R (R Z2430 u109 109) u112 112),Z3828⟩,⟨Z751,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u126 (R u117 Z2787 117) 126),Z4034⟩⟩,⟨⟨Z247,(R u117 Z1058 117),Z1993,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z417 1),Z1231,(R (R Z2193 u47 47) u59 59),Z3618⟩,⟨Z612,Z1418,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z806,(R Z1769 u33 33),Z2859,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4154,(R u1 Z89 1),(R u1 Z89 1)⟩,Z935,(R u34 Z1815 34),(R u61 Z2931 61)⟩,⟨Z319,(R Z1126 u94 94),(R u48 Z2029 48),Z3434⟩,⟨(R Z509 u66 66),(R Z1282 u81 81),(R u48 Z2228 48),Z3716⟩,⟨(R Z666 u109 109),Z1446,Z2680,Z3934⟩⟩,⟨⟨(R u65 Z130 65),Z970,(R (R Z1900 u97 97) u109 109),(R u126 Z3003 126)⟩,⟨Z346,Z1184,Z2068,Z3495⟩,⟨Z543,Z1349,(R Z2271 u112 112),Z3774⟩,⟨(R Z718 u94 94),Z1501,(R u117 Z2736 117),Z3969⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1010 82),(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z396,Z1216,(R u98 Z2148 98),Z3572⟩,⟨Z564,Z1395,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3832⟩,⟨Z759,(R u34 Z1723 34),Z2795,(R (R Z4040 u45 45) u109 109)⟩⟩,⟨⟨Z275,(R u117 Z1065 117),Z2005,Z3321⟩,⟨(R u1 Z424 1),Z1235,Z2198,Z3633⟩,⟨Z616,Z1425,Z2630,Z3901⟩,⟨Z814,Z1780,(R (R Z2883 u55 55) u64 64),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4163,(R u1 Z101 1),(R u1 Z101 1)⟩,Z950,(R u98 Z1829 98),Z2958⟩,⟨Z330,(R (R Z1151 u31 31) u55 55),Z2043,Z3452⟩,⟨Z517,(R u18 Z1290 18),(R u48 Z2235 48),Z3724⟩,⟨Z677,(R u61 Z1456 61),Z2690,Z3944⟩⟩,⟨⟨Z172,(R u18 Z981 18),(R u34 Z1916 34),(R Z3015 u114 114)⟩,⟨Z350,Z1192,Z2094,Z3506⟩,⟨Z547,(R (R Z1366 u31 31) u59 59),(R u48 Z2344 48),Z3791⟩,⟨(R Z722 u94 94),Z1514,(R (R u117 Z2748 117) u125 125),Z3977⟩⟩,⟨⟨(R u65 Z225 65),Z1023,(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63)⟩,⟨Z402,Z1223,(R u98 Z2157 98),Z3579⟩,⟨(R Z590 u16 16),Z1404,Z2488,Z3858⟩,⟨Z768,(R u98 Z1739 98),(R u127 Z2840 127),Z4050⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1081 18),Z2009,Z3328⟩,⟨(R u65 Z443 65),Z1251,Z2207,Z3641⟩,⟨Z620,Z1429,(R Z2642 u123 123),Z3907⟩,⟨(R Z825 u112 112),Z1791,Z2898,Z4110⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z960,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z334,Z1156,Z2056,Z3463⟩,⟨Z524,(R u18 Z1303 18),Z2252,Z3758⟩,⟨(R Z692 u16 16),(R u61 Z1467 61),(R Z2695 u114 114),(R (R Z3951 u45 45) u109 109)⟩⟩,⟨⟨Z184,(R u18 Z986 18),(R u34 Z1924 34),(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z374 u16 16),Z1200,(R u34 Z2122 34),Z3536⟩,⟨Z554,Z1381,(R (R Z2377 u109 109) u112 112),Z3816⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2753,Z4019⟩⟩,⟨⟨(R u65 Z233 65),Z1051,Z1986,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z406,Z1227,(R u98 Z2163 98),Z3613⟩,⟨Z597,Z1411,Z2594,Z3864⟩,⟨(R Z775 u95 95),Z1754,(R u127 (R u117 Z2847 117) 127),Z4059⟩⟩,⟨⟨Z308,(R u18 Z1093 18),Z2014,Z3339⟩,⟨(R u65 Z450 65),Z1265,(R Z2217 u123 123),Z3661⟩,⟨(R Z643 u45 45),Z1436,Z2647,Z3916⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1796 u97 97),(R Z2907 u128 128),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4129 u45 45) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u34 Z1811 34),(R u61 Z2919 61)⟩,⟨Z316,(R u82 Z1114 82),(R u48 Z2025 48),Z3395⟩,⟨Z497,Z1274,(R Z2222 u123 123),Z3686⟩,⟨Z652,Z1441,(R Z2671 u50 50),Z3928⟩⟩,⟨⟨(R u65 Z127 65),(R Z966 u81 81),(R (R (R Z1877 u33 33) u45 45) u53 53),Z2995⟩,⟨Z343,(R Z1180 u95 95),(R Z2063 u112 112),Z3489⟩,⟨Z539,(R u82 Z1334 82),Z2265,Z3764⟩,⟨Z704,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u117 Z2730 117),Z3964⟩⟩,⟨⟨Z194,(R u82 Z1007 82),(R u98 Z1943 98),Z3112⟩,⟨Z387,Z1213,(R u34 Z2135 34),Z3559⟩,⟨Z559,(R (R Z1392 u95 95) u123 123),(R u48 Z2446 48),Z3829⟩,⟨Z752,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u126 (R u117 Z2788 117) 126),Z4035⟩⟩,⟨⟨Z249,(R u117 Z1059 117),Z1999,Z3317⟩,⟨(R u1 Z420 1),Z1232,(R (R Z2195 u47 47) u59 59),Z3619⟩,⟨Z613,Z1421,Z2621,Z3895⟩,⟨Z808,(R Z1770 u33 33),Z2878,(R (R Z4069 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4155,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z941 u17 17),(R u98 Z1826 98),Z2946⟩,⟨Z320,Z1129,(R u48 Z2031 48),Z3439⟩,⟨(R Z510 u66 66),(R Z1285 u81 81),(R u48 Z2229 48),Z3719⟩,⟨(R Z669 u109 109),Z1447,Z2681,Z3936⟩⟩,⟨⟨Z139,(R u18 Z971 18),Z1905,(R u126 Z3004 126)⟩,⟨Z347,Z1187,Z2080,Z3496⟩,⟨Z544,Z1355,(R Z2275 u112 112),Z3784⟩,⟨Z719,Z1502,(R u117 Z2739 117),Z3970⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1011 82),(R u98 Z1950 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z399,Z1217,(R u98 Z2151 98),Z3575⟩,⟨Z565,Z1399,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3848⟩,⟨Z761,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u126 Z2799 126),Z4044⟩⟩,⟨⟨Z282,(R u117 Z1069 117),Z2006,Z3324⟩,⟨(R u65 Z434 65),Z1236,Z2200,Z3635⟩,⟨Z617,Z1426,Z2632,Z3902⟩,⟨Z815,Z1781,(R (R Z2884 u55 55) u64 64),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4165,(R u1 Z102 1),(R u1 Z102 1)⟩,Z951,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125)⟩,⟨Z331,(R (R Z1153 u31 31) u55 55),Z2044,Z3458⟩,⟨Z518,(R u18 Z1293 18),(R u48 Z2240 48),Z3729⟩,⟨Z678,(R u61 Z1457 61),Z2691,Z3945⟩⟩,⟨⟨Z174,(R u18 Z983 18),(R u34 Z1917 34),Z3071⟩,⟨Z351,Z1197,Z2106,Z3517⟩,⟨Z548,(R (R Z1367 u31 31) u59 59),(R (R Z2354 u45 45) u62 62),Z3792⟩,⟨(R Z723 u94 94),(R Z1525 u62 62),(R (R u117 Z2750 117) u125 125),Z3978⟩⟩,⟨⟨(R u65 Z227 65),Z1025,(R (R Z1982 u47 47) u55 55),(R u126 Z3220 126)⟩,⟨Z403,Z1224,(R u98 Z2158 98),Z3582⟩,⟨Z592,Z1406,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3860⟩,⟨(R Z771 u95 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2841 127),Z4053⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1083 18),Z2010,Z3333⟩,⟨(R u65 Z446 65),(R Z1260 u17 17),Z2209,Z3642⟩,⟨Z621,Z1430,Z2643,(R (R Z3908 u45 45) u109 109)⟩,⟨(R Z826 u112 112),Z1792,Z2901,Z4111⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z961,(R u98 Z1840 98),Z2965⟩,⟨Z336,Z1158,(R Z2058 u112 112),Z3464⟩,⟨Z525,(R u82 Z1316 82),Z2253,Z3760⟩,⟨(R Z694 u16 16),(R Z1468 u31 31),(R Z2696 u114 114),Z3955⟩⟩,⟨⟨Z185,(R u82 Z997 82),(R u98 Z1932 98),(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z377 u16 16),Z1202,(R u34 Z2125 34),Z3539⟩,⟨Z555,(R Z1388 u95 95),(R u127 Z2425 127),Z3817⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z2778 u50 50) u53 53) u62 62),Z4022⟩⟩,⟨⟨(R u65 Z237 65),Z1052,Z1988,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨(R u1 Z408 1),Z1228,Z2166,Z3614⟩,⟨Z598,Z1412,(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨(R Z776 u95 95),Z1763,(R u127 Z2849 127),Z4061⟩⟩,⟨⟨Z309,(R u18 Z1094 18),(R u48 Z2016 48),Z3341⟩,⟨(R u65 Z452 65),Z1267,Z2218,Z3670⟩,⟨Z645,Z1437,Z2652,Z3919⟩,⟨(R u82 Z906 82),Z1799,(R Z2909 u128 128),Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
