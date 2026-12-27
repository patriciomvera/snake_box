import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1089973376620331187) (lf 119311441649815) (lf 3408175)) (node (lf 114910844559503) (lf 1548349) (lf 9298167940976811344076) (lf 3424615)) (node (lf 4362346513) (lf 127008023060679) (lf 15906726091) (lf 117659421818926)) (node (lf 4094009387) (lf 14027448463) (lf 136905641238745) (lf 138553498501216))) (node (node (lf 11208351879) (lf 31339772796967) (lf 66526963769417) (lf 3473723)) (node (lf 14161436819) (lf 139100906021021) (lf 106390194929471083827036192) (lf 3309941)) (node (lf 56628540137479) (lf 15638012103) (lf 138554371571884) (lf 113262180548666)) (node (lf 25841409253391) (lf 1008921229322191048) (lf 139104664527069) (lf 25841409253391))) (node (node (lf 1155211) (lf 3825655861) (lf 1558297154291458122) (lf 3408207)) (node (lf 118209782145171) (lf 4228341807) (lf 1612345848116297798) (lf 3506559)) (node (lf 3825606697) (lf 120410416439435) (lf 134706483716275) (lf 1572928)) (node (lf 26941189365777) (lf 133605092909203) (lf 8657838145) (lf 26941189365777))) (node (node (lf 43433863536651) (lf 136902151184565) (lf 68725718556701) (lf 3440987)) (node (lf 1794195) (lf 12953551024) (lf 66527500755017) (lf 102265050841116)) (node (lf 32438613270539) (lf 13758980237) (lf 139104933028083) (lf 128657222615126)) (node (lf 32439284441139) (lf 16443449557) (lf 3522833) (lf 32439284441139)))) (node (node (node (lf 9799024774) (lf 4094074931) (lf 118761685926038) (lf 3522863)) (node (lf 936845489248256140) (lf 68723839311931) (lf 9298154428528259072156) (lf 3211625)) (node (lf 160532187676712) (lf 127008023044231) (lf 15772442827) (lf 102266795671606)) (node (lf 11879686315) (lf 53331750412365) (lf 136905574121688) (lf 136354877866086))) (node (node (lf 13356032135) (lf 11437260579666835849238) (lf 136903762043093) (lf 3375425)) (node (lf 10182981059645553156114) (lf 139101174472877) (lf 15101296848) (lf 3449251)) (node (lf 127005875314855) (lf 14027399305) (lf 1892559) (lf 126456320278586)) (node (lf 11142112669538808283150) (lf 50033618231379) (lf 139104597278908) (lf 11142112669538808283150))) (node (node (lf 15944059559947) (lf 3825655849) (lf 14832853195) (lf 3539279)) (node (lf 118209782145159) (lf 35738221944865) (lf 15638257891) (lf 102264245534736)) (node (lf 12416524455) (lf 1053962173263995018) (lf 134156727894194) (lf 117661569302606)) (node (lf 35737416572945) (lf 1089990970819895442) (lf 3293443) (lf 35737416572945))) (node (node (lf 113809185431691) (lf 1116998273120764072) (lf 139103322218715) (lf 3318163)) (node (lf 981886983818330250) (lf 1745097) (lf 136904835915977) (lf 119857237147676)) (node (lf 58827026554891) (lf 15906611405) (lf 139104664576181) (lf 138552827412566)) (node (lf 63225878437907) (lf 52232775721043) (lf 3490073) (lf 63225878437907)))) (node (node (node (lf 4764852231) (lf 7852204085) (lf 1777753) (lf 3408183)) (node (lf 3422740499) (lf 68723839311925) (lf 6376087639) (lf 3342701)) (node (lf 12081004712) (lf 1035945575865442438) (lf 68726792478797) (lf 119858981978166)) (node (lf 11879686285) (lf 53331750412305) (lf 2072701) (lf 138554169589866))) (node (node (lf 4899086345) (lf 100617327796375) (lf 136904298930389) (lf 3506497)) (node (lf 5838659603) (lf 7084401006900703232156) (lf 194621209362531) (lf 3391869)) (node (lf 819750800968704134) (lf 1663051) (lf 1990771) (lf 136351925076026)) (node (lf 97318524477583) (lf 50033618214931) (lf 1056831) (lf 97318524477583))) (node (node (lf 918820095555379338) (lf 4362543145) (lf 53332555817045) (lf 3359063)) (node (lf 3825377289) (lf 96718788228421268288241696) (lf 15638257831) (lf 119856431841296)) (node (lf 11879653513) (lf 7315497035) (lf 133605831098546) (lf 128656685744206)) (node (lf 106114751783057) (lf 7852466261) (lf 3449251) (lf 106114751783057))) (node (node (lf 13892722831) (lf 1414164371881812018) (lf 139103053766813) (lf 3490145)) (node (lf 990895282651824268) (lf 47834058006599) (lf 136355079848104) (lf 1277980)) (node (lf 129205167038635) (lf 44535523139599) (lf 1117027414004367540) (lf 1785946)) (node (lf 100617462112403) (lf 52232641470487) (lf 3522845) (lf 100617462112403)))) (node (node (node (lf 10134560903) (lf 12685090997) (lf 8120901719) (lf 3522871)) (node (lf 12013723795) (lf 106115557187741) (lf 53332555800657) (lf 3391859)) (node (lf 56628540153895) (lf 5973352521) (lf 139104127639725) (lf 1490998)) (node (lf 8707709976289488486540) (lf 114912858284177) (lf 14020102025498824900700) (lf 138554706460786))) (node (node (lf 109962438189190) (lf 101167352037526) (lf 1117015867454554312) (lf 3293509)) (node (lf 47832446984211) (lf 4362592315) (lf 16242229475) (lf 3383707)) (node (lf 1384489) (lf 50033081278475) (lf 1666395641519816754) (lf 119859653066816)) (node (lf 11745419407) (lf 133605092925651) (lf 8658067553) (lf 11745419407))) (node (node (lf 43431850270731) (lf 136901614297269) (lf 68725718605853) (lf 3490135)) (node (lf 1286283) (lf 106115557171377) (lf 127008828350631) (lf 1179664)) (node (lf 15637749897) (lf 7315628109) (lf 68727597867093) (lf 138552290541646)) (node (lf 797232803100295312) (lf 14564368595) (lf 3383707) (lf 797232803100295312))) (node (node (lf 13892706439) (lf 12685107379) (lf 123709890863261) (lf 3309923)) (node (lf 4362346525) (lf 56630687883271) (lf 1630362445917470762) (lf 100067235512366)) (node (lf 837765199746654346) (lf 12322848423588720590862) (lf 70926621024345) (lf 126458870415456)) (node (lf 133603213631667) (lf 12617996333166656798742) (lf 3309861) (lf 133603213631667))))) (node (node (node (node (lf 1138823) (lf 1089971177462849682) (lf 118211661586583) (lf 3440943)) (node (lf 792713258540826760) (lf 35738222026805) (lf 8265136760400524181660) (lf 3457383)) (node (lf 6509830161) (lf 118210990497927) (lf 15906726059) (lf 119858445107246)) (node (lf 4094042157) (lf 13893165199) (lf 136905641238713) (lf 128658296356966))) (node (node (lf 13355835527) (lf 30239992635415) (lf 6510288969) (lf 3506491)) (node (lf 1946329107) (lf 106115557138589) (lf 123709890961617) (lf 3342709)) (node (lf 10847144907794660253702) (lf 13490512009) (lf 1925351) (lf 117660227125306)) (node (lf 11142112670088899674150) (lf 941365585509941392) (lf 139104664395965) (lf 11142112670088899674150))) (node (node (lf 1171595) (lf 35737953558569) (lf 1558297154224275530) (lf 3440975)) (node (lf 12282159239) (lf 4228309039) (lf 1612345848116297766) (lf 3539327)) (node (lf 7046832169) (lf 129207314768011) (lf 134706483585203) (lf 133053792796736)) (node (lf 35737416622121) (lf 133605361344659) (lf 3162371) (lf 35737416622121))) (node (node (lf 43433863536647) (lf 136902151184553) (lf 68725718491165) (lf 3473755)) (node (lf 1532043) (lf 12953518256) (lf 66527500754985) (lf 105563585773596)) (node (lf 58827831877675) (lf 14832771277) (lf 136905641320661) (lf 1753174)) (node (lf 63225878454323) (lf 14564368533) (lf 3178773) (lf 63225878454323)))) (node (node (node (lf 1105927) (lf 7852171315) (lf 972895731106496662) (lf 3162419)) (node (lf 936845489248256136) (lf 68723570860085) (lf 6510338139) (lf 3342697)) (node (lf 1417385) (lf 963883583378350214) (lf 15772442795) (lf 105565330604086)) (node (lf 12684992683) (lf 44535523155985) (lf 136905574121656) (lf 138553901154406))) (node (node (lf 7305658333200028598407) (lf 11437260579116744491030) (lf 123709622509769) (lf 3408193)) (node (lf 116560313360530) (lf 139101174472861) (lf 15101264080) (lf 3187075)) (node (lf 100617059360903) (lf 15638143177) (lf 1892527) (lf 128655343566906)) (node (lf 97318524510375) (lf 47834460741651) (lf 139104060407996) (lf 97318524510375))) (node (node (lf 24740957921293) (lf 8120639543) (lf 14698569931) (lf 3162451)) (node (lf 963870385950048390) (lf 35737953509409) (lf 128108608643271) (lf 105562780467216)) (node (lf 11342766217) (lf 1679437) (lf 134156727763122) (lf 119860592590926)) (node (lf 106114751783085) (lf 1089990970954113170) (lf 3326211) (lf 106114751783085))) (node (node (lf 9731956871) (lf 1531963) (lf 123709890977949) (lf 3375457)) (node (lf 1286173) (lf 1745101) (lf 136904835915945) (lf 123155772080156)) (node (lf 58827831861259) (lf 14832738445) (lf 139104933028053) (lf 123159932829786)) (node (lf 11289920813158069854226) (lf 48934106587159) (lf 3522841) (lf 11289920813158069854226)))) (node (node (node (lf 2617434119) (lf 12416622771) (lf 5973401685) (lf 3424567)) (node (lf 5570224147) (lf 68723839311901) (lf 6376087631) (lf 3285391)) (node (lf 1368103) (lf 1646665) (lf 68726792478765) (lf 123157516910646)) (node (lf 15906250925) (lf 123709085573325) (lf 70926889492573) (lf 1982578))) (node (node (lf 92918464454791) (lf 828762948696850582) (lf 136904298930377) (lf 3522881)) (node (lf 3691175943) (lf 9298023808194401697948) (lf 194621209395299) (lf 3416479)) (node (lf 1035927981531660455) (lf 50033081294923) (lf 64329148424243) (lf 138550948364346)) (node (lf 11879702695) (lf 63228026183699) (lf 778303) (lf 11879702695))) (node (node (lf 918828892453707914) (lf 66524816023593) (lf 53332555817037) (lf 3408215)) (node (lf 10330573028833030750228) (lf 96718788228421268288176160) (lf 128108608413863) (lf 123154966773776)) (node (lf 15637815465) (lf 6241787981) (lf 2007157) (lf 1687630)) (node (lf 106114751766673) (lf 5973385237) (lf 3482023) (lf 106114751766673))) (node (node (lf 11745222795) (lf 1414164371881812010) (lf 139103322218709) (lf 3514795)) (node (lf 1237135) (lf 56630687948871) (lf 1925227) (lf 133051376877596)) (node (lf 102816082649227) (lf 44535523106831) (lf 1135041812513849524) (lf 133055537627226)) (node (lf 133602945179827) (lf 52232641372183) (lf 3178789) (lf 133602945179827)))) (node (node (node (lf 11208302727) (lf 16443187381) (lf 66526963769429) (lf 3359035)) (node (lf 14161207443) (lf 139101174472891) (lf 106390194929471084095537232) (lf 3424627)) (node (lf 30239724199943) (lf 7047094345) (lf 139104127393965) (lf 136351656640566)) (node (lf 1433647) (lf 123709085573265) (lf 14020102025498824900668) (lf 138555109113976))) (node (node (lf 1138699) (lf 100617260679318) (lf 1794139) (lf 3342661)) (node (lf 47832446984199) (lf 4362592311) (lf 16242262243) (lf 3408255)) (node (lf 3288670247) (lf 58829174300683) (lf 1666395641519685682) (lf 123158187999296)) (node (lf 792729753094504590) (lf 118211795902611) (lf 8658067521) (lf 792729753094504590))) (node (node (lf 25839664226311) (lf 106115288719529) (lf 68725987057749) (lf 3539287)) (node (lf 1532061) (lf 106115490054320) (lf 15503777959) (lf 136349106503696)) (node (lf 1400875) (lf 14027432139) (lf 68727597867061) (lf 119861129461846)) (node (lf 864788446912544912) (lf 14832804051) (lf 3424519) (lf 864788446912544912))) (node (node (lf 13892968591) (lf 12685107371) (lf 139103322218653) (lf 3342691)) (node (lf 6509830173) (lf 12027736546106405347334) (lf 1630362445917274154) (lf 102266258800686)) (node (lf 1053937981860438154) (lf 12322848423038629232654) (lf 13872528070710125199416) (lf 128657893703776)) (node (lf 133602945163411) (lf 12617996332616565440534) (lf 3326245) (lf 133602945163411))))) (node (node (node (node (lf 1204359) (lf 1089973376486105234) (lf 118761685926086) (lf 3457327)) (node (lf 936828446616682632) (lf 35738222026797) (lf 9298167940976811344028) (lf 3506535)) (node (lf 6510092321) (lf 127008023109831) (lf 130307900334283) (lf 123156980039726)) (node (lf 3288702989) (lf 936862535504150670) (lf 136905641107641) (lf 1884262))) (node (node (lf 11208417415) (lf 11437260579666835947558) (lf 8120967257) (lf 3522875)) (node (lf 3557007381) (lf 139101174472885) (lf 123709823844560) (lf 3375481)) (node (lf 100617059377319) (lf 14564335817) (lf 1925327) (lf 119859250413626)) (node (lf 11142112670088899674126) (lf 1008921229322158224) (lf 139104597410012) (lf 11142112670088899674126))) (node (node (lf 1400971) (lf 4362543159) (lf 121510733439179) (lf 3457359)) (node (lf 14429642887) (lf 1581121) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 7046897705) (lf 981897982156300426) (lf 133605898215603) (lf 136352327729216)) (node (lf 26941189333009) (lf 981902380739747986) (lf 3187075) (lf 26941189333009))) (node (node (lf 9961593089371192508422) (lf 864792845495992488) (lf 123709890978005) (lf 3490139)) (node (lf 1794187) (lf 178126521466952) (lf 1621353597059530792) (lf 113260167282716)) (node (lf 32438747488267) (lf 15906513101) (lf 136905641320629) (lf 133055269191766)) (node (lf 32439284424723) (lf 16443482325) (lf 3375385) (lf 32439284424723)))) (node (node (node (lf 4764803079) (lf 4094107701) (lf 118761685827734) (lf 3309875)) (node (lf 936845489248239752) (lf 68723570860061) (lf 6510338135) (lf 3391851)) (node (lf 1482921) (lf 1035941177416278150) (lf 1062978719843958954) (lf 113261912113206)) (node (lf 15906218155) (lf 53331750412361) (lf 136905573990584) (lf 1917034))) (node (node (lf 1140924423) (lf 101717107957911) (lf 136904298930391) (lf 3440961)) (node (lf 1237015) (lf 139100905971869) (lf 1859683) (lf 3219847)) (node (lf 127005875364007) (lf 14564270217) (lf 1695919) (lf 1523770)) (node (lf 97318524510351) (lf 63228026200147) (lf 1139544861982818492) (lf 97318524510351))) (node (node (lf 95117487743115) (lf 4362543157) (lf 120960977617098) (lf 3293523)) (node (lf 1543675913) (lf 96716463925156082222497824) (lf 128108608643239) (lf 113259361976336)) (node (lf 15637749927) (lf 5436448843) (lf 1099011914909499570) (lf 123159127523406)) (node (lf 97318524526737) (lf 6241820755) (lf 3350935) (lf 97318524526737))) (node (node (lf 96216999387271) (lf 33539064487979) (lf 139103053766869) (lf 3440993)) (node (lf 10478164998020239958036) (lf 14228750536) (lf 136904835670185) (lf 126454307012636)) (node (lf 102816082665643) (lf 1695823) (lf 139104933028021) (lf 126458467762266)) (node (lf 11289920815357093109778) (lf 52232775721031) (lf 3391773) (lf 11289920815357093109778)))) (node (node (node (lf 79187223900077411688054791) (lf 12685058227) (lf 66526963769431) (lf 3473719)) (node (lf 5570453523) (lf 106115557187765) (lf 6376054863) (lf 3482023)) (node (lf 30239724216359) (lf 5436416071) (lf 1639378441399271468) (lf 126456051843126)) (node (lf 12684992653) (lf 114912858316945) (lf 70926889492541) (lf 2031736))) (node (node (lf 110512261177481) (lf 101167352135846) (lf 1008925627905638600) (lf 3547567)) (node (lf 5838659591) (lf 9298023808194401632412) (lf 133606435250403) (lf 3539325)) (node (lf 1035923583082487942) (lf 58829174317131) (lf 63228563054643) (lf 113262583201856)) (node (lf 11879702671) (lf 12470512453668838203410) (lf 210015311609918) (lf 11879702671))) (node (node (lf 1171471) (lf 8120705081) (lf 68725987057755) (lf 3424599)) (node (lf 10330573028833030750216) (lf 96718788228421268019740704) (lf 15504007367) (lf 126453501706256)) (node (lf 12416524425) (lf 7315529805) (lf 68727597867123) (lf 133054732320846)) (node (lf 106114751733905) (lf 7852499029) (lf 3514795) (lf 106114751733905))) (node (node (lf 13892706443) (lf 1414164371814629418) (lf 123709890928797) (lf 3539297)) (node (lf 1228942) (lf 47834057990151) (lf 59930564976683) (lf 136349911810076)) (node (lf 129205167055019) (lf 12322848423588720623686) (lf 1135043461982617780) (lf 136354072559706)) (node (lf 133603213615283) (lf 12617996333166656897094) (lf 3195173) (lf 133603213615283)))) (node (node (node (lf 13355786375) (lf 16443220149) (lf 6510288981) (lf 3391803)) (node (lf 1466515) (lf 139100906021045) (lf 106390194929471084095537184) (lf 3506547)) (node (lf 56628540203047) (lf 14027399367) (lf 138554371817676) (lf 138550679928886)) (node (lf 26941189349415) (lf 123709085556881) (lf 14020102025498824769596) (lf 26941189349415))) (node (node (lf 2885804043) (lf 1515577) (lf 12765570287955625001034) (lf 3293511)) (node (lf 12282159251) (lf 4362592303) (lf 1892455) (lf 3441023)) (node (lf 3825541159) (lf 120410416455883) (lf 1666395090623021106) (lf 126456722931776)) (node (lf 1450033) (lf 133605361361107) (lf 8658034785) (lf 1450033))) (node (node (lf 43431850270727) (lf 136902151184567) (lf 53332555767837) (lf 3359067)) (node (lf 1794205) (lf 106115490054320) (lf 1044962122311188646) (lf 138548129792016)) (node (lf 32438747504683) (lf 14832738507) (lf 13724918087124272185396) (lf 123159664394326)) (node (lf 864788446912512144) (lf 16443416787) (lf 3211535) (lf 864788446912512144))) (node (node (lf 7600842263877932630150) (lf 12550824107) (lf 139103053717661) (lf 3359079)) (node (lf 35736342732817) (lf 118211393167559) (lf 1630361895557480490) (lf 105564793733166)) (node (lf 1053944578930204810) (lf 14027448523) (lf 13872528070710125068344) (lf 1835104)) (node (lf 133603213598867) (lf 119311441748167) (lf 3162407) (lf 133603213598867))))) (node (node (node (node (lf 1204363) (lf 1482805) (lf 972895731106496662) (lf 3506479)) (node (lf 7674638247921714299016) (lf 35738222026781) (lf 9298167940976811278492) (lf 3539303)) (node (lf 53330676293649) (lf 118211393151111) (lf 130307900334251) (lf 1425454)) (node (lf 7315267629) (lf 1712209) (lf 136904835801273) (lf 133056342933606))) (node (node (lf 13355901063) (lf 11437260579666835947542) (lf 123709622509781) (lf 3350935)) (node (lf 5704491029) (lf 106115557073053) (lf 15101296856) (lf 3424633)) (node (lf 100616656707719) (lf 15638077641) (lf 1925295) (lf 123157785346106)) (node (lf 11142112670088899641358) (lf 1728595) (lf 139104597409980) (lf 11142112670088899641358))) (node (node (lf 1663115) (lf 66524816023607) (lf 14832853203) (lf 3490127)) (node (lf 14429905047) (lf 35738222010401) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 11879653543) (lf 1053955576194228362) (lf 134156727894226) (lf 138551351017536)) (node (lf 35737416622097) (lf 1089988771796639890) (lf 3195139) (lf 35737416622097))) (node (node (lf 9731956875) (lf 1116994424628740264) (lf 123709890977997) (lf 3539291)) (node (lf 1794235) (lf 1679561) (lf 1621361843598065704) (lf 117658213859356)) (node (lf 58827831894059) (lf 14027432077) (lf 139104664576213) (lf 136353804124246)) (node (lf 63225878470707) (lf 1761367) (lf 3424537) (lf 63225878470707)))) (node (node (node (lf 2617368583) (lf 3825639445) (lf 118211594469526) (lf 3359031)) (node (lf 1204243) (lf 35738221977629) (lf 6510338127) (lf 3457387)) (node (lf 1482925) (lf 1035945575462789254) (lf 1941613) (lf 117659958689846)) (node (lf 12685025453) (lf 44535523123217) (lf 136904768684216) (lf 136355146301546))) (node (node (lf 2751602697) (lf 101717107859607) (lf 136903762043081) (lf 3473729)) (node (lf 3691175955) (lf 139100905906333) (lf 63229100089443) (lf 3375485)) (node (lf 127005875298439) (lf 8560262142083443769480) (lf 128658297176238) (lf 133053390143546)) (node (lf 11879702699) (lf 63228026216531) (lf 1056863) (lf 11879702699))) (node (node (lf 112709673787531) (lf 66524816023605) (lf 1810525) (lf 3375445)) (node (lf 5973155863) (lf 96718788228421268288241712) (lf 15638257863) (lf 117657408552976)) (node (lf 12416589993) (lf 6241755211) (lf 1099011914909499570) (lf 126457662455886)) (node (lf 106114751783081) (lf 7852433491) (lf 3416479) (lf 106114751783081))) (node (node (lf 11745239183) (lf 11584834534455804051498) (lf 139103053766861) (lf 3473761)) (node (lf 10478164998020239958028) (lf 1630279) (lf 128108541313192) (lf 128653330300956)) (node (lf 102815948431499) (lf 44535523139655) (lf 1135043461982863540) (lf 128657491050586)) (node (lf 102816619602099) (lf 52232775720983) (lf 3490077) (lf 102816619602099)))) (node (node (node (lf 9597689991) (lf 16443154611) (lf 6510288983) (lf 3506487)) (node (lf 1237139) (lf 106115557187757) (lf 1843297) (lf 3359091)) (node (lf 56628003282983) (lf 7047028807) (lf 139104127639757) (lf 128655075131446)) (node (lf 15906349229) (lf 123709085573321) (lf 68727329235005) (lf 2064508))) (node (node (lf 92368641532038) (lf 101167352135830) (lf 1117012018962530504) (lf 3178821)) (node (lf 5838921751) (lf 9298010295745849426076) (lf 15705358563) (lf 3359103)) (node (lf 1035927981128999046) (lf 58829979639883) (lf 1666395641519816786) (lf 117660629778496)) (node (lf 11745452199) (lf 120410953392339) (lf 8658067577) (lf 11745452199))) (node (node (lf 25839664226315) (lf 106115288719541) (lf 53332555816989) (lf 3473751)) (node (lf 1286291) (lf 96718788228420168508112928) (lf 15504007335) (lf 128652524994576)) (node (lf 15637881001) (lf 5436448781) (lf 66528306159669) (lf 136353267253326)) (node (lf 864788446912544936) (lf 102762974726248130400632852) (lf 3547567) (lf 864788446912544936))) (node (node (lf 11745222791) (lf 103916399648939) (lf 139103322218701) (lf 3162467)) (node (lf 2214830097) (lf 56630151012359) (lf 1630362445917470794) (lf 138548935098396)) (node (lf 129205167022219) (lf 12322848423588720623630) (lf 2039929) (lf 138553095848026)) (node (lf 102816619585683) (lf 12617996333166656897046) (lf 3260709) (lf 102816619585683)))) (node (node (node (lf 10134610055) (lf 1499191) (lf 8120901717) (lf 3440955)) (node (lf 1728659) (lf 139100906021037) (lf 106390194929471084095471648) (lf 3277173)) (node (lf 56628003266567) (lf 14564270279) (lf 130307833036972) (lf 105565599039546)) (node (lf 26941189349391) (lf 123709085524113) (lf 14020102025498287898684) (lf 26941189349391))) (node (node (lf 9597722763) (lf 35737953558581) (lf 1558297154291458130) (lf 3359055)) (node (lf 14429642899) (lf 4228341815) (lf 57731273252903) (lf 3473791)) (node (lf 7046766631) (lf 129207314784459) (lf 134706483716307) (lf 128655746220096)) (node (lf 35737416622125) (lf 133605361377491) (lf 8658034753) (lf 35737416622125))) (node (node (lf 43433863553039) (lf 136901614297257) (lf 68725987057693) (lf 3391835)) (node (lf 1532051) (lf 12953551032) (lf 1908841) (lf 100066027552796)) (node (lf 58827026571307) (lf 15906480331) (lf 13724936103172250435636) (lf 126458199326806)) (node (lf 1466419) (lf 14832836821) (lf 3375377) (lf 1466419))) (node (node (lf 82209907429036952849072136) (lf 103366643826858) (lf 139103053652125) (lf 3408231)) (node (lf 53330676293661) (lf 113812943986823) (lf 15906726115) (lf 113261375242286)) (node (lf 1417261) (lf 14027448519) (lf 13872528070709319761976) (lf 136354475212896)) (node (lf 837769598330101906) (lf 119311441748119) (lf 3359023) (lf 837769598330101906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbb23cec3bf0809 0x1ae433e479f864a 0x1e8635486028cfb 0x1ae431447a38d02) (w 0x1e54212877c8f4b 0x18ce2eb86328f4f 0x18b43d4c6a90d4d 0x17fe35c85fe8f57)) (q (w 0x1eb615e82bb0df1 0x1a9e35386a90cd9 0x1ebe2ec86b70b69 0x19aa3d8c6b90d49) (w 0x1ae435b47b38d72 0x1ede2da866b0f6b 0x1ae430d47b98942 0x1eee2e986828c37))) (q (q (w 0x52411b47bd898e 0x1ed63da86a48f7f 0x1ec430747c18b6a 0x1f0e11e82368f63) (w 0xbb23e2c35b0f3d 0x68a3e3c3950732 0x7e413f47c9823a 0x1dc422b86f08f97)) (q (w 0x1f3e36085b48f9b 0x1bf23e8c2870de1 0xaec38447d38582 0x12343ad47d58572) (w 0x12443b547d78916 0x6923ebc7d70eba 0xae437d47d982ce 0x7f400447db857a)))) (q (q (q (w 0x17cc355860a8fbb 0x8920f5c10903d6 0x86c2ba460b848e 0x1f8600d80388fbf) (w 0x1f8e18e83250819 0x7fa3f2c4db0819 0x6342d347e78426 0x186c31447e98316)) (q (w 0x1fb62b0854a8fd7 0x19c23f7c2b905a5 0x1fc631886718ce6 0x1a5432247f3893e) (w 0x191e33986468c8b 0x174430947f58c0e 0x1ac4359862a8ba3 0x197635c865c8fef))) (q (q (w 0x18723fcc5d50c45 0x1fe433247fb8d66 0x1ff632e86ae8ff3 0x35c3ffc0d90011) (w 0xb8c0c782b69003 0x173431d480385be 0xbb2402c5fb05ca 0x11dc2398807872e)) (q (w 0x129c405c4ab1013 0x203e2338806901b 0xbb235ec6bd0b69 0xb82408c47708e6) (w 0xaa42d588138326 0x1c0c03d874a902b 0x124c24a875a902f 0x2403a874a9033))))) (q (q (q (q (w 0x20762e986049037 0x18be317881f834e 0x208600480750e99 0x1d72411c0750011) (w 0x1cda412c48f092a 0xbb2413c73b091a 0x39400448298726 0x183a416c0e11057)) (q (w 0x1eac2be460f8d72 0x8a430786288f57 0x17562ea8616905f 0x11a425487c50899) (w 0x195635486549063 0x1a94328c6b90ca1 0x15c41b285a49067 0x1a5435f483585da))) (q (q (w 0x69c302c5b50c0a 0x18262eb8608906f 0x20ee32d8839834e 0xb8241ec6550c85) (w 0x2106154883f8396 0x1c6a421c46f05d9 0x2116389870f082a 0x1dfa423c6b30d61)) (q (w 0x2126389873b048e 0xb92425c1cb0221 0x17342fd484d8c6e 0x83c31d85cd8212) (w 0x15842c6420f85ca 0x212e0e7884a8bf7 0xa5c16e818904fd 0x21463f882d2909f)))) (q (q (q (w 0x214e393848d0e45 0x38c42ac0df0011 0x1bf616186fc90af 0x8dc021809d0011) (w 0x184242cc0c701ea 0x8ac138885b8ff6 0x217e2b0854890bb 0x18fa430c62f05a5)) (q (w 0x1acc32f463f8d72 0x10fc35cc6530cbf 0x16ec2db874490c7 0x219e1d7843e90cb) (w 0x1d12434c5610b11 0x1dfa435c73b0b7a 0x21ae43585c10b7e 0x1632309c7a10c25))) (q (q (w 0x54c08847a1847a 0x21be1ae84a890db 0x212c0d982150469 0x21ce1d7876c90e3) (w 0x21d614482870ded 0x16d416987a50d6d 0x1bb243bc2930f4b 0x1d0a43cc729050e)) (q (w 0x102243dc739075e 0x19cc36043bb8776 0x1df42de87948d83 0xa540f7827e90fb) (w 0x1e0422c876a90ff 0xd9429047818dd6 0xa340b382728a43 0x42c08782669103)))))) (q (q (q (q (q (w 0x22160e382d49107 0x16bc0e3862f05a9 0x1aa434d462f8b66 0x4ca443c61f0d37) (w 0x18bc36841338292 0x1ce440b8071023a 0x154247848b0e96 0x205e03c80088c5f)) (q (w 0x1fde2ce87f705a1 0x2226388811d0ed9 0x22445c219056d 0x223e062888d817e) (w 0xb44448c7eb04e1 0x225630981a89127 0x225e3a684930ed5 0x17cc44cc6ab0b85))) (q (q (w 0x5a444dc1090002 0x1acc34c489d82be 0x15f41f78226913f 0x17642e786a50c22) (w 0x16cc2d786970d32 0x89c3d8857c87df 0xfbc29d83f107d2 0x19fa1f4c5b30b5e)) (q (w 0x21f7c6990d66 0x14ea1f8c5c50b86 0x17160f385c38aaa 0x18022e7c18902f9) (w 0x19fe30e85d98d66 0x1a5e16887eb04e5 0x1ec62d985af0512 0x1d2a3f5c2b705b9)))) (q (q (q (w 0x225e44b848b091e 0x22862d981e704e9 0x1892451c11d0351 0x1ad445085d78bae) (w 0x1ad62aa859c8c4b 0x131a413c245104d 0x186c35748a1823a 0x229e03c80f4914b)) (q (w 0x166a2e9c5d30c29 0x15541f448a98a1e 0x12343a448ab83ce 0x154c2d248ad8e9a) (w 0x16bc1438892915f 0xa042d448938b66 0x216c11248b18aa6 0x22d60f388929167))) (q (q (w 0x22b2236c46d1085 0x16cc4514825904a 0x228e1f085709087 0x1a3a2ecc5d90d31) (w 0x8742d246998d2a 0x174c34148ad8b56 0x1a0e0f382708ba7 0x1a3245bc16709f5)) (q (w 0x175c137468d8d66 0x22ee03a88169173 0x1e4410848b1035 0x89240dc89706da) (w 0x122c39348bd823a 0x22fe07080df0e4a 0x23063bc848b0ed9 0x192a461c3e50b55))))) (q (q (q (q (w 0x203a325c6370d56 0x129c255880f88ca 0x231e196808c918b 0x1c1c464c1c70db1) (w 0x233601280f49197 0x1d12467c5750a91 0x109c17648d18496 0x234e207840905fa)) (q (w 0x102446ac31f0619 0xbf420648d7881e 0x1f1425442fd8856 0x236e01080f491b3) (w 0x4d2340c6a90d01 0x119c17647bf8f7e 0x237e233844c91bb 0x1132470c28d0dc5))) (q (q (w 0xf7c17648e388ca 0xd8c3f1840911cb 0x23a6014840c91cf 0x23ae213842b05d9) (w 0x68a476c307081d 0xbb2477c2290c26 0x42c13448f18866 0x23d647584a691e7)) (q (w 0x12e247bc1670e3d 0x103247cc50d0a46 0xf6c17648fb91d6 0x163c10d857291fb) (w 0x119446e48ff8b12 0x240e20c857c9203 0x42c0ed49058aaa 0x62c0dd41db83ba)))) (q (q (q (w 0x13142e9822883bb 0x241e10982648ba7 0x16242c6815709dd 0x242e0a9858e9213) (w 0x20b407980270709 0x24362268467100e 0x2432487c3971051 0x1e441648e391c6)) (q (w 0x238e47180f5121b 0x24461cd80710709 0x148629081971025 0x274409c7bf0475) (w 0xb8a48ac0bd1227 0xf6c2024917837a 0xe5c1c988fc9233 0x100c1ff8385094e))) (q (q (w 0x24761bf84049237 0x243c1c2491f8956 0x246c48f8401084e 0x1dc248dc075008e) (w 0x864170491f8926 0x43c0ec892185c6 0x247c3a94923821a 0x2236446891b123f)) (q (w 0x2240ea80390109 0x184c114491b80ce 0x444c86368c27 0xc4016863785ca) (w 0x34c06a80a70146 0x85416f489981ee 0x12da492c7e703fe 0x24a629589278a4e))))))) (q (q (q (q (q (q (w 0x24ae0f081e51135 0x24b62d1821d0ae9 0x220c10d814f0221 0x24be49682e105be) (w 0x24c63ab84930ee9 0x854499c9290a91 0x24942a449359246 0x129a49bc92910ae)) (q (w 0xbb4204893987b6 0x27c004493b91d6 0xc3449fc40f127b 0x24ec1ce807d0a56) (w 0xe0602183810fc6 0x1f7c04f89370791 0x6d418682e3081e 0x229413749378a56))) (q (q (w 0x79c0b3828d0b3a 0x1dbc3bb86e90aaa 0x1c443b987030e4a 0x1672452c5b30b5e) (w 0x15540b3828d0c4a 0x1d443ac86e50e42 0x124c38687550dfe 0x152c1868523114a)) (q (w 0x37c04e892f081e 0x11e449b8009013e 0x16bc498893b1022 0x12a41ef844f0086) (w 0x3d41c084ab0856 0xe0c49f4381911a 0x223407a80430702 0x136c0dc81348703)))) (q (q (q (w 0x27412d840f0476 0x10c0048859013e 0x24f4204462581ea 0x10c3128381085a) (w 0x99a1c0c88d01ea 0xb8416f8625829e 0x220c0c782e290b3 0xe02446c859056e)) (q (w 0x81411d4381905a 0x12a44918835111a 0x39c06e83bf088e 0x20d6215842d07b2) (w 0x229638884930e19 0x247a497c4ad0a91 0x84035840f106a 0x8c206800500ee))) (q (q (w 0xe0406280f500f2 0x20d60fc823a8703 0x24c62558363094d 0x24de17382eb086e) (w 0x20643a584910e91 0xf8428f85a49033 0xdf4437493b85da 0x1d8a437c5250692)) (q (w 0x12443b8493d8702 0xe1249ec93d127f 0x25c07a486f90de 0x1d4c24a87629283) (w 0x251612d82de9287 0x43412b81350469 0x20164028108928f 0x2526171818f05bd))))) (q (q (q (q (w 0x252e2548325094d 0x7624a6c3e10b49 0x238a4a7c94902a6 0x243a4a8c449088e) (w 0x129c1be88e307b2 0x238e49e89510952 0x24f63a884950ec1 0x254636784950d99)) (q (w 0x254e37f84950e01 0x250a4aac5610b49 0x1d8a1c0c38111c6 0xd417648e3927e) (w 0x24fe04d80ca806b 0x1272185c31f0615 0xbac243495790a2 0x1d407a4485890a))) (q (q (w 0x25661df8408890f 0x1fba4adc3e50a8d 0x11a42d448919122 0x13b4217858892bb) (w 0x16240ab858c92bf 0x103c18f840892c3 0xd8c1b5808692c7 0x259e0fc855092cb)) (q (w 0x15f24b4c39d0951 0x15543dac5b50f6a 0x25b63db849c92d7 0x10f44b7c65f0d75) (w 0xce431b49718b6a 0x10b420449738666 0x1134023834692eb 0x16ec14982d0868f)))) (q (q (q (w 0x85c2a1857092ef 0x16fc3d582d092f3 0x7419180388f57 0xec41d486368647) (w 0x23c621888f092f7 0x10f434786950cc5 0x9fa347c33709fa 0xe234ac217043a)) (q (w 0x5e0468089002e 0x1a724bec305081d 0x1a7633285370ce6 0x19624bfc1f90a91) (w 0x260611385d58baa 0x12724c1c38d0941 0x7541714985884a 0x26260a38134930f))) (q (q (w 0x19624c5c2ab05bd 0x16d2360c5b50d82 0x117c4b6498d8d76 0x102e186840a931f) (w 0x1aea4c8c45512d9 0x1ac62da86b10d66 0x18ec17245998b32 0x1adc3d9849a8c77)) (q (w 0x196633986588d6f 0x1b0a0bbc1770fb9 0x1aee2da82750bae 0x18623d9c63312ed) (w 0x89c36186198c6a 0x2dc12589938b6a 0x10140138408932b 0x2666082896c932f)))))) (q (q (q (q (q (w 0xb8a4cdc28d04e1 0x1afc2da499d847a 0x265c18684048d7f 0x268612f858e933f) (w 0x12924d1c42d1211 0x9409a49a5885a 0x26a611a8237134f 0x8d411b810d134d)) (q (w 0xda41b284a4934f 0x24e61ec89389357 0x15224d6c25b0469 0x26324d7c56503e6) (w 0x9cc30ec61d0d66 0x26ce0a982e29363 0x13ba46fc33f11bd 0x2b407a49b5829a))) (q (q (w 0x26e62a9859c936f 0xb924ddc3870951 0xcfc22646398c72 0x154410b8574937b) (w 0x1adc2da49bf8a8e 0xb9632582e48d6f 0x267a325c6730cc9 0x3e44494665884e)) (q (w 0x187630e82709127 0x159c4e0c4730b49 0x27163db849e9387 0x25be2da896f087d) (w 0x271e25483df0955 0xdd24e4c8110b49 0xc1420249cb85e6 0x273e02180f4939b)))) (q (q (q (w 0xbb24e8c0c50819 0x9742c649d39262 0x52e0a587e093ab 0x182a3f0c3e51259) (w 0xafc42e460b8576 0x24b62e0895690bb 0x21da4abc48b1321 0x172400048778b76)) (q (w 0x172e2e580008b93 0x52000c5c70001 0x17cc08440158bb6 0x176e2fa81088b8f) (w 0x4222f9c5f70211 0x193c1eb41098bf2 0x16d636185b487af 0x179a2f6c6b30bd9))) (q (q (w 0x1aa400a45e78d52 0x17a633985e8802b 0x17822f7c6730bdd 0x18d42f545e18c6a) (w 0x17c631a85f08bd7 0x17f22fac6ab0ced 0x1ab400045f78d56 0x176e35685da8003)) (q (w 0x18f22f9c6930be5 0x19a432645f98cd2 0x172633485c88bfb 0x172a31ac6690c71) (w 0xf744bc45cb8c4e 0x18e616c88708c4f 0x255a31ec2c11101 0x87449a464d8b72))))) (q (q (q (q (w 0x19a61ae84a48c9f 0x1902339c3371395 0x8b43f346778cbe 0x1aa605085488d27) (w 0xf12355c0210475 0xb42354c5470d52 0x197c4c646ad850e 0x1b0e19b89708d67)) (q (w 0x21c627084e31009 0x8dc11a80c31311 0x24d6022817a9103 0x255e002809b1025) (w 0x12a24b8c7af0c51 0x20f41bd49798726 0x256e1ed895a9323 0x272e2a483dd0aa1))) (q (q (w 0x147a4ebc6b90885 0x276e2d489d9832e 0xbc431b49c19382 0x2f400449dd85ea) (w 0xa9c17049df8186 0xb524f1c11113c3 0x26c1e249e592e2 0x172e2e5867a93cf)) (q (w 0x11e44b449e98962 0x27b61d3854a93d7 0x1407449ef83be 0x27ce02a80f493e3) (w 0x24ba4fac4770951 0x1acc220492f83be 0x7ec05e823693ef 0x1f0e0ef87c293f3)))) (q (q (q (w 0x11324fdc29b0b55 0xc2420749fd86b6 0x17417b837893ff 0xece1d9897285ef) (w 0x16723fec7fd087d 0x8f416f4a018d62 0x9fc06f82029407 0x10f43258684940b)) (q (w 0x281e19b82f30982 0x282613082630221 0x2672505c97105a1 0xa345004a0d837a) (w 0x266c299843e941f 0x2dc1fb4a118b3a 0xbd417889729427 0x176c34484e4942b))) (q (q (w 0x176e03580f489cb 0x25ca344c0c301e9 0x1544db4a178162 0x286e12d81349433) (w 0xb8c16f818f03b1 0x287e14082de943b 0x1692510c29705c1 0xe9c20449db93b6)) (q (w 0x28962a9858c9447 0x2842513c2890f49 0x96c0ec4a1188b2 0x255e05089569453) (w 0x1982515c21d0ae1 0x1a7421e4a2d8d36 0x28be011840e8d3b 0x28ae2d28a2b0b55)))))))) (q (q (q (q (q (q (q (w 0xbb2518c0ff1259 0x28d623e8a3388fe 0x253251bc5cd0d21 0x28e6515894d87be) (w 0xf2251dc10505a1 0x28f620684050136 0x151a51fc3a7087d 0x1522520c5670772)) (q (w 0xd3c1ba4a438ad2 0x24c1da4a4586a6 0x22049c3f507f2 0xa8c0884a478136) (w 0x27fe06489fe9493 0xf84525c31f0871 0x2936060854b081e 0xd3e1ac834f09ed))) (q (q (w 0x12721acc3010809 0x8ea3f8c2d10fe2 0x1f7c4d34a4f825e 0xa1c51849a78aea) (w 0x2946184840c9463 0xbb2529c2150405 0x18a416a4a558606 0xf1e04f83c694af)) (q (w 0x8da52cc2eb11be 0xbcc1fa4a5b813a 0x297e0c4893494bb 0x2986174831d1479) (w 0x298e17483011479 0xb42532c1f90469 0x2942458c7b51162 0xc0c2064a67818a)))) (q (q (q (w 0x29ae12e82dc94d3 0x8ec11c82130409 0x29be061812f14db 0x29c6180842f0819) (w 0x29ce11e84110b19 0x29d6217842905d9 0x294253bc04502f1 0xf9447f4a798192)) (q (w 0xf7c1b1879e94f7 0xf1e1e3844c8f3f 0xb4253ec2190221 0xa243f74a7f8512) (w 0x52411781309503 0x2a0e20684dd004a 0x2a162b682590b15 0x2a1e28c829f0b55))) (q (q (w 0x145c2d5827b0a19 0xc9c47f4a89867e 0x14da546c2e91517 0xf1a547c6bd0d36) (w 0x7dc11d48d991b2 0x2a4e10e85729523 0xabe28c82af0b55 0x2a56277810d0ae5)) (q (w 0xeca54bc811094d 0xebc52e43ad875a 0x9fa52ec6c10767 0x154254cc1f902e2) (w 0x11b44aa4a9b8786 0x2a7e0cb85a8953b 0xd7e1b4835f0899 0x3c2550c46f12a9))))) (q (q (q (q (w 0xd7c53a4aa38322 0x7d42a54aa5877e 0x2a945504aa78aca 0xa842414aa194ea) (w 0x2a962b089550b4e 0xb72554c4ad0a19 0x7e44d44aab852e 0x2abe18e84aa955b)) (q (w 0x13ba508c28d1421 0x15ac4844ab182a6 0x14642d34ab385d2 0x284e20b8a12956b) (w 0x2ade2d083270b11 0x2ae617685171455 0x120a353c6a70939 0x4642614abb85d2))) (q (q (w 0x97416f4abd89c6 0x18d4350855c957f 0x2b061ae88e48abb 0x2b0e1e080c10811) (w 0x2b161dc85630a8d 0x1aa2563c3c10811 0x8540ff4ac9896e 0x2b361ae88fc9597)) (q (w 0x13f23e0c7c10afd 0xf641e44acf82d6 0x27c04b897c95a3 0x4c60a3813092fb) (w 0x16a42d2836513b1 0x2b4e175851e93b3 0xfd256ac3af07ed 0x15543d54ad7875e)))) (q (q (q (w 0x2b663fc82728f57 0x23c42168467078d 0x2b7645d80f495b7 0x10cc56fc8110951) (w 0x2ae64088ab895c3 0x12a2571c1df0469 0x15b42c64ae588d2 0x2ba61f282ec95cf)) (q (w 0x2bae2d2879f0b11 0x12aa576c4331021 0x15a42d44ae195c2 0x2bc62b485a695df) (w 0x2bce33386190451 0x10cc478881112f1 0x2bd61c988f092f3 0xb7a57bc2630b1d))) (q (q (w 0x64c2d34af98436 0xb7c1f28a9295f7 0xf842b94afd8b1a 0x162a580c58b15ff) (w 0x2f41024b03843a 0x1302582c2350472 0x1c407a4b078966 0x2c2e0128a469613)) (q (w 0x83a586c3070819 0x5040c2835707a6 0x1c6a0c2c0ef01da 0x114004420f84aa) (w 0x11543f98a8086af 0x1fce146859e87a7 0x1fc621282550fe1 0xa4416882110b39)))))) (q (q (q (q (q (w 0x6fc0e185c68523 0x11e423a82ec9503 0x28c622b8a30961f 0x936141824d05a1) (w 0x4c2588c4730b55 0x151a098c0210362 0xf120d8c3e107b2 0xebc4314b1387b2)) (q (w 0x2540f5486395ae 0x23761ef88dc812b 0x2c5618f8027061d 0x10da4f3c3d913cd) (w 0x26441d94b179296 0x275c1d9499185e6 0x1ae41fa49d7875e 0x7d413f4b198886))) (q (q (w 0x2c761f084369637 0x278258fc39b0951 0xa8c16f49e183a6 0x2240a883229643) (w 0xa9c5244323810a 0x63c0c985aa9647 0x7d42b28548964b 0x3d4011840c964f)) (q (w 0xa5c14a81109653 0x2cb604e827e9657 0x9ca597c0070195 0x29ec2c44b318502) (w 0x23fc54a890894f7 0xfbe1f7853691ff 0x103254ac2170405 0x692585c4051616)))) (q (q (q (w 0x2b442064b338c12 0x2cde0628008966b 0x39c45f80e30fae 0x2259cc72701ea) (w 0x85c0ff4b3b8132 0xb4259ec5510a8e 0x16bc1438245105e 0x314415482f8b66)) (q (w 0x225c07080f5167f 0x3840044b41904a 0x225c5a0807300ee 0xefc2a84b418a5a) (w 0x151c10b85509687 0x7fc2a84b45877e 0x225a5a3c3bf168a 0x27c40d4b498a52))) (q (q (w 0x1c9441786e89697 0x2b4447885701b2 0x414162862f01ea 0x18ba5a6c3070c5f) (w 0x2d2c207462f818a 0x9145a6862f01ea 0x1dac3eb8897023a 0x2d244608b410e06)) (q (w 0x206c03c89128c5f 0x225c5a080c701ea 0x103a5a5cb490fae 0x223c1c1c09f0706) (w 0x1f5c44b80751036 0x59c292876e969b 0x185440e87251086 0x3d4056823d0452))))) (q (q (q (q (w 0xb825a7c11d0b66 0x16cc0de819f1662 0x1dbc0b381a29663 0x2d3c2d985251662) (w 0x1854308881d0ff6 0x4742d9823d0452 0x1c9407a80ad0e06 0x19fe33f8272969f)) (q (w 0x2d4e0b38b518346 0x6f414085250ede 0x1c945a782e305be 0x2d3407a80c510ae) (w 0x1c4408e862f0e82 0x1c0c5a488c11696 0x1f5c44b8b410b66 0x14945a9877a8c5f))) (q (q (w 0xb8c16f81bd0502 0x2d0438288970b66 0x2d2e317848b1672 0x68c421cb311085) (w 0x1fec292877b02ce 0x8a430a8611103a 0x208459c8b4b047a 0x1f5c2d980c5017e)) (q (w 0x1c1408e889706da 0x20865a0862f0916 0xe0e07a83831035 0x20863eb88971042) (w 0x225c41080ad0705 0x31407a43838fae 0x8dc50d823a9043 0x3d440d8079013a)))) (q (q (q (w 0x1f5c44b8b41018e 0xe0c3894a1b9692 0x122c5a488c11436 0x3e441743838c5e) (w 0x36408e86eb105f 0x31406380090e26 0x206c07a8b39015a 0x18bc24587050fae)) (q (w 0x23041c187411682 0x8ec389481b9692 0x17fc0d38113023a 0x3f414387ef0c52) (w 0x27436986eb038e 0x15403888bf01ae 0x230440d80bf01ea 0x225c2d985af1692))) (q (q (w 0x18bc24587050fae 0xe0e1c187411682 0x18be14380fd0fdd 0xc1c47683d90819) (w 0x1f5e2d988ee8e0b 0x9c240dc0790d11 0x95c10248979166 0xb7a459c23b0472)) (q (w 0x123c3a948bf829e 0x39407088170efa 0x13bc2c548c18706 0x230646080f491df) (w 0x214c0b382870d2d 0x1a5e2d985af01ce 0x1f5c40e87fb1085 0x8a40b386150c22))))))) (q (q (q (q (q (q (w 0x1a5c08e88530e82 0x14a43b0875f01ce 0x20941c185b30a4a 0x3ec2468b410e02) (w 0x4745a846978efa 0x214c3b0875f02ce 0xa040de85250a52 0x209c16f82e301ce)) (q (w 0x20941c185b3047a 0x1df42468b410e02 0x1a5c06e86e68e03 0x123405683830e02) (w 0x24061870f0efa 0x1df4246838301ca 0xe0c4608b3f1182 0x8da1c1c38301c2))) (q (q (w 0x4340a48697840a 0x226a380ca6d026a 0x120a08bc11f022e 0x1f5e2d485a706d2) (w 0x14ea412c54904f2 0x12dc2a8482783ce 0x214e44f853a9087 0x892460c6090345)) (q (w 0xc842064a1b83ce 0x17c0d34b318656 0x102401188d49673 0x8453648d5881e) (w 0x15842a34b3f8e02 0x2cbe0018b2e9683 0x2b8a5a4c529096d 0x175c0d1826f0226)))) (q (q (q (w 0x30c59d4b4b8c12 0x1de259dc239046a 0x51c3f54b4d823a 0x4d408687eb8216) (w 0x2d3e11b82350186 0xafc0f0828b04dd 0x12ac23a890e8517 0xe061c0838296a3)) (q (w 0x12a25a9c5291031 0x17a444c4b559582 0x296e05e8a5a96af 0x20325acc51b0b55) (w 0x2bd4254497992f2 0x2d761c184a716b7 0x226a5afc31f061d 0x14e2024c0490096))) (q (q (w 0x15844bf404b895e 0x143413b81fe96c3 0x16942d3835d042a 0x9e42d442778a2e) (w 0x1aa42c587e7088e 0x9dc1768a750656 0x15842a485470142 0xa7c2d342778362)) (q (w 0x1f9c10981110a32 0x28413b858d12c2 0x9de2b085490a8e 0x6a25b1c2f306f1) (w 0x1bf438546058c0a 0x19343be46fd8f5a 0x20da3d6c7970ee2 0x2d343894837823a))))) (q (q (q (q (w 0x2d364c786f08e27 0x12a421a4b658f2e 0x6c43548b67888e 0x1eb25b4c32b0a8e) (w 0x9dc5b4842d077e 0x9e416e86fd0822 0x1524050810d03fe 0x149c2c384ef02a6)) (q (w 0x1df23d6c5470656 0x2da63a086d9020e 0x3d4021800900d6 0x6c4354842d07fe) (w 0x2dae2a485470142 0x1eb45b583bf16cd 0x4340ff827905ba 0x13bc0a985490142))) (q (q (w 0x151c0d8832b0b0e 0x2d9e07386a88f5b 0x2dae0d88383085a 0x1eb42c580e70fcd) (w 0x2db62a385490142 0x1c1a45ec8bd0e0d 0x1af25b7c8bd0586 0x1c1c3cb82c30b72)) (q (w 0x1e145b785d10efa 0x1aa421685270e32 0x8f43f38b6b16da 0x77c13b87ad0b16) (w 0x6c42a485470142 0x2dae22f849c8f5b 0x5e25b6c3250869 0x11413e81ff021e)))) (q (q (q (w 0x23c43e283650a1a 0x151c05083bf16da 0x1eb429381b10a92 0x1ac01541798a46) (w 0xaa099c1330057 0xcc099858b136a 0x2c9c0bb81710222 0xff41ff85270a92)) (q (w 0xd6c28683a50a8e 0x1aa421683a106ca 0xc9429281b102f2 0x23ba015c5230f5a) (w 0xac0ff87e7021a 0x28429187ad064a 0x2cda015c5490a8e 0x2cc43f3803381c6))) (q (q (w 0x2842c685231212 0xac2c485490a8e 0x1e14179837a8267 0x4cc5b341778ea6) (w 0x1f9c291890905d2 0x151c050802b0b1a 0x22e42da402b8a92 0x5e60c5817c8267)) (q (w 0x4da13ec07701e9 0xdda09bc1bb0a56 0xa5c08843a18cee 0x111c1ed83c8874b) (w 0x169c1f285708f5b 0x12ca477c5ab1173 0x272c3ef4b278bea 0x1dc0044b378a92)))))) (q (q (q (q (q (w 0x15f25b6c07316cf 0x38c00446a78d4e 0x1f4e3e9871e96df 0x2a1a5b8c21904fd) (w 0x22e614f85191172 0xf12543c29f1409 0x230c2b84b7387b6 0x2dd61b4851e9187)) (q (w 0x16925bbc5a90b4e 0x27411d4a9f953e 0x2dc61098b7096f3 0x2dee0a781490375) (w 0x1d4a2b7c8c30add 0x115c37b48c38722 0x215c3934b7d88aa 0x2e064ff88d496ff))) (q (q (w 0xc325c1c3bf01d1 0x27411d812d0a5a 0x27c2078409063e 0x204a5c2c0c70012) (w 0x27411d8b8509b6 0x31c004809f081e 0x2e1e07d86e0970b 0x1dd25c4c4250de9)) (q (w 0x1f6c3e94b8b884a 0x31c4e78b848fa7 0x55c59884f08fb7 0xc2411d854509ba) (w 0x31c537812f13fe 0x84c11d4b85800a 0x2e363e982690256 0x1dc0dd852702f9)))) (q (q (q (w 0x96c0a781490fa6 0x3c25c7c0030216 0x444475819108f2 0x64c286852e9723) (w 0xb9c1a281110312 0x278c16c8b910872 0xefc1dc80e90156 0x8c5c0840d0a8a)) (q (w 0x22cc45380f500ee 0x2e1400280030476 0x1f6c5c78b8d04ae 0x1f6c06388db018e) (w 0x10242c285469167 0x97413e87d293c7 0x1f6e06387db1166 0x1f5438f82bf0e15))) (q (q (w 0x1c9c22b86e08fab 0x233646681369167 0x1f6e15f87db0e31 0x12c25c2c63f06ed) (w 0xdd233dc5cd0cf6 0xd9c0784375866e 0x5f25c6c4790952 0x235a5c7cb7b008a)) (q (w 0x1f6c3964b918782 0x4de5bd81368fb7 0x215a5c9c12b0475 0x37c5b680f5018a) (w 0x225cbc7db172b 0x1f6c07180df11b6 0x236e5cb86fd018e 0x2e66033806b0011))))) (q (q (q (q (w 0x1e40118b351701 0x2e6e07180e70012 0x31c46d8a91106a 0x3d43ed8b970dfa) (w 0x236e5cb86fd018e 0x4425cec0c701e9 0x13742974b9f84c2 0xf2413f85450056)) (q (w 0x10341ec85850b0e 0x3d40988023081e 0x39c06f80c5114e 0x974170818910ae) (w 0x1f6c5cb8a09052e 0x142c25b413191b6 0x20d413f8b37025e 0x117c3bb4ba183f2))) (q (q (w 0x1a9a5becb7d0dd2 0x762353c5b30b62 0xf641e488351106 0x84073840f081a) (w 0x31407a806b0046 0x7625d1c14f01be 0x225d2c14f0312 0xa6c17080e31746)) (q (w 0x37c09888db172e 0x2e845684ba38fb6 0x2dc442c840f081a 0x2e8c06f813111b6) (w 0x31407380f50046 0x2e9417041318fb6 0x1ac46d8b970262 0x1c62098c0c501ea)))) (q (q (q (w 0x8ec46dc7070586 0x3d4010813104f2 0x4c63ed8b97018a 0x129c5cbc9310911) (w 0x101426a899e9743 0x1f6c09888569747 0x1f6e2b085a68263 0x20c045836700a5)) (q (w 0x2e9608781d886cf 0x6ea5d3c05f0d8d 0xb7a5d4c2e104f6 0xccc4bd4bab852a) (w 0x6bc5b84bad8672 0x2ea4425829505be 0x5d45ba4ba9804a 0x9fa5bac5a90b4e))) (q (q (w 0x10442554baf853a 0x1c6415d87409763 0xa545b882de9767 0x27b62a989ec976b) (w 0x2403b8ba901e9 0x236e5d980e311b6 0x2ea617382e90911 0x1e0246dc0df11b5)) (q (w 0x2ea44a5478196fa 0x2ede13182e29767 0x2ec25dcc21b16ed 0x1b40dd4bb1870e) (w 0xe741cf82ec80db 0x204423684829777 0x2ef61f28a3506c6 0x16345dfc32b1369))))))))) (q (q (q (q (q (q (q (q (w 0x26d42c74bc18b16 0x2f042b983e105d2 0x26d614d82dc8ae7 0x2ef62d38bbd0b55) (w 0xe0c2e082bb1331 0x98c4da4bc3892e 0x2f1e304865a978b 0x13025e4c3370881)) (q (w 0xab42d443ef87de 0x55c19584f0855b 0x59c27c44f18b0e 0x2f363fa81a69797) (w 0x20125e7c4e905d9 0xad2017c031005e 0x8d2159c2b3021e 0x14a427742b584ba))) (q (q (w 0x170412289e497a3 0x1ef435f4bd3820a 0xb044fb47bd895e 0x2f5620c873093ef) (w 0x1dfa5ebc25d0b1d 0x1d725ecc419082e 0x96c171475d884a 0x2de25eec1cf17b7)) (q (w 0xc9c5744b79817a 0x2ba62558931094e 0x85c2a180a10409 0xba417583a297bf) (w 0x2f643ae876697c3 0x2f6620b87488ebb 0x6ea5f1c2170469 0xb725f2c125039e)))) (q (q (q (w 0xc844cf4be78366 0x8745f34321880a 0x72c15482dc97cf 0x2fae0ea811097d3) (w 0x109c4874bed83a6 0x23ac2554bef8952 0x2fce5dd81d897e3 0x279a5fac42b11b9)) (q (w 0x27c3d649e787fe 0x1ad62db86b48f5b 0x2e4a56ac49115a9 0x124c3394b938192) (w 0x29861928a608ce7 0x9321d9c4930765 0x43c45c424d8572 0x28ee2e08a3a9173))) (q (q (w 0x2972537c00514dd 0xae45184a5d8926 0x2e0600f8b809463 0x25aa48dc0031235) (w 0x124c347496b8b6e 0x1fde2dd87f68d1f 0xf4a4ebc49313ad 0x16f43f843d38916)) (q (w 0x2c662488b188fe3 0x289a148c5bb0521 0xaec5e94a278572 0x2b6e2188ada97a7) (w 0x281a4ccc5c11331 0xb045a54a07892a 0x284e2468a129697 0x2a2256bc49115ad))))) (q (q (q (q (w 0x122c518446f88de 0x1b0e24986c29463 0x1fc21e9c5c107a5 0x124443147f1820a) (w 0x264624a899090c7 0x1e92513c5bb144d 0x63428f4a89850e 0xe4402f837897ef)) (q (w 0x219a246c48d05e6 0x220c5554bf98b66 0x11c224834897f7 0x233e4e588ce97fb) (w 0x29b2517c01f145d 0xa4c3fb4bff8256 0x5e60bc81ba9803 0x6ea15fc2bf0e31))) (q (q (w 0x14b438641bb919a 0x300e25784c2919b 0xb724f8c00313e1 0x1b72602c257054a) (w 0x1b92603c7590722 0xb72604c6c50722 0x23c44ea4c0b84ae 0x303e1ad8344981b)) (q (w 0x304610280050269 0x304e3ac82f30f15 0x103260ac215046d 0x7c11c4c17861a) (w 0x306e0968bc09833 0xafc60ec25d05c5 0x30860dc80f4983f 0x1d02611cc1b0471)))) (q (q (q (w 0x1b8a60fc2b9183e 0xae43a04c2581f6 0x1cc0ee8110984f 0x96c53680c30012) (w 0xb8c170892116f2 0x77661382bf04d6 0x2d9e07a89cf16cd 0x2cdc08887e11029)) (q (w 0x96c5b3822d0a92 0xb8c170892116f2 0x309c60f82bf03ba 0xb8c61341dd9252) (w 0x307c1178c20983f 0x12920eec2bf03ba 0xba417583db0746 0xb040ee8706845f))) (q (q (w 0x287e11e8a1e83bb 0x152260fc05d00fd 0x51c5824c2189ae 0x140618696984f) (w 0x1a5e5828147026a 0x22160c2c10e0d 0x4ac0044c298186 0x1bc07a4c2b9676)) (q (w 0x30be15885a8985b 0x72c618c2570221 0xcdc2214c33829e 0x1d942aa8768986b) (w 0x30e619b84fc986f 0x2f94088825705bd 0xafc31c81b5035e 0x77415c87410396)))))) (q (q (q (q (q (w 0x24d443f41dd8582 0x7e459b42b9821e 0x233c09484b6857f 0x109422f86a68583) (w 0x2f9623c88ea8c73 0x2ab6556814714c9 0x2aaa61dc1ef0221 0x15543c94aab8396)) (q (w 0x11643ba4c3d8f2e 0x6ac16e4c3f8dea 0x12da0d5c29510fe 0xf9447f487f8a56) (w 0x28c05280489883 0x151a024c0ef01da 0xefc4cb40a3877e 0x8ce093823281df))) (q (q (w 0x8da621c18905c1 0x31160fc8a65004a 0x940938c3b046d 0x2ee60878bb8988f) (w 0xa5c0b887cb1171 0x312620c8ad49173 0x2ddc4778ad30ae1 0x15ac1ef858c95a7)) (q (w 0x30660108c189897 0x313619383250b1d 0x16cc22c87fd0d69 0x64c47747fd875e) (w 0x19446244c4f95a6 0x16dc35886b48ca3 0x10fc4f6859c98a3 0x1f3c3d7864b0d5e)))) (q (q (q (w 0x314e5808bd693db 0x13ac2c58aff0b1d 0x98c2c54c5584c6 0x31660f3822698af) (w 0x2e7e2c58c57173d 0x315e12c825f0221 0x12aa62dc4ab0705 0x9942c64c5d885a)) (q (w 0x318604f854a98bf 0x1c32631c25b0221 0x68a632c74f023a 0x162a2ecc5390bb2) (w 0xcdc3b54c678ac2 0xa6c13f4c698e9a 0x31b614d85a698d7 0x174a47ec8fd132d))) (q (q (w 0x77450d45d3823a 0x31be0ee87b89437 0xdda638c2a505bd 0x16d23fac1a50fea) (w 0x4743c448c19182 0xc943ce471b8e36 0x77430e4c73863a 0x130c2a9892e8c3b)) (q (w 0x1744340857b0c16 0x7d4521492f8f52 0x31de1f087de98eb 0x2bda63cc1e50455) (w 0xebc4134af789d6 0xbcc19b8782904f 0x1d0263dc37906ee 0x4743c14c7d9192))))) (q (q (q (q (w 0x75e0a781d698ff 0x2792640c5bf0f29 0x74417049e5848e 0xa5c0b787ca9907) (w 0x11bc2938a7682df 0x236c390446f8a1a 0x7e42a54c8583ba 0x32260e982e0990f)) (q (w 0x21ba479c10f11e5 0xbfe487807905fe 0x28ea437cad90881 0x10844c14a3b84aa) (w 0x4e00981229307 0x20d2091c69909f1 0x7743d74ad98042 0x323643884c29917))) (q (q (w 0x10da647c39b0955 0x11d45dd4c9187b2 0x272c1e24c93894e 0xe444e24c958aa2) (w 0x110264bc6e708be 0x32a27ac59f09ea 0x9842c6459f812e 0x9845904c998aca)) (q (w 0x85404e81fe9937 0x327e32f8a3e993b 0x157a650c457087d 0x17dc2e3455f879e) (w 0x2c5e58b84a68bef 0x1a0a1f1c3e301e1 0x15842d4468383ba 0x32960f3861c9947)))) (q (q (q (w 0x329e04b8b2f01d1 0xb7a654c2a90221 0xc5c2734cab84c2 0x24aa273c4c3098e) (w 0x59408d8cad822a 0x108424d4caf82ba 0x32c612582288843 0x4ce0ee81670265)) (q (w 0x222a44bc1dd112d 0x23c425548839106 0x2ce608e8b389967 0x12a4255847911e1) (w 0x14e42af853c996b 0x32de25a82768abf 0x13f427c83510a29 0x32ee1528ca89973))) (q (q (w 0x2e7a65ec1bd034d 0x5740d14cbf89d6 0x330e05081fe9983 0x1372662c585094d) (w 0x7fa663c5230976 0x7cc4d44cc9854a 0x9ce0ee82729997 0x33365e082170ae5)) (q (w 0x333e10d82190b4d 0x2ac2668c4af0a79 0x2ac62fd8c670656 0x319c651832b1469) (w 0xcac2c64cd38bf6 0x2a16542856d09de 0x43c2b6821516ed 0x335e0f98a4299ab))))))) (q (q (q (q (q (q (w 0x2dda28aca370a29 0x27cc3ec4a378ada 0x21c24f9c60903ba 0x8d21a9c3d506a6) (w 0x22da1eac2150432 0x49458248b7866e 0x336e1ee834699b3 0x27ac65a88f11925)) (q (w 0x337e47884a699bb 0x2042670c4a9073a 0x338e5708ce1073e 0x19fe0b3867f0fb1) (w 0x33964ef85db0011 0x339e0888cbb1911 0x7b20e4c1c905a9 0x1b920f6c6350c1a))) (q (q (w 0xbcc450460d8526 0xbb4276858e99d3 0x230e46186d899d7 0x10d2676c4eb0221) (w 0x16342c583df0656 0x280622a8a0099df 0x2342107c245041d 0x158435448d1848a)) (q (w 0x24d649a827e99e3 0x33ce39a805f0d95 0x33d636e84550da1 0x33de37882930f2d) (w 0x2f3608e8bcd16c5 0x2c1267cc1df0c39 0x8f411c4cfb8252 0x33f60d382d50226)))) (q (q (q (w 0xc3267fccf705a1 0x22541154d018006 0x340e2468788912b 0x341625b812f0011) (w 0x10fa210c38d0841 0x15fa683c441075a 0x34262e08247082a 0x218241cc0551071)) (q (w 0x3fc5444861857a 0x2843f34a898b82 0x33aa685c5470a92 0x15942c54ceb9566) (w 0x343e2a0858a9a1b 0x300a688c1890221 0xa6c5694d13823a 0x32f665e82e29a2b))) (q (q (w 0x325e3678c970ed1 0x345e394848d0d91 0x2dda68cc4eb1975 0x1e5a68dc10f054a) (w 0x59c3c64d1d8b72 0x4345d24d1f8e5a 0x348614b8c88974b 0x1e12691c1050e81)) (q (w 0x10943ab4d2585e6 0xe4421286da9a4f 0x34a624e849f1a4e 0x1b12695c8c30f71) (w 0x3222696c0fb0206 0x10943cd4d2f8552 0x1b9422f87589a63 0x34d620b87689a67))))) (q (q (q (q (w 0x2eda69bc1d30221 0x29946294d3983aa 0x96c086814702a6 0x125c3d3849c9a77) (w 0x1b423dbc7b71a7b 0x1b9269fc74b00be 0x40c67a4d4181f6 0x1d7446186b719eb)) (q (w 0x3ec3784d43892e 0x351e1ea8b049a8b 0x340e36d8d030ecd 0x1da43b38c370b39) (w 0xb6e0e982da986f 0x17ec0d884ed0869 0x32ec651443598ce 0x2a626a4c56119de))) (q (q (w 0xa446b4d4b852e 0x15426a6c239081e 0x343a6a7c2b509ae 0x133c3ce4d0f8992) (w 0x136c2074bd797ae 0x8c420084dc89b7 0x343c0518bd70b02 0xd1a118c3bf1a9e)) (q (w 0x16063ef82eb07ca 0xb6a3efc25718c5 0xf842a642db854e 0x5345ef858a97af) (w 0x343e11b82391a9a 0xb6c6a7ca4905bd 0x43416089ac85b7 0xafc26b84b68583)))) (q (q (q (w 0x7e411b883504ba 0x1e5c4b587929aa3 0x1ccc0b387909aa7 0x33ee0868cfa9aab) (w 0x2e126a9cd530f29 0x279a5c2c66b0722 0x352411c85470462 0x17ec27584d10992)) (q (w 0x10e2118c56118ce 0x103c18f84d51482 0x2bec5bb4d498812 0x17ec4f3854695f7) (w 0xaa455a4d578ac2 0x1024525840e9ab3 0x1f963f282389497 0x16ac2b8851b19b5))) (q (q (w 0x15bc6ac451b8b52 0x1c922b7c2a90a32 0x311400448b39166 0x259c088895704b6) (w 0x14bc6a5850b19ae 0x336e14d87cb008a 0x8dc11c81471875 0x12dc15f4d5b936a)) (q (w 0x10041854d5d9532 0x14a426e830b804e 0x8e415a858b0a82 0x357e0948af709d6) (w 0x29aa6b0c19303b1 0x2c126b1cba5043a 0x8544d44d658ae6 0x75466582b69acf)))))) (q (q (q (q (q (w 0x332e16f82e31292 0x30464d48c111609 0x12a6b4c1f30221 0x12e3c9878d187a) (w 0x148c42782b90221 0x213e532812903f2 0x299415c84d7119d 0x4426b5c52303f2)) (q (w 0x1d8a6b6c00902de 0x2faa6b7cb65082a 0xb7c1718295052e 0x4d400180e897d7) (w 0x31c6a68239077e 0xd040044d7193f2 0x301c22f8c088683 0x30264b687b9180f))) (q (q (w 0x34a4698845f1711 0x1ebc3358d2d1812 0x40c2948d2a9813 0x8e4063875d0db2) (w 0x28740948d5f092e 0x7743964d298336 0x1d8a694cd291a57 0x31c3f24d31882e)) (q (w 0x2cea3f2c4110eba 0x350c3dc4d5f81b2 0x35ce6958d439186 0x287417181471abd) (w 0x345c3904d5f8336 0x34b45b24d178e46 0x35c26bbcd5f1aeb 0x325a687c0c71a1e)))) (q (q (q (w 0x1c8a64bcd2d082e 0x325c5ec4d79882e 0x357c2928d0f1aee 0x325e695819b1a52) (w 0x31c6b887eb0471 0x345a687cb4f03e6 0x19bc3228c0903ba 0x325c687875d0942)) (q (w 0x34a424b85251186 0x19be6af8d2d0336 0x1bc264bc19b0a5d 0x1b9a24cc499141e) (w 0x12644e2845f082e 0x34d46bc858d0aa6 0x12666968b650822 0x2f7c47687eb0269))) (q (q (w 0x126406382391782 0x357c5a781f3192e 0x12663378d290336 0x34b424b875d16c9) (w 0x32843fc899a8cdf 0x10241d383bf1716 0x1cb45a684111712 0x126433780c70f2e)) (q (w 0x357c5a781df1a5a 0x12666958d290336 0x2c841718c271439 0xb723f5c4990336) (w 0x35945a78ba5042a 0x1fe43d38b648ff3 0x314c6b1858a8ff3 0x358c2688b04941f))))) (q (q (q (q (w 0x283c5b284110b1a 0x1fac6958d2d0336 0x1f946ba4b4d8932 0x1fac6958497169a) (w 0x1fac6968d2b0ff2 0x126624b819b0932 0x3643f2cc190011 0x3644fc8c2901ea)) (q (w 0x8746108b4e8fd7 0x74c15b81f307aa 0x1fac0cd82df05c6 0x4bc59d47f98932) (w 0x30c2ed4b3b8012 0x2e266a2896c969b 0x2d343ff4bdf8f02 0x1264694c0d71a2f))) (q (q (w 0x2d3c268858a9a6b 0xadc10a83d5043a 0x2d3e55f82e303a6 0x1bdc3798c510de9) (w 0x1e043ae896d01f6 0x1ff439246f3892e 0x1cbc39887230dc2 0x39437981dd0e66)) (q (w 0xadc60a80c70012 0xb7c171828103a6 0x34d45a78a5b169a 0x12660cd84990ff2) (w 0x22379cb991739 0x1d746b947f981ae 0x374453825d092e 0x126406c87f90186)))) (q (q (q (w 0xa9c55182e08ffb 0x2ac17384810222 0x103451783b90872 0x97412b84970ffa) (w 0x8c06e80d704b6 0x3643fc80c301ea 0x7745b247fd8932 0x1d743fe8d2d0e5a)) (q (w 0x2a8e24c825d092e 0x103c52584d917ad 0x2d3e2a284dc9497 0x10c03e897d0011) (w 0x145c189fe92fb 0x31c07a804312fa 0x2a8e3fe819b1546 0x2f5e002813516f1))) (q (q (w 0x3d460ac04301d1 0x357e1df8a2e9a6b 0x3d402180e90012 0x1cb40ee866f018e) (w 0x66c3fe8aa317ae 0x1ff624c825b04ba 0x2f7a551cb4d1059 0x1a9a6b1c4970eba)) (q (w 0x77439886e101f6 0x27c2a585531ac6 0x2d3411e800903f6 0x1ff46948aa30f02) (w 0x126412e84970eba 0x22419480388d4f 0x1f7c0e980838106 0x96c35380670082)))))))) (q (q (q (q (q (q (q (w 0xca63fe8b4d0932 0xf045618a4b16f1 0xca406386f303f6 0x1ff424c825d092e) (w 0x10469b80828653 0x2f5c353c00900ce 0x66c3fe8b4d0652 0xca624c825b04ae)) (q (w 0x1cc437085550c71 0x18e60ee87330e5e 0x1ff6063897d01e9 0x2004696863916c9) (w 0x66c53787fd0eba 0x126412e823d092e 0x2cfc07a4a4b8652 0x35c60638bd71ac7))) (q (q (w 0x30c45380dd1a85 0x1cb40ee866f1002 0x66c5258d710eba 0x126412d825d092e) (w 0x2e1c31c466f8652 0x3845ef463983ba 0x8f43378d290c72 0x126412e84970eba)) (q (w 0x19bc5a686a70652 0x1a9e24c825704b6 0x27c20484111aa5 0x18e435380c70de6) (w 0x974194866f1a52 0x1d5a194c499047a 0x2ff224cc6db00be 0x774138466f86ba)))) (q (q (q (w 0x9d60ee827484e3 0x266a137c1dd04dd 0x7743ec46a783ba 0x266e24a8b628fb3) (w 0xdd2525c2191771 0x122c65043758926 0x15be087856e96c7 0x260a5c3c10d18a9)) (q (w 0x77433f4983891e 0x221615e88848cff 0x2702210c5bd0841 0xf6411749c188e6) (w 0x21be0ee886e845f 0x20da0fec1fd18c1 0x77435d48378586 0x174e16185d28d77))) (q (q (w 0x2792248c49118f5 0x16e450042bb8576 0x26c60ee89b093cb 0x314a44ac2c31129) (w 0x7745084a0184ba 0x2e3e0858b8e9423 0x12217fc2e905fd 0x12d42a3404981ee)) (q (w 0x2f7e0ee8c589773 0x10824c1c5bd1305 0x124c5e44421891e 0x27062b389c0891f) (w 0x6aa192c3251519 0x16fc15d41ab84ae 0x122e24589e48577 0x11ba17fc00305fd))))) (q (q (q (q (w 0xb0c5e6446f8a2e 0x2a362498d0693cb 0x3d25e4cd030ead 0x1e125cdc0df1736) (w 0x1d8a025c7950096 0x1dc432e879317f2 0x1d7424e8b650cd6 0x240a5b2c4970f02)) (q (w 0x2f363ca8763187a 0x36c0738d2d16c9 0x253c1714b658652 0x253e0cd8b65141e) (w 0x442507cb4d10ad 0x253a5b2c2951a76 0x2dba4a7c329141e 0xb8a4fcc9f9188a))) (q (q (w 0x66c4a7884f155a 0x1ea45e6484f8652 0x34b43c0849d0cda 0x125c3ae823d01b6) (w 0xca4073884f04ba 0x253c5078328929f 0xa5c62187ca929f 0xca4427894f0fbe)) (q (w 0x28bc0118b34909f 0x31c5cd8328929f 0x4bc42a4a0f909e 0x97414b816f1aba) (w 0x7e441a82370fbe 0xca442780c7141e 0x23bc0c98d1482df 0x442194c29b0572)))) (q (q (q (w 0x1f344b6484f831a 0x95c45c8110941f 0xb8455f832904b6 0x5bc0cd829b05be) (w 0x2cd65d28c4e8653 0x283a5cdcba5184d 0x34ac4b64a0f9a56 0x814119800897f3)) (q (w 0x43450780e501c2 0x262c1948a0e840b 0x8ce24b875d02de 0x3940708c290409) (w 0x5bc119898b0652 0xb7c15482a50222 0x754696420582de 0x81408882e31316))) (q (q (w 0xb7c15282a90eba 0x442102c16f092e 0x25b42278233902a 0x283e24b875d1a56) (w 0xb825fec1030d91 0x339c69682ab166a 0x81412d8257141e 0x283e194816f0336)) (q (w 0x81259acc270221 0x5bc507856f0fbe 0xa945d28c0a840b 0x2cd61548b34941f) (w 0x97455f82e3054a 0x8160b78329040a 0x1d4a194c1330f19 0x31ba246c785091a)))))) (q (q (q (q (q (w 0x12da605c72d1186 0x6240bd4c2989fe 0xa6c3e582e101c6 0x51c57183289887) (w 0x96c16f82e30502 0x283c5fc844f0466 0x5bc1028c430e5a 0x7545ed4ae38336)) (q (w 0x2fe612b8c7097b7 0x229a629c98b1a59 0x325462ac009045a 0x12dc2978bd701b2) (w 0x14a446186b698b3 0x205406e844f18b2 0x34b415582e103b2 0x2ff40ee8c5304b6))) (q (q (w 0x310c24b875d15c6 0x1ade0cd816f040a 0x2b8e6978bdb0221 0x1ade0b78bf90d6e) (w 0x18fc3d4857d1791 0x154c24d866b0cda 0x7641578d59089e 0x96c69682ab05c2)) (q (w 0x230c6058c53047a 0x1d74291852519b6 0x125c0b782050d6e 0x5bc5fc8ae30336) (w 0xb8c1188ab0855f 0x125c10282af04ba 0x318c6ad420582de 0x27c446b42319172)))) (q (q (q (w 0x1ade3358d3c855f 0xb840c98b991451 0xa6c47780df05be 0x96c52d47a997f2) (w 0x31c07a8d71167e 0x29bc571897c9453 0x3d45fc87a91452 0x8c462147a9818e)) (q (w 0x1f92118cbf9018e 0x3d43f2c04314b6 0x35841704ae3818e 0x3a42a182ab0b4e) (w 0x28bc01083bf0476 0x3d40218b990012 0x150e571825b018e 0x150c1e08d4917ad))) (q (q (w 0x96c06387a90462 0x814571825d15c6 0x5be0cd849702de 0x1df2102c6451335) (w 0x296c59d423182de 0x2cfe12b8baa8f53 0x28740a382790469 0x2f260cd82df05c6)) (q (w 0x38c13f8c550a5d 0x2f5c17081d90312 0x2ff60cd8bc904b6 0x149447c80e30689) (w 0x6246b08bfd1817 0x39c1d282e103b2 0x95c12d8231126e 0x10da1d2c19b1792))))) (q (q (q (q (w 0xe8a21bc4ab138e 0x36c5d984370a52 0x8c449b80e7074a 0x24dc1d184368463) (w 0x1abc3288724874b 0x194662886b503ba 0x1ddc62481dd0d81 0x2872328c6510e66)) (q (w 0x66c11882e31736 0x2f3464586a48d6b 0x8c435a823d0e5a 0x1ad65ea87228463) (w 0xebc360c1dd12dd 0x2e6e3ba8c3f0e62 0x1c9432e845910cd 0x15f40ee86a50dc2))) (q (q (w 0x15f620c855512d6 0x2e6a433c45918a1 0x774433457d8afa 0x1c8c3ad8b230dce) (w 0x1c8e14087690ece 0x34845ed8c3117d5 0x8544a348678462 0x2f6c5a6819b1822)) (q (w 0x251e11882df10ce 0x25ae15b80d90f51 0x2c8e39284590dc1 0x19445918d1f1361) (w 0x35544d846518f2a 0x1c8c29186510e66 0x8dc05687930502 0x251c4b58b21042a)))) (q (q (q (w 0x63c118886717b6 0x2d3441682df05c6 0x322408846518462 0x27842be8796928f) (w 0x95c4a387230222 0x219c5ed8651047a 0x8c455187930462 0x15f6021807c8463)) (q (w 0x19460618c1901e9 0xf8e23a83e3094d 0x26a2391c18f16c9 0xadc08682150a46) (w 0x28046768d6490cf 0x59c3bd88670546 0x1c9c0ee85b51696 0xa040b7819b0e46))) (q (q (w 0x974171818f037a 0x2802433c231157e 0xada4a3c10d02a6 0x13c48d42db85b6) (w 0x10c40048c0d1776 0x219c52d825d0b1a 0x162c1ea84e9025e 0xb6c10a89a9043a)) (q (w 0x2afc0c78723143a 0x66c12e82e3128e 0x309c171404f8462 0x8c616f829b17f2) (w 0xfe456a82f30ed9 0x15f62be80f485b7 0x13a433c3871335 0xb7c15481110462))))))) (q (q (q (q (q (q (w 0x31aa118c04f17f2 0x313c28c884f1876 0x228c2d4484f91de 0x15bc57d496b894e) (w 0x25ac23985710222 0x8c412d82e10efa 0x32a40278bf902de 0x13c5fc823104b6)) (q (w 0xb8c14d8b348463 0x2fe4118825d157e 0x6243ef404f809e 0xc5c17d42318f96) (w 0x4241fc85f9097e 0x2b402f805b027e 0x1f6446087c10ab6 0x347c20c890313e6))) (q (q (w 0x1e5c3b186d90f1a 0x195440e872d0f2a 0x1af435f85b50d4a 0xe2c40242fb8f5e) (w 0x138c2ad85591336 0x1afc3e087b50c8a 0x1e143a9841900be 0x1e543cb87630db2)) (q (w 0x148c29283a50626 0x5fc0e98d2b05f6 0x8c43be81bd1862 0x251417082df047a) (w 0x2ab217dc16f009e 0xca439643179ad6 0x51c4d681df0653 0xbec16c83170502)))) (q (q (q (w 0x26a225fc19b009e 0x7cc10e83d51842 0xbec16c818f0222 0xf522b8c19b009e) (w 0x17e60f9821d1842 0x266a25fc4bf0ae1 0x195432283f91762 0x17c17986bd0d7e)) (q (w 0x1d8c36c87850ea6 0x8e4056872d03ba 0x5bc5ed81470efa 0x66c17d82d9062e) (w 0x13c25f85230a4a 0x28743f58cca8ae3 0xc5c25f85230ae2 0xbec027819b05b2))) (q (q (w 0xc5e14b87de85b3 0xbec16c82e30e5a 0xa0468f8272897f 0x12fc0ee898d0ff6) (w 0xbec16c82e3062e 0x15c623187f2897f 0x1fce25588c7002d 0xfc41da833913ed)) (q (w 0x2c405a85fd08c6 0xfd408485c7100a 0x13842ad855907f2 0x1f043da865509c6) (w 0x106417986bd0de2 0x1d4c0ee817f054e 0x1d8c39681110f0a 0x148c29287950f2e))))) (q (q (q (q (w 0x8f412d8317097e 0x14c416c892105c6 0x1d82058c2fb009e 0xa6c19441098832) (w 0x51c4d681df0502 0x2c412d82df05c6 0x1f2c68882e085b3 0x121a17dcbf90536)) (q (w 0xbfc64a8009045a 0xca625b852f17ae 0x13c16c82fb0e59 0xca417643b58162) (w 0x66c088881508d2 0x1df449b8afb0ace 0x13c5fc82d905c2 0xca605882df02de))) (q (q (w 0x1d2410483b103d5 0x123c35d89b1087e 0x126469f857b027e 0x1a940b387d91182) (w 0x20744c6865f0f5e 0x1ed209fc1dd0d7e 0x11a409f878f0212 0x5fc0e98815089e)) (q (w 0x77419485290222 0x5bc10f877d076a 0x8f416c8bf90a62 0x2bec2a981bd05be) (w 0x32a4058804f05c2 0x4260588bf905b2 0x77c39682810c39 0xb7c1718147135a)))) (q (q (q (w 0x148c2928cdb04b6 0x66c058804f0212 0x1d8c4818794827f 0x35642a987af0d4a) (w 0x34dc0ee819b03b2 0xb7c170823d0e5a 0x148c2928cdb17f2 0x66c058804f0212)) (q (w 0x2fe409f8ca9027e 0x7dc004404f8162 0x42620c875e8163 0x2cac6958d6f0ef9) (w 0x77431c8726827f 0x2cac61982de83d7 0xa5c63142d9839e 0xb6449082e105c6))) (q (q (w 0x1df216cc04f0e0e 0x1e5409f83299a5a 0x7440e78c3305be 0x1d740f58d52827f) (w 0x4fe09f82e3047a 0x73c09f8c331a9d 0xa9c63141eb8396 0x7ac49082e105c6)) (q (w 0x13c38382d9027e 0x28444168770827f 0x1e4c3cb86f10e5a 0x263435787fb0cbe) (w 0x30cc3288d2b0f5e 0x292416c804f0e0e 0x72c0e78c3305be 0x30da0f5c04f0e0e)))))) (q (q (q (q (q (w 0x129c22786b10832 0xa046958d530822 0xb8416c813f0f2a 0x4fe0f582e3047a) (w 0x7ae16f823105c1 0x7ae0f5831713f1 0x6ae46781ab14c9 0x8c609f81eb1a55)) (q (w 0x7440e5864f056d 0x7ac38382e305be 0x15c216cc13f009e 0x15640bf88710a22) (w 0x240c088857f0ab6 0xb6411e825704b6 0x1ebc35786a50de2 0x1cb43c287970462))) (q (q (w 0x7ac38385270f1a 0x1e5420c813f009e 0x72c524413f8ec6 0x7ae17182df039e) (w 0x444118c2a7107d 0x7ac12b825b05b3 0x14ac0278707027e 0x2b8c09fc04f0e0e)) (q (w 0x24c447e84a683d7 0x38c2088bb30012 0x2f5c0988d5301ce 0x5bc3be813f047a) (w 0xbb218bc1eb04b6 0x129c23a846b14c2 0xc5a1dac9310956 0xf2218bc70701b6)))) (q (q (q (w 0x2e6446a80e7045e 0x31c3be80f501be 0xae44674499827e 0x27e225fc1f9096e) (w 0xc5c25f8d4b0fbe 0x12fe0958856862f 0x138e06381310472 0x1ec06d8c090931)) (q (w 0x138c06f80f50de6 0x126618b813f018e 0x126415f81f90355 0x6ae18b8527096e) (w 0xb7c34b810d1acd 0x6cc536431785c6 0x212c09f81f1018e 0x31c11b41f18356))) (q (q (w 0x6ac09f831703e2 0xf340898c8c83e3 0x77c0f18a8f046a 0x166c2888513095e) (w 0x1e34025872d18a2 0x1a043c28793187a 0x263435e86af113e 0x1e541408d2b0f5e)) (q (w 0x7c40d582dd0f2e 0x1444231859883e3 0x78c1da88710de2 0x1cb43d3857b083e) (w 0x1e5c61e878d0096 0x4440bf87850f26 0x354c352889f0822 0x4fc69587af131a))))) (q (q (q (q (w 0x96c12b823d0356 0x16020f8c79503e2 0xc5e05183bf0a5a 0x1dc422c84f51361) (w 0xa3431e8707062e 0x16d42eb878d0f2e 0x263432f87af0d5e 0x1545ce431783ba)) (q (w 0x6f40e587070fb2 0xc5c37882a705c2 0x4440ee85b50c12 0x95c12d878d0e5a) (w 0x6ac25b813f03d6 0x149c4d441eb83e2 0x63c0a382b7042a 0x7ac16f82e31a8e))) (q (q (w 0x149468741f18356 0x6ac09f81f10a4e 0x149c6b841f183d6 0x96c0f581ab027e) (w 0x27bc21f431783e2 0xed630d865d04e2 0x12aa20fc3b9133d 0x118e2158bb318e6)) (q (w 0xefc46f88eb133d 0x27b40ef86a68933 0x118c24c877108b2 0x1df414685b50bae) (w 0x4c4292872d0de2 0x1c1c0b7813f03e2 0x6ac0f583170a4e 0x43466c41ab8f2e)))) (q (q (q (w 0xa9c0e582dc83e3 0x8c5c688fa862f 0x35c07a857d0156 0xb840c883e3018e) (w 0x1df408882a713c2 0x6ac571825704b6 0x1c1c0b7813f0a4a 0x33ea0d5c1eb0a4e)) (q (w 0x3046b641eb84b6 0x354416082b90192 0xb0629181f90a56 0x29421f1c3bf0899) (w 0x39c4be8b8115a2 0x31c06f80f50de6 0x144609f81ab0a52 0x1bcc5bc809f09b5))) (q (q (w 0x15c653780c70ffa 0x1446288813f0356 0xb8c0c785f9056d 0x2e0c517457b85be) (w 0x15322bfc043000a 0x7ec20784d918ee 0x241e08b791586 0x31c07a80430afe)) (q (w 0x1444160857b09b3 0x6ac29581ab027e 0x13c45a7823a8a9b 0x294409783090af7) (w 0x36407a8009145e 0x15fe0638ae301ae 0x14421acc35905d9 0x15340d5813f0afe)))))))))) (q (q (q (q (q (w 0x1ff209fc1ab0a56 0x15fc26c41ab94de 0x104451144d995c6 0x153612b8b208a23) (w 0x7c22bfc95b137d 0x96c42741f184b6 0xa6c1708b3f05be 0x42c17d4581827e)) (q (w 0x336c022852502f6 0x4fc14d85810f96 0xb8459f8c4e8b03 0x4fc2c085270536) (w 0x5b44d681108b33 0x1f2c25b8a43036e 0x16042cc852703f2 0x13a2c0c13f0536))) (q (q (w 0x16662c087071452 0x13a2cdcd590221 0x150a2fcc70715c6 0x13c2fc825b17ae) (w 0x4fc2cc85810e0e 0x2fe442081108b33 0x4422fec1f10bf3 0x335c31cc84117ba)) (q (w 0x166429384b70bfa 0xbea2c0c581027e 0xb8416f8c4f04b6 0x6aa17dcbf90536) (w 0x1c1c0278bf919ce 0xbec2c081eb027e 0x6ae09f85810a46 0x150c1e084db16f1)))) (q (q (q (w 0x1c1c02781ab018e 0x4fc2c0852305f6 0x442027c5810a56 0x7ec52641ab82da) (w 0x1d0226dc3c11586 0x16663838581857a 0x1a522fec1050e3d 0xafc4678a65036e)) (q (w 0x6de0fc89291266 0x19460fc87bf1069 0x152a34bc9cf0011 0x1efc54846b187ca) (w 0x215c396475f83ee 0x10243b147bf83ba 0x1fc23efc411082a 0x35c3e647f1850e))) (q (q (w 0x27c3ef896d01c2 0xee42a547df812e 0x1ce461a8734907f 0x14b43a9484f8e7e) (w 0x1bc43e687f090e3 0x38c06c80e50e5a 0x1f7c00448c78e82 0x348c3df804f118e)) (q (w 0x7ec54d47bf809e 0x1efe3df87948fbf 0x2212463c2f30ea9 0x305a442c2bd12e2) (w 0x233e1e482e907b2 0x1e1a47dc3af19a1 0x1e1e56a83f9118e 0x722463c8cf11ad))))) (q (q (q (q (w 0x255c2a841c984a6 0x18a4458425383f6 0x27c2a848b18f5e 0x1f0c13848cf813a) (w 0x23f6318862305a2 0x25161c1842d14f1 0x224c390495796a6 0x1d8c0ef84950dca)) (q (w 0x8f412e823b0e82 0x14a459d80c301ba 0x4bc4a2895701ce 0x2242449c0050006) (w 0x328a448c5b30b5e 0x2244140887508d2 0x2a7c61748918706 0x358a4a2c56108d2))) (q (q (w 0x255e0618893000a 0x112c2a988a90a19 0x22a62d785510a92 0xfcc028834b1131) (w 0x13fc263819907da 0x24f40ed88a9095a 0x59c0b282b30eb2 0x9cc088894502b6)) (q (w 0x44c093823d04b2 0x8dc30d867d108e 0x18a431585e90476 0x224431788fd03be) (w 0xa1c36688cb01fa 0x12543a786e50e42 0x255c1c087410ec6 0xc2d985af12a6)))) (w 0x37406188930706 0x30c13e881b169a 0xa3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(9,10847144907794660253719),(10,127242025229758921382625287),(11,7674746351356946292876),(21,9187577560622870315190),(23,3099395306545140080649),(25,118210050580626),(26,954875282531164297),(36,85837127663786203782717446),(37,111834936590392112474538034),(39,1116998822741934174),(40,75263712908787538029764703),(54,6494042137350181625991),(65,6494010598407284031622),(73,6937420966373282454330931436748870),(74,34457448261756137867935784),(81,1099011914909573335),(88,842273747645841542),(119,1094495120471548039),(132,1035945570160394329),(139,31131758528153741401669642),(145,1914089222441812010),(152,14429921343),(153,38689574254271261716135983),(155,55919534564749182701256838),(159,9298276011972355948638),(165,13423141001),(183,7121267441558950232111),(187,100953792367888648605614094),(188,579413066993516285054074077322),(194,47189460052425859839010432891090108445),(213,842272098110234792),(216,133605831155925),(219,9298276039460415529135),(221,6715407572583371309198),(228,792320315233275877970132860945),(235,864792845160399020),(238,516155),(245,8929264569304701395113),(246,282275719203508000156018958354),(248,8929093428670369226921),(254,134156727574675),(258,15680196381248863199246),(263,136351656190009),(279,1013427028308377744),(280,106114617548957),(281,1139531664957276328),(294,11806492703664504217632),(297,8966153571994233585811),(311,1414163272303001642),(312,172627352576050),(313,172627352576042),(314,172627285393450),(315,9335174031210683580598),(318,11745280135),(325,11585118260682304167978),(328,940931148534558564588705980448),(342,1139544860908757149),(343,569518312461489744622654816406),(346,1121502422369714342),(348,8633945524040772264110),(349,4464535439940503601184),(351,76171477315281164759933111),(352,623996742166805835105208590519),(364,869293695874433181),(365,6937153602757642903437406078885910),(370,186372858675272),(379,100949106390483070995275783),(381,9335169522660434993335),(382,1013428127551529110),(383,1013429776818970759),(389,119310837670039),(395,869295894897729693),(400,8597218685024632193230),(401,936858133631975564),(402,1135044011537080521),(404,123155772473377),(416,986402131471908998),(419,8634067138824709456076),(423,1630361895557636173),(425,299616854461565931802300153900),(427,11476811910),(428,8523368657785053659340),(431,130306826453197),(435,53199082445646305766228104),(442,12322906976431257542726),(448,1581151),(449,1835103),(464,12802463769505168965646),(466,9150598488137666199696),(470,34759974995184208725999622),(473,103367400792108542938767439),(474,1022612225890261608217790873659),(477,972895731307430035),(483,8929215044004330766538),(489,309514329630138468605683433504),(490,103916131229862),(491,124523639479311455545344020),(497,1094495670428688586),(500,299616552599009877521965965362),(503,35063091988392191936053318),(504,213856219643910),(517,569517707998579937309006938246),(527,73450730016758360065032392),(528,12987052816778924777545),(538,626472924476808986263375249577),(539,1117016417009008840),(561,9298253511568553222300),(566,139103053766856),(567,76473229078273864857370796),(578,1135030266232520860),(579,13892763787),(581,4612208489316584243260),(582,100953792367890297872834577),(583,1558304301117038671),(584,827014676888993628745944915982),(588,601709891971112877298493800648),(607,102816619552935),(620,76171477315283915418058935),(621,9150679558429120848019),(625,968376736504209471),(626,3874275662226906251304),(627,108816532174561988472799270),(632,15638143161),(634,63145347830456800377844449370605846571),(648,118207567044691),(650,4575283464424284061736),(653,42041866003513379386973340070493716653),(656,138554371612865),(673,626471110054913256511373688978),(678,106115154485405),(686,36272091640008665385730100),(687,921139219441970303187357696050),(695,9335169527061300125869),(696,8929264581399329300654),(697,76171514204267911373553831),(701,4929197527577516890613366943694998),(702,927837190817448070),(703,9298276039463033086162),(704,12885418031),(716,12886327359),(717,9335151508811681267880),(719,117659959222406),(730,237503102304318),(737,13651153631026661179442),(738,111830250545370408382062647),(739,213308745809960),(740,222652312666118),(741,195164521971718),(742,224853617901608),(743,1053944579265749130),(744,3449143),(745,31435871654542306642878486),(746,2810167),(747,3547451),(748,2353044269853599608671035514503206),(749,10067517575),(752,3547409),(755,3449113),(756,3514649),(757,3547417),(758,3416349),(759,3514653),(760,3547421),(761,220455571390504),(762,3187043),(763,162181455118376),(764,1139516820879171752),(765,1139547611231617208),(766,864793389546553377),(767,3383599),(770,38689094494803009225408526),(772,3547439),(773,11437526296992653131814),(774,7600761188634916823101),(775,3383607),(777,11179006162634902126614),(780,3547447),(782,576512433376944178),(786,1116994424628740273),(787,136355885244595),(793,3547457),(794,222656742391880),(795,3099395317538511470598),(796,1139516820879212719),(797,224306009833544),(798,11585118287070851620893),(799,3383631),(802,3481935),(803,3514703),(805,3514715),(806,4612122917624927993888),(807,1094480825008169104),(808,73450729886136376067539078),(810,3449175),(812,3514711),(814,3383643),(815,3416411),(818,69521536631065378811396296),(820,1013428677374484683),(823,15705284811),(824,3514721),(825,100949254004974105169363023),(827,2842959),(829,4206317070397085155368),(831,3947873480190300905486),(832,3449191),(833,1414193508939948087),(836,12282085511),(838,3416427),(839,32342381650910976496230442),(841,837771247530205330),(842,134702725243050),(843,10067525766),(844,3481963),(845,3449203),(846,287236849347507371761057022026),(851,1414199006430904349),(852,9003105606939157643476),(853,824256598411174023),(854,792320313167227029267520159773),(856,1094496219781808306),(857,190773858123838),(858,1117010367815032890),(859,124528509581881449858695200),(860,2842967),(861,576512433309761578),(862,230906032537662),(863,233105055793214),(864,4722789871818260496443),(865,38689574245281106435366974),(889,118209782104209),(894,105565331505215),(896,599232499111764944048062873734),(898,968391031765778567),(905,8486511180284925698087),(909,9150620988537844391975),(913,76171513983568989845381297),(942,136354475982937),(943,69520134534379144305860742),(960,1135030266030686301),(963,6937183316948720518830955654995990),(974,1094495120471548102),(975,14832836817),(976,136905573990457),(977,2941231),(978,38689094508322055652769824),(979,16644833369),(980,127005942538378),(981,2535600816705830098665558319235104),(982,16242155731),(983,227057741840446),(984,37782437037097581654917152),(985,130870831952070099947749405),(986,38690090862203211029659704),(987,74958123619490725552963616),(988,38689205319405182097276960),(989,3481959),(990,316947410622438425180156444710),(991,9150409292967616192606),(992,38690090808160015501213752),(993,100615380738099),(994,119311240405195),(995,116562259992721),(996,91277699689437103546294314),(997,1094478076094898346),(998,119857237205085),(999,235304079048766),(1000,85766269542459),(1001,105565599940671),(1002,105565600006207),(1003,76473561110659443088392348),(1004,11142315338119512449038),(1005,1139547611231781052),(1006,1094477525801844870),(1007,1094498968963309715),(1008,136355885326525),(1009,118211527385238),(1010,12349530255),(1011,837771247731761298),(1012,139104596893867),(1013,133603012305053),(1014,1139547611231568050),(1015,96718788228420168709439520),(1016,299610809426589934044477612061),(1017,8301971678660090011788),(1018,1906744597028558015456429025345550),(1019,309520072064607570598071566368),(1020,10537222278),(1021,3416379),(1022,8523364136590689566854),(1023,10537287814),(1024,1286278),(1025,9298028310144627409052),(1026,3099395317540793450536),(1027,1013426478418354380),(1028,1139534415615631567),(1029,1139534415615688911),(1030,139103322177743),(1031,1013431426891784399),(1032,139103322218696),(1033,8486326530506415587462),(1034,139102986444973),(1035,113809252540554),(1036,119861130412127),(1037,13893034119),(1038,3481903),(1039,15680011712221449338894),(1040,14429569159),(1041,113809252540550),(1042,5132053817913626361669021955743900),(1043,111829918476942290041921591),(1044,1013426478418354376),(1045,14698037382),(1046,1794182),(1047,28714386558319642275979286),(1048,9335065931624279081170),(1049,3088727),(1050,1094477526070509718),(1051,38689426680315922522431502),(1052,15975524416667267751974),(1053,12654745684133082873870),(1054,2810191),(1055,1099011914171326642),(1056,139101174358189),(1057,1094503367748239538),(1058,9150593984536427307062),(1059,3416445),(1060,9150593972441799458873),(1061,106114953126063),(1062,213310893555784),(1063,856725237389638869256942272576),(1064,106692426240241958979502112),(1065,1878064824006098994),(1066,12550488198),(1067,1532038),(1068,1116998823077920948),(1069,2580791),(1070,2213875031463086571542),(1071,1139547611231699122),(1072,316932297315451575566598406158),(1073,4243165518152600313926),(1074,136352327803005),(1075,12323366350190788861966),(1076,1139547611231748312),(1077,136354475802753),(1078,128105185681580),(1079,28413151371721600211050538),(1080,1433678),(1081,8486484121853924925523),(1082,1134992872366907451),(1083,37782400143611082966302749),(1084,8486340029205837258813),(1085,8929206021953145167936),(1086,16644833409),(1087,15705333935),(1088,8486331036855090684078),(1089,76171477072064794515128476),(1090,38689094508318756245340177),(1091,3039547),(1092,8486484158686758821927),(1093,9298010295746184970396),(1094,76171477090079192823267484),(1095,14429642890),(1097,1121523313090289759),(1098,16624574905800796888285198),(1099,2213875032013178028070),(1100,693273021172001792512732831754),(1101,1918659564040838266886),(1102,32340684347767820887670790),(1103,3416435),(1104,13208332681418425950255),(1105,1117027414004408500),(1106,981897980679020598),(1107,13892763783),(1109,309521584070567438007828676663),(1110,139104060407989),(1111,139104060407925),(1112,42041297813759991379561097946252902432),(1113,8265123232005697019962),(1114,284754923422195783419971239965),(1115,109411771653779054783848495),(1116,76473708734137883092770989),(1117,13892731023),(1118,93698170950976262201860146),(1119,106115489996969),(1120,38689094494803559316799526),(1121,113259362132049),(1122,123709756735695),(1123,599232500292500697545736077446),(1124,79169199677487),(1125,95667175825457),(1126,100067302817846),(1127,16309305491),(1128,136352327213111),(1129,8302003222551797006486),(1130,8486470663288824971407),(1131,8486470663288824971398),(1132,73148314112430563477078228),(1133,12550848575),(1134,1013431426891849928),(1135,1058469622188753101),(1136,7084252354570109820987),(1137,14631485535),(1138,121510599164104),(1139,995413729243439254),(1140,972895728220422279),(1141,123709622509772),(1142,968389382498336903),(1143,9335169527061367193780),(1144,136904298930380),(1145,136352328261805),(1146,123709823836364),(1147,7084387452663326171179),(1148,1090000867967975594),(1149,111829881547431942942285874),(1150,8681324441756734285429564993134624),(1151,76171514204267913521299656),(1152,123709890977992),(1153,13872528070710125060152),(1154,113643749973274493660618808),(1155,864792845495984296),(1156,1121530463070650568),(1157,1121515066820534441),(1158,14698537103),(1159,123709286916303),(1160,1013423729169449105),(1161,8486326528305781694598),(1162,1035928531287302278),(1163,12953518129),(1164,995414279334830278),(1165,7674746360701251584139),(1166,972895731106586831),(1167,14631419999),(1168,12953493680),(1169,106115020210320),(1170,869296994879168658),(1171,15436898479),(1172,1859759),(1173,17833685210871661313736710),(1174,1967626492090138453476072975892512),(1175,69955552220664109067963232467118645286),(1176,15101264077),(1177,134156727500975),(1178,8633923006042299809964),(1179,136354543091917),(1180,15101239507),(1181,76473192157763020095291564),(1183,963886330949066886),(1184,1204366),(1185,14362984543),(1187,76171514204247570341306537),(1188,12953518253),(1189,15101296841),(1190,139104060383445),(1191,73148055835457595490033799),(1192,963883579619401744),(1193,963883581632667694),(1194,1139547611231781084),(1196,1094495120471548054),(1197,133605831188693),(1198,1139544861244612796),(1199,1121530462063894697),(1200,136905573990569),(1201,118211594494102),(1202,8154384215269987958920),(1203,1094498968359362743),(1204,123709823754385),(1206,38689205319407381657403424),(1207,4722789871818260496446),(1209,27506161805062804009533446),(1210,1121520016703504534),(1211,96718677547956825762299933),(1212,139104932864207),(1213,27506272503542194532073478),(1215,1099011914909311159),(1216,12654745688531666354198),(1217,12987052816778052313120),(1218,106390195037559124554121248),(1219,106115221495953),(1220,1035925232752582790),(1221,139101174431901),(1222,228707009282110),(1223,316950432568012044583183843357),(1224,284757342233196325944452268046),(1225,38689094494807957900247062),(1226,38690090763120169191923762),(1227,118761685926023),(1228,3579091739248066830398),(1229,12322888959833724805134),(1230,12953452601),(1231,8486475169637500305608),(1232,1121523865061089449),(1233,9187577553475373555912),(1234,1121520017039089872),(1235,623996742240588306150480822446),(1237,130307229155533),(1239,1121529913046130869),(1240,576512433376944170),(1241,128106058154153),(1242,1139516821147680944),(1243,1163287),(1244,14020628948305098539068),(1245,15101296721),(1246,1058466873409683661),(1247,9298276039463033012434),(1248,9335147004664445837516),(1249,1139544312227045589),(1250,38689205319407381120532512),(1251,15101239504),(1252,1139544861982859464),(1253,133605831123122),(1254,1040450275608510671),(1255,1228939),(1256,118761685827719),(1257,123709555376328),(1258,1121530462130938039),(1259,34760417753075723381891146),(1260,1139544861848600785),(1261,1139544861848600780),(1262,26297235985448724523532298),(1263,12282159242),(1264,106114483200145),(1265,75264598406562216347639958),(1266,2089320948200596116642836349575182),(1267,119861331779735),(1268,4206317070394803175430),(1269,123708816728209),(1270,4929066279031579845472555744346172),(1272,119859250954375),(1274,139103322112205),(1277,1139540462862344379),(1278,990912328639324365),(1279,1040449725516931207),(1281,12953550905),(1282,8929070911221921120426),(1283,2170475350252355925755882562535503),(1284,136902151184556),(1285,38689094508322055652835360),(1286,12952477745),(1287,9334921796642577694864),(1288,63145348290971402350547985950191345693),(1289,1540284404713799735),(1290,27506272508047443628711954),(1291,225331384385924658206475476998),(1292,188431),(1293,11437499272096421175334),(1294,869295894830579856),(1295,12952510521),(1296,106115422879917),(1298,136903694680181),(1299,4612109392530448449568),(1301,9335169527061367455956),(1302,3039579),(1303,118211594018951),(1304,29319808829428677921341469),(1305,1139532215988322461),(1306,139103053611165),(1307,9335174026259726770348),(1308,9335169527061367455961),(1309,11806461196059701395516),(1310,8929206035155875692742),(1311,1558361475855908955),(1312,1139544311555875029),(1313,1139544311555596466),(1314,12322848430735546228806),(1315,116008611299462),(1317,139103925903541),(1319,1040432131183132807),(1321,1089975025887764626),(1322,968390481809039495),(1323,124524082079557739037982752),(1324,8929282601297611768013),(1325,12349530259),(1326,316947410474810426097557692478),(1327,128654740144299),(1328,1089990971021205705),(1329,8929264583050610270409),(1330,1094477526137757862),(1331,127008090284167),(1332,972895730502123655),(1333,1121502422705299632),(1334,8929061901822569136274),(1335,1089998115900416135),(1336,1121523315238314134),(1337,136905572950073),(1338,136903762043084),(1339,102266259734699),(1340,1040450275608289415),(1341,9298280542513307295960),(1342,103916265373864),(1343,792320315380849830561017430048),(1344,1747432393037717551),(1345,574474002033400409435051335854),(1346,76473745605103084304244904),(1347,76473487157030168680571050),(1348,29319919406308679481688093),(1349,76171514204260216671445193),(1350,104576326562183575608295430),(1352,842273746773524627),(1353,1135041812513849533),(1354,1103514961828012178),(1355,139103322177736),(1356,8966176069101918019757),(1358,9335174031210750632136),(1359,139104597278893),(1360,9335174031209609765079),(1361,14698340497),(1362,5132066197314388150353245138157755),(1363,1121529911972421813),(1364,1062978718233084003),(1365,869297544769167533),(1367,123709555286215),(1368,9335174031210347692209),(1369,1139547610359202005),(1370,1139544861915447469),(1371,76473745636648624875774153),(1372,76473708765686172778922184),(1373,8265136760399987286172),(1374,13208413748962376736809),(1375,136902151209143),(1376,121510599155912),(1377,1094493471136735379),(1378,1121529913046393045),(1379,1094493471136465043),(1380,73753441168080973772538068),(1381,851282596369686674),(1382,121510196502728),(1383,13355924648406880313355),(1384,1089990971155439762),(1385,76473708765685620539818156),(1386,12618090910408166268950),(1387,12618090910408166268998),(1388,8965959893568541810823),(1389,9187568543526937108682),(1390,13892763794),(1391,139103322112200),(1392,139104932864208),(1393,14429913271),(1394,139103322202320),(1395,1139547609419415733),(1396,134705812611288),(1397,9335174031760506552529),(1398,1139547610023698649),(1399,1139544311153000629),(1400,1139544312226742453),(1401,12802319641121342668822),(1402,1121520016837714127),(1403,1121523315305357481),(1404,134703127953589),(1405,1139544861848338609),(1406,76171514204262965718819000),(1407,1135041812513890484),(1408,76171514204269013099806900),(1409,1121523863249158325),(1410,8929061902373466046630),(1411,108211921663782136115421254),(1412,13892763793),(1413,972895730300936330),(1414,972895730904776839),(1415,123709890822301),(1416,1139540463198052540),(1417,981904030141407378),(1418,1035947225669755031),(1419,1117016417411711188),(1420,3357703786016606339142),(1421,1094478076094881962),(1422,1117027412326662344),(1423,123709823770769),(1424,106115221594269),(1426,139102986313901),(1427,213862662881379),(1428,118761685434503),(1430,103366643761299),(1431,117659959222411),(1432,128107534688406),(1433,15975159617400802197518),(1435,9298276039463032791218),(1436,747746916483089579803117215761),(1437,1040432681274458250),(1438,8966135548799832473746),(1439,106115422937269),(1440,1139547611231699154),(1441,1094498968963571890),(1442,1094498968963571893),(1443,73450582456316567458594962),(1444,15705333967),(1445,1072111691360620170398830813226),(1446,12282110087),(1448,1013431426690441373),(1450,1013429227130282184),(1451,1062179152879045114432671850506),(1452,1139531665762648237),(1453,1121520017039106255),(1454,136903963304031),(1455,1035947225669755014),(1456,9335174031210079281335),(1457,1558298803491717149),(1459,11745280146),(1460,123158188392481),(1461,871548477895258300936769241117),(1462,11745247375),(1463,12550553734),(1464,102816753819818),(1465,995415378779332754),(1466,76473560948512811589664939),(1467,1139544861848338604),(1468,12282282131),(1469,833262149740863630),(1470,1135026963334570077),(1471,123154295685178),(1474,106691282672723124969152526),(1475,9298280542513239957673),(1476,47152829768354254534934590),(1477,1117012560865607769),(1479,8633913997743332073614),(1480,73450730012249808406995078),(1481,968374537145409671),(1482,14429937839),(1483,76170628665970186218274972),(1484,9799082127),(1487,1121530463204679852),(1488,9298172442927037055132),(1489,8375794705195242995912),(1490,99517682008208),(1491,6715263404610951700495),(1492,1135028616763613340),(1493,106115422945461),(1494,27506272503543844001349638),(1495,1139513522210095274),(1497,1135030815786868892),(1498,106115422920874),(1499,136902151110825),(1500,1099011915513651410),(1501,123709286916241),(1502,1139540462124204220),(1503,128108541452455),(1504,1121530463070388391),(1505,436899747295928375),(1506,9335174003719671251113),(1507,2810159),(1509,13355929156955920621615),(1511,1121524415823773900),(1512,128106997809320),(1513,436900845263970352),(1514,1116994968142667834),(1516,963883576465236046),(1517,106115154387089),(1518,106115154436265),(1519,11437499272096421175318),(1520,117112015798416),(1521,1103483076057931942),(1522,1013431426757615773),(1523,9039773892012980691111),(1524,1139516820946280621),(1526,106114953126033),(1527,1013430877001801935),(1528,123709488234700),(1529,68009899714159784504950952),(1530,1013431426891849943),(1531,130307833036971),(1532,139101174423733),(1533,9150454358104572559533),(1535,73146875099735434166681735),(1536,309520072064607570597802934301),(1537,13208386729564038815782),(1538,1139516820879220912),(1539,76169927396920719559073873),(1541,73148720008353628869320874),(1542,9187577550725185020087),(1543,981899631557959818),(1544,599232499111769452597506064552),(1545,9298194954321929101383),(1546,981886983818330255),(1548,101167351849095),(1549,9187577528183787217063),(1550,136902151168176),(1551,673463562802440916150167601159),(1553,9187577528183787217046),(1554,864776896872185889),(1556,15906685155),(1557,828762948495360138),(1558,11745280145),(1564,13355924648408021327914),(1565,842273747646120104),(1566,138554706436213),(1568,623997044472097262901458043080),(1570,1094477526137757831),(1571,6899911046515666509959),(1572,12618117945200271351830),(1573,1139547609755197624),(1574,136903225057464),(1576,37783396492988639789695036),(1579,136901614297260),(1581,14497218655),(1582,136904298914000),(1583,75264635255001721230229672),(1586,8486430115490425069607),(1587,1139547611231748280),(1588,8265123242997524987979),(1589,1139516821147631786),(1590,1139544861982597307),(1593,1094495120404390089),(1594,1139544311555645621),(1596,93694038682141518159069203),(1598,105562780344367),(1599,8634112112688173015079),(1600,16644055105),(1601,106115489980561),(1602,113261912113215),(1603,1099011913835569335),(1604,106115489964177),(1605,227057741840443),(1607,123709555335313),(1608,1117012018962522312),(1609,1013428677441200273),(1610,8966135553199758000274),(1611,128658297176111),(1612,1121529912375124149),(1613,136902151151773),(1614,103916332564659),(1615,1878117049399214171),(1617,1139547611231649980),(1618,4722884448507866341431),(1619,8043744288724418265239),(1620,1139516821281865896),(1621,136902151209141),(1622,146093549247474162481982685190),(1623,2176963526717933445159),(1624,11437526295343385591830),(1625,136904298856652),(1626,136904298856605),(1627,9335174031210683621558),(1628,110025605586145804856688682),(1629,139101174472872),(1630,91281020652813374028300302),(1631,9187577554022981533865),(1632,91276187042908412123127846),(1633,950361788171845811),(1634,1121531012490952889),(1635,1089998668676251814),(1636,76471679385120343556776082),(1638,76171514204267911373545639),(1639,139104060121269),(1641,9335174031207529119901),(1642,1139547610627350707),(1643,1139544311555612853),(1645,626471110608374129366375260334),(1646,136904298438801),(1647,136904298954956),(1648,136904298954897),(1649,139104932864145),(1650,100615113023626),(1652,108202661326189092844003375),(1653,76473745605120677899600041),(1655,9187577550176570228920),(1656,76473745663672971553325268),(1657,7600923328665922953231),(1658,9298140877039728304161),(1659,138548934615101),(1660,806214708352221243),(1662,435611611727694491975387501541289779003406),(1663,792357793225239745061418631200),(1664,1035941177416278155),(1666,8634098644228005576842),(1668,113643491624268673533354039),(1669,9003105606937009922230),(1670,1121529913448792245),(1672,98967926169768),(1673,108203104088588605979025455),(1675,100615851229329),(1676,9335174025712856735933),(1677,1139544861848379573),(1678,16912490593),(1679,128655343083563),(1680,106115422855313),(1681,12885696545),(1682,126449676312647),(1683,1117005963795832910),(1684,12282208401),(1685,1523775),(1686,85771571437601),(1687,139101174341777),(1688,14362091609),(1689,9298086840441269624910),(1690,981886983818363026),(1692,136902151053457),(1694,106394622287662012238102560),(1695,8043708236831480209423),(1696,927827291655487521),(1698,10469777441),(1699,8929075414271926919334),(1702,69521167673662056447795350),(1705,76171477310704990720344120),(1707,76473745663672971553079447),(1708,1139544861915488429),(1711,1094495120403849351),(1712,1067450430144184464),(1713,73148498426729119146492050),(1714,623997044361362731071933178036),(1716,1094475326778867880),(1724,963872581348958266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1420ccc8c50705 0x26ac5de405181ce 0x76e1c182ed11fe 0x8ea159c00514d9) (w 0x26940ed82b304f2 0x111c1db80290606 0x10b420480ef081a 0x224c1c180510192)) (q (w 0x14440d881880a3 0x3242168b2880a3 0x250a028c38300a2 0x31120edc0c3114e) (w 0x20c42ba42b3857e 0x3bc5a280a3084e 0x76c0288383077e 0x10341db8a5480a3))) (q (q (w 0x28e1c188eb132e 0xafe0ed80c9114d 0x1409580e714d9 0xafc29783038192) (w 0x14625b805103b6 0x12ec26e84f10471 0x27fc53c8309077e 0x76c0648051025e)) (q (w 0xefc46f80a280a3 0x39c6b140a38706 0x14405180050606 0x14429181db0192) (w 0xafc13e852e80a3 0x23b2051c1db0192 0xafe00287050792 0x2722181c005129d)))) (q (q (q (w 0x247a1f6c2e70a2e 0x28e05180510a4a 0x2cea1f9c4930da1 0x4bc06480030af6) (w 0x29e421383c90612 0x27fc00280510706 0x20b4028c1db0146 0x76e2b3883e8147)) (q (w 0x10b421389e7137d 0x28c06388e289e3 0x16be2b189a28af7 0xe4c48783b911a5) (w 0x7ec1e085508c37 0x18ac24380088c57 0x28c471857b00a2 0x18bc29284b68c5f))) (q (q (w 0x235c1e086968c5f 0x18bc028857b11c6 0x14b4380457b8146 0x43c0cb851a8c5f) (w 0xd1c1db8a2b0a3e 0xcba28dc38308d2 0x12543ab467d806e 0xc941d147058ece)) (q (w 0x224605188e2907f 0x14407a807b1229 0x1ee4ef80510012 0x1ec00388570c5d) (w 0x15ec0288891018e 0x235c04f88c680f7 0x28c03d8819018e 0xe0a03dc0510af6))))) (q (q (q (q (w 0x124c392457b8952 0x124c3ac462f8e42 0xfcc36648938eee 0x37c096857087e7) (w 0x3d4021800916f2 0x1ec44880c700a2 0x2406f84d88ae3 0x10b421580431022)) (q (w 0xe0c2b884ab01ea 0x1ec44880c700a2 0x10c00444d98af6 0x1ba22b8c0f5013e) (w 0x28e2448c6e50926 0x22a621688eb06ca 0x2de400448d3894e 0x3d43fe8043025a))) (q (q (w 0x1441c184271776 0x136603d80c709b2 0x136420480510ae1 0x1bcc3fe4051818e) (w 0x28c028881889b3 0xd1a028c07b0a52 0x26ac28d407b93fa 0x1a0a051c3831456)) (q (w 0x221c29e451b910e 0x24241ee891c8ae3 0xe4c4e0890e8ffb 0x23b66208908910f) (w 0x21d414980e70e65 0x176e06285da91ff 0x2ae447583bf11bd 0x404362491d884e)))) (q (q (q (w 0x25161c08740927b 0x15ec48f8bf50705 0xef41a3457b98b6 0x2404254434785d6) (w 0x15ec40c8383129f 0x255e24a87588af7 0xe1249ec0f91279 0xf041fe8487102e)) (q (w 0x14a425b84f1137e 0xd7447543fd8706 0xe0c25589c707fa 0x12a41c188110af6) (w 0x33dc3fb43fd8706 0xc8a243c5b3187a 0x205e1c1891100e2 0xdac40b893d090d))) (q (q (w 0x83c3cb844f0912 0x2b04587894500a2 0xe0c25589c70952 0xff63ca83fd0af6) (w 0xff61fe8adf0705 0x121a40bc0bf158d 0x1bc43cb877108b2 0x121e37886d901fa)) (q (w 0xff24b5c1010db1 0x221fec57b0a4a 0x2374254457b902e 0x10dc62d83fd0706) (w 0x39c59e43fd8706 0x1dca46ec051077a 0x12aa249c7550926 0x238c1fe83830856)))))) (q (q (q (q (q (w 0x1da64ab87688ee7 0x255e37384950dc9 0x214045819100a5 0x1d9424a875492e3) (w 0x12ac21589428ecb 0xe124bec3fd0706 0x252c4be87730892 0xff41c184ab063e)) (q (w 0xc7e4be8773121a 0xba1fec5530fed 0xbe06980d5014a 0x14438784950e19) (w 0x1c3e18389d0814b 0x16344b089070a91 0x12ac21688e28ee7 0x253a3fbc31f0706))) (q (q (w 0xc7c1c184ab0866 0x16cc600431f8fee 0x241e25383828fef 0x243a486c42d094d) (w 0x12dc18f838312b6 0x1e524a7c91f0a52 0xe0c48f839b090e 0x2514028820f063e)) (q (w 0xe0c1cb894f161e 0xe0a243c91f063e 0x247c243831f1012 0xe0c443831e890f) (w 0xc7c1c988f49013 0x238c2438383123e 0xf944e689a2890f 0x247a47ac42d07b6)))) (q (q (q (w 0x243c1cb87fd0a52 0x247c2438383085a 0x32c07a4487863e 0x121c47147fd9282) (w 0xefc480807a890f 0x121c18f838318e6 0x1b6407e87f691c7 0x11942358bbb0de2)) (q (w 0x253e18f8383089e 0x33da4bec0c51651 0x2eec4b587ab01ba 0x253c4838411084e) (w 0x1e543c98247187a 0x1441c185b30e32 0x1e5c24388e3063e 0x241e18e840491c7))) (q (q (w 0xb82471c8e31289 0x28a441c2e31106 0x1ec1df83b71152 0xc7c1c188e308d2) (w 0x23ac0cc40a3890e 0x121c18f83830726 0x31cc19240a38146 0xe0c18f84691202)) (q (w 0xede267840c8333 0x28c2168199094d 0x250c051c4870706 0xd8c2328807099f) (w 0x201e243831f0706 0x129a471c8ab0e41 0xe0c03d894b1922 0x201c0518487063e))))) (q (q (q (q (w 0x2696296870680f7 0x12b446e49a982ce 0x9cc310869909fa 0x1cb4378828d1352) (w 0x113419880e701ba 0x1e5c070878d077a 0x201c1c9839705da 0xc7c1c1807b090e)) (q (w 0x1441258718877b 0x26a6073872c91bb 0xef43c988dd1156 0x28c3b184870f2e) (w 0xef602887190f2a 0x154c1f481e71351 0x20244ed88dd0f26 0x1d8c3ca8719077a))) (q (q (w 0x201c051848700a2 0xc7c1c1807b0726 0x121c4078b5c80f7 0x133c18f838300f6) (w 0xf945dc899e80f7 0x1ec5d9848907b6 0xc7c1b183830946 0x31cc4a140a39032)) (q (w 0xef61c1831f1202 0x1e543cb8c3d129d 0x247c1de8051041e 0x125412588e2877b) (w 0x1da43b187050eca 0xef44a243e9814a 0x162408083fc877b 0xc9c122828907e6)))) (q (q (q (w 0xe045878741073e 0x128c22785b30146 0x22944498383063e 0x1fec13840a380a2) (w 0x239c05682270c22 0x1e8444883db051a 0x79c5748b0f05da 0x28c2498a7b14c2)) (q (w 0x224c40c88a50c5e 0xe0c25180510b66 0x1fda051c31f06c6 0x16243a0823d0aa6) (w 0xc7c1938381189a 0x24045dd895101ee 0x11ac0cc876912ae 0x128c1de80a308ca))) (q (q (w 0x28e18f8383089e 0xd0c47580ef0af5 0x1ec1c183e3067e 0x3be051891f1286) (w 0x1b8439788ff0f55 0x6662d987b10e62 0x1bdc39988b50f31 0x24f40ad81990e3a)) (q (w 0x1f145dd836511f2 0x374208842711d6 0x1ec18f8383094e 0x3bc1f480a3123e) (w 0x3be4a28051041e 0xba0ccc90d0705 0x29c4a8889902c2 0x34c5dd834b0f62))))))) (q (q (q (q (q (q (w 0x129c208843111e2 0x3e44bb862d0bce 0xc7c2d980b7048a 0x2941c087410706) (w 0x1c840cc80dd12ae 0x6643b48763092a 0xbe077891f0146 0xbe01780e7123d)) (q (w 0xbe017852500f5 0xbc1c188d3063d 0xc7c63984988147 0x29e1c1807b123e) (w 0x1d044a98c65105d 0x1ec02883810a4e 0x125405b8721014a 0x3744ab80e70ec6))) (q (q (w 0x247c29180a7014a 0x11a4051405180f6 0x1441c1802f123e 0x2f7c42d86828147) (w 0x2dc1408721014f 0x1d8c4ae824b092a 0x23c407383e10e0a 0x29644a584a705da)) (q (w 0x11a405180a50eca 0xe0c017807b123e 0xbe03d852500a2 0x1eba028c0f90dc1) (w 0x2344385407b805e 0x2962db87968147 0x1e443ac848f0eed 0x586359848e81df)))) (q (q (q (w 0x8e011801f0819 0x29fa0ccc5b70f29 0xbc513431f83ba 0xe0e01786b28703) (w 0x21ba1dec0f90dd1 0xcdc1f4c02f051a 0xff6082873887e7 0x27b2243c1050e7d)) (q (w 0x124e01781dd19f2 0x125617382e90901 0xe4402f8b85093d 0xcdc4374391805e) (w 0xbc08e8604899f 0xe34148855c8af7 0x18cc42383d10712 0x2634245864d138a))) (q (q (w 0x1dea148c02f0b6a 0xf46017874d02c2 0x102e00280990815 0x1f9a2aecb8b12d9) (w 0x152c4ea858d0816 0x1df2205c3db07ca 0xa3424945b39a46 0x179e361878c8927)) (q (w 0xbc0ee819902c1 0x1dc422787530f1a 0xe7e1cf84aa8c0b 0x148c4cf83db172d) (w 0x1012317c6051752 0xbb4359c31d147e 0xbc0ee898d0cbe 0x1cbe1e081fe8e0b))))) (q (q (q (q (w 0x11d423c87050955 0x664227862f0e0b 0x1d9651f899e8c5f 0x7740cc898d0cbe) (w 0x148c24a844f005e 0x18163b886050c5e 0x11d423c8bcf0b11 0x1df42d982908c5f)) (q (w 0x7743a082890a62 0xa242ce85530c5e 0x211c3a987410de2 0x774227898d0926) (w 0xa4601786050aee 0x1b8c48482891371 0x12aa3b4c44f1752 0x7744c6865f0d66))) (q (q (w 0x1c143b446b3805e 0x2634423844f0926 0x1d92382c02f03ba 0x7744c6865f089e) (w 0x18141488705092a 0x347c1f94291805e 0xfce135878d0de2 0x9ac3c68d1f099d)) (q (w 0x26434944cf805e 0x1d960c58a768e0b 0xa443b4c5bb0e81 0x256c26485888523) (w 0x14fc541479987ca 0xc062748301189a 0x122417683590c5e 0x2e823ccc52b0f32)))) (q (q (q (w 0x322a3d0cba90816 0xb6429747ab805e 0x3143ff47b184c6 0x1e8458787e30fef) (w 0x9ac49884ab0f32 0x1e663028291102e 0x205c06c8a670011 0x34442864807890a)) (q (w 0xb7c17082630f62 0x1eac357859d0502 0x120429f8acd06d2 0x2424205899f0aa6) (w 0x121424a8c9b100e 0xa44135844f0f32 0xc04255440b8c0a 0x11e4587862f06b2))) (q (q (w 0x132c2a3430188ea 0x984397462f8b12 0x27542c685470a92 0x98c4858bb68f33) (w 0xc0629583008f63 0x1c1c180852307e5 0x1d4c302844f0a56 0xc0620585b90efa)) (q (w 0x1fda3d0c26b0f41 0xc743f184050782 0xc043d08b0f0956 0xa4420585b90efa) (w 0x18bc20242918c0a 0x1dc2180c3db07ca 0x274a148c7970522 0x18164cf840b87b6)))))) (q (q (q (q (q (w 0x2712052c0a50f35 0x124c378462f805e 0x10b45f287710332 0x10e23d0c291089e) (w 0x1e8414883df092a 0xbc4cc877c8fef 0x1d0420881dd089e 0x1bca403c2910f42)) (q (w 0x73c5db480981ae 0x263464f8a2e901f 0x44240cc02f0012 0x216e69c882f93c2) (w 0x230c5f68d39002d 0xbc3e786710936 0xd8c0ee844f1936 0x121420885b906d6))) (q (q (w 0x1df41ef8481092a 0x201c14887a10fee 0xa4664d885a802f 0x10fa00bc0170f2d) (w 0x31c59e4481805e 0x120224ac8170812 0xbc36047a18cbe 0x10141d387710d83)) (q (w 0x204422784ab063a 0x32043a047f7802e 0x10323fbc7f7100f 0x224606380e91a02) (w 0x19c43bd89850f1d 0x224e01787cf0d86 0x1576017855d0ed5 0x1d3439a8d271331)))) (q (q (q (w 0x113c44948a5889e 0x1dac5c589989127 0x1dea455c02f0e72 0x224c3618487890e) (w 0x224e435844f1156 0x19c469e848f0ef5 0x7744c687cf0cbe 0x22ae3a9886b005e)) (q (w 0x1ce437487f10ed5 0xbc0ee88ab0eea 0xbc0ee81608fe3 0x1daa243c4871157) (w 0x121c39c86e901fe 0x113c43587530fe2 0xbc45244878fee 0x21ac22785e68fe3))) (q (q (w 0x11fc23e8359074e 0x15722f3c1dd0fe2 0x113c2f3876b07fa 0x121c3fb886b03ba) (w 0xbc69e43fd802e 0x1f3c3388105090f 0x774227874d0e6a 0x774449802f10d6)) (q (w 0x12dc24a83a70fee 0xb421fec26b07fa 0x1d040ee820f0fa2 0xbc0ee85b50c66) (w 0x31c51f84088bcf 0x113c4c6865f0bce 0x179e403802f03ba 0x5c3f8c47b0ef9))))) (q (q (q (q (w 0x2aea2f3c7710bce 0x113c3db47f785ce 0x774017849710d6 0x32453445e78bce) (w 0x267c1d386c09127 0x1acc3fb48a5889e 0xff42278523114a 0x1b421fec0170fe2)) (q (w 0x12ac3748bbb01fa 0x1ce43b5847308f6 0x5c2f3880707fa 0xff63a085e7020a) (w 0x12dc2a4822d0ee5 0x17ec40884e91662 0xeda2f3c5610b12 0x86413243b7818e))) (q (q (w 0xedc3f381db0fae 0x15844b085890bf6 0x1f9c2a443b7902e 0x205c1db84b71122) (w 0x9ac3fb85fb0ac2 0xede00b83fd0bce 0xc842a483c10d25 0x28d42748b31096e)) (q (w 0x16242fd826b076e 0xede00b83fd0ac2 0x9dc13284ff199d 0x2044132cb31018e) (w 0x17ec2b089610b12 0x1a4c3fb89088d27 0x1d02349c5230ac2 0x99451a45c18b82)))) (q (q (q (w 0x25842fd83b70d26 0x5c1fe85610b12 0x1dec455874c876f 0x135424a43fd90fa) (w 0x34b44e24495880a 0x77443e83fd1186 0x34b42ae43fd805e 0x2448d83fd0ed6)) (q (w 0xf6c241836306d6 0x7742278a67092a 0xff640b887d04d6 0x29042a48cc90fad) (w 0x9ac40b83fd096e 0x2044017887d009e 0x1a3a1fec017076e 0x1d4c3c6877102ce))) (q (q (w 0x152449984ad0e0e 0x31c20281ff074e 0x205c2558d35063a 0x151a24acd1b04d6) (w 0x14ac25b89330e5e 0xff424a87f68abb 0xff61db8017089e 0xaac24acafb05c1)) (q (w 0xff600b83b707fa 0x205c69a80c710b1 0x15a43f083b704d6 0xeda347c01707fa) (w 0x5c2b487e110b2 0x21f402743fd87fa 0xedc347847b07fa 0x2bca1fec02f002e)))))))) (q (q (q (q (q (q (q (w 0x1c6408e843f0496 0xbc0ee87950f0a 0x2b420283a70ee2 0x1c1c2558d35063a) (w 0x113c40b85230a4e 0x9ac00b83fd1022 0x1dc443e86c0887f 0x1fdc291899f074e)) (q (w 0x10fe1fe844f087e 0x10fc4cb88170ffd 0x333c27f8a428d1f 0xaac4c58859124a) (w 0xff421f868f0782 0x10fe1358017076e 0x149c21f8ac30a85 0x5c1db826b07fa))) (q (q (w 0x132c48c82ec87fb 0x1f6c25b836909d2 0x9840888cbb1ab2 0x17ec2c489610f32) (w 0x9ac1db83fd0ac2 0x10ac40843b7802e 0xf7c3fb843887fb 0x10fe00b83b707fa)) (q (w 0x132e39a8bc30e19 0x25b43a080ff0de1 0x1f443a04543805e 0x5c3f8843e8d1f) (w 0x1044691896c8d27 0xedc0ee844f005e 0xb52349c693100e 0xff43be46b3841e)))) (q (q (q (w 0x2bea360c017076e 0xaac17088590ad2 0x1a4c21f887d009e 0xbc3608497002e) (w 0x84c27f85488e5f 0x262c42c8569199e 0x125c43e804f0556 0x1b04397843f005e)) (q (w 0x217a21fc693002e 0x1c1c13881df10fe 0x21bc33381670bae 0x1d343bd8c69091e) (w 0x9ca349c02f085a 0x59c33a86c18bae 0x1704691849c8e5f 0x1cbc3c64799805e))) (q (q (w 0x12dc51f85468e5f 0x197439787070a56 0x1a4c20887990cd6 0x15841ef87d70502) (w 0x5c1db843f085a 0x1d4a349c02f089e 0x355c61144cf899e 0x1574295825d096e)) (q (w 0x133c38385611a36 0xa04135844f0d26 0x5c2b083df0fae 0x1dc41db843f085a) (w 0x10fc2178017146a 0x10b43be44cf876e 0x19ac01783b48abb 0x1584208855d0f32))))) (q (q (q (q (w 0x2ac417143b58502 0x15846ac811104c6 0x1f5c3b883b5054a 0x133c291856107be) (w 0x10fc216844f002e 0x10fc2178a33076e 0x5e00b83b707be 0x21943cd85bf0e8d)) (q (w 0x25fc0fc89a6876b 0xbc1078a0a876f 0x1cfa21fc3b50e82 0x10fc67b873502c2) (w 0xbc1da844f0dfa 0x13640638a4e887f 0x14ac21f81f901be 0x25aa21fc0170e5a))) (q (q (w 0x2dbc06280f500d6 0x10fc267c74101be 0xeda21fc0170e5a 0x206407a41b7836e) (w 0x2e8446d84f101c6 0x6dc1dbc9bf0782 0xed4242843f096e 0x6de22780170e5a)) (q (w 0x2e8a21fc60d0eb1 0x6dc1ed895b084e 0x1eca0dbc4851752 0x1f5438485b5048e) (w 0x305226cc02f0e3e 0x31c07a82af0782 0x1ccc02886e109b2 0x1992157c0170e3e)))) (q (q (q (w 0xabc39844d987b6 0x6dc29183b5002e 0x20d44748650836f 0x33dc10782d0855f) (w 0x236c2da86330e82 0x221dac02f076a 0x31c07180f515b2 0x133c0db80df076a)) (q (w 0x1cb20dbc771036e 0xbc4b743b5802e 0x101426a857e89e3 0x1354019840e8abb) (w 0x13c2019c0df137e 0x236c2278033074e 0x109c2ae40338582 0xce242803307b6))) (q (q (w 0xcc052c1990149 0xbc09f83b68067 0x29401984b709b2 0x6dc1da8ba9089e) (w 0x7b2019c771090a 0x138410580910ab2 0x1f0445e87b50452 0x1e1438c824b023a)) (q (w 0x16d430c84110f2a 0x236c2938531005e 0x1c1c1a580170f2e 0x29409f84890a4e) (w 0x6dc3968ba1005e 0xcc29184d9002e 0x1c62019cba9090a 0xc042d7413f848a)))))) (q (q (q (q (q (w 0x10b45d48ba1085a 0x1b1a019c4850066 0xe420ccc6d5023a 0xf6c35841b7866e) (w 0x1d3469384ca83db 0x1cfc0db86ca8417 0x32441a41b78e6a 0x17f439342c1825e)) (q (w 0xcc06d872c8603 0x265c3ee4017802e 0x4a411a40338aa2 0x6da1c8c1f918ae) (w 0x6de017849f10a2 0x221dbc7690f2d 0xf7c4cf417382e6 0x91c497448587b6))) (q (q (w 0xb7c49186248997 0x10e415744d585c2 0xf6c1f28c86855f 0x1e1408e87188873) (w 0x1df22acc1a909b3 0x258462f455d9a3a 0x15fe1ed83e5154e 0x16222d7c3e51211)) (q (w 0x9962fd895f04ca 0x1dc22fec02f0d79 0x201c306c78d0d86 0xd641d3852b0dfa) (w 0x11cc23b844f07fa 0xca1acc0170ea6 0xe9c306403381c6 0xff425b88070066)))) (q (q (q (w 0xaea019c017089e 0xcc1da42bb805e 0xed446d83590ea6 0x1ebc35b877c8067) (w 0xd66227802f10d6 0x586017844f02c1 0x58437780ff0ef5 0x1d043b8886b06b2)) (q (w 0xce019844f0416 0x184048841b0c6d 0x8a4270849d00c6 0x132c33881a70c16) (w 0x18b431885ff0c1e 0x91c08e82d50c52 0x236c0194161805e 0x2ce436c4033876a))) (q (q (w 0x18a42ff820b8f0a 0xe7c46888cb05aa 0x20442158707100e 0xcc29185270ea6) (w 0x133c38c8741002e 0xcc29386fd076a 0xa3c20d880485ab 0x19b4168849d0842)) (q (w 0x2592147c02f0c5a 0x1034186801d0046 0xc342088542861b 0xa3c2e88229015a) (w 0x6f463e81c3037e 0x1df4123811d02c2 0x113c3ca86f10f0a 0x1fdc43587530696))))) (q (q (q (q (w 0x149c24187070e32 0x1fdc0198523090a 0x3e4375416185aa 0xb540b0828f820a) (w 0x149c37e41618e82 0xed406d803302c2 0x58601787b68067 0xb5663a829b10b1)) (q (w 0xa6c5bb8afb17f5 0xd6603d866a861b 0xa6c186856910b1 0xc3600b83b50066) (w 0x13fc635854118d9 0xed418682d50a16 0x179a019c0170066 0x53c55842d5885a))) (q (q (w 0x12dc5208824861b 0xb542b083b50a56 0x15fa20dc0170066 0x2e64043442187be) (w 0x44463381d702aa 0x6dc39c41d78992 0x170469688c3125a 0x10443be802f18fa)) (q (w 0x158426481d70b12 0x7f4412852f0e0e 0xa74140841b089e 0xd8c2b087d7053e) (w 0xed4210848306d6 0x6de00b803305aa 0xb5462584b71049 0x6dc37e81310a56)))) (q (q (q (w 0x5c0198561076a 0x10b413288108263 0x5c01981310ac2 0x34b44968740836f) (w 0xbc2088c7d0efa 0x113c0ac808d03af 0x1c1a0acc36b06c6 0x23414086fd03ae)) (q (w 0xc340ac8c6702aa 0x149c37e8707089e 0x120c1b583630502 0xa7414f811112c2) (w 0x148c3fb84850fae 0x158409883b5036e 0x1252098c033002e 0x25840acc2610b36))) (q (q (w 0x31b41b48a750bf6 0x15841da81310536 0x1dca098c0170066 0x29d42c484e9096e) (w 0x2dc408841b78ac2 0x6dc13b85190a0e 0x158423f8cd312be 0x257c0ac82a1146a)) (q (w 0xa845528a3519a6 0x4c423f847d08f6 0x5c1da80330ac2 0x1f2c44983568067) (w 0x25fc3f0881107fa 0xe8421e41318c56 0x215a0acc02f066e 0x4c425b81b78582))))))) (q (q (q (q (q (q (w 0x4c61da8033002e 0x1f2a0ebc8f31889 0x6dc1da4265808a 0x99400441b78066) (w 0x14bc4bf8b930fc2 0xed40fc81b7096e 0xcc09884db0066 0xff444988568263)) (q (w 0xcc1da80171022 0xabe06382ae836f 0xaba16ac29f1531 0x6dc3fb85230a4e) (w 0xcc1da81310872 0x336a098c3b501b6 0x7e463581750a46 0xa7c1c88110836f))) (q (q (w 0xb040048265053a 0xabe2b08c870782 0x315c2fd89e7046d 0x321c15784b705aa) (w 0xed42b08b6103f2 0x5e00b80330262 0x1282019c02f07e9 0xbc24e4131805e)) (q (w 0xb060178440855f 0x127a1abc02f0879 0xbc24d4391805e 0xed601783f88743) (w 0xfda1fac02f07f5 0xbc22143f7805e 0xdde017837687f3 0xdea1bcc02f06f1)))) (q (q (q (w 0xbc43b437b805e 0x106e017896c87f7 0x264a210c02f1259 0xbc4ca4439805e) (w 0x110601787b4887b 0x2632221c02f0b69 0xbc3e7447d805e 0x120e01786be88ff)) (q (w 0x1aea24ac02f0d39 0xbc049449b805e 0x12760178a108127 0x291217bc02f05ed) (w 0xbc0bb449f805e 0x128601787b882ef 0x2f4a265c02f0f79 0xbc3fa44cf805e))) (q (q (w 0x13860178c5089b7 0x21ba2bfc02f0c39 0xbc4f6459b805e 0x13d601784f48b6b) (w 0x1e92099c02f0265 0xbc46045e7805e 0x183601788368bff 0x26c230ec02f13c9)) (q (w 0xbc5444625805e 0x19960178ca48c5b 0x354a0b7c02f02dd 0xbc16d466d805e) (w 0x1a4e0178b6a85b7 0x263a34ec02f0f81 0xbc5c446b1805e 0x13e017804e8d6f))))) (q (q (q (q (w 0x213a35dc02f1109 0xbc3c346bd805e 0x1b0e01787be8d7f 0x25ea017c02f1161) (w 0xdec1c5805900ba 0x16617983370ce6 0x174a02ec65f0581 0xed22e9c0b7048a)) (q (w 0x26041fb46738cb2 0x11641f446c78b62 0x47441d83b487d3 0x19f237ec5b1016e) (w 0x17bc02443118622 0x18f433f8623038a 0x12443b0467d851a 0x266c3ad4491866e))) (q (q (w 0x984502472f8eda 0x28123b4c9b50536 0x9840d54773852e 0x6ae4da8bc50ed2) (w 0xc0a3b4c52b09dd 0x11a4530401f803e 0x1074211863a8607 0x1e1e2958706883b)) (q (w 0x1e6619b816709b5 0x1e961cb88f5121d 0x1ebe12c8be30b19 0x1ea23d9c29b0e45) (w 0x1ed612e80f50086 0xe423dbc0c91619 0x33f23dcc38908a6 0xe823dec6330c12)))) (q (q (q (w 0xd662de841506b2 0x11f23dfc36511f1 0x18cc22147c1908e 0x126e0b3849a8f9f) (w 0x204a017c5bf005d 0x2b5439c46ab8d56 0x19de33b83768fa3 0x1f5629e8a2d07f1)) (q (w 0x31242aa88331205 0x1fc62588c388faf 0x19be1c285250cdd 0x1fd66ab8aa10bf5) (w 0xfe23fbc3af09e1 0x8642d44819875e 0x146e28d8826904b 0xd12419c4af140d))) (q (q (w 0x2f1c1fa434586ba 0x20de3d0864086bb 0x2aca2e0c5c10ef9 0xebc3b8483b8a52) (w 0x33c43c9484f8ec6 0x21965b88a0490a3 0x1702435c27f0e59 0x79c396486f8956)) (q (w 0xe4c41d82ec90ef 0x201c1db85c1072e 0x10cc2e0483b90de 0x221641d886f900e) (w 0x10c457088290b81 0x20ec1db88070b82 0xebc3c94829910a 0x1d8c1db877119e2)))))) (q (q (q (q (q (w 0x2216325848e9077 0x16c408e81e70bb1 0x224605b870a8bb3 0x1b1a051c20f0145) (w 0x71c36d420f83ce 0x1b1e2958784838f 0x10c4216887f19e1 0x13cc1db85c1100e)) (q (w 0x197c1fc487f8876 0x1b1a449c3f70ca6 0x104443f879313ae 0x1704403842d0ec6) (w 0x2eec25446c7866e 0xbbc2c384dc90ff 0x38c58c812f1676 0x104468f885701be))) (q (q (w 0x161e29884bb075e 0x31f42d889bb09b5 0xbb41db847710fe 0x1704403843110de) (w 0x1c6436c858700be 0xbb423b80b710fe 0x13cc1db886f0862 0x1d8c3638707066e)) (q (w 0x224c2e08807085a 0x10b43b183af0822 0x161e19b85c1100e 0x11dc4aa836515c1) (w 0x21bc21882ed076e 0x1e4c449c5c1100e 0x264442845878b0e 0x1e1443f86d900be)))) (q (q (q (w 0x1b1c3838587096e 0x1d8c208843b066e 0x10c41768477085a 0xedc2e0886f100e) (w 0x10b446c458789e6 0x10c417684770d8f 0xedc2e0886f100e 0x12da2c3c5870ee2)) (q (w 0x224c2c348a58992 0x224e41487528b0f 0x1c62455c5270e0d 0x91408981df046a) (w 0x227c16681a70a76 0x196c32986330c12 0x148c3c248b18b62 0x17c45883b3116b))) (q (q (w 0x1c1c465896b0db2 0x1dc41d7852710fe 0x29642a985850502 0x25542d285ab0f26) (w 0x1d8c208878d0a2e 0x10c41768477085a 0xedc2e0886f100e 0xece3a088930b0e)) (q (w 0x2a5a2c3c47b094d 0x17c455486f873e 0xdd61ba83790f1a 0x22c62e083b3094d) (w 0x1e340ac805f0f0d 0x148c43484bb1076 0xecc179878509d2 0x11cc408844f100e))))) (q (q (q (q (w 0x170445884690ee2 0x25ca0acc763076e 0xfd42098091016a 0x213c56b853b06ae) (w 0x21a42c487930aa6 0x2044189844f0766 0x170445884690ee2 0x12ee4038763076e)) (q (w 0x1dc4227884f0901 0xedc2e088b108d2 0x1e1426084ad10a2 0x1a0425d84df09d2) (w 0x190c32f889f0caa 0x201c0ac83750c82 0x11a43b884731022 0x170443786d91162))) (q (q (w 0x1cb20acc3b70766 0xa1c38c815b0f96 0xb3410581a50502 0x1a1c02f86330c12) (w 0x149c26087071196 0x13a425684b70f0a 0x21a411e8cf109be 0x204440385b10bf6)) (q (w 0x1b6407e847308d2 0x1bc43a083b310de 0xedc2e088b108f6 0x4441408ab486eb) (w 0x8f412c88cb059a 0x1a1c2c685270c66 0x281c26085530f1a 0x1dc422785b107de)))) (q (q (q (w 0x21bc36c80fd08d2 0x137c23d86f10766 0x22c4408880709da 0xb363a085c1076e) (w 0xfd408f8413142d 0x19640d3817715ae 0x1a1c34286090c8e 0xcc441b837a87df)) (q (w 0x11a43b8844f0a1a 0x12ee1db85c11162 0x1fa40b885831609 0x1ebc08885190976) (w 0x17c1f784c50226 0x1e3429387071196 0x20a42d882cd095e 0x1b6423487710626))) (q (q (w 0x1e143c983b310de 0x201c27684df0972 0x17041db88b11022 0x174c38c42cd8e82) (w 0x1e3429382cd0e0e 0x113c3a084df1066 0x170445884690ee2 0xb363c28793076e)) (q (w 0xc44088817113e1 0x11ec403825f0976 0x5641c383b310de 0x11a43c9884f1022) (w 0x20a41db85c11162 0xd7410543118972 0x17c1888719016e 0x16c429387071196))))))))) (q (q (q (q (q (q (q (q (w 0x15b42c7886f0db2 0x213c16685890b42 0x1d041ba84690f26 0xecc40387630b82) (w 0x1252105c3b71162 0x82c3c68337095e 0x1e1416685890aa6 0x1dc422788070766)) (q (w 0xdd43c9884f0ec6 0xedc2e088b108d2 0xdec02f87068417 0xd5c33186450a56) (w 0x82c291878d066e 0x113c1ba8793109e 0x21bc36c84690ee2 0x17041db88b10766))) (q (q (w 0x55400d80368417 0x21a42c7832f198e 0xbbc179878509d2 0x21bc0ac83870416) (w 0x22c440888070766 0x6e3b185c1076e 0x6c00b8a6115c1 0x1704458881108d2)) (q (w 0x6e41483b7100e 0x120201bc3210b11 0x5560ef853b145a 0x56605e80051225) (w 0x295a00dc01b1125 0xebc240420b80f6 0xc461d783f4859b 0x1cec39386ad0dd5)))) (q (q (q (w 0x1f3c168432f8036 0xd7622c849286af 0x2d621bac65907e9 0x2afc17d43b3853e) (w 0xfbe2488376876f 0xaba248c85308f9 0x864581449388aa 0x12561308d0c8433)) (q (w 0x110a25dc6990905 0xa6c17044c18c32 0x64c3ed8864898b 0x130411444ed8312) (w 0x168622b82c08983 0x25a41a3894b05d9 0x43c51b4347963e 0x13960a184e48b83))) (q (q (w 0x1102273c22109cd 0x27c1e245d38496 0x18ba342c3db088e 0x21ec35e468788aa) (w 0xebc19b83f88f9f 0x1fa6388870d0e2e 0x1c260ee88db0e11 0x3442403cd1f0351)) (q (w 0x20a617082df029e 0x20ce2dc845f0c5d 0x11fa41bc2870c49 0x2082339c2f30ce6) (w 0x19bc254483b80ee 0x3d42558b15109f 0x100442748538a52 0x213e25580f510a6))))) (q (q (q (q (w 0x1d8c33086550769 0x2943b8842d0582 0x104422788111202 0x194c02e877090a7) (w 0x1d8c05283b508d2 0xdc4429842b0866 0x3d43a980ad06e6 0x12ac2278411109e)) (q (w 0x1761c380550952 0x1c1c259811f098d 0x148c29385f50f0a 0xea45d6878d109a) (w 0xdec240848f069a 0x194c32287bb0cbe 0xdc61da88630cae 0xfc425881691871))) (q (q (w 0x5a42e543738bea 0xd5427b84fb0962 0xea41d88373109a 0x1a6432a83f715aa) (w 0x198c330878d0e0e 0x1e1416085230a56 0xdc417a82f306de 0x1d8c05284690ee2)) (q (w 0x174189842b0866 0x21321b8c411089e 0x2b541d483b106e6 0x1c1c34c865507ee) (w 0x14ac33186610f1a 0xdbc3c282c10a46 0xc5617a831505e6 0x172418d8679160d)))) (q (q (q (w 0xec419b8339175a 0x131c0228aa886df 0xdbc005811f0012 0x149c24087850e0e) (w 0x1e343dd865f0a46 0x218c19b86570ca6 0x1d8c18a8853076a 0x1dc41a58369085a)) (q (w 0x240456082ed014a 0x1d4c05683711022 0xe1c427894101ea 0x292022c411089e) (w 0xda6254847b196a 0x11a448084330149 0x10b41fe80a486df 0xa6c309880686e7))) (q (q (w 0x216408e824b016e 0x1e1400489150e32 0xbfc03a89230e0e 0x1c429685290a4a) (w 0x233c5b342ff8f2a 0x3a2258c52f096e 0x149c0db86ab03f6 0xbcc43187930962)) (q (w 0x273c3a98771097a 0x444697807c836f 0x1ea417d825b13e2 0x6dc3c285230a56) (w 0x2dc4e7871917f2 0xbfc3a98371015a 0x113c02e801b0b62 0xdcc3b1836f0822)))))) (q (q (q (q (q (w 0x2b844e38369008a 0xe1c25584a91022 0x47c016801480fb 0x18f433e861f05f2) (w 0x1b6438387850f1a 0x1c429685290a4a 0x6f45db87f2802b 0x15f417987190dfa)) (q (w 0x149c3c288130e0e 0x1d8c208801b0a46 0x1d4c25584a906e6 0x14ac3228176823f) (w 0xcdc24787070cc6 0x1d4c08f878d07e6 0xdbc3b88369089e 0x12a425583730ec6))) (q (q (w 0x1e3405a867c823f 0x149400a86d90e0e 0x27408f80710a5a 0x113c39680e913e2) (w 0x1d8c1b783690de2 0x10c25584a906e6 0x2dc18a837a802b 0x1ed433187190c8a)) (q (w 0x1e342978337091e 0x2d63a9805d0036 0x214c3298bad0f41 0x20d438c80b7076a) (w 0x1e1417988630f26 0x1d4c1c780b50a46 0x1ac03c80210db2 0x5442b800b00ee)))) (q (q (q (w 0x1044227805d01e6 0x1141b987630ee2 0xdac1a58ba90f2e 0xda41b789c70912) (w 0x12ac03e80a50952 0x6a00ac77d070e 0x10ac48e40219292 0xa7414f8110808b)) (q (w 0x1f619b89d680bb 0x1e3419b84af0fa9 0x14ac29387530f0a 0x1dc41d781df0a5a) (w 0x1e4c271876301ce 0x12fc11d84bf106a 0x47e0fb8b66816b 0x8ea0bbca4b15a5))) (q (q (w 0x215a08fc4bf023e 0x1bba08fc11f0186 0x13f20dbc79108b2 0x99c16e41f78976) (w 0xc5612586da85f7 0x97455f872305c5 0xed42ea8bde86d3 0xdc619584ee86df)) (q (w 0x14a1b9c1670bfd 0xfe045808d007e 0x1d443a788fb0e91 0xc42029c74b0eaa) (w 0x2bd4559408b85e6 0x1f4439b408d921e 0xdee23b83b28623 0x2c21adc35b0f7d))))) (q (q (q (q (w 0x160423f40b18186 0x34c43be438f8036 0xfce16d874a8767 0x18ba058c0e30161) (w 0xf741e444b188ae 0x1d0467b82d28977 0x12fe461877c85a7 0x136001804d0105)) (q (w 0x2c12041c2930d89 0x32d2271c147061a 0x74417145c9921e 0x184e05b83b48bab) (w 0x87c642463d882e 0x236c37d46538a5a 0x77410f82c30ca6 0x198e4ef8adc8ca7))) (q (q (w 0x1bec37c80e301be 0x19e632986ff03ba 0x13c07a825d0fc9 0x2442362c5b10cfb) (w 0x86409a8ba509a6 0x11c401810d07aa 0x1c84004897901b2 0x2dfc55f82e30f66)) (q (w 0x77452d86c50186 0x4d62d8804f04ba 0xda655f829b06d1 0x16042d8816f0269) (w 0x4d632986790e12 0x134e09a86531199 0x22329c52d0269 0x3d403b81b91522)))) (q (q (q (w 0x134c09a81dd0e42 0x194c39080e30ca6 0x38c390413583ba 0x30c05e800903ba) (w 0x4d632984d3026a 0xb8a0dcc40116bd 0x13c12e85291312 0x63c0884401804a)) (q (w 0x194e5ed82e309a7 0x74c55f8d691a8d 0xad412e82e303aa 0x2bea362c04f0cf3) (w 0x5bc3be46f98ac2 0x16742278b5a8df7 0x4cc3c8459d8f82 0x154c37d859d0e66))) (q (q (w 0x54c292858b18ce 0x28743d882811a8e 0x77c3628abf05c6 0x13c12e8401056a) (w 0x442099c67d0e0e 0x10065ed8d2f17f2 0x167617181471439 0x134a1b9c11306e5)) (q (w 0x2afc1718bdb042a 0xa042bf44d384ba 0x21c40998721157e 0x19f60ef804f026a) (w 0x97433e859d0569 0x1d2a33ec871009e 0x1d2422784670fee 0x26bc21689690eaa))))))) (q (q (q (q (q (q (w 0x8644ea8c0d099a 0x63c4408111043a 0xb8c33c8bdb09a6 0x4cc3a6867d157e) (w 0x974438870702de 0x2afa099c135009e 0x2202266cbf90ca6 0x9742ea82e30a52)) (q (w 0x133612e84cc8ca7 0x292329c6530ea5 0x74c53544018802 0x134c329467d8552) (w 0x1672269c1330802 0x194e12d84d3024a 0x194c58289b318cd 0x1d4a329c25b021a))) (q (q (w 0x1ec440184310b92 0x43409986530aba 0x2b2458245c984b6 0xff42d185290a4a) (w 0x203448784a915ca 0x270c582465385be 0x24dc2ce851f0ca6 0x294296852515c6)) (q (w 0x96c2e4875310fa 0x134c099810d0216 0x1d8c02a82fe8b93 0x11a440883fd109e) (w 0x44440688150946 0x1d4c052887d17f2 0x4ce2e48133026a 0x346a17fc52d1439)))) (q (q (q (w 0x2efc15a46538ada 0x1b160f98c99092a 0x4cc12e82ff0ea5 0xb7a099c4d30b92) (w 0x220217fc25707aa 0x7bc12b82b90a46 0x22e41db4257980a 0x283c14d825b0222)) (q (w 0xb7c02780a50802 0x4cc02780a50536 0x2c411c42b990e2 0xede12e82b50163) (w 0x4ce09983690571 0xc141e080c1081d 0xa401388348183 0xc1604b80088573))) (q (q (w 0x233c49484d70ca1 0x7e400280970476 0x12dc292875287ab 0x134e0fc823b09ae) (w 0x10342e4c0e71929 0xf5414f82b30b0a 0x152410d81110572 0x7e411d82370292)) (q (w 0x17260fc85c88567 0x17243db858504d1 0x4441598a990a5e 0x8ec0a483d5025e) (w 0x7e411b85490436 0x134c1ea813316de 0xacc0958b6e8567 0xace1ea81f90476))))) (q (q (q (q (w 0xacc1ea80c316dd 0x134e07c820a8567 0x1cdc3a188fb0e71 0x2a1a2e4c73f0e7a) (w 0x2fdc28f86fd821e 0x1bfe20a82ae8a3f 0x97c058c0b10469 0x22a446c4709824e)) (q (w 0x1c8e2538ae507c2 0x2702200c4010035 0x16e4349474385d6 0xc7e2dd831e8d27) (w 0x12a22ddca090035 0xb0c3e4475588f6 0x124e2dc84928f67 0x24123afc0050ebd))) (q (q (w 0x77435647b58b6e 0x7262df81c88d5b 0x19e2026c10b0099 0xcfc23745bf86d2) (w 0x11be0ee862c867f 0x1e62242c2e90909 0x16dc3eb462d83ba 0x13b60c784ec8b6f)) (q (w 0x1ac228ec51f0a39 0x6c169451f8b72 0x19e615e8cfe85a7 0x23f22a1c01b0a85) (w 0xaf43de46b183ba 0x9c0dc8c8e857b 0x1c41c280f50a52 0xc2c4d047998736)))) (q (q (q (w 0x14a412f823909ba 0x6e2094c4eb0252 0x16ec05241b9804e 0x1376161857a8617) (w 0x1122bdc2591509 0x128c4544045885a 0x1ef62bb866c8f6f 0x223dfc4eb096d)) (q (w 0x39420780e10612 0x21f402747c1877e 0x13c23480a48f93 0x29402747d18f92) (w 0x167431382348fab 0x20c412d8bdd0b4a 0xe8c5f0811106ca 0x129c5fc894b0802))) (q (q (w 0x4cc1b68ae5102a 0x1f443e487d5009e 0xfbe1f7872e846b 0x1c1a2cec2a515dd) (w 0x29402f8bf90c72 0x13c09984010db2 0x18e633b82c08c4f 0x1f2c0c988ef0fa9)) (q (w 0x2cfc14b882905c2 0xb7c14d87d48cef 0x2cfc33b811104b6 0xebc22787a08cef) (w 0x53c119472f88fa 0xaac23d82e105be 0x13c0528bf90f92 0x1fc06683b48467)))))) (q (q (q (q (q (w 0x17842f8865501da 0x3dc3248643089e 0xbcc4cd894b0832 0x1e545718763074a) (w 0x18b43c685230f0a 0xb8c3838281037a 0xdb412d8bdd05be 0x100400a86d90c4e)) (q (w 0x1bc409987c9092e 0x1cb411a87710466 0x2262066c677009e 0x5642f58d35015a) (w 0x1d8c20c899b0c92 0x1bc420086d90f2a 0x18e419c83330f0a 0x15bc2d5844f002e))) (q (q (w 0x6f4316878d0a46 0xb8411e87071ac2 0x44415480211082 0x2fe4119872d019a) (w 0x10043b880a5002a 0x8d43138677009e 0x4cc1b687c9092e 0x13c12e84e2809f)) (q (w 0x319c0f540cd821a 0x3b6027825d09d6 0x2fe408880cd819a 0x7ae027825d05c6) (w 0x33ba119c7f50869 0x13fc4aa8a9d002e 0x319c195852f0466 0x8e458285610bf6)))) (q (q (q (w 0x13c12e813306da 0x13445e0423381da 0x200c17f821d0432 0xda455f802103d6) (w 0x3ae027825d01d6 0x51c088854d0de1 0x13c12e82e30042 0x35843ed423581d6)) (q (w 0x2fa433e8b0505ba 0x974087810b0552 0x44212dc04f076e 0x13c1db825b0466) (w 0x157412d81ea8467 0x7ae0278235076e 0x13c086852b0af5 0xbcc41e83b484b7))) (q (q (w 0x1d8c3c2805f1336 0x150409486d9002a 0x162c3838411085a 0x4cc0a98bdd0f62) (w 0x125c11c80ad056a 0x153458285bf05c6 0xedc0f580eb0de2 0x4a6027825d046a)) (q (w 0x4a40f5c0210221 0x97407586f10a9a 0xdac48d40eb809e 0x21fc3d48bf311e2) (w 0x275421882190656 0xb8c0c78111043a 0x28740278abf04ba 0xbfc10e8bc11836))))) (q (q (q (q (w 0x974171818f0222 0x1faa094c04f157e 0x434401804f04ba 0x4a412e82e3128e) (w 0x13a094c04f06d2 0x2fa46084235983a 0x2ac4066857b0222 0xda4199c04f04ba)) (q (w 0xce60278129046a 0x2872200c369009d 0x334027825d099a 0x442266c1290802) (w 0x3342668be904b6 0x4a4027825d0802 0xaa4076811084b7 0x96c5358c05136a))) (q (q (w 0x13c12e81290672 0x8d406685f881db 0x8cc1b9877a819b 0x1c9c0ee8bf90a46) (w 0xccc066870702de 0x8d40de80ed01d6 0x4bc00480e3019b 0x6cc12b8d11165a)) (q (w 0x13c12e80b1028e 0x4a6066829b046a 0x23e407184490689 0x64c4fd81290a5e) (w 0x95c68881110f96 0x2c414d81470366 0x4cc1b68235019a 0x1c1a066c04f04ba)))) (q (q (q (w 0x3ae07580ed0df6 0xdc42c540ed8a4e 0x35940f882170f5e 0x3ac29580cd04ba) (w 0x4a602783b7056a 0x3b4425817914d5 0x1b141db825d1832 0x13c075852b0252)) (q (w 0xad411c80990012 0x200a04cc04f04ba 0x1b1408883171556 0x494066804f04ba) (w 0x3b6075852b0132 0x3b42b98be71781 0x33404c80eb0a56 0x36404cc04f04ba))) (q (q (w 0xc0d9898881db 0xbfc07682b68253 0x2afc171818f0252 0x334027825d06d2) (w 0x14ac075404f8132 0x301c20d404f809e 0x105c09840998942 0x3ae1d38480819b)) (q (w 0x328c4aa81970221 0x4a61f0857481db 0x4be651819712a9 0x21d437082930e65) (w 0x51e2b482ac8267 0x323a019c2f30065 0x2ecc1cd879916aa 0x5e6692875282df)))))))) (q (q (q (q (q (q (w 0xcc1fb80b70e29 0x6ce1ef85ae832f 0xae2b289af0055 0x265c1a183050811) (w 0x85e1f183bf03e3 0x1e12119c56305d9 0x179a11ac7530c3a 0xc640c242579196)) (q (w 0x9940bd87ca830b 0x976622865084b7 0x27ac5f888eb1925 0xf040608842855b) (w 0x33142d640c183f6 0xade19384ee856b 0xbfe23b8473179d 0xadc2554305964a))) (q (q (w 0x1e4a15bc10b060a 0x63c0c983058fb6 0x1a6c4138718862f 0x1dc41d784810cc2) (w 0x11a422785890aa6 0xc5c02782b7164a 0x21bc49e820a864f 0x2c9423d81bd0dc6)) (q (w 0x163c11e801b03ba 0x7743974333856e 0xce426987388673 0x6c2c7823d0666) (w 0xadc0de81dd064e 0x7765928469062e 0x82c35d80b50e05 0x9fc116886f0da2)))) (q (q (q (w 0x6f4392873901f2 0x63c59284690312 0x163c11e804f0036 0x12bc39540b5856e) (w 0x1f4c295852710f2 0x14ec29b81df04fe 0x142193c04f0e82 0xc9c0ef82d704fe)) (q (w 0x1984319869b0a76 0x6c3a084810cce 0x13c00d84f1009e 0x6240de80b5075e) (w 0x169c2a9847b089e 0x8f40c78193164a 0x55205ac2b70b1e 0x1b84374827f075e))) (q (q (w 0x11ec2278189016a 0x2c942d3855308d2 0x1bf205ac18f0326 0x63c0c987db0312) (w 0xc5c0ee80b50e5a 0x2abc40840b58ec6 0x64c3ed80b5147a 0x2c942348473031e)) (q (w 0x55619b8376816b 0xd60ea8035007d 0x1f3a01fc56112c1 0x18920eec01b0706) (w 0xaac42c42b782ce 0x1ce218bc04f05af 0xfc0884327848a 0x6c05182d08667))))) (q (q (q (q (w 0xd0e1bd8cde8673 0x1dc43c688fb0f09 0x129a1b4c7630f26 0x2a7c08783431146) (w 0x2cb407186628687 0xd0a1b8c18d053e 0xdc447788f11016 0xdc61bd829f021e)) (q (w 0xdec28c81711815 0x14ba1b9c34308d2 0xdc61b88373023e 0x1fda1b9c8eb14c5) (w 0x6c295844f0b32 0x1d8c1a18371009e 0xd0c23487710f26 0xe0c1b988108707))) (q (q (w 0xd0c234837b06e2 0x243ed81d68687 0x1f2c13283d5031a 0x75e027829f0686) (w 0x95436f804f0dc5 0x86c41242658496 0x2b5435c84808687 0x145c84371875e)) (q (w 0xe0e1308baa86e7 0x90c5408cc10b8d 0x18426e439b847e 0x2e463c43b782ca) (w 0xd341aa84f687c3 0x51409e84c2869b 0x17ec01f8a7c827b 0x342c2c641459946)))) (q (q (q (w 0x328c5b082b086ab 0x1282158ccd7025e 0x59c3d94401882a 0x4be09781448893) (w 0x18920a2c2951635 0x2f12266c57f195e 0x13460a28111061a 0x82a269c45506b1)) (q (w 0x19641fb44dd9196 0x13ae0028bfe89c7 0x7e44b3809f1929 0x14de13287b489ef) (w 0x1122107c3af041d 0x34645cf453b837a 0xfb42d48a9f096e 0x10c42b0847719e2))) (q (q (w 0x1f842a5454191e2 0x10a420f454d9596 0x241c4cf441f85d2 0x1d4402f86d68853) (w 0x31405f882a8ac7 0x19c02645658f82 0x34ac08f88da809b 0x13c065456f8b32)) (q (w 0x1622065c94101ea 0x15ce2538ba107ca 0x34aa016c02d183d 0x15be2b7804f11b6) (w 0x15d62b785b90d0d 0x2c022c4c21305bd 0x32ac414459982a6 0x133450f84388b5f)))))) (q (q (q (q (q (w 0x18240d281a7195e 0x133411445b98886 0xb841718281047a 0x18642dc81bd0b7f) (w 0x18642df45b98886 0xe3431d45bf8886 0x107420d84a108a2 0x107623f86710f72)) (q (w 0x9460e182510415 0x178617984150769 0x20cc1ab85ef0309 0x117e22f847f0a3e) (w 0x6a2f5c4190c25 0x75c37e45f985c2 0x3fc25845fb82da 0x12c6027826681ff))) (q (q (w 0x1f62309c94b0749 0xa34270462798fa 0x4bc17f88688c5b 0x5c639890085ff) (w 0x20fc18183a28c77 0x356425b430386c6 0xbfc2b0833306aa 0x17fa1aacc99009e)) (q (w 0x1e4a1b1c6250592 0x674137464384ee 0x2dd20cec1e71436 0x72c08881450ad2) (w 0x131614d84c5039e 0x194614d852716ed 0x44432881af0d29 0x5d40bb41af839e)))) (q (q (q (w 0xb7402781ab10ca 0x5d614d84c5035e 0x13140ba816d0df9 0x19241bc416d809e) (w 0xb84276885882eb 0x43c14d804f05be 0x9dc28384d082ef 0x15843ed8b77196e)) (q (w 0x6ae0bb829b009e 0x6be14d85af04fd 0xa6c02788291409 0x6ac14d81af0b12) (w 0x6be02784d48357 0x333c5b8850316ed 0x13c16f88590436 0x6ae0d581770536))) (q (q (w 0x4c2262c0b70e31 0x10643ba41318b7a 0x13461da83f5075e 0x13c4f8859f0af9) (w 0x53c0bb811089ab 0xb7c170886503ea 0x13c68f829b18d6 0x2920bbc15b0036)) (q (w 0x6a0fac177085a 0x2a4c2c544ed976a 0x20e442745038a62 0x15f62d883f70cb6) (w 0x15f41d382790aa1 0x136428187930a5e 0x13c3b1819b096e 0x17c31c45038036))))) (q (q (q (q (w 0x1dc436c8753066e 0x15f429485028afb 0x1e3400a84c51202 0x13c3b18411092e) (w 0x10cc25183df089e 0x6f40bb81f5014a 0x75400d82df05c6 0xb8c010811102a6)) (q (w 0x542be45038036 0x125c3c68bed0a52 0x17922bec01b089e 0x1bc444c82290c1e) (w 0x1c6436c84c509b2 0x11e400d804f0b62 0x10443c681690696 0x140c11e81f50ec6))) (q (q (w 0xf7c176801b17da 0x15f40bb80a50866 0x5dc05284331202 0xb8414b830a87bf) (w 0x5dc00d850307be 0x5dc00d80a50706 0x140e5ad875287bf 0x1c6436c805f0469)) (q (w 0x1d8c00a823586da 0x1bc22bec01b009e 0x89c078861716ae 0x9fc59681df0156) (w 0x1c6436c84c50696 0x6c02785b105da 0x34841708191047a 0x10c41318111052e)))) (q (q (q (w 0x1e340b480a50866 0x1d8c1ef84ed0822 0x56c0bb801b03ea 0x11841d583d68157) (w 0x22740688031100a 0x57c2ef802d00fe 0x1dc2016c0f700be 0x17c31f815501ce)) (q (w 0x90401640318db2 0xd2c01885e51132 0x1c6400a86d9098a 0x162c2a9879705da) (w 0x4e40a981d50a06 0x125c0b481110de2 0x6c02787630822 0x1e342188433037a))) (w 0x5dc0fa83df09da 0xa64171802102b6 0x29400d80ab05be 0x2d82ee)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242899462),(9,10847144907794660253719),(10,8657829969),(11,1094496220117393614),(13,1572993),(15,1089990971020664967),(16,12349448321),(17,118761685377159),(21,1121529913650462901),(22,70730462459672908152561707),(23,626464155262989642046774902816),(24,124828490606071205243510831),(25,12618036865563303231567),(26,524949448326762068645235622033),(27,75264635318065312367788238),(31,1139547611231617193),(34,9335110970919221928151),(36,85837127663786203782717446),(37,111834936590392112474538034),(38,96768634265739),(39,1581239),(40,837755296960430113),(41,7505090787060779112545627602010162),(44,6774589757921262547334129345167377),(46,139100906021032),(54,6494042137350181625991),(61,27717009470),(62,34760565381073157921366095),(65,5756032738067560767504),(69,103367400792108542871592982),(70,9335174024063186772175),(73,846853145309220565352855535686),(74,34457448261756137867935784),(76,5111677298569826727285816451121184),(81,136352328237113),(82,16913465473),(83,4243021385370190667798),(88,102816686727334),(90,9335174021313803460781),(96,8966171580347039801491),(101,117660697346182),(102,12987084341975980834848),(117,190229672329307),(118,9335174031209676570792),(119,104581381609640746623664220),(127,38689205305889984162021405),(132,1035945570160394329),(139,31131758528153741401669642),(143,12550856879),(145,1914089222441812010),(148,1135043461982658740),(151,1139547611231650008),(152,12987052816778656350240),(153,1135009371148263485),(154,639039),(155,55919534564749182701256838),(158,1612345298024603689),(159,12214345785),(162,1094480824873951402),(163,1139544311152943261),(165,13423141001),(170,12322906976431257542670),(172,126456119541907),(176,9150161574644729495584),(182,139101174456495),(183,9298172442926432616593),(185,842269349062525062),(186,1945599024791339022),(187,1139539357242613803),(188,126457662332999),(194,5760432135305891039584357900877853),(203,103371643899028217363316815),(204,8486322008206566809616),(206,6369444173129812637842476311650351),(213,16980123835),(215,1116998823077855376),(216,133605831155925),(217,1121522765885251784),(219,9298212941231439978587),(220,126458401448087),(221,6715407572583371309198),(227,9150233644881339097135),(228,96718529974004235079254033),(235,1139534413333717165),(237,1139544310817661106),(238,599233709218279772077454524478),(245,101167150727297),(246,133605495578802),(248,8670956121723569324235),(251,4722848421910810181674),(254,134156727574675),(258,15680196381248863199246),(261,4722659250934043246624),(263,2616715592586410537187815752917014),(267,8966176086696251818199),(268,136904768463029),(279,1013427028308377744),(280,106114617548957),(281,1121531013698781384),(282,569507429509121542462745477167),(294,11806492703664504217632),(296,4722659250933439209504),(297,8966153571994233585811),(299,52593586392026088043151392),(301,73450877464594764998754476),(302,73450729886136926427529366),(306,85770027606044),(311,1414163272303001642),(312,172627352576050),(313,172627352576042),(314,172627285393450),(315,9335174031210683580598),(318,11745280135),(325,11585118260682304167978),(327,123155771826209),(328,136902150955153),(342,123709487816849),(343,12987084341976316444704),(344,626472924476808984062875590812),(345,133603213631566),(346,76473745632147224539922617),(347,576519580202524719),(348,1094484123408851079),(349,544971292731113504),(350,8782736489774992637541603795533838),(351,8929206034605582499975),(352,190221686366282),(358,1558308699163549783),(361,96723363592960378113753120),(362,9335147005211651268781),(363,9335169500119708369053),(364,869293695874433181),(365,846820508149126327687409426454),(370,186372858675272),(379,12322888955985366491143),(381,74960522106096258303525032),(382,1013428127551529110),(383,9335174031210415136984),(384,1008911882129981473),(385,616567287878236308863308120208),(386,1139547610761625714),(389,138550881648769),(390,9335174031210347634857),(392,846816881224440323224990384150),(394,1116971876250738704),(395,1139547058120065181),(399,11806479192865622130720),(400,8597218685024632193230),(401,936858133631975564),(402,1135044011537080521),(403,981890277923299383),(404,123155772473377),(407,6490925728341436618938218147414048),(409,9335174031209408135340),(412,792356585627828898119209680928),(415,9335110971468977643692),(416,986402131471908998),(417,139102986379445),(418,995415378242396298),(419,8966171585845470650513),(422,1630361895557537869),(423,1630361895557636173),(425,299616854461565931802300153900),(426,76473745663672421663121594),(427,4722659250934311747616),(428,4464548965584940433470),(429,1090000316467355818),(430,8965694149300729634845),(431,130306826453197),(433,316932297389288091457606172705),(435,53199082445646305766228104),(436,111834567592453645356679218),(439,284752808613717738307371589654),(440,4243165518152600313878),(441,8966153565948462940307),(442,1932092074401251350),(443,1504246261309063182),(444,1504246261309030414),(445,1139534414541709485),(448,562985691509030944),(449,136902151200949),(455,28724166703),(456,12987084341976316379168),(461,7870322661647908724924154431004710),(463,123709555286161),(464,12987084341976316444752),(466,9150598488137666199696),(470,34759974995184208725999622),(473,15034138713),(474,1540279456911376406),(475,38689426612764127604891659),(477,972895731307430035),(478,981870486714064929),(483,8929215044004330766538),(488,579423645832091459789945266238),(489,309514329630138468605683433504),(490,133603213631635),(496,93694961032858202682998803),(497,1094495670428688586),(500,4612095886679368613917),(502,1139544861915750605),(503,827014676889565655717609332750),(504,213856219643910),(505,6937153602761000305435512970862614),(506,1540278906820018198),(507,1540279456911474710),(508,190221619183690),(509,4611978786491248934941),(510,1139534415615697111),(512,38690090776630969282052128),(517,1013431426690474184),(525,4722803382616941117472),(526,123315156404074242401353760),(527,9187573049875075080398),(528,240188176162134634838995894304),(532,8486475169637500330190),(538,626472924476808986263375249577),(539,1117016417009008840),(540,4722645736836559159318),(542,4722911466257474052146),(543,9298086840439994327101),(544,4722911482202137542712),(545,28992077886),(548,91277847448039477437923375),(559,2596457943596084640974478208401437),(561,9298253511568553222300),(566,139103053766856),(567,436884901942657053),(574,27918336062),(575,28723642430),(576,190221686366290),(577,28455206974),(578,1035949424760234190),(579,12987624790974366711840),(581,4612208489316584243260),(582,100953792367890297872834577),(583,1558304301117038671),(584,4722888963653842223154),(585,12987070831177367224352),(586,1121529913448865973),(588,601709891971112877298493800648),(589,576519580135342127),(590,7708172398800220013494626989596701),(591,1504253408134668358),(592,4722803380417380991008),(600,1116998822876577960),(605,1103514964244193426),(607,123159127916625),(608,4722645736836559061014),(610,12214525975),(613,38689869460746876463071270),(614,4722636731286571835431),(615,53330676473904),(616,103372308143959300899389462),(617,37783396411922196894187582),(618,539806542260703037879542317200),(620,126456051392551),(621,198094285300995605387404460046),(622,52593586392026088043118624),(624,4612231017210392854588),(625,1932092624492707862),(626,3874275662226906292268),(627,7302553858654304744000000899833896),(629,8929061901823173116039),(632,576511335945879614),(634,7708172342585058639872490432069675),(635,8966135553199758074039),(641,1121520017039106126),(648,118207567044691),(650,4575283464424284061736),(653,35063091929836598136889399),(654,8929291613443661979830),(655,4612122915973915475997),(656,138554371612865),(667,113644782990942621395509276),(669,91280430010248384808935471),(672,626472924476804479365414568129),(673,7084252339178826301502),(678,614091709883496945490031198354),(684,91282385702867629280411662),(686,16913268865),(687,921139219441970303187357696050),(689,8634004047191259602959),(690,133606166716631),(695,63),(696,1418697111117643826),(697,76171514159229168602775708),(698,563003285842821152),(701,9335174024060367970472),(702,569517100915867619476585709615),(703,70372771192882),(704,12885418031),(707,139103322177693),(716,623997044361304183176997249193),(717,3394610777814605455402),(718,1139544311153041589),(720,1558298803491651613),(727,136902151209131),(729,15033958433),(730,601692661014597148005957615676),(731,37783396492986990186659862),(732,477883543078046462002375868430),(733,136901614207105),(735,477898052622865568280575598614),(736,1139547610627408053),(737,13651153631026661179442),(738,111830250545370408382062647),(739,213308745809960),(740,7505090787060779112545626662371378),(741,195164521971718),(742,224853617901608),(743,1053944579265749130),(744,3449143),(745,4722911482202137542711),(746,106115221545105),(747,3547451),(748,21436154476303134535663187721095340074),(749,14429593735),(752,103367622153040725921095702),(755,4722659250934311682080),(756,3514649),(757,1540297598853234743),(758,3416349),(759,3514653),(760,3547421),(761,220455571390504),(762,3187043),(763,162181455118376),(764,12617908353),(765,9335142496114465693869),(766,28186771518),(767,4722645732437975711782),(770,69521536658088626178605256),(772,3547439),(773,11437526296992653131814),(774,4722830383871055749134),(777,9150598491436738003088),(780,3547447),(781,8966131047950527881366),(782,255041945181199821217651351566),(786,70372771192874),(787,91280983579205981331382286),(789,1094498968694874259),(790,37783396492987538264776733),(791,4722803382616404246560),(793,3547457),(794,222656742391880),(795,3099395317538511470598),(797,8966131051249465434318),(798,1540284404713701431),(801,9335174026812032729202),(802,3481935),(803,3514703),(805,3514715),(806,4612122917624927993888),(807,1094480825008169104),(809,1139547610627449013),(810,3449175),(812,3514711),(814,3383643),(815,3416411),(818,576523978249035831),(820,1013428677374484683),(822,9298276038904014946360),(823,995409880751325326),(824,3514721),(825,38689426653311919024750614),(828,792357793225239745061015904288),(829,4206317070397085155368),(831,3947873480190300905486),(832,3449191),(833,1414193508939948087),(834,14832812243),(836,12282085511),(838,3416427),(839,105563585749051),(841,12987070831177165439005),(843,10067525766),(844,3481963),(845,3449203),(846,4722911475605067776056),(851,1414199006430904349),(852,9003105606939157643476),(853,8486326530506415587471),(854,96718788228419618752167965),(856,1059731987519132603201716969504),(857,792356585258650822265140543520),(858,1117010367815032890),(859,5755960665082172211262),(861,4722659247634904252433),(862,104580717454789901032243264),(863,846824135369716858559388114966),(864,238048294428714),(865,1116993321895460961),(867,75264561508573218684477652),(889,118209782104209),(892,9335174031210616160433),(895,106390195037559124419862560),(896,599232499111764944048062873734),(898,102266997989527),(900,1121499123834757255),(903,118761685901447),(905,8486511180284925698087),(909,9150620988537844391975),(913,9335156016261747146971),(929,1139544312092827861),(938,139103322112157),(942,136354475982937),(943,8486344547653704138899),(946,103916332499115),(948,128106527842472),(953,73147133372170714914070698),(960,1135030266030686301),(963,1892398),(972,123708951314577),(974,1094495120471548102),(975,14832836817),(977,2941231),(978,9187491980133980053711),(979,16644833369),(981,27717009467),(982,16242155731),(984,136903694753961),(985,11142297321521979711530),(987,9335142496116479287505),(989,3481959),(990,9298248950785797242936),(991,1121524965713928361),(993,100615380738099),(994,119311240405195),(995,116562259992721),(997,1094478076094898346),(998,119857237205085),(1004,11142315338119512449038),(1005,1139547611231781052),(1006,1094477525801844870),(1007,1094498968963309715),(1008,136355885326525),(1009,118211527385238),(1011,837771247731761298),(1012,856725237389638863760793460790),(1014,1139547611231568050),(1015,96718788228420168709439520),(1016,896375582583990803756034416682),(1017,8301971678660090011788),(1019,4722884447410435317822),(1020,10537222278),(1021,3416379),(1022,117659959148678),(1023,10537287814),(1024,1286278),(1025,9298028310144627409052),(1026,3099395317540793450536),(1027,91282533294834617466273806),(1028,118209782194321),(1031,136902151102633),(1032,139103322218696),(1033,8486326530506415587462),(1034,139102986444973),(1035,133605160050835),(1036,1558308699096408138),(1037,13893034119),(1038,3481903),(1039,15680011712221449338894),(1040,14429569159),(1041,113809252540550),(1044,106115490021547),(1045,14698037382),(1046,1794182),(1047,869293695404581009),(1050,1094477526070509718),(1051,576496490391093277),(1053,14429839495),(1055,76171514204256367978053776),(1056,139101174358189),(1058,9150593984536427307062),(1059,3416445),(1060,9150593972441799458873),(1062,213310893555784),(1063,123709018464398),(1064,76473745587107379573063794),(1066,12550488198),(1067,1532038),(1068,1116998823077920948),(1069,1121502422168215697),(1070,2213875031463086571542),(1071,1139547611231699122),(1072,316932297315451575566598406158),(1075,12323366350190788861966),(1076,1139547611231748312),(1077,103366039781434),(1078,128105185681580),(1079,139103322177681),(1081,8486484121853924925523),(1083,102262299353139),(1086,16644833409),(1087,123709823811729),(1089,76171477090079192823234716),(1090,1932103070188789839),(1091,9335147004664445804751),(1092,8486484158686758821927),(1093,9298010295746184970396),(1094,76171477090079192823267484),(1095,14429642890),(1096,864791189852258327),(1098,16624574905800796888285198),(1099,2213875032013178028070),(1100,693273021172001792512732831754),(1101,1918659564040838266886),(1103,3416435),(1104,13208332681418425950255),(1106,15705383139),(1107,13892763783),(1109,1925166),(1110,139104060407989),(1111,139104060407925),(1113,8265123232005697019962),(1114,1925222),(1115,109411771653779054783848495),(1117,13892731023),(1119,106115489996969),(1122,123709756735695),(1123,599232500292500697545736077446),(1124,79169199677487),(1127,16309305491),(1130,8486470663288824971407),(1131,8486470663288824971398),(1135,1058469622188753101),(1136,7084252354570109820987),(1138,121510599164104),(1141,123709622509772),(1142,76171514204267913856876744),(1144,136904298930380),(1145,136352328261805),(1147,7084387452663326171179),(1148,1090000867967975594),(1152,123709890977992),(1156,1121530463070650568),(1159,123709286916303),(1163,12953518129),(1165,7674746360701251584139),(1168,12953493680),(1169,106115020210320),(1170,869296994879168658),(1171,15436898479),(1172,1859759),(1173,17833685210871661313736710),(1176,15101264077),(1177,134156727500975),(1178,8633923006042299809964),(1179,136354543091917),(1180,15101239507),(1181,76473192157763020095291564),(1182,85771571175457),(1183,963886330949066886),(1184,1204366),(1188,12953518253),(1189,15101296841),(1190,139104060383445),(1194,1139547611231781084),(1196,1094495120471548054),(1200,136905573990569),(1201,118211594494102),(1202,8154384215269987958920),(1204,123709823754385),(1205,9664208929),(1208,62871669594184056575180936),(1209,27506161805062804009533446),(1210,1121520016703504534),(1211,96718677547956825762299933),(1212,139104932864207),(1214,14497276039),(1215,1099011914909311159),(1217,12987052816778052313120),(1219,106115221495953),(1221,139101174431901),(1227,118761685926023),(1229,12322888959833724805134),(1230,12953452601),(1233,9187577553475373555912),(1234,1695790),(1236,1794106),(1243,1163287),(1246,1058466873409683661),(1252,1139544861982859464),(1253,133605831123122),(1255,1228939),(1260,1139544861848600785),(1261,1139544861848600780),(1262,26297235985448724523532298),(1263,12282159242),(1264,106114483200145),(1265,75264598406562216347639958),(1267,119861331779735),(1268,4206317070394803175430),(1272,119859250954375),(1274,139103322112205),(1279,1040449725516931207),(1281,12953550905),(1282,8929070911221921120426),(1284,136902151184556),(1286,12952477745),(1289,1540284404713799735),(1290,27506272508047443628711954),(1292,188431),(1293,11437499272096421175334),(1294,869295894830579856),(1295,12952510521),(1296,106115422879917),(1298,136903694680181),(1303,118211594018951),(1304,29319808829428677921341469),(1308,9335169527061367455961),(1309,11806461196059701395516),(1313,1139544311555596466),(1315,116008611299462),(1321,1089975025887764626),(1324,8929282601297611768013),(1326,316947410474810426097557692478),(1327,128654740144299),(1328,1089990971021205705),(1330,1094477526137757862),(1331,127008090284167),(1334,8929061901822569136274),(1335,1089998115900416135),(1336,1121523315238314134),(1337,136905572950073),(1338,136903762043084),(1339,102266259734699),(1341,9298280542513307295960),(1344,1747432393037717551),(1349,76171514204260216671445193),(1350,104576326562183575608295430),(1354,1103514961828012178),(1358,9335174031210750632136),(1360,9335174031209609765079),(1361,14698340497),(1369,1139547610359202005),(1371,76473745636648624875774153),(1372,76473708765686172778922184),(1374,13208413748962376736809),(1378,1121529913046393045),(1383,13355924648406880313355),(1384,1089990971155439762),(1385,76473708765685620539818156),(1386,12618090910408166268950),(1389,9187568543526937108682),(1392,139104932864208),(1393,14429913271),(1394,139103322202320),(1395,1139547609419415733),(1397,9335174031760506552529),(1398,1139547610023698649),(1400,1139544312226742453),(1402,1121520016837714127),(1403,1121523315305357481),(1404,134703127953589),(1405,1139544861848338609),(1406,76171514204262965718819000),(1407,1135041812513890484),(1412,13892763793),(1413,972895730300936330),(1415,123709890822301),(1416,1139540463198052540),(1417,981904030141407378),(1419,1117016417411711188),(1422,1117027412326662344),(1423,123709823770769),(1424,106115221594269),(1427,213862662881379),(1430,103366643761299),(1431,117659959222411),(1433,15975159617400802197518),(1435,9298276039463032791218),(1437,1040432681274458250),(1438,8966135548799832473746),(1440,1139547611231699154),(1441,1094498968963571890),(1443,73450582456316567458594962),(1444,15705333967),(1445,1072111691360620170398830813226),(1446,12282110087),(1448,1013431426690441373),(1453,1121520017039106255),(1457,1558298803491717149),(1460,123158188392481),(1462,11745247375),(1463,12550553734),(1465,995415378779332754),(1467,1139544861848338604),(1469,833262149740863630),(1470,1135026963334570077),(1471,123154295685178),(1475,9298280542513239957673),(1479,8633913997743332073614),(1481,968374537145409671),(1482,14429937839),(1484,9799082127),(1487,1121530463204679852),(1488,9298172442927037055132),(1490,99517682008208),(1491,6715263404610951700495),(1495,1139513522210095274),(1497,1135030815786868892),(1499,136902151110825),(1501,123709286916241),(1505,436899747295928375),(1509,13355929156955920621615),(1512,128106997809320),(1514,1116994968142667834),(1516,963883576465236046),(1519,11437499272096421175318),(1520,117112015798416),(1522,1013431426757615773),(1526,106114953126033),(1527,1013430877001801935),(1528,123709488234700),(1529,68009899714159784504950952),(1537,13208386729564038815782),(1543,981899631557959818),(1545,9298194954321929101383),(1553,9187577528183787217046),(1554,864776896872185889),(1556,15906685155),(1557,828762948495360138),(1558,11745280145),(1564,13355924648408021327914),(1565,842273747646120104),(1571,6899911046515666509959),(1572,12618117945200271351830),(1574,136903225057464),(1579,136901614297260),(1582,136904298914000),(1586,8486430115490425069607),(1587,1139547611231748280),(1589,1139516821147631786),(1598,105562780344367),(1599,8634112112688173015079),(1601,106115489980561),(1604,106115489964177),(1607,123709555335313),(1610,8966135553199758000274),(1611,128658297176111),(1612,1121529912375124149),(1613,136902151151773),(1614,103916332564659),(1617,1139547611231649980),(1619,8043744288724418265239),(1620,1139516821281865896),(1622,146093549247474162481982685190),(1623,2176963526717933445159),(1624,11437526295343385591830),(1625,136904298856652),(1626,136904298856605),(1628,110025605586145804856688682),(1629,139101174472872),(1630,91281020652813374028300302),(1631,9187577554022981533865),(1633,950361788171845811),(1635,1089998668676251814),(1638,76171514204267911373545639),(1642,1139547610627350707),(1643,1139544311555612853),(1646,136904298438801),(1648,136904298954897),(1649,139104932864145),(1650,100615113023626),(1652,108202661326189092844003375),(1653,76473745605120677899600041),(1655,9187577550176570228920),(1657,7600923328665922953231),(1658,9298140877039728304161),(1659,138548934615101),(1666,8634098644228005576842),(1668,113643491624268673533354039),(1672,98967926169768),(1673,108203104088588605979025455),(1675,100615851229329),(1677,1139544861848379573),(1678,16912490593),(1679,128655343083563),(1680,106115422855313),(1684,12282208401),(1686,85771571437601),(1687,139101174341777),(1688,14362091609),(1689,9298086840441269624910),(1690,981886983818363026),(1692,136902151053457),(1695,8043708236831480209423),(1696,927827291655487521),(1698,10469777441),(1702,69521167673662056447795350),(1708,1139544861915488429),(1711,1094495120403849351),(1712,1067450430144184464),(1724,963872581348958266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fc57e8d210615 0x24c425387a50c76 0x29400d87630956 0x9843b9830a80ff) (w 0x29400d804f15fa 0x34602787188157 0x2ac25340f18036 0x2f445f040ab82b6)) (q (w 0x2e845d985730956 0x44469080db01ce 0x6c0528c990f62 0x1cb40bb802d0156) (w 0x2812016c78d02ce 0xa6c2e082e10df2 0xb468f855d10fa 0xb60ad801b009e))) (q (q (w 0x2ae3d987a31a25 0x1c14100861b0c75 0x10b403f84ab094e 0x157400d804f07ce) (w 0x6ca03fc213014a 0x2743f3415f8a52 0x243c4274177809e 0x2403c815f0323)) (q (w 0x89a0afc09d01c6 0x69430185d1098a 0x57c3a981f580be 0x13c03f87630b62) (w 0x5dc07380db1766 0x8f418581d30db2 0x3c4052801b05be 0x157401681df037a)))) (q (q (q (w 0x129c0fa850282bf 0x1b6403f876302be 0xb7c11e830b03a6 0x6f40ef804f0b62) (w 0x157400d802d01e2 0x13c42c407f814a 0xb7c0d5817682bf 0x1fe2fc807f0036)) (q (w 0xd20facbbb0fe5 0x6c5dd84a908ee 0x44414b8176806b 0x85400d8bb705c6) (w 0x13c64e4177814a 0x1fe03f82790036 0x80625b8cbf0221 0x17443d98a0d1435))) (q (q (w 0x9bc310861f103a 0x85608e801b03ce 0x17440d48a190451 0x16c4310861f103a) (w 0xf5e59b87928757 0x1e4a1efc04f1105 0x13c17d44618aa2 0x297c63542fb8036)) (q (w 0x1cb40f3827489db 0x21f438c86f90f26 0x69430087fb009e 0x13b401685b1037a) (w 0x6c0cd807f0bf2 0x162637c87928ae7 0x12c60a784b10035 0x161425580b517e5))))) (q (q (q (q (w 0x53c10d84b10ad6 0x17e457d857305be 0xb7a258c19b0036 0x15ce00d856b8616) (w 0x9d449581150451 0x167e2d88733016e 0x16542dec2730e59 0x12b419d84f90b3e)) (q (w 0x1d8c17a86850aa2 0x1d4c31d837909b6 0xe1c1f28a7b121e 0x16142c184ab094e) (w 0x1e342ae80a501e2 0x1744300868d0ff6 0x8f40bf86470c06 0x15cc0c4827f05be))) (q (q (w 0x6f40d2860700fe 0x6c258802d0b62 0x8a465682268b07 0x13c2d884c505ea) (w 0x1e7418142f58036 0x1d8c21684ab094e 0x1dc41bc82ef05ea 0xcdc1b6872d002a)) (q (w 0x34742ae80f1014a 0x541bb42f58f1a 0x167c19d82f48b3f 0x1cb22efc78d1a3a) (w 0x152408e87931436 0x1d4c29484b70f0a 0xb7c11e85830bbe 0x5fc0c481d304fe)))) (q (q (q (w 0x181c2e886470ae6 0x16c40de81a50c06 0x6c078807f005a 0x165402444b18962) (w 0x12c42fc45738b26 0x226401885e48963 0x4443788af70822 0x6c14b82950532)) (q (w 0x347400a86d9014a 0x27a2018c3350676 0xc439681e703ca 0x1e1408d82210446) (w 0xc619d80f1023a 0x1dc4018826f1351 0xb427d84f9066e 0x1fec3a9878d0502))) (q (q (w 0x15cc37840318d1a 0x46c08a801b0532 0x16f43cb86d901e2 0x12c4140802d0062) (w 0x3c408e87850a52 0xbd2018c7fb0bda 0x1e3419d801b133a 0xa5c18582e283cb)) (q (w 0x70400a837703ca 0x184432081a5037a 0x16c436c80310c02 0x3474258802d0036) (w 0x4743c285290ea6 0x261c088403181e2 0x6c14b82950616 0x88619b877083cb)))))) (q (q (q (q (q (w 0x191c274859f1202 0x4443038ce10432 0x6f40c781d5034a 0x294258802d0b62) (w 0x14a43a9878d1a3a 0x1e3210cc55d0036 0x67439642218442 0x136c32486190bae)) (q (w 0x152c3c9822106ee 0xe1c23283e507b6 0x65467087f303ea 0xb8c5db823d0616) (w 0x1d4c01881e50432 0x16c408e87850a52 0xa0403f802d0036 0x157407880a50962))) (q (q (w 0x12b429a84608063 0x15442cc419d874e 0x5bc25b8a1d1246 0x13f411087530a52) (w 0x22541fb83a7033a 0x1e34078807f0336 0x104432a86010d1a 0x6a4301842d0ec6)) (q (w 0x32d4171802d0b62 0x10cc25489010036 0x2942ae80310956 0x6c02784c48433) (w 0x8a411e82188447 0x12ac21687630446 0x17442ae80f1014a 0xb42d881a90c06)))) (q (q (q (w 0x113411042198062 0xfdc3a983a706ee 0x10c457a879f0f8a 0xe1c2ae80a50822) (w 0x24c41198afc8443 0x8ce00d858d094e 0x8cc21682210ec5 0x16c4114823d189a)) (q (w 0x8862ae80f1014a 0x25d43f1840b094d 0x2b41118763085a 0x195432382190442) (w 0x6a430186070ba2 0x29401685b10062 0x229463340318aba 0x245c0d2421990be))) (q (q (w 0x79c1378621103a 0x44413182190f26 0x13c2d887190e5a 0xa6c140807f005a) (w 0x12c401882a50552 0x16c42ac42198036 0x886016801b009e 0x1dc41d28565198d)) (q (w 0xde40aa894b05de 0x14a40248753089e 0x125c36c80150442 0x17bc322813910fa) (w 0xb8c0a481570c46 0x46c3c6867f037a 0x9cc310881d0352 0x1bc415282a90222))))) (q (q (q (q (w 0xc414d872d0556 0x16c425882810036 0x55e10c80f1005a 0x113425383d90069) (w 0xcc419b877108d2 0x1e1429487530b3e 0x19140d4811d02ae 0x125c1398621103a)) (q (w 0x3c43c6872d0222 0xaa4152821910fa 0xa04018829b0556 0xb400d85b10962) (w 0x1b6402f87528063 0x21f44b4839302af 0x205425384a91276 0x294018801b1296))) (q (q (w 0x854230421990fa 0x120425b8785074e 0x188c3a9864b0a52 0x1dc42cd8273066e) (w 0x1cb410c844f08d2 0x1e34078807f005a 0xbea10cc0a510fa 0x24d4276810f0216)) (q (w 0x1d4a110c01b0536 0x1b64588805f0322 0x42c17d81d31ac2 0xc402a801b021e) (w 0x21f411082190502 0x646052819b00fe 0x8ce00d8af90221 0x8cc2fc88bf0035)))) (q (q (q (w 0x864140819116ee 0x1fc0cd80a50442 0x1d4c57a884e8323 0x7543d886d900be) (w 0x64400d803100aa 0x64400d826305c6 0x1ff448089f08433 0x33842c6842d0866)) (q (w 0x287464d821d052a 0x13c185811105be 0x194c08842218036 0x66c00d82190442) (w 0x8660c8803100aa 0x243c57a81b3094d 0x886294884f072e 0x654074846503e9))) (q (q (w 0x348464481d3009a 0x17c36c8ce119ba 0x6c4a082210ea6 0x42c0c8803100aa) (w 0x2fb400d404d8432 0x6545db8110832b 0x7d62ae801b1a5e 0x6c5db8ca905c1)) (q (w 0x157432982198aba 0x8860c8804d0036 0x154c2ec84ed0e59 0x143c177838515d6) (w 0x13f427c84c70662 0x180c26f868d0d02 0x6f40d180ab0c02 0x217c3c984af0442))))))) (q (q (q (q (q (q (w 0x14a425b84d90f0a 0x7d436c805f0ea6 0x1e3438c855d0ca6 0xc402a8191009a) (w 0x66c00d804f0b62 0x2d2016c07f005a 0x35840ec82b515da 0x15841004031829e)) (q (w 0x346a026c79310be 0x32ec00d407f8ad2 0x74c0f2856a8157 0x7b43c940b58036) (w 0x6464a080e8829f 0x1fec0d1c28104e1 0x89c0e9861105c2 0xc941d1823d0616))) (q (q (w 0x129c49884ab15fa 0x3c40f3801b0b62 0x175c0d141ed8f26 0x2b5411e865b05be) (w 0x68e0f3801b041e 0xb7c1408a250a35 0x3c40d184110036 0xb840c988f88347)) (q (w 0x9d4140833102b6 0x14c400d86831032 0x184432587fb03ce 0x8f418582270c2e) (w 0xb42d881e70346 0x18720c9c22301e2 0x6f42918785002a 0xa9c36c82e100be)))) (q (q (q (w 0x3c4016801b13c2 0x66c26a801a802b 0xfd20d1c3e704d6 0x1eec32c8ce9033a) (w 0x217430a861703be 0x1e1408e82f30452 0x74c17082810a46 0x8f418580150346)) (q (w 0x3c424b801b0b62 0xb429287530446 0x10cc25a84ee802b 0x43424a8c990056) (w 0x148c2be402b8036 0xac08881d50347 0x5401082e3037a 0x64c3c985250ea6))) (q (q (w 0x125c016801b07ce 0x18ec54540158ee2 0x12ac29284850c0a 0x862168523094e) (w 0xc2c17181bd0345 0xb400d81e5052e 0x185408e881e8327 0x17c29182270f0a)) (q (w 0x8f413f86d903be 0xb7c2d781bd016a 0x14943a9819305c2 0x1d8c11180150e5a) (w 0x6c2d880f10042 0xcca00ac497005a 0x35642d28ae10946 0x9dc2b0802b09fe))))) (q (q (q (q (w 0xd6a015c01b009e 0x66c47881ab14ee 0x2b8400d802d0056 0x1ec408840b5802a) (w 0x546718923016a 0xb8205ac01b0336 0x2d415489490062 0x6c00a8ce30336)) (q (w 0x2f843e28ada802b 0x2b946718979094e 0x195a015c02b08d2 0x1b641da805f040a) (w 0x3384208838705e6 0xc625384a90a06 0x17c4005828d0091 0x19240e280090e5a))) (q (q (w 0x1e5c07280e101ce 0x1d4c02f899b0c3a 0x32cc36c8387121e 0x11943788433073e) (w 0x113c235890108ce 0x843b182230062 0x148c01580f10f0a 0xb7200ac02d002a)) (q (w 0x5405240218426 0x6c15285f88057 0x185c1d384e28063 0x8f410982290a9e) (w 0x6c3b185b105be 0x15a457885231852 0x1d8c05b83710f26 0x2fcc1cf8bf10822)))) (q (q (q (w 0x11a423988110ee2 0xb4087844f08ee 0x66c5d280f1054a 0x12600d802b0062) (w 0x252c2d488eb1639 0x5402484a712d2 0xc40cd8ba5054a 0x22d2018c01b0056)) (q (w 0xb401880f1023a 0xc413381ea8063 0xc600a801b009e 0x29a024c5230059) (w 0x3c400d82e3047a 0x2d618b801a814f 0x1744114824b0f29 0x64e078811d0b62))) (q (q (w 0x24ac0d3805b0db1 0x8f417181bd03aa 0x3c409c801b0b62 0x3520d1c15d02ca) (w 0x130c2638579001a 0x171c49585f50966 0x185c3dd85e90f2a 0x180c0d182290c2a)) (q (w 0xb427985b10326 0x79c0f0811d0272 0x360ae816501e2 0x12b430a87bb19d1) (w 0x1d8c2a782290ea6 0x159c1ec823d163e 0x21bc171847303b6 0x6c2d881d5006a)))))) (q (q (q (q (q (w 0x47401580310216 0x35607880490f0a 0x207411e89170f65 0x3413986210756) (w 0x1e4c06a86d901ee 0x47442e81df03ce 0xa0407880490f0a 0x13c42c829b0e5a)) (q (w 0x43405a86f10036 0x3601580150062 0x23541b983bf1a69 0x207465e40d58a4a) (w 0x1a0c44b8621047a 0x15406a879303ce 0x2b405b876301ea 0xa0414d872d001a))) (q (q (w 0x6c02785b110b2 0x1243c2811d005a 0x43401580b501e2 0x2392006c0150062) (w 0x169c2d4832b0a2e 0x984152856d0b16 0x1fb43c940158036 0x3408782188057)) (q (w 0xc42dd82e28063 0x5c4aa40318036 0x2b9c436858e8093 0x145c2dd8a75016b) (w 0x342ae802d0a32 0x16ec05a855c81ab 0x2bc120889a816b 0x225c0ae81650166)))) (q (q (q (w 0x1cb40f3821510ba 0x4742ae82810536 0x6c027800d0e32 0x54088813905be) (w 0xb42ae85bb016a 0xd1200ac01b001a 0x6242d588f9008e 0x1243c980150552)) (q (w 0x148c3c2803101aa 0xb42ae801b0a4a 0x29d46754015801a 0xcfc54e84b88063) (w 0x44401882e70a2e 0x6c15482a50b76 0xb4291800d0aba 0x11140f84031802a))) (q (q (w 0x10bc05a818911f2 0x3542d587db08da 0x157400a80310bf2 0x1d4a00ac02d001a) (w 0x74c018c4bf046a 0x543b1800d037a 0x1494170801b009e 0x157400d82a9005a)) (q (w 0x1260168523001a 0x6f40ca85250061 0xb416f82e3054a 0x157400a804f0ec6) (w 0x3402485bb0036 0x3443e802d0a46 0x149c57c8afa801b 0x17e40e581cf0222))))) (q (q (q (q (w 0x5600d800d0e0e 0x10442168ad50ec5 0xc600688aa805b 0x3438381cf0155) (w 0x24ca024c01b002a 0x32ec00a40ab83be 0x1245db40b38036 0xb8a05ac01b0166)) (q (w 0x34d206ac01b0092 0x252c1d28b4307fe 0x1f9c49987e1094e 0x14ac25b829b009e) (w 0x34383852d0062 0x27c00d80150556 0xaa406a8743006a 0x2cc01880150556))) (q (q (w 0x184a06ac01b016a 0xd43f0870506e6 0x14b42a38551167a 0xaac154804f0e86) (w 0x14ac25b80150536 0xc400d800d0e0e 0x2d405980d505c6 0x2e3a01ac0490036)) (q (w 0x2b405b876311aa 0xb8c295852d014e 0xc400a829b0502 0x6c00687070166) (w 0x29e01a87930092 0x1e1434184af0ae1 0x34383878d0a56 0x79c01880150502)))) (q (q (q (w 0x29c1d380350f26 0xc410c887d0063 0x12400d8015054a 0x5414d872d01e2) (w 0xc605280158036 0x6c16f821d0b1a 0x340da8706806b 0x240432786c68093)) (q (w 0x10cc02487fd13e2 0xa5401a842d0862 0x4441858b2105be 0x73c0e581d10aba) (w 0x6c0068707009e 0x6ea024c031002a 0x343838bb7009e 0xdba052c0310036))) (q (q (w 0x1e4c17981ed0822 0x14ac49485510f0a 0x2b404d80bf0ec6 0x14b43a9817701e2) (w 0xa5c3968031047a 0x1dc03980090bf2 0x1574171830b014a 0x5400d800d0e0e)) (q (w 0x7b4208807c814f 0x15443c2878d0f26 0x2dc29585271252 0x27c3b889750ec6) (w 0x1cc00480a701c2 0xa5c39680a500ee 0x14b417187530616 0x157407885f902ee)))))))) (q (q (q (q (q (q (q (w 0x5400d800d0e0e 0x3442024c0490062 0xc2c17181cf006a 0x6c00687070316) (w 0x6c2d780150092 0x3d201ac0490062 0x13c1518295194e 0x1da424a40738036)) (q (w 0x72c2ae81110866 0x6c0068707039e 0x1f601a8031002a 0x89a052c2e30035) (w 0x29411e85850156 0x88c1da865b0c32 0x1e143a980f105e6 0x1d8c03e852b0a5a))) (q (q (w 0xc42d8800d0e0e 0x157203ec0350822 0xc400a807d085a 0x62c2fc407d806a) (w 0x12400a80a50616 0x296407285ce814b 0x6b403e82df00e6 0xc2c02481cf0222)) (q (w 0x157421688f10396 0x1c1c0528031006a 0x5600a801b001a 0x44400a82950b5d) (w 0x12405281cf0396 0x6c00687070062 0x1c345f68ba6801b 0x342214015809e)))) (q (q (q (w 0xc61b987928037 0xdda01ac00d08fd 0x2b421c4049942a 0x77c07a8073801a) (w 0x8f4161805504fe 0xa5c00a8d1105be 0x17c632407d8222 0x42c03e40a58332)) (q (w 0x24ac24d40a7821e 0x2ae0b385ff022a 0x18c36b80a70d92 0x5fc0de805f00c2) (w 0x43c00a82c303a6 0x2ac39040a7801a 0x15c02d87510586 0x29c03e800d0d9a))) (q (q (w 0x74c0bf810b037a 0x130203ec10f002a 0x3d416f80ad047a 0x63c02a8523014a) (w 0x43c00a807d0586 0x56006804f03a6 0x1e4a03ecc9b1a81 0x7cc3c940a7877e)) (q (w 0x2ce2b487928157 0x1e4a05ac5490f25 0x153c3c940d58a96 0x42e3ee879281e3) (w 0x1e4a0bbc5450f25 0x34167417f8a7e 0x63e29882028313 0xaba0c9c5310791))))) (q (q (q (q (w 0x15843c94195801a 0x6b61dc87928347 0x1e4a0ddc5310795 0xf043c941c58786) (w 0x786006839083b7 0x1e4a0f2c00d0741 0x7ec3c941eb83f2 0x7c600682d083db)) (q (w 0x12e20f9c00d0fdd 0x3420d41f58a62 0x7ee006843883f3 0x1e4a100c9550f25) (w 0x3421e4203906a 0x83e3a18792840b 0x110203dc00d00f5 0x342fe4215801a))) (q (q (w 0x886006847c8433 0x1e4a111c00d0905 0x3424e42339396 0x9065628792846b) (w 0x1e4a130c53114dd 0x14c41e3426f9542 0xaae298832484ef 0x1e4a157c53114c1)) (q (w 0x14c452c42b58d52 0xb3e0068a5c8587 0x28e2168c5311571 0x343d542e78a62) (w 0x6c60d8879285eb 0x1e4a126c00d0499 0x14c438042fb968e 0xc962988a6c8617)))) (q (q (q (w 0x1e4a195c00d0941 0x14c43d6433193c6 0xcd600684ca8667 0x18ba1a2c85f0f25) (w 0x25fc3c9436f801a 0xdce3e5879286e3 0x1e4a1bbca650f25 0x14c456943919486)) (q (w 0xe862988b868727 0x1e4a1d5cc670f25 0x342bf43b9967a 0x342da8792877f) (w 0x7f60fe87928783 0x23e21e1c53115fd 0x3427a43c78a62 0xf2e00685e68793))) (q (q (w 0x1e4a1f2cca30f25 0x32543c9440b99ae 0x10be2988ccc8837 0x183221cc00d0bfd) (w 0x34312443d801a 0x110e00684868883 0x2812232c00d10c1 0x3433244738a62)) (q (w 0x11fe29887bc88fb 0x1e4a240c5310cd9 0x118c3c944838932 0x12e298804a88c7) (w 0x1a7221ac4350f25 0x3435b4485801a 0x126600686ba890f 0x1e4a24ec5310d7d)))))) (q (q (q (q (q (w 0x34361425384a6 0x12c631587928943 0x1ac225ac7df0f25 0x14c400f44b9801a) (w 0xafe29882be803f 0x1eda260c531118d 0x233c3c944c38a62 0x5e00b87928997)) (q (w 0x1e4a26ac00d0d65 0xb543c943e387c6 0x136e2988a5285ab 0x1e4a26fc00d09e1) (w 0x341ae44ed902e 0x14c4476435d8f26 0xc36186879289e3 0x82a27ac00d0fed))) (q (q (w 0x3415e420b801a 0x13ee5a08792857b 0x1e4a27ec8690f25 0x14c454a44ff9932) (w 0xd1e1a387928a07 0x19ca28cc00d0d59 0x12543c9451b801a 0x7de00681f6892b)) (q (w 0x147229ac00d0dfd 0x34066451d8a62 0xace1598792819b 0x14a29fc5310b91) (w 0x14c41ad40538a62 0x15162988ad086b7 0x2622a3c5310e45 0xf543c94099801a)))) (q (q (q (w 0x1246006849087ab 0x12ea2a4c00d0cf1 0xae43c944bb8a62 0xda629883688573) (w 0x5820eec53103b9 0x85c3c94161801a 0x152e2ce8792842f 0x1e4a0a3c1470f25)) (q (w 0x96c3c940ed81da 0x95e006825684b7 0xd5a2a7c00d106d 0x3424d4357801a) (w 0x154600685d28937 0x1e4a01fc03f0f25 0x9743c940c18182 0xede00683b684bb))) (q (q (w 0x1e4a128c00d04a1 0x342df4145828a 0xade00682b68ab3 0x1e4a266c00d0999) (w 0x341e8454d8a9a 0x137600684dc87a3 0x13aa20ec00d0839 0x4bc3c944eb8a62)) (q (w 0x15764ac8792825f 0x1e4a2b0c00d0b71 0xac43c94567910e 0x117e006845e8563) (w 0x1e4a20fc41f0f25 0x13dc3c945658aca 0x15062a0879289ef 0x17ea2b4cd5f0f25))))) (q (q (q (q (w 0x3407f456b8a62 0x1006006840081ff 0x1e4a17fc2ff0f25 0x14c4181456d8c76) (w 0xd561aa87928607 0x1e4a006c00d06c5 0x1a3c396407f80fe 0x8be117819286c7)) (q (w 0x15bc22c88850069 0x15c612283568a63 0x116414683c904e5 0xf261c381e084e7) (w 0x48a2b9c1e703f5 0x6a091c223095e 0x1ec31445798c12 0x15fe6bc87268afb))) (q (q (w 0x160e3bf8b630de9 0x126a086c10d0af5 0x14a40dc457b83ce 0x3d22c6c0f30cde) (w 0x9da00fc0c5003e 0x1c1a13bc44d07b2 0x195410c459380ee 0x20022cccad50b2b)) (q (w 0x27406a459d8bb6 0x169e0ef80d48b3f 0x2fc22d4cbef094d 0x16a45878479072e) (w 0x2bd45a884a6872f 0x160c3ba4479996a 0x1a2c273855e8b07 0x90c2f985cd0d3e)))) (q (q (q (w 0x2124197423f847e 0x18c433881e08487 0x89c0098224865f 0x89e29280168027) (w 0x214191832d0809 0xa3c612873a8647 0x101609b82e2851f 0x169a17dc4cb05f5)) (q (w 0x95424c44e78aa6 0x16a612381f08b4f 0x6221bac3750069 0x874401457d8afa) (w 0x23843a3421d85be 0x116416645b18266 0x13d42cb84908b6b 0x165e0f383af08fa))) (q (q (w 0xb82064c0c909d5 0x26c45d42998532 0x16562ca83f689d7 0x1a603487c70709) (w 0x4ce2d881330e3d 0x8ac38d84150e25 0x196430c83f7108a 0x8cc01a801b03be)) (q (w 0x14944848707096e 0xdb409a852d0a52 0xd222d8c2e90ec6 0x243a2dcc3850cd2) (w 0xffc25545bb9272 0x11142dc45bd8b76 0x1652222c385094a 0x1e401384450822))))))) (q (q (q (q (q (q (w 0x16f43b1893f0006 0xe9c056836d026a 0xe1203cc5250b76 0x6e41a084459046) (w 0x26c2558b130a52 0x16ec03c80c70186 0x2424250877c80f3 0x279c1e282e907ba)) (q (w 0x1e404d852901ca 0x24220dcc0c70186 0x6e4004434187ba 0xf120dcc0c30136) (w 0xd2219ec2eb067a 0x2cbc19e85250896 0x223a252c1b90136 0x291a252c4a5008e))) (q (q (w 0xecc1fb459581ca 0xdb409a80350cb2 0x16540628763074e 0x1d8a2cac079015a) (w 0x16e6177840306ea 0x6e40138403127d 0xdbc06c87808b77 0x16f63be836d026a)) (q (w 0xcac227812f0f4d 0xdb409a877d06de 0xe141c385bd13ce 0x165425285bb00ea) (w 0xf742d845bf80f2 0x291c06285b1878a 0x26c1d380ad0b7e 0x16544f381b900f2)))) (q (q (q (w 0x1e42de888e8b7f 0x12ec29289db0376 0x16fc0c983db05d6 0x1112175c09b0b2a) (w 0x12942dd82eb070e 0x16542df81bb018a 0x223c19e42eb8136 0x149404d80470692)) (q (w 0xc3c17483c4867b 0x9e04d8403004e 0xcf401384eb0709 0x16e41c240278a52) (w 0x2b41b6813509d6 0x9e013844b074e 0xba61cc83410f8d 0x1de45bf853b0ab1))) (q (q (w 0xc3e00d86090ef6 0x99423f83db13b5 0xf740d68583084a 0x192c1d380e900d2) (w 0x215c1b68135006a 0x34b41ca82e901f6 0xa3c1b68135061e 0x1e404d80ad018a)) (q (w 0x149429481b90e32 0xdfc1be852d0e0e 0x16544f382eb004e 0xe9c0dd85b0804f) (w 0x9c06c888e80d3 0x6e42ca89e700d2 0x9e056809b00f2 0x2cca034c193002d))))) (q (q (q (q (w 0x1e621c801b014a 0xada04dc0b71961 0x1241bc40a58502 0x96462380b08093) (w 0xa242d44135821e 0x6e61448682835b 0x7ec2cc855314e5 0x1c2408841bb8922)) (q (w 0x7760ee873684b3 0x25c2036c1cd00d9 0x19343cb41cd865a 0x1efc1d542658766) (w 0x70c28a42e9886a 0x8242e642eb830e 0x7ec1ab8251037e 0x41412284cf083a))) (q (q (w 0xcb64b488ea861f 0x29c10b88df11d5 0xcf607c8518842f 0xd060fc84570ee1) (w 0x1c643ca81ad0e59 0xce20d6c7970e82 0xce62c0807b0c52 0x186031806107e1)) (q (w 0x6a40ad826d10d5 0x2441048a8100c2 0x8a411282bb03be 0x1c6426c87950146) (w 0x207410c85d10ea6 0xb1419c82810446 0x82606d86f08123 0x962162c4c3094d)))) (q (q (q (w 0x10540984135826a 0x9662b780348263 0xcaa1a4c56f0035 0x30ec5d7432b8ade) (w 0x36c6a2437d8222 0xd432583f886ff 0xc24062840f074e 0x148c3c68771066e)) (q (w 0x14a43a943858ade 0x36c3e64385870a 0x1df438c84111786 0xd8c1ab43958e82) (w 0x204a1ccc56f0e82 0x15bc03d43ab8336 0xf6e07c86f0878b 0x1f620fdc56f03f5))) (q (q (w 0x15bc383878d0af2 0x100e2b7857087bb 0x1e32212c4af0f19 0x12221ac75302aa) (w 0x1262b780350c8e 0x11163e68d450329 0xc7e22a832f063d 0x1df43cb808d15c1)) (q (w 0x35c37884450d4e 0x8ac067824b0f2a 0x1c1c29484d91436 0x186403d866b03ce) (w 0x38438c801b0bae 0x562046c52d0ade 0x236046852d0a52 0x1112060c5250181)))))) (q (q (q (q (q (w 0x1e544ba877d01ae 0x27406a85530aa2 0x19ac38c84ed0822 0x2340ed80c100f6) (w 0x24aa046c56f01c2 0x112402b805b0382 0x1b64292878d100e 0x8a411582491612)) (q (w 0x87c3c2826b09b2 0x1d8c4d2856f016e 0x23400d86190c12 0x1f0c1df401b8ade) (w 0x9ac3788363067a 0x13c3a0807b0c52 0x1c6406b80578ade 0x91419e401b8036))) (q (q (w 0x6e294801a80b7 0x2363be83b30889 0x1fc200dc0970035 0x2774426816b0bea) (w 0x148c024878d0716 0x146c17881790752 0x1d4c56a83b507ee 0x88c34c80350cb2)) (q (w 0x9a2067c56f0ee2 0x2d8a0b5c3450722 0x1df404684450a22 0x15a0e0c6f10ee2) (w 0x120202bc0d7017a 0xe1c254801708ee 0xbbc3ca83790496 0x103c4ba841111d6)))) (q (q (q (w 0x1542b787530812 0xd43238191013e 0x6c1358007017e 0x15c38c80e101ae) (w 0xe1c02442498ade 0x33c20884130956 0x1584383806f0db2 0x16c3a0819100aa)) (q (w 0x1d8c262807b0c52 0x9ac04780070492 0x35c378801b0ea6 0x15c38c80e10ee2) (w 0xecc1a0401b8ade 0x702024c56f0efa 0x1ec01a866b0c96 0x351402480bf0ade))) (q (q (w 0x35c378801b0efa 0x37c396401b81c2 0x47404d401b8036 0x27d45f840358ade) (w 0x15e2b781a68093 0x6a202dc56f0349 0x15bc0c4407b8ade 0x37e2b78228819f)) (q (w 0x8920c4c56f03e1 0x15bc11541a58ade 0x6a62b783fa834f 0x10820e0c56f03f1) (w 0x15bc4bb41f18ade 0x8962b7864c83f3 0x852102c56f0409 0x15bc10c42158ade))))) (q (q (q (q (w 0x8862b782208433 0xb3a111c56f0445 0x15bc19a42298ade 0x9262b7836e8457) (w 0xf02135c56f09c1 0x15bc51d42cf8ade 0xcd62b783ca865f 0x122a1b7c56f0871)) (q (w 0x15bc23f43798ade 0xe462b784848717 0x121a1e0c56f0a3d 0x15bc01743cb8ade) (w 0xfde2b78542805f 0x137a1fdc56f09a9 0x15bc27a44138ade 0xd662b783588843))) (q (q (w 0x201a105c56f0415 0x15bc0e444398ade 0x11262b7851a8393 0x2620fbc56f03ed) (w 0x15bc16940998ade 0x5862b7816085a7 0xd5a12bc56f04ad 0x15bc2a843578ade)) (q (w 0xf862b783e08897 0x9421cdc56f0735 0x15bc2ac42518ade 0xf462b783d088ef) (w 0x107223fc56f09b9 0x15bc269441d8ade 0x12162b785608903 0x3fa22fc56f08bd)))) (q (q (q (w 0x15bc00640ff8ade 0x1ce2b78072801b 0x1e2200c56f0801 0x15bc2d440798ade) (w 0x122e2b7862c890f 0x15ca1bac56f06e9 0x15bc2cc44918ade 0x48e2b78122894b)) (q (w 0x4a25dc56f0af9 0x15bc2cb40138ade 0x26e2b7809a899f 0x7720ddc56f0375) (w 0x15bc12141dd8ade 0x9962b782648487 0xd02187c56f061d 0x15bc0d643418ade))) (q (q (w 0x2462b78090835b 0x162c0a68377027d 0x19d43198189047a 0xa6c3e68741032a) (w 0x68c14082a100ba 0xf9422781c0829b 0x89421d8797029a 0xb741408378829b)) (q (w 0xfc13185530f2e 0x13fc510811112c2 0x53414c8d44807f 0x3d201fc03f0822) (w 0x8f442b802300e6 0xa5c13f82df03be 0x1ec40888d111a62 0x104427f804f0e32))))))))) (q (q (q (q (q (q (q (q (w 0xfe01f837f029a 0x13641a4861901bd 0x2e540a6c7190e0e 0xa6638c82450313) (w 0x3e42a481a30121 0x12b406d80b50de2 0x13640d284c703be 0x10341778b950e0e)) (q (w 0x1e141228299015a 0x18641e286290e32 0xa6610c86810692 0x1f346a2803f0885) (w 0x36c253877d007f 0x19c400b82a18ee2 0xb7614c874104b2 0xb742ae80ad0311))) (q (q (w 0x76c03482a08313 0x107c2c78321014e 0x62411e824b0f2a 0x96433882990e82) (w 0x1e9c22241898e32 0xfe01f87708533 0x6bc22c829b0f2d 0x1ac1d3842d0826)) (q (w 0x1df407a8a2f0046 0x36c37880c5007e 0x2e5412c86710ee2 0x7ea01fc85701ce) (w 0x3e4104429b83be 0x2eec0248cf68543 0x2e5406d847f06ae 0xa843ca8255084e)))) (q (q (q (w 0xa86216803f0e82 0x62615c83070311 0xa86150840d10ae 0x2dba16ec3c50c51) (w 0x6c07382a1070a 0x215c1c281888543 0x8220c4c0e7081a 0x39c0c484110682)) (q (w 0xfc15085b30efa 0x914296814c8313 0x624056803f0e82 0x14a41b682b30e32) (w 0x85427381fa8413 0x2b420883ff0543 0xe5421687950146 0x1c640c480e7007e))) (q (q (w 0x1d04187877c860f 0x2b40738771007e 0x2e5438387190312 0x5c25382090ea6) (w 0x31c183820901ce 0x13c492403f8312 0x1a60348b728313 0x2232104c04f0561)) (q (w 0x9541cc42b1809e 0x12dc0bb89fe860f 0x300c3dd822282ef 0xd0611e83568643) (w 0x7ec12c853309c5 0xde612580b70896 0xc605e80c10061 0x2b3a060c2550f35))))) (q (q (q (q (w 0x2bc1f8433b8676 0x2be39682830b8e 0xa143dd869b047d 0x88c10c820b095e) (w 0x1e3415d8381066a 0xe1647b873e86ff 0xcd21cac1030da9 0x17aa149c29308be)) (q (w 0x11a42a543f182f2 0x10ee43b8718884f 0xc5e4c58343062d 0x226a1a1c5550895) (w 0x1754383444382ca 0x11f450f81fa88bf 0x16746a244c783ce 0x352081c1030db2))) (q (q (w 0x1df2109c21b0426 0xff419641038206 0x57422143fd90de 0x1cc41a187328887) (w 0x15c08d81150886 0x5c208860900b6 0x12a42558349040e 0x7540e980810222)) (q (w 0x25d41fe83df037a 0x1c4079808f013e 0xab40c880e900aa 0x40c0278719105a) (w 0x176c42a40818bb6 0x131c39640818102 0xe7447584a7002e 0x1045d980ad1236)))) (q (q (q (w 0xff43cc80f501c6 0x11c03380d901ca 0x40c02787190102 0x1b2407b86e08103) (w 0x81e02f848481e7 0x10b436d83150541 0x131c253841107fe 0x16342554315815a)) (q (w 0xc5400b814f121e 0x3cc26386f101ee 0x10c07280f5015a 0x204027871901b2) (w 0x1e08180070312 0x10e21c811d0f09 0x3ce36c80f70de1 0x1334396414f8102))) (q (q (w 0x24410805500ae 0xd2430482e3037a 0x5740b2892a862b 0xd242eb82710882) (w 0x24005872d02bb 0x13c18a82670272 0x9c60cd81af0502 0xc56005813902b9)) (q (w 0x10b40d782a304e1 0x101a138c0d70336 0x11ac034831d111e 0x129c2558475161e) (w 0x53c06b839704e2 0x40c0278719000e 0x36c0a740078102 0x20ec0044007800e)))))) (q (q (q (q (q (w 0x3cc040c0d901ae 0x112a079c0070e0e 0x4da0a7c411115e 0xab41fe888b0316) (w 0x175464181d100de 0x1c1c5ca80f30bb6 0x1e0278103000e 0x323c1cf852b0c09)) (q (w 0x7441ef842d19c2 0xcb425340f3855a 0x76e0ed859e826f 0x103a138c7651051) (w 0x1b8a151c40d0a8a 0x3de49e86cb01ee 0x33c0d2826d0d91 0x33cc0d08101048a))) (q (q (w 0x664080873c819f 0x1e40678057087a 0x18241e286290e32 0x1d02067c3490c32) (w 0x1c2ed819992d6 0xe20d2c82d0343 0xe6042808902a2 0x3da042c96305d9)) (q (w 0x6844004151800e 0xccc204415182a2 0xd0e00b84a8865b 0x1b8c3a2848b0e8d) (w 0x9ac37b43978e3e 0x4cc1cb80f90dea 0x124254844f17ca 0x12ac1a1842d000e)))) (q (q (q (w 0x23ac1b0803884d7 0x1e6425581a10856 0xeea135c26b00e2 0x6845dd8009017e) (w 0x694135839d11d6 0x1d02081c1510206 0x1c06c815187b6 0x22081c103000f)) (q (w 0xb1c24841a58036 0x27c0c9426b88fa 0x68442a81028327 0x145c1004007800e) (w 0xe619180388207 0x4bc27e84e908d9 0xb1e14484028343 0x33a40d381df0339))) (q (q (w 0x8a438a419d823a 0x24a0d3c70d0e22 0x127c22d838d05ca 0x70419586550c8a) (w 0x1122049c2190446 0x12941f942e5816e 0x86405b86550647 0x162417041a7834e)) (q (w 0xa0423e42a98552 0x227c21d83688687 0x1fec0dc43618442 0x17dc00941b98442) (w 0xda62e584b28027 0x1e5219ec2550679 0x13941c843978a6a 0x151c4ec8ae4873b))))) (q (q (q (q (w 0xa2436043bb88d2 0xd2439687971a3e 0x10ae2b38ae487e7 0x166a1e8c3d10ed5) (w 0x32e221dc457050e 0x1a44351855f04da 0x1a6c14182850b9a 0x61c27c426d8432)) (q (w 0x4ec190418782c6 0xd5c105826d0286 0x252c21b4143895e 0xab623d82ad1776) (w 0x1e12017c411005d 0x22c3ba43218bc2 0x5fc19f44378f12 0x4ba0bfc8df07da))) (q (q (w 0x8e219fc10314ea 0x13ec12f812507fe 0x13ea092c12f01da 0x9bc01b4239924e) (w 0x8fa137c0a70346 0xdfc2578143030e 0x276c1af85a4847f 0x14e429e8553074e)) (q (w 0xffe163879686bf 0x2402221c5310e39 0x1dc222dc4a7073e 0x10643ab446d8926) (w 0x23144808b5a88eb 0x338421989008917 0x252c1d1449188b6 0x141407844938952)))) (q (q (q (w 0x11ec0a382d681e3 0x7344804147809e 0x42ee41cd88ce 0x15ec396400180ca) (w 0x149429687070f1a 0x8f41a182de80cb 0x9c1dc42d79436 0x10a1a1c0f50996)) (q (w 0x14b4383834300aa 0xd24304804f096e 0x622021c0650a4a 0x1961a284fb0142) (w 0xd0a021c5290085 0x12dc027843900aa 0x29417043438e0e 0x2960b3836f037a))) (q (q (w 0x9d2068c04301a1 0x78e1a485d703c6 0xb5c29384d90e0d 0x13c1a486190e5a) (w 0xdbe08e82d684eb 0x3d404c84110045 0x8e06e80c50bb6 0x2405f809f11ad)) (q (w 0x43c53b4099803e 0x1fe45be409f84e2 0x1c9444482d6817f 0x43e1a48619009e) (w 0x3d213ac52304e9 0xa0405682e1036a 0x1cb4297847d098e 0x1e1a0dac0d104ea))))))) (q (q (q (q (q (q (w 0x1cb43c6849f8af6 0x1d4a0dac1b504ea 0x1314190427581a2 0x2082265c2590cb2) (w 0x39407080090ad2 0x5c18b829889a7 0x19c406884d30533 0xedc31b44d584b2)) (q (w 0xe2405c80bb079a 0xc843c280330e5a 0x196420a8401072e 0xce12c86711306) (w 0xd7425f859d0de1 0x1cb43b887970aea 0x1d8c26984d50173 0x34429387070066))) (q (q (w 0x1df43ca8275036a 0x1534059815e8067 0x14240c483e301aa 0x13c17d80a701c2) (w 0x32ec1868bb68167 0x3560328c29060a 0x8e07080230011 0x2f640e080dd1a65)) (q (w 0x20ba011c0e50046 0x12fc37284ff0f62 0x11b42ba835d0822 0x1c843ac80230e96) (w 0x18f2011c2590ce2 0x96432c827585e6 0x8c26987630f0a 0x3440da803301aa)))) (q (q (q (w 0x2ec0ce8374860b 0x33a41db83e106d2 0x1864279811d05e6 0x67610c86810692) (w 0x1cb405c87630f0a 0x1c1c0688023060a 0x6d401980d50a4e 0x12da011c5230efa)) (q (w 0x1e52019c2fb0aca 0x1d8c02787530996 0xa0415b872c8173 0x2e4295870702be) (w 0x1fc3c6804f0066 0x2e4154804c8173 0x1fc06880e10312 0xa62026c1b50046))) (q (q (w 0x1f3205cc2590ce2 0x1d8c1cb844f062e 0x2e612c86710172 0x35426482a9173d) (w 0x2e2032c0650346 0x8c03280d1009a 0xca026c77d036a 0xf043784033809e)) (q (w 0xcc06e83b30f2e 0xce011804d036a 0x1e5c3b887a70449 0x3644be80be8173) (w 0x12fc19582490822 0x9cc37840bf8b3a 0x1cb43b880d58f2e 0xd242eb82590c96))))) (q (q (q (q (w 0x12fa0dac3c50d5e 0x2fc3b180cd10b6 0x96433881b51936 0x34401980b90f1a) (w 0x8e3be804d0046 0x1c62019c11d0149 0x24a011c04f0046 0x330c27d404d844a)) (q (w 0x14dc37a4093868a 0x11a402284a68173 0xb4418e8406808b 0x2f7c5f084c3015a) (w 0x1cb41fe8049045e 0x1864292824b0036 0x129a05fc0450692 0x131c26180ad065a))) (q (q (w 0x2fe05f87310092 0x151c2d2850104ed 0x65a066c469094e 0x4743a982d717aa) (w 0x196408783af009e 0x3461a4861904b2 0x1e240dac41906f1 0x149438380cd01a2)) (q (w 0x2fe05f87630a4e 0x1d5c36d82f702b9 0x964225872d0c8e 0x3342258788819b) (w 0xa042a981110272 0x23ac1c381af07da 0x20542a587070822 0x149c25384a9026e)))) (q (q (q (w 0x2fc05982270a4a 0xf64078844c8167 0x7fc1768b1d129a 0x252c40a80e102fe) (w 0x13c2348427094e 0x3460bc88a0819b 0x2dc1b480630909 0x1cc41db83e101e3)) (q (w 0x1c1c08e8ce907e2 0x186434087530a4e 0x9641a482190cb2 0x1e1409cc76309e6) (w 0x8c05f80b30a4a 0x5fe1dd842a8167 0x18642bd8c7f05ad 0x89639681ff8692))) (q (q (w 0xad2113c52d0e0e 0x57c25480490b46 0x89c107807f0ace 0x20420bfc4b702fe) (w 0x89e02483bb055e 0x1e0a024c2c50091 0x89c0244299891e 0x12602783bb06c2)) (q (w 0x12dc23482fb162d 0x1012113c20f009e 0x11040e7805502b6 0x1dd43c78cbb02aa) (w 0x1cb41b2814f0eae 0x20ec14088eb070e 0x14bc0af84a70952 0x13c12c8647002e)))))) (q (q (q (q (q (w 0x5fc024822700fe 0x2942b18438829f 0x1e3a0aac3490c12 0x16436d41cf8bd6) (w 0x2dc2f583f50eea 0x1db202cc2f3039e 0x104417241cf8532 0x113c0e78059073e)) (q (w 0x1d4c17683131296 0x53c3b18059926e 0x5fc024820f044e 0x96432386590c96) (w 0xd52059c0230166 0xb0c081414f8a82 0x124423480450926 0x129c1818354808b))) (q (q (w 0x40e62e842d07fa 0xd6c456852704e1 0x43a0bfc4930a2e 0x113c29387070842) (w 0x40c3b1804502fe 0x53c6718ae112f2 0x1164bc8103008a 0xd82087c1e706bd)) (q (w 0x1941dd814f809e 0x11602289790206 0x118a059c0230166 0x40e10b848308d6) (w 0x237c475842917e1 0x1c6c3c585c3074e 0xb5c2938707023a 0x1864027872d03ce)))) (q (q (q (w 0x149410c869b0692 0xb5c102871a82ff 0x149c383872d03ce 0x1864027817f0ec6) (w 0xfc43ca417f8692 0x196410bc763039f 0x14940bf810304b2 0x9c601180b302ff)) (q (w 0x1cc43cd82350ee9 0xe4290850c8533 0x19c02383330082 0x1cc201cc003026e) (w 0xaa616b80df0496 0xaa408e847d0e51 0x2b401c81af0502 0x1c1c04c809f139e))) (q (q (w 0x7d41a486190a4e 0x21cc2e2878a8073 0x1cb204cc7290f12 0x149c383809f86de) (w 0xe43b1809903eb 0x86434d83490c32 0x44418a80088073 0x1cb40ed82a701b2)) (q (w 0x6bc09482b10502 0x4dc25389230e0e 0x4a601c80170a4e 0x2a42f180610909) (w 0x46c178897307d2 0xea42ad8caf01a6 0x92c04d85eb0762 0x65c22580b7040a))))) (q (q (q (q (w 0x1e243b6878b0212 0x1c1c39687530272 0xe409487630a4e 0xd242f486590c32) (w 0x8c027852504b2 0x1e32030c0b304e2 0x1cb43c2811d014a 0x55204dc52d0e0e)) (q (w 0x79c02540a9823a 0x1a6c25b82fb0e5a 0x1c1a025c04f0432 0x12c10b40d383a2) (w 0x12e04d82590cb2 0x2413980d90de1 0x6c39687710f2e 0x24c41d184aa8237))) (q (q (w 0x92c1c584110253 0x2045d986f10532 0x175c12c864b01e6 0x53c1e286af0692) (w 0x12c04d82250e0e 0x20ec08d878c8103 0xd242eb82590c96 0x4e602583c50d5e)) (q (w 0x4dc09c80a90e0d 0x12c04080170e5a 0x73a025c7850136 0x196402587630136) (w 0x8c030804b84b2 0xb5c39640618166 0xd2430c81f48103 0x8f426280de8137)))) (q (q (q (w 0x1d8c3838803023a 0x40c06e85271246 0xd2430c804f0136 0x40e3c284910a4a) (w 0x4de38380b7040d 0x4e666e806f0321 0x10b462e8303094d 0x4440e987f2829f)) (q (w 0x2eec244849506d6 0x34e45d981b309de 0x129a0c8ccdd19c2 0x1d4a0d9c42d002e) (w 0x1cb40d98763033a 0x149404d85270e0e 0x133c3b1409b8206 0x8d43768cdd029e))) (q (q (w 0xd242eb82590c96 0x1ca429283c50d5e 0x26c3c581030eda 0x1d8c09b86d4839f) (w 0x73c0d981910a4e 0x40c04d87290e9e 0x10cc245409b8a4a 0x1f1413b4103918a)) (q (w 0x4de25384a90862 0x240423382ab1965 0x1244081814f026e 0x161434284a68207) (w 0x6241dc80b5043a 0x12dc02782fb01c2 0x40e04d80dd0206 0x186430480810685)))))))) (q (q (q (q (q (q (q (w 0x1bb2040c52d0692 0x1ca43c1878b04e6 0x1c1c040811d1112 0x192c02784790a5a) (w 0x1abc1a485d704b2 0x206081809b078a 0x4e461680f3165d 0x2dc23b40f3809e)) (q (w 0x1254088876303a6 0x3cc38381ff0366 0x34e45d984ef0e5a 0x204081809b19ba) (w 0x203c64d82d881e7 0x13c0a78360826f 0x26c081808101e6 0x6264f880ca8273))) (q (q (w 0x1e340c480770235 0x6cc0548707026e 0x192c079872d0272 0x1abc1a485d704b2) (w 0x204081809b078a 0x2cc03080778f0a 0xde439840618046 0x1c1a040c7630d6a)) (q (w 0x66c0bd40a98256 0x3ce09687068167 0x1c1a037c06f0e0d 0x66c0ec41038396) (w 0x4ae0cd89228237 0xc2a096c9290e0d 0x2e3c38341378336 0x5ee5b687068273)))) (q (q (q (w 0x1c1a0e5cb7b0e0d 0x30ac38341cf9726 0x74e611870683a3 0x1c1a0eccc2d0e0d) (w 0x66c12941db8462 0x5660cd815883eb 0x1c1a0ffc19b0ebd 0x320c38342059082)) (q (w 0x85e0cd86aa840f 0x1c1a10ec19b1269 0x66c12d411f823e 0x8c60cd8256844b) (w 0x11fa129c19b04b9 0x66c0d742578336 0x96e2b58706835f 0x1c1a0b9c1730e0d))) (q (q (w 0x5b4383425d972a 0x1b6036870682db 0x532138c19b07b9 0x9f4383414d8336) (w 0x49609287068337 0x1c1a11cc2390e0d 0x203c38340c98192 0x9de003876284e7)) (q (w 0x26616b811d0131 0x1e5213ec3950ef1 0x9dc1a48619006a 0xa6645587850046) (w 0x1a041db80f119d1 0x186408e83e10432 0x186404c80f18692 0x26610c869b0692))))) (q (q (q (q (w 0x9dc39380f10e99 0x3ec37642a78046 0x34b2148c7790522 0x186404f42a981ba) (w 0x9d4390409f8692 0x20bc6a042758e4e 0xb5c15380f100fa 0x19541a4861904ea)) (q (w 0x8c69c82770432 0xa4429284f3023a 0x1f601182991156 0x9d404f80f10ea5) (w 0x22ac10c865509e6 0x9f401182770a4a 0x6ea03ec02300fa 0xd74376409f875e))) (q (q (w 0x6ee13a872881e3 0x117c490813904cd 0x99e02780d300de 0x8c03e877d0552) (w 0x194c102811084eb 0x94036427d84e6 0x3d444580090316 0x81c22f80e101ba)) (q (w 0x9f415480e500de 0x1f4011877d04ea 0xa9409c8110804b 0x814103806f08be) (w 0x113c18b8d2c80db 0x1e5403684bf06b2 0x8c4d2877d04ee 0xd84032406d80fa)))) (q (q (q (w 0x8c012800700da 0x1dc2036c07d009e 0x99c3cb84bf0902 0x2694012877d0f2a) (w 0x8c03e806d04ee 0x3a44f08a0880db 0x117c07a8097165e 0x386003804f00de)) (q (w 0x34b464d81db0221 0x1df4036827301c2 0x1cb2012c023004a 0x1f43c680250066) (w 0xce2bd8080804b 0x148c012c0250f09 0x963c3802480db 0xcdc40088a70e41))) (q (q (w 0x2b421088191166 0x1f613b8725094a 0x1b43c680070065 0x1f62019c023004a) (w 0x3746a24015802a 0x57a040c77d0046 0xadc14082df0426 0x19540198a13074e)) (q (w 0x1e3413b872d0432 0x1df4012802300da 0x15ec2bf807c8067 0x197c3c6800700ca) (w 0x9403680330442 0x792012c0810046 0x216c25f8cf51a62 0x326c01280430efa)))))) (q (q (q (q (q (w 0xcc1e2866b000e 0x20404680810046 0x8c00383c50cd6 0x963ae83ca8047) (w 0x8e02780230e31 0x62402a80b70909 0x3340a382770e5a 0x8c0308007017e)) (q (w 0x5fc01140339156 0xe9c150406d8066 0x4240cb824b016e 0x1d4c45580990f12) (w 0x196403680390e5a 0x13cc021804f04b2 0x18413b80070046 0x26a019c5230066))) (q (q (w 0xcc2918023008a 0x83c11380588067 0x196432380430092 0x8c01982590c96) (w 0xe60308277000e 0xe401180330095 0x1e32024c7870073 0xcc024804b8af6)) (q (w 0xadc3c640598e5a 0x1e1c03f815f0502 0xe4019872d00b2 0x1b6019878c80c3) (w 0x39402a84a30399 0x4ac02d845b068e 0x59c1ef82b1037a 0x182406e878700da)))) (q (q (q (w 0xcc01c80610692 0x1f602c872d0046 0x22dc61c85130cf5 0x1d4c3cb828b0ee2) (w 0x88434683490bae 0x1b4052811502ce 0x1cb402c807d0092 0x18401c84bd0086)) (q (w 0x1dbc05b809e8073 0x1d8c39681e7093e 0x11403283bb029e 0x8c019804319c6) (w 0x13340aa40458072 0x1e44377828d0f0e 0x11403b80330086 0xe424880dd0e5a))) (q (q (w 0x5408d40338046 0x182417081bd002b 0x98c22083490502 0x1e1c09581671006) (w 0x10c24880dd0066 0x8c01c804500ee 0x19c0d240338e5a 0x15ec0d9818900d6)) (q (w 0x1dc0218cdd0f0e 0x1cb40118039008a 0x52019c06d0066 0xb8416f81bd04c6) (w 0x1e1c0b384410502 0x1b401983490c12 0x10c02280770e5a 0x13c38c80390046))))) (q (q (q (q (w 0x26da011c741002b 0x87c12b814d00e2 0x3741474033848e 0x87c04880228073) (w 0x8a021c8ab0a4a 0x10e3be8043020a 0x11601181050ef9 0x572024c4b31141)) (q (w 0x37c25d80bb0386 0xba02cc3490c32 0x91c017c58708f6 0x91c1cc40618e82) (w 0x10c00a80610e82 0xf1431481ac8087 0x10c10f801500c3 0xd2430c80348087))) (q (q (w 0x1e14455804304ee 0x10e208886e806b 0x5a01ac0350f29 0x286a032c33f04de) (w 0x8c39684d9048a 0x1b61a48619043e 0x1c7c39e819d0e69 0x3443c24077802a)) (q (w 0x190c25680650ec6 0x1a0410f852500da 0x1f601a88ab0432 0xf41f081070001) (w 0x1ecc390874d05f2 0x47467488a1087a 0x1a041a486190c12 0xc0201ec2770432)))) (q (q (q (w 0xaac278407f802a 0x2062168c5d094e 0x26601181b90f2d 0x8a04dc07d0e5a) (w 0x1cb403e8797058e 0x96432c81ba813f 0x29604f82770a4a 0x2ee3c5819d0eb1)) (q (w 0xb2c1cd8b270079 0x1824279811d00b2 0x2ec03b82890692 0x9dc4558525014a) (w 0x1e1403e809b013e 0x17d40088048807b 0x10f40b2839b0002 0xf8402c82cb0f66))) (q (q (w 0x18643048277023a 0x67410c86810692 0x24f2008c27709e6 0x1dc455404982de) (w 0x149404f82770136 0x4407e86e480b3 0x1bb2008c277033a 0x22ac06e801101f2)) (q (w 0x337463e80ce80ef 0x87c29288ab002a 0xd601a809f007a 0xd400880f10ed9) (w 0x1cb405d828900ee 0x1f429280591156 0x4604f82770136 0x286c14281190b99))))))) (w 0x10741228403049a 0xd2430c83c50c52 0x6b 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2877773149089082458118),(3,1761313),(6,2398342467801598705697),(8,129208052826167),(9,6287799533827022899667315317899304),(10,1581242),(11,995415378846400626),(13,147),(15,119861196939379),(16,869298094323687600),(17,1523776),(18,9150593984534682542172),(19,14161666199),(21,1139547609016713330),(22,103372345069028722682322966),(23,76472859832590130911576096),(24,1035946124077326450),(25,69520872124858986031079456),(26,2332732149387843675986844392546336),(27,75264635318065312367788238),(28,123160000725025),(31,14429937778),(33,139103321595993),(34,15033909281),(36,76170628652453335994474529),(37,1053905538683166767),(38,309519467786268800557179781152),(39,1581239),(40,837755296960430113),(41,7505070978810781986970028349177906),(43,1360113478899384334),(45,1360113478899417102),(46,139100906021032),(48,9298276011422801903648),(50,76473745627646373356224626),(52,8154442781860782784658),(54,1035930176594567215),(55,9731956782),(57,83016886444082),(60,69520835506133846121111594),(61,1360112928808026126),(63,123157785034785),(64,9298280535915767718003),(65,5756032738067560767504),(66,968390482211733654),(69,103367400792108542871592982),(70,1585390228768211100),(72,74961887246222498384437280),(73,76473745587089785239273586),(74,34457448261756137867935784),(76,1135009368396750903),(81,136352328237113),(83,120410953375858),(84,100616522227758),(85,100617462112370),(87,3772689136922465887441503970738182),(88,102816686727334),(89,1053936882281431087),(90,134155586650226),(92,113648177331465971424747548),(96,1135043453861240889),(100,7932937721840172687406),(101,117660697346182),(105,106114751537198),(106,940939013525975945511730634811),(117,190229672329307),(118,9335174018562608398450),(119,104581381609640746623664220),(121,127005875298350),(123,105563586428961),(127,436899197003243549),(129,106114751766574),(132,1035945570160394329),(133,842271545871089778),(134,1139547610358931637),(135,7505118021741274460479367745593399),(139,31131758528153741401669642),(143,12550856750),(145,517973337956999210),(146,5132066192175863080629072191963182),(148,1013428677240225936),(150,1859630),(151,1139547609688113266),(152,12987052816778589241376),(153,1135012671697158205),(154,1121499123834781831),(155,569508639874070957905364803631),(158,1612345298024603689),(159,12214345785),(161,60150082125198666049902163774958665760),(162,869297544567799922),(165,13423141001),(166,1035927973611823126),(167,9187491976834840658035),(168,12886179873),(171,113259361722383),(172,126456119320623),(176,136345952157728),(181,76472896883739457244954738),(182,139101174456366),(183,9298172442926432616593),(185,842267148361449518),(186,1945599024791339022),(187,70730536237639808068935794),(188,126457662332999),(189,9799065646),(194,5760432135305891039584357900877853),(195,13355924648405873598509),(199,819754100241612915),(200,623997043918618372897556799602),(201,119860996235379),(202,1585320401323098144),(204,12886081569),(205,10067435566),(208,9335174024612539990130),(209,139104933027954),(210,1130630),(211,69521278336098901424799831),(212,562985690770702365),(213,16980123835),(214,96723363845181756778397728),(215,1116998823077609519),(216,124259378307186),(217,9187491978484712587378),(218,66528171712567),(219,9298212941231439978587),(224,53332488683552),(226,120410684416114),(227,9150233644881339097135),(228,11806461178465904492561),(229,833259400894464046),(231,968374537145081902),(232,828762946549137454),(233,9187577528183787012142),(235,1139534413333717165),(236,10067517486),(238,70730204191755526925606976),(240,1585320401323032608),(241,63225878454314),(245,102816619585650),(246,100617327632498),(248,29319845722916825407553568),(249,11806208974139200765984),(250,8486520188037359353903),(251,58830449360938),(252,11806479192865420607517),(253,30790016974870),(254,134152969150578),(255,8486344547652093501487),(256,1139547610761887858),(257,842273746773524594),(260,76473745587108477003858034),(261,35737886392352),(263,1139539363686424690),(265,115461137539186),(266,66528238829624),(267,8486326530504804917295),(268,420),(270,8633923006042299793455),(272,416),(273,424),(274,70729097265501268687601711),(276,4243215057748501389391),(277,517972787932479526),(279,68010121084111809313636467),(280,648554084496171040),(281,124259109585010),(282,940939013525403965817992208413),(284,9335174024062179360814),(287,33801262285481295891225349413207273276078574460960),(288,1121520566459342962),(289,6490985159134950370192605347315744),(292,53332488618016),(294,1441187618846318624),(296,35737282355232),(297,69520134538887691735285807),(299,648554084227735584),(300,428),(301,9335065914029139451950),(302,14429937710),(304,1040433780785995891),(306,9298167937120399482912),(309,4243043903368260231190),(310,60150082125198666049879645776956055592),(311,76473745605122327905419378),(312,1053874751619325966),(313,136902151053358),(315,704545),(327,123158188490785),(329,563003284097597469),(333,98410049232918),(336,63473070155292609173970966),(337,8043748798918967836787),(342,9335169517713907490961),(345,102816619053134),(346,9003029041347177382002),(347,58827899101231),(348,896319142465953906),(349,544971292731113504),(350,1072111387911702669827462397966),(351,8043748803866770071667),(352,190221686366282),(355,562985691509088288),(358,1558308699163549783),(359,6567603902872359231548),(361,11807051219843796041760),(362,9335110950026084720754),(365,846820508149126327687409426454),(366,321),(371,9335169523761758806131),(372,626472924144758580237777051762),(373,37480722140570882396266543),(378,3383355),(381,8338914727845095194738),(382,1013428127551529110),(383,9335174024612942643314),(387,7084387479605186404384),(391,29319808788896281006563350),(392,846816881224440323224990384150),(399,309514329630138468605683499040),(401,846820508149536170096974290966),(402,6863013045421294633075),(403,981890277923299383),(404,123155772473377),(405,53332220182560),(407,1441218407722131516),(408,75263971167721363864731762),(410,35738154827808),(412,74960485185522183635853344),(413,13355924648407215857675),(414,1441218405574598685),(416,101709188136992),(418,1139547610090455154),(420,432),(422,1630361895557537869),(423,1630361895557636173),(425,299616854461565931802300153900),(427,35738154893344),(429,1058460825155879027),(430,563012631691485213),(432,70730646931632092108734579),(433,105565599793213),(435,53199082445646305766228104),(440,1099002566443196530),(441,846779546565165170),(443,842274297670320242),(445,1139534414541709485),(446,9334894775044209459368),(447,579390698803193934840794054688),(448,562985691509030944),(449,136902151200949),(450,8633941019883402027051),(455,28724166703),(456,66527433523256),(457,76473708729631534216478835),(460,864793393505959968),(462,299612320362413446505410469932),(464,9298280536463375671411),(466,9150598488137666199696),(469,8486326530504804843567),(470,34759974995184208725999622),(473,15034138713),(474,1540279456911376406),(477,1139539363686473843),(478,981870486714064929),(479,4027015218),(481,1135041810835865715),(482,413),(483,1062978718233084019),(484,1585381974309830688),(488,8634085152673193787484),(489,309514329630138468605683433504),(490,102816619323506),(491,9298276030114432434290),(493,10469515297),(498,1139547609687883890),(503,827014676889565655717609332750),(505,1135035761440596015),(507,864776896872415320),(508,190221619183690),(509,11807033199941621514272),(510,139103322169489),(511,1134942844185141280),(512,544988887064903712),(513,35738154885152),(517,1139534962821079154),(521,6174761042),(525,8338910223695174844530),(527,9187514494833447780466),(528,63228093358167),(530,128650578813027),(535,76171514150199426742018163),(538,12323478996806590398478),(539,6937198172229634782358807857717270),(540,11142887365091109683214),(541,29319808766378283138105373),(542,463901001410535438),(543,9298086840439994327101),(545,76169041732499661493026845),(546,1585386926071619672),(548,463919145969901590),(560,124258908258418),(562,19647258394225192422604814),(566,12987489681336278122528),(567,436884901942657053),(569,6936818044912748806259),(570,1117005963258945614),(572,136904298848413),(579,11806461178467179749408),(582,100953792367890297872834577),(583,1558304301117038671),(584,136904298946705),(585,1013430876263514256),(588,292764765259038737),(589,58827831918639),(590,846820507706404471567714803734),(592,136351723864161),(594,517963990832963606),(600,1017931725567844466),(602,1017933924591100018),(604,129361814882671981649944608),(607,123159127916625),(608,569518312461471699435135221875),(610,12214525975),(616,103372308143959300899389462),(621,851280397144834163),(632,76171514150219770190430323),(635,8338910223695779127410),(637,1139547610090717298),(641,1103481976277581939),(652,11806208973589243494429),(654,8744810645413869043827),(664,563008783400951837),(666,12987052816778924843040),(671,7505070978810781986962331767668786),(676,96723363430780763346690080),(679,35738087669789),(686,986407080079573106),(687,921139219441970303187357696050),(691,9335106467318923386994),(694,8302030246898474532978),(713,9597673518),(718,14429692049),(720,1558298803491651613),(723,544971292194111505),(727,136902151209131),(729,15033958433),(730,12765709912188457246749),(731,37783396492986990186659862),(736,1139547610627408053),(747,3547451),(749,14429593735),(759,3514653),(772,3547439),(773,11437526296992653131814),(780,3547447),(787,91280983579205981331382286),(793,3547457),(794,222656742391880),(802,3481935),(803,3514703),(805,3514715),(810,3449175),(812,3514711),(814,3383643),(815,3416411),(824,3514721),(832,3449191),(836,12282085511),(838,3416427),(839,105563585749051),(841,12987070831177165439005),(843,10067525766),(845,3449203),(862,104580717454789901032243264),(889,118209782104209),(903,118761685901447),(905,8486511180284925698087),(938,139103322112157),(942,136354475982937),(960,1135030266030686301),(963,1892398),(972,123708951314577),(979,16644833369),(984,136903694753961),(998,119857237205085),(1004,11142315338119512449038),(1012,856725237389638863760793460790),(1020,10537222278),(1021,3416379),(1023,10537287814),(1024,1286278),(1026,3099395317540793450536),(1028,118209782194321),(1032,139103322218696),(1036,1558308699096408138),(1037,13893034119),(1038,3481903),(1045,14698037382),(1046,1794182),(1059,3416445),(1064,76473745587107379573063794),(1067,1532038),(1075,12323366350190788861966),(1079,139103322177681),(1087,123709823811729),(1096,864791189852258327),(1107,13892763783),(1109,1925166),(1124,79169199677487),(1130,8486470663288824971407),(1131,8486470663288824971398),(1144,136904298930380),(1145,136352328261805),(1159,123709286916303),(1179,136354543091917),(1182,85771571175457),(1202,8154384215269987958920),(1205,9664208929),(1212,139104932864207),(1217,12987052816778052313120),(1227,118761685926023),(1233,9187577553475373555912),(1234,1695790),(1246,1058466873409683661),(1252,1139544861982859464),(1263,12282159242),(1272,119859250954375),(1281,12953550905),(1284,136902151184556),(1293,11437499272096421175334),(1304,29319808829428677921341469),(1331,127008090284167),(1336,1121523315238314134),(1338,136903762043084),(1350,104576326562183575608295430),(1361,14698340497),(1369,1139547610359202005),(1371,76473745636648624875774153),(1374,13208413748962376736809),(1392,139104932864208),(1393,14429913271),(1413,972895730300936330),(1417,981904030141407378),(1430,103366643761299),(1437,1040432681274458250),(1444,15705333967),(1445,1072111691360620170398830813226),(1446,12282110087),(1460,123158188392481),(1465,995415378779332754),(1467,1139544861848338604),(1484,9799082127),(1497,1135030815786868892),(1501,123709286916241),(1509,13355929156955920621615),(1519,11437499272096421175318),(1543,981899631557959818),(1545,9298194954321929101383),(1564,13355924648408021327914),(1572,12618117945200271351830),(1579,136901614297260),(1582,136904298914000),(1589,1139516821147631786),(1598,105562780344367),(1607,123709555335313),(1611,128658297176111),(1642,1139547610627350707),(1646,136904298438801),(1649,139104932864145),(1650,100615113023626),(1655,9187577550176570228920),(1657,7600923328665922953231),(1659,138548934615101),(1666,8634098644228005576842),(1668,113643491624268673533354039),(1675,100615851229329),(1679,128655343083563),(1680,106115422855313),(1684,12282208401),(1692,136902151053457),(1695,8043708236831480209423),(1702,69521167673662056447795350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4a008c5230021 0x286c14282830276 0xd2430c83570416 0xa0c1ce401383ce) (w 0xaec1ab875d037e 0xc6c1c8403d848e 0xf43be875d0802 0x1b6201ec2470ec6)) (q (w 0x14202cc3990b3a 0x1de00a871f08f2 0x1f610c869b021d 0x113c23881610485) (w 0x1e343c284af00fa 0x1cb41e28629043e 0x2f7a04dc0150022 0x1d8c2af83eb0422))) (q (q (w 0x104431a80370d42 0x9240e0834d0632 0xe9c1e78553089e 0x186429e853900fa) (w 0x79c110868d0692 0x15dc2c882190d36 0x12bc1228012806f 0x26c3c6877d006e)) (q (w 0x269400880150e82 0x61c40240138e5a 0x1d4c55e85571306 0x5841a7879506fe) (w 0x1a3434083c50cd6 0x14e429e83cf0442 0x86434d8785095e 0xde3c6877d03ce)))) (q (q (q (w 0x1d443c180350edd 0x8fc3c240358ef6 0x1a6c110868d0d02 0x15dc01a807d8432) (w 0x26940098741006e 0x1cb400880150b22 0x9aa009c72d0132 0xfba01ac0f5015a)) (q (w 0xd402a806f097e 0x964323853f00a6 0x79c00382190d36 0x4c03f89a50072) (w 0xeea009c011002a 0x1e1201bc0130022 0xffc3a04039884a 0xde00a872d006e))) (q (q (w 0xcec5ef8121015d 0x2af412384870c16 0x1d4c03e8039030e 0x1d043c2878d06fe) (w 0xf1431480150b22 0x86434083490c32 0x79c00882210d1a 0x6b2029c9a50e5a)) (q (w 0xdc02983610102 0xf14314821f002a 0x692009c0130022 0x1d0407280350b26) (w 0xd8400a80130e5a 0x4410f8013000e 0x10d2009c78700da 0xd63b8838702ae))))) (q (q (q (q (w 0x1cb4008804b0025 0xd1466a80928027 0xde0098011043e 0x724402404b825a) (w 0x114c22886d91306 0x5842ce87710ea6 0x12dc00982fb134a 0x28c1cc877d0cd6)) (q (w 0xa0c15d8183043e 0xf143148795090e 0x543a0872d0022 0x34241a9821480a7) (w 0x1d8c3ae85350262 0x121c0c1828300a6 0x1df43ca80a30576 0x1cb410f87850e82))) (q (q (w 0xf14352866b0c52 0xcc0484053802a 0x87c02987410f2a 0xf2019c045002a) (w 0x28c3c3849900b2 0x1cb410f87410f2a 0x16cc01984bd002a 0xf60258033802a)) (q (w 0x440198b49006d 0x113c20883f680a7 0x1dc410081a101ba 0x1d4c5e58c390a1e) (w 0x1a343c6877d1a3e 0x1cb400a80530442 0xdc25b84ad0026 0x1e5c008803d0066)))) (q (q (q (w 0xce011872d058e 0xca01ec3ff0e59 0xbc1cc4033808a 0x8c00a80a30f2a) (w 0x12c017c033043e 0x12c01e80228097 0x5401780608097 0x8c439f402f843e)) (q (w 0x21fc28782811796 0x10cc40889c907ca 0x68c25684b705fe 0x1cb400a820f006e) (w 0x88434680330026 0xf4008804b005e 0x3f4377402f8046 0x111c43f40378dae))) (q (q (w 0x4b411984610836 0x2b404b81fb03be 0x1c019801303b2 0xbc4b58245005e) (w 0xd942d5403d8046 0x12e23d87550926 0x2eec57082ad07b5 0x4c008820f12d6)) (q (w 0xfcc011802f0066 0x46011803d0022 0x4da009c1010dad 0xbe06383ab013a) (w 0x1c62019c08f022d 0x31243b8403d8022 0x2b405e800901ca 0x1d8c12c865901ea)))))) (q (q (q (q (q (w 0x1e544d2803d005e 0x14e00a8384805f 0x5a439480330011 0x1e3410681810fb2) (w 0x16c02982570462 0x1c403a843918fa 0x149400a802f00aa 0xbe4d283490c12)) (q (w 0xbe017881b0079 0xce1d581df0935 0x1c43134053818e 0x1d541cc405580aa) (w 0x1df41f9856704aa 0x149401184a1002a 0x1e5401e89a5005e 0x49c205826880b3))) (q (q (w 0x77c11d823707e6 0x12dc00a872d0936 0x8c02c80c30f1a 0xf429289a5005e) (w 0x11e0238798805f 0x3d405e80130012 0x1d43fc80368027 0x4e3bd801300e2)) (q (w 0x1baa01bc80100a1 0x277a028c00901b2 0x1443ff893d008e 0x2f401b82b7050e) (w 0x8c250801301ea 0x149401e802f134a 0x3f406b86e0806f 0x1d402a86c90012)))) (q (q (q (w 0x1284009803700e2 0xf401783490c12 0x8c00a89a50a4a 0x652017c03d1036) (w 0x146422b80ff030a 0x19c42f7828708de 0xde1e2862904b2 0xa3a023c64b0971)) (q (w 0x14a401740519a52 0x1660d88ab2805f 0x1865898b73025d 0x240f681c50055) (w 0x268a015c81b01ca 0x13ec15a802705fa 0x14a40d1820f096e 0x16442840278056))) (q (q (w 0x105c188402b8056 0x2b405e800901ca 0x1cec02980330ec6 0x196440d80150e7e) (w 0x2d2a02cc9a504b2 0x78c11e826d05d6 0x7dc0a1813d06a2 0x347c3c680390246)) (q (w 0x1a0434680590f0a 0x15dc1a482190442 0x1cb4292803d134a 0x1dc201cc591005e) (w 0x2f400480e504ca 0x1df43c680530066 0x149401e881b134a 0x1a5a019c0390e5a))))) (q (q (q (q (w 0x269401581f5018e 0x8a015c02f1036 0xf401589a507e6 0x14a40198525096e) (w 0x11e42a786f08057 0x149401189a51a3e 0xae017872d0056 0xce40d8801051d)) (q (w 0x2201cc4790091 0x3c08080010076 0x3416481e90fb2 0x3d405e82b70936) (w 0x8c009816700aa 0x206c1b683490c12 0xcc03b8525092e 0xbc01580110e32))) (q (q (w 0xe2000c9a5002a 0x9c011881b105a 0x1c6401985250002 0xac01780150022) (w 0x2a406183248003 0x20b42604005800a 0x324063832501e6 0xecc224400d8002)) (q (w 0x44c192800f815a 0x5e4455878d0456 0x1d8c00087530f0a 0x1e1c01e801b001a) (w 0x9e15e81748027 0xa8c06e868f065d 0x543a084a10052 0x1cb417a86290f2a)))) (q (q (q (w 0xf4063801b064a 0x1dc401b86f08057 0x2d34250402f81b2 0xce3b18401097e) (w 0x401e87950056 0x11740df88048057 0x1a3c378838d066a 0x37419581c10696)) (q (w 0x1034151841114ea 0xa43148251049a 0x1d04009813705ea 0x43a9872d002a) (w 0xac00d80c7064a 0x19c41e44029807a 0x1f3402084b9010e 0x23245cc88090d1e))) (q (q (w 0x31c00d8741037a 0x12fc0ab8026806f 0x108c54640278ea6 0x12e451880630c96) (w 0x1a3c37887cd08ca 0x52c01b80271012 0x20b43b882a305de 0xa41308a710012)) (q (w 0x4c06383250226 0x6c39680150e82 0xf401580010ea6 0x3c5a68136804f) (w 0x6c3c2848d0db2 0x541c786470ea6 0x20aa007c0010ec6 0x4c013800f04c2))))))) (q (q (q (q (q (q (w 0x24017801b007a 0x6c013800f04c2 0x5401e87410e5a 0x72a007c77d0026) (w 0x2ac479826902fa 0x164c45581cf03a2 0x5401884a10006 0x12dc09240138f0e)) (q (w 0x73a013c8ab021a 0x235c19888ab02ee 0x235a014c0a71a9a 0x3b2015c0c701d6) (w 0x68c0e9825f088e 0xba467780ec805f 0x284030802f045a 0x43411c84b7016a))) (q (q (w 0x7c2017c8ab0346 0x12dc4de8133089e 0xcc4042841101ba 0x9bc053855d1a9a) (w 0x420f80c7002a 0xde0328c968063 0x43ca80130065 0x4e0088719001e)) (q (w 0x74432e80030055 0xc7c0f0823d0cd6 0x11c2d0400388aa 0xc25f88090de2) (w 0x9c19b87970512 0x31c01480170ee2 0x132001c7530036 0xbc0bc87970766)))) (q (q (q (w 0x543a080030ec6 0x4438c87530e5a 0x1e340008013001e 0xaf2001c7871156) (w 0x1d045a68c7d02ae 0x1c640618001002a 0x1c6425083490022 0x26f2009c0030022)) (q (w 0x6f4464801d12ca 0x103c46b88d5010a 0x543a080a70062 0x4438c80c70006) (w 0x4009800f083e 0x12fc63e83d2802f 0x1cb400a87410002 0x192c075401d8006))) (q (q (w 0x20244f884b911ae 0x31c3b88455003a 0x4c01b87970512 0x3c00180110e32) (w 0x543a0872d0002 0x353425b8330803b 0x31c00e80a7002e 0x4438c800f0002)) (q (w 0x2d3438c400f8026 0x191424686d90022 0x3c3b180030446 0x39404640138002) (w 0x19ac009800901b2 0x3e00d800f078a 0x31f40ab82bd0691 0x4438c80150e82))))) (q (q (q (q (w 0x1c62009c0030002 0x4c00bc0111546 0x10ec68b86f0803b 0x148c3c68d1f066e) (w 0x1d04009801d0ee2 0x1d4c00d872d002a 0xc00887190002 0x30c4154013801e)) (q (w 0x6c00887190026 0x1dc419b843a803b 0x347c06c86f1003a 0x30c00485230f1a) (w 0x1d4c001800f0026 0x1c643a0872d0036 0x1df40008011002a 0x1d2c23a849c8007))) (q (q (w 0x10dc08482da801f 0x3e268800f05e6 0x1dc2009c01b0649 0x4c056808b01ca) (w 0x5e43c6822b0226 0x1d8c32c80091156 0x1e140068259000a 0x4438c801b0ea6)) (q (w 0x83c42840058002 0x8f407281d0801b 0xf425a80dd0732 0x4e0028015025a) (w 0x3640bd86890011 0x77c20d401d81ae 0xa60a4816a804f 0xfe41df81630129)))) (q (q (q (w 0x50419b854f049e 0x1dc43ca878d03e6 0x1bc41cc872d0ea6 0x4400a801d06c6) (w 0x96432583490c66 0xf400088ab0046 0x1a2015c0050026 0x83c104800d0962)) (q (w 0xbe45584b70472 0x1cb43b880d50f19 0xc455801d005e 0x175c01e8013000a) (w 0x192c1e286af0692 0x16015800104b2 0x5c11880dd06c5 0x4e0028023002a))) (q (q (w 0x21bc3b184110451 0x1c7c11a874707fa 0x5e00a80010e6a 0x2406c83070f29) (w 0x8c00a8b4d02b2 0x82a00ec005007a 0x7463e879504aa 0x7600280150046)) (q (w 0x2b43a380430891 0x5c03380f506ba 0x1cf439c86e30012 0x400a871f0e6a) (w 0x211c3fd82590c96 0x1bcc3b18b4d0442 0x219c044401782b2 0x19c0de819f0082)))))) (q (q (q (q (q (w 0x1bc400483350a9e 0x1cb43a9878506c6 0x5643798763002e 0xc00a8cdd169a) (w 0x191401e8013000a 0x4e000801d0446 0xd8c1c0804b0f2d 0x8c11882810e5a)) (q (w 0xc00a801318fa 0x1e1c002c0050002 0x36419e86f08027 0x55c2918270802f) (w 0x54000800518fa 0x5c00440018e5a 0xf143148001169a 0x6c39680150e82))) (q (q (w 0x7601e80130f2a 0x1bc42a785231a3d 0x1d04396800119ba 0xc00a8013003a) (w 0xb7400b4001800a 0x1cb43a08b4d0012 0x1c6400a801b0f2a 0x543a0896b0022)) (q (w 0x1445b440038002 0x4666e8150800b 0x40018045002a 0xc00a81988007) (w 0x196419140018002 0x18427d400384b2 0x562818b768027 0x200bc1ef0001)))) (q (q (q (w 0xa74000401d852a 0xae0b880008047 0x2017c10b0001 0x38c000403181ce) (w 0xde13c80008067 0x201cc0db0001 0x7ac000403b84fe 0x10614b8000807b)) (q (w 0x2021c29f0001 0x215c000404584f6 0x1261018000808f 0x2025cb2d0001) (w 0xdcc000404d86e2 0x14e1bb800080a3 0x202acc6b0001 0x3484000405983fa))) (q (q (w 0x18e0ff800080c3 0x2032c4730001 0x47c0004067843a 0x1b628e800080d3) (w 0x2038c37b0001 0x17400040758566 0x1de058800080bb 0x203ec3d50001)) (q (w 0x75c000407f8572 0x21611280008103 0x2043c2530001 0x13dc0004089828a) (w 0x23e0d580008117 0x2048c25b0001 0xb5400040938706 0x25e0b98000812b))))) (q (q (q (q (w 0x204cc25d0001 0x4d4000409b82da 0x27e1be8000813b 0x1bc2000c03f0001) (w 0x1d043be87970526 0x10e021809e807f 0xea03bc42f00ed 0x5401d40a18502)) (q (w 0x2acc0c940158096 0x115c247404b8812 0x1d843ad87490dce 0x29e20b81a6814b) (w 0xf1433580390119 0x63a054c0990062 0x32a010c4db0042 0x18406983670032))) (q (q (w 0x2ecc1d2806f03b2 0x1ca037c0990136 0x2a403780a3004e 0x2b400784b70072) (w 0x196438c80090336 0xcc00d88ab04b2 0x2643b18031134a 0x1d041228072801f)) (q (w 0x1be21f8402804f 0x444020810305c1 0x1ce007809304e6 0x129c22784210ee1) (w 0x3d405680030822 0x2643b189a50062 0xa04201409b8152 0x164c04d4015802a)))) (q (q (q (w 0x6c0488015012e 0x77412c864b0fd2 0x22ac4d2803100e6 0x5605480990ec6) (w 0x108440c8337036d 0x1ba419381f88123 0x192c03780910eee 0x541a4863304b2)) (q (w 0xe43b187e903ba 0x269412c864b00e6 0x5604c88ab0062 0x1ce437185310e8d) (w 0x66a037c73f0e6a 0x77c0398027804e 0x12dc04c841b005e 0x5400d80311156))) (q (q (w 0x110c38640978066 0x25c38887170dbe 0xe44d28015001a 0x3c04c80a90062) (w 0x129a006c8ab096e 0x76422780ad005a 0x7741de893d0842 0x5601c80990ec6)) (q (w 0x106c0ef8027005d 0xcc00d8073002a 0x196400687190152 0x3c25b803104b2) (w 0x3604c88ab134a 0x104c18983ad0e91 0x113c40882cd0582 0xe4a007c2590c96)))))))) (q (q (q (q (q (q (q (w 0x3200ac017006e 0x16d439c400d80d2 0x1e1c00640178e8e 0x9e11e829a801b) (w 0x16a016c3c30b15 0x152017c223103a 0x1ec0de815b0042 0x31243cd402180ae)) (q (w 0x8c2e040558eee 0x15e0da87448047 0xa8a02dc5af00c9 0x11143be40698612) (w 0x11c062804b0822 0xa8a025c2590ce2 0x6c0238309018a 0x12a039c7630062))) (q (q (w 0x1cc3b180390062 0xe4018808c8097 0x12c12c867107ce 0x1ce338808c8097) (w 0x4fc2a4407b84b2 0x25e1d9846c811b 0xfe0258039007d 0xafa025c2450a91)) (q (w 0x25c3cb4099818a 0x25e12c86710efa 0x70201fc5b3007d 0xe43be87cd0f4e) (w 0xfe2d9803f0062 0x31400d803100d1 0x65420b80a480d3 0x964338864b07a2)))) (q (q (q (w 0x1e04124877c8137 0x115c12440a5897e 0x17c01040a98ee2 0x2a43a686d30e26) (w 0x6c01c84bf0de2 0xc400683490c12 0x11c2ed804f00d2 0xc401c80a5007e)) (q (w 0x1daa010c0470bb6 0x26a02fc421014e 0x1d8c3c0805f0a46 0xc401c8021011e) (w 0x11a010c03f009e 0x8601080310132 0x1ddc37484170d25 0xf14210866b0ed6))) (q (q (w 0x1d8c01880390f02 0x8601f8021011e 0x24c69c80610221 0x108407d86e880bf) (w 0x10843b5409b84ee 0xe43c082770136 0xfc010808f0062 0xfe63e80788043)) (q (w 0x224439c85b70e89 0x1b7204dc0a30e8e 0x20e24c83570106 0xa0411840a5847a) (w 0x2a612a81c6814f 0x2ae3b385a70d9d 0x2e404180a90351 0x2a606083c50d4a))))) (q (q (q (q (w 0x1cda02bc0570e15 0x6d43ba40ab8156 0x13c425340af8e22 0x1d8c05680030822) (w 0x11c03585db01ea 0xe42918ce31766 0x2ba001c0210062 0xc44378411094a)) (q (w 0x2b45a685db0ec6 0x2c6010806b01ea 0x26c05accf70671 0x2d342ed87630162) (w 0xc401c800d008e 0xe01c81510006 0x23c41d18ab70925 0x2b84607835b078e))) (q (q (w 0x26e01980310042 0x56c015809d007d 0xae291800d0136 0x18cc07b8c7d05a5) (w 0x11c015800d0692 0x8da015c0030072 0x1a439e403f80ee 0x15c679843d0ec6)) (q (w 0x3dc63e820b0e16 0x1e5202bc0a30072 0x343a0825704aa 0xac001803901ee) (w 0x5e00b86e28007 0x12c2ed87e90ec5 0xd243258633008e 0xc401c806f071e)))) (q (q (q (w 0x1b9422c87588057 0x9dc1de8091059a 0x1bc1c7864b0056 0x3394015c0390062) (w 0xcc010800d19c6 0x265a034c0030036 0x34fa03bc1dd085a 0xbc2d58a67001e)) (q (w 0x56c0c688f100f2 0xa04033803b00e2 0x2c0c780770462 0x31f411780470046) (w 0x1a407b80210036 0x3400180310072 0x1af41d380768017 0x2c046400f8012))) (q (q (w 0xd243258633001e 0x6c0198021071e 0x3dc00680030062 0x11a005c03900d2) (w 0x2c0108081013a 0xcc59d803e801f 0x30c03b80a50036 0x6c01c822f008e)) (q (w 0x3c010800d0062 0xe403480f70016 0x1b4173400b8006 0x1d8c0578421089e) (w 0x2d34023400f926e 0xff4437800f0047 0x8400580030062 0xbc011802a805f)))))) (q (q (q (q (q (w 0x11a011c003001a 0x8c005800d00ae 0x20400a823a8057 0x11c061809f024e) (w 0x8401580810166 0x2c00680030066 0x28c041806e802b 0x2a4055402b81ee)) (q (w 0x1bc041823d15c6 0xc401c802b01ee 0xc0058023002a 0x5c39b4003801a) (w 0x31f4051820a8017 0x5e0478002802b 0x4a43b18411034d 0x8e5d9804f029e))) (q (q (w 0xe84088804100b5 0x17c04980390046 0x840188017009e 0x16d402a40238006) (w 0x2bc32c864b0057 0x1d8c05686f104b2 0x11c03585db01ea 0xc40018017009e)) (q (w 0xe92001c0230072 0xc0238031003e 0xc401080171766 0x1494001c0230072) (w 0xc4bc8020802f 0x323c1fe800e803f 0x5c01080030062 0x31f41fd8740801f)))) (q (q (q (w 0xd24319800f01ee 0x3e00f8039001a 0x3c00bc81b008d 0x1c3a007c08f0006) (w 0x18cc046800b085a 0x11c1c783490c96 0xe4018816f01ee 0xc007800d002e)) (q (w 0x1142d7401f8042 0x24c01687b08047 0x282408882e302a6 0x24c02780650082) (w 0x7e007801f0046 0x3dc04680990015 0xd24325863302de 0xc401c8047071e))) (q (q (w 0xc010800d002e 0xac057400b801e 0x192c05680c50ec6 0x11c12c88a70cb2) (w 0x7c005804f0de2 0xc0188039001e 0x21a005c0010007 0x2542918c5713be)) (q (w 0x3e0018033001a 0x5e4ef821701e9 0x1df4262830f0ee1 0x1d4c00687410e32) (w 0x7e00587630062 0x914010c4c50299 0x148c3a0800b0ec6 0x29a015c719001a))))) (q (q (q (q (w 0x10cc40883e510fe 0x3464b820f05fe 0xe4025402d8006 0xb4017c3c50c52) (w 0x34015801f0e82 0xb4008801e805b 0x4638c802d0332 0x13143ca8b730541)) (q (w 0x10643b180030036 0x1c6400a879510fe 0x34107800b0ec6 0xac00f87410006) (w 0x5600880a30062 0x3400a80390169 0x542008c0110e82 0x4600880158072))) (q (q (w 0x16b200fc34100a5 0x86c109850716e6 0x49c134809f00ba 0x1284024823700c6) (w 0x2c045877d13be 0xcc04a800f0a46 0xc008803d001a 0x3414014400f8062)) (q (w 0x31c02482370036 0xc008803d0066 0xe4007807b0053 0x1cc318400f8062) (w 0x8dc01c823d0a92 0x2c001803d001a 0x1d040088031001e 0x7e26b801e801f)))) (q (q (q (w 0x44007803313bd 0x2c2a002c011000a 0x1fc02683d70b0a 0x8dc00d80091a0a) (w 0xf401980c70092 0x49c021400f8006 0x30c285804900a2 0x2c01880090116)) (q (w 0xae001807d0066 0xa04018801f0115 0xac0148c97010a 0xc00887410102) (w 0x5a002c005001a 0x3401e80330a46 0x341402440178006 0x22c019801b13be))) (q (q (w 0x1400b800f0062 0x24f2002c0110006 0x1401c8047169a 0x1494002c7410022) (w 0x460108762801f 0x4a00bc5290009 0x68c02c80310002 0x1d040178003096e)) (q (w 0x1c6400b800d001e 0x14001836d00ea 0x3400580108003 0x1d400b80010146) (w 0x54001800506da 0x1624881908003 0x1494007c0310365 0x23c01880968023))))))) (q (q (q (q (w 0xb3a009c0010016 0x280c0fd40158142 0x116400a81df006e 0x4a420883b51826) (w 0x8c3788bb30ee2 0x86426286550062 0x440478763000a 0xe402785230a4a)) (q (w 0x3a002c0030002 0xea007c0030a52 0x12a2008c2df004e 0x14a4006844f006a) (w 0x1dc200bc2230c8a 0xdc00b80ef002a 0x8c02f80b70022 0x1d8c110865f0062))) (q (q (w 0x4294800f011e 0x15b2007c0050006 0x317412084a7121e 0x4200ac003085a) (w 0x8c20d8037016e 0x543b180310036 0xc002800f096e 0x7541b340058002)) (q (w 0x3d404480190222 0xe94030806b0166 0xcc01880471766 0xe400685230a52) (w 0x3e000808f0006 0x7416f823d0299 0x641b381d50222 0x18403580f5015a)))) (q (q (q (w 0x40278039074a 0x14005800f001a 0x2ecc019801b0012 0x404780390062) (w 0x106a008c5250013 0x5bc00ac1af006e 0x12dc018801b0012 0x2c047800f0022)) (q (w 0xe40068013000a 0x13c38c80010006 0x17c194400b8002 0x4e000800b0072) (w 0x1df400387810049 0x2c0188039011e 0x44009c0130002 0x46000804f0e32))) (q (w 0x5bc25b801b0029 0x4c0028009001e 0x23c01c80110062 0x13c00580070e32) (w 0x1800d0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h56 h59 h61 h76 h77 h79 h80 h95 h97 h111 h120 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1283 u81 81),Z2205,Z3538⟩,⟨Z389,Z1500,Z2376,Z3787⟩,⟨(R u12 Z794 12),Z1780,(R u119 Z2729 119),Z4023⟩,⟨(R u18 Z1081 18),(R u119 Z1994 119),Z3111,Z4140⟩⟩,⟨⟨(R u65 Z126 65),Z1343,Z2240,Z3594⟩,⟨(R u65 Z452 65),Z1536,Z2460,Z3848⟩,⟨Z937,(R u98 Z1828 98),(R (R Z2805 u114 114) u120 120),Z4053⟩,⟨Z1141,(R Z2058 u120 120),Z3220,Z1141⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R u12 Z1397 12),(R (R Z2300 u13 13) u61 61),Z3682⟩,⟨Z554,(R u63 Z1568 63),(R (R Z2615 u55 55) u59 59),Z3885⟩,⟨(R u18 Z981 18),Z1893,Z2947,(R (R Z4075 u56 56) u120 120)⟩,⟨Z1185,Z2106,(R u63 Z3274 63),Z1185⟩⟩,⟨⟨Z316,Z1433,Z2348,Z3737⟩,⟨(R u79 (R u77 Z657 77) 79),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2655,Z3945⟩,⟨Z1031,(R u98 Z1938 98),Z2992,Z4119⟩,⟨Z1236,(R u98 Z2157 98),Z3399,Z1236⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3543⟩,⟨(R Z403 u80 80),Z1504,Z2380,Z3794⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1792,(R u119 Z2738 119),Z4034⟩,⟨(R u82 Z1103 82),Z2013,(R (R Z3118 u123 123) u128 128),Z4156⟩⟩,⟨⟨(R u65 Z130 65),(R Z1366 u59 59),Z2252,Z3614⟩,⟨(R Z484 u2 2),Z1541,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3861⟩,⟨Z952,(R u98 Z1838 98),(R u127 (R u119 Z2849 119) 127),Z4059⟩,⟨(R Z1155 u55 55),Z2065,(R (R Z3226 u125 125) u128 128),(R Z1155 u55 55)⟩⟩,⟨⟨Z249,(R u12 Z1402 12),(R u77 Z2311 77),Z3688⟩,⟨Z558,Z1620,(R u119 Z2621 119),Z3902⟩,⟨(R u82 Z998 82),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),Z4103⟩,⟨Z1199,(R Z2115 u97 97),Z3325,Z1199⟩⟩,⟨⟨Z330,(R Z1446 u76 76),Z2358,Z3756⟩,⟨(R u77 Z669 77),(R u98 Z1736 98),Z2681,Z3951⟩,⟨Z1039,(R u98 Z1948 98),Z2998,Z4123⟩,⟨Z1254,Z2171,Z3437,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1303 18),Z2223,Z3574⟩,⟨(R u1 Z420 1),Z1513,(R u63 Z2394 63),Z3817⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1798 u97 97),Z2761,Z4040⟩,⟨(R u82 Z1114 82),Z2020,Z3177,Z4161⟩⟩,⟨⟨(R u12 Z159 12),Z1381,Z2261,Z3618⟩,⟨(R u12 Z516 12),Z1547,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3874⟩,⟨(R Z964 u81 81),Z1852,Z2912,Z4063⟩,⟨Z1161,Z2077,(R u63 Z3236 63),Z1161⟩⟩,⟨⟨(R Z295 u66 66),(R u12 Z1411 12),Z2330,Z3716⟩,⟨(R u12 Z579 12),Z1629,(R u119 Z2627 119),Z3908⟩,⟨(R u82 Z1008 82),(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),Z4109⟩,⟨Z1216,(R u34 Z2131 34),Z3333,Z1216⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1470 u13 13) u61 61),Z2365,Z3762⟩,⟨(R Z723 u80 80),Z1751,(R (R Z2699 u114 114) u120 120),(R (R Z3957 u56 56) u120 120)⟩,⟨Z1058,Z1962,(R Z3015 u114 114),(R (R Z4129 u56 56) u120 120)⟩,⟨Z1264,Z2183,Z3458,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1325 82),(R u12 Z2233 12),Z3579⟩,⟨(R u65 Z446 65),Z1529,Z2446,Z3835⟩,⟨Z926,(R u34 Z1810 34),Z2788,(R (R Z4046 u56 56) u120 120)⟩,⟨Z1126,Z2044,(R Z3198 u61 61),Z4166⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1392 u95 95) u123 123),(R Z2275 u76 76),Z3639⟩,⟨Z528,(R u63 Z1557 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3881⟩,⟨Z970,Z1867,(R (R Z2934 u59 59) u61 61),Z4069⟩,⟨(R u119 Z1174 119),Z2093,(R u63 Z3267 63),(R u119 Z1174 119)⟩⟩,⟨⟨Z304,Z1424,Z2339,Z3722⟩,⟨(R u79 (R u77 Z646 77) 79),Z1643,Z2636,(R (R Z3914 u56 56) u120 120)⟩,⟨(R u82 Z1012 82),(R u34 Z1922 34),Z2977,Z4113⟩,⟨(R Z1231 u120 120),(R u98 Z2145 98),Z3341,(R Z1231 u120 120)⟩⟩,⟨⟨(R u79 Z344 79),(R u77 Z1479 77),Z2370,Z3773⟩,⟨(R u12 Z789 12),Z1766,(R (R Z2722 u55 55) u61 61),Z4017⟩,⟨(R Z1070 u81 81),(R Z1983 u55 55),Z3088,Z4135⟩,⟨Z1274,(R Z2195 u59 59),Z3495,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1285 u81 81),Z2211,Z3539⟩,⟨(R Z400 u80 80),Z1501,Z2377,Z3789⟩,⟨(R u12 Z795 12),Z1781,(R u119 Z2730 119),Z4024⟩,⟨(R u18 Z1087 18),(R u119 Z2003 119),Z3112,Z4153⟩⟩,⟨⟨(R u65 Z127 65),Z1355,(R u12 Z2241 12),Z3595⟩,⟨(R u12 Z460 12),Z1538,Z2472,Z3849⟩,⟨(R Z940 u17 17),(R u98 Z1829 98),(R u127 (R u119 Z2843 119) 127),Z4054⟩,⟨(R Z1151 u55 55),(R Z2060 u120 120),Z3222,(R Z1151 u55 55)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z1399,(R (R Z2302 u13 13) u61 61),Z3683⟩,⟨(R u79 Z555 79),(R u63 Z1571 63),(R (R Z2616 u55 55) u59 59),Z3886⟩,⟨(R u18 Z983 18),Z1898,Z2948,Z4076⟩,⟨Z1187,Z2109,Z3317,Z1187⟩⟩,⟨⟨Z319,Z1438,Z2349,Z3738⟩,⟨(R u79 (R u77 Z658 77) 79),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2656,Z3946⟩,⟨Z1032,(R u98 Z1942 98),Z2994,(R (R Z4120 u56 56) u120 120)⟩,⟨Z1242,(R u98 Z2158 98),Z3412,Z1242⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1297 18),(R Z2220 u123 123),Z3553⟩,⟨(R Z404 u80 80),Z1507,(R u63 Z2385 63),Z3800⟩,⟨(R u82 Z906 82),(R Z1794 u97 97),(R u119 Z2739 119),Z4035⟩,⟨(R u82 Z1107 82),Z2015,(R (R Z3119 u123 123) u128 128),Z4157⟩⟩,⟨⟨Z139,(R Z1367 u59 59),Z2254,Z3615⟩,⟨(R (R Z509 u66 66) u76 76),Z1542,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3866⟩,⟨Z960,(R u98 Z1839 98),(R u127 (R u119 Z2850 119) 127),Z4060⟩,⟨Z1156,Z2068,(R (R Z3227 u125 125) u128 128),Z1156⟩⟩,⟨⟨Z261,(R u12 Z1404 12),(R u77 Z2320 77),Z3697⟩,⟨(R Z562 u76 76),Z1623,Z2623,Z3903⟩,⟨(R u82 Z999 82),Z1905,(R (R Z2961 u123 123) u125 125),Z4104⟩,⟨Z1210,(R Z2116 u97 97),Z3327,Z1210⟩⟩,⟨⟨(R u79 Z331 79),Z1447,Z2359,Z3758⟩,⟨Z671,(R u98 Z1739 98),Z2682,Z3952⟩,⟨Z1043,(R u98 Z1949 98),Z3003,Z4124⟩,⟨(R Z1259 u17 17),Z2174,Z3439,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1316 82),(R u12 Z2227 12),Z3575⟩,⟨(R u1 Z421 1),Z1516,(R u63 Z2396 63),Z3823⟩,⟨Z917,Z1799,Z2762,Z4041⟩,⟨(R u82 Z1115 82),Z2039,Z3191,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨Z173,(R Z1388 u95 95),Z2266,Z3619⟩,⟨(R u12 Z520 12),Z1549,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3875⟩,⟨(R Z965 u81 81),Z1854,Z2922,Z4064⟩,⟨(R u119 Z1162 119),Z2083,(R u63 Z3246 63),(R u119 Z1162 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1412,Z2331,Z3718⟩,⟨(R u12 Z588 12),Z1630,Z2630,Z3909⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),Z2965,(R (R Z4110 u56 56) u120 120)⟩,⟨Z1222,(R u34 Z2132 34),Z3335,Z1222⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1471 u13 13) u61 61),Z2367,Z3763⟩,⟨(R u79 (R u77 Z761 77) 79),Z1763,Z2700,Z3958⟩,⟨Z1063,Z1965,(R Z3016 u114 114),Z4130⟩,⟨Z1265,Z2188,Z3488,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1329 82),Z2235,Z3589⟩,⟨(R u65 Z447 65),Z1530,Z2456,Z3837⟩,⟨Z934,(R u34 Z1811 34),Z2799,Z4048⟩,⟨Z1129,Z2046,(R Z3199 u61 61),Z4167⟩⟩,⟨⟨Z194,(R (R Z1393 u95 95) u123 123),Z2276,Z3641⟩,⟨Z532,(R u63 Z1560 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3882⟩,⟨(R u18 Z971 18),Z1868,(R (R Z2935 u59 59) u61 61),Z4070⟩,⟨(R Z1176 u95 95),Z2094,(R u63 Z3268 63),(R Z1176 u95 95)⟩⟩,⟨⟨Z306,Z1425,Z2341,Z3724⟩,⟨(R u79 (R u77 Z647 77) 79),(R (R Z1653 u80 80) u95 95),(R u119 Z2639 119),Z3916⟩,⟨Z1023,(R u98 Z1932 98),Z2978,Z4114⟩,⟨(R Z1232 u120 120),(R u98 Z2148 98),Z3343,(R Z1232 u120 120)⟩⟩,⟨⟨(R u79 Z346 79),(R u77 Z1481 77),Z2371,Z3774⟩,⟨(R u12 Z790 12),(R Z1769 u33 33),(R (R Z2724 u55 55) u61 61),Z4018⟩,⟨(R Z1072 u81 81),(R Z1984 u55 55),(R Z3093 u59 59),Z4136⟩,⟨Z1277,(R Z2196 u59 59),Z3496,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1286 u81 81),(R (R Z2217 u111 111) u123 123),Z3540⟩,⟨(R Z401 u80 80),Z1502,Z2378,Z3791⟩,⟨(R u12 Z796 12),Z1789,Z2732,Z4025⟩,⟨(R u18 Z1088 18),(R Z2006 u111 111),Z3113,(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1363 u59 59),(R u12 Z2242 12),Z3596⟩,⟨(R u12 Z471 12),Z1539,(R (R Z2482 u111 111) u128 128),Z3858⟩,⟨Z948,(R u98 Z1836 98),(R u127 (R u119 Z2846 119) 127),Z4055⟩,⟨(R Z1153 u55 55),(R Z2062 u120 120),(R (R Z3224 u125 125) u128 128),(R Z1153 u55 55)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R u12 Z1400 12),Z2307,Z3684⟩,⟨(R u79 Z556 79),Z1606,(R (R Z2619 u55 55) u59 59),Z3896⟩,⟨(R u18 Z985 18),(R Z1900 u97 97),Z2958,Z4077⟩,⟨Z1188,(R Z2112 u97 97),Z3318,Z1188⟩⟩,⟨⟨(R Z322 u15 15),(R Z1441 u76 76),Z2356,Z3739⟩,⟨(R u79 (R u77 Z659 77) 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2670 u50 50) u56 56),Z3949⟩,⟨Z1037,(R u98 Z1943 98),Z2995,Z4121⟩,⟨Z1247,(R u98 Z2160 98),Z3432,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3560⟩,⟨(R Z405 u80 80),Z1510,(R u63 Z2388 63),Z3803⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),(R Z2751 u125 125),Z4038⟩,⟨(R u82 Z1109 82),Z2016,(R (R Z3120 u123 123) u128 128),(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨(R u12 Z146 12),Z1370,Z2255,Z3616⟩,⟨Z512,Z1545,Z2488,Z3868⟩,⟨Z961,(R u98 Z1840 98),(R u127 (R u119 Z2852 119) 127),(R (R Z4061 u56 56) u120 120)⟩,⟨Z1158,Z2070,(R Z3229 u128 128),Z1158⟩⟩,⟨⟨Z276,(R u12 Z1406 12),(R (R Z2323 u111 111) u125 125),Z3704⟩,⟨(R u12 Z567 12),Z1627,Z2624,Z3906⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),(R Z2962 u123 123),Z4105⟩,⟨Z1211,(R u34 Z2122 34),Z3328,Z1211⟩⟩,⟨⟨Z332,Z1452,Z2361,Z3760⟩,⟨(R Z694 u13 13),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z3955⟩,⟨Z1051,Z1958,Z3004,Z4127⟩,⟨(R Z1260 u17 17),Z2175,Z3452,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨Z113,(R u82 Z1319 82),Z2229,Z3577⟩,⟨(R u1 Z426 1),Z1527,(R u63 Z2399 63),Z3830⟩,⟨Z922,(R u34 Z1800 34),(R (R Z2779 u50 50) u56 56),Z4044⟩,⟨(R u82 Z1119 82),Z2041,Z3192,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z186,(R (R Z1389 u95 95) u123 123),(R Z2271 u76 76),Z3620⟩,⟨(R u12 Z521 12),Z1550,Z2525,Z3879⟩,⟨(R Z966 u81 81),Z1855,Z2932,Z4067⟩,⟨(R u119 Z1165 119),(R Z2089 u33 33),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u119 Z1165 119)⟩⟩,⟨⟨Z300,(R u12 Z1413 12),Z2332,Z3719⟩,⟨(R u12 Z590 12),Z1631,(R u119 Z2632 119),Z3912⟩,⟨(R u82 Z1010 82),(R u34 Z1917 34),Z2966,Z4111⟩,⟨Z1225,(R u34 Z2134 34),Z3337,Z1225⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1473 u13 13) u61 61),Z2368,Z3764⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1764,Z2710,Z3959⟩,⟨Z1064,(R Z1979 u55 55),(R Z3017 u114 114),Z4131⟩,⟨Z1268,(R Z2191 u59 59),Z3489,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1332 82),(R u12 Z2236 12),Z3591⟩,⟨(R u77 (R u65 Z449 65) 77),Z1533,Z2458,Z3840⟩,⟨Z935,(R u98 Z1826 98),(R (R Z2800 u114 114) u120 120),Z4049⟩,⟨Z1130,Z2052,(R Z3200 u61 61),Z1130⟩⟩,⟨⟨(R u1 Z206 1),Z1394,(R Z2297 u61 61),Z3649⟩,⟨(R u79 Z550 79),(R u63 Z1562 63),Z2594,Z3883⟩,⟨(R u18 Z972 18),Z1880,(R (R Z2938 u59 59) u61 61),Z4073⟩,⟨Z1182,Z2096,(R u63 Z3270 63),Z1182⟩⟩,⟨⟨Z307,Z1427,Z2342,Z3733⟩,⟨(R u79 (R u77 Z648 77) 79),(R (R Z1654 u95 95) u128 128),(R Z2644 u123 123),Z3917⟩,⟨Z1025,(R u98 Z1936 98),(R Z2989 u50 50),Z4115⟩,⟨(R Z1233 u120 120),(R u98 Z2151 98),Z3384,(R Z1233 u120 120)⟩⟩,⟨⟨Z349,(R u77 Z1490 77),Z2374,Z3784⟩,⟨Z791,Z1777,(R (R Z2726 u55 55) u61 61),Z4019⟩,⟨(R Z1074 u81 81),(R u119 Z1987 119),(R Z3094 u59 59),(R (R Z4137 u56 56) u120 120)⟩,⟨Z1280,Z2198,Z3498,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1288,(R Z2218 u111 111),Z3542⟩,⟨Z402,Z1503,Z2379,Z3792⟩,⟨Z797,Z1790,Z2733,(R (R Z4030 u56 56) u120 120)⟩,⟨(R u18 Z1089 18),Z2011,Z3117,Z4155⟩⟩,⟨⟨(R u65 Z129 65),(R Z1364 u59 59),Z2250,Z3613⟩,⟨(R u12 Z472 12),Z1540,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3860⟩,⟨Z951,(R u98 Z1837 98),(R u127 (R u119 Z2847 119) 127),Z4056⟩,⟨(R Z1154 u55 55),Z2064,(R (R Z3225 u125 125) u128 128),(R Z1154 u55 55)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z1401,(R u77 Z2309 77),Z3686⟩,⟨(R u79 Z557 79),Z1618,(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨(R u82 Z997 82),(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125),Z4078⟩,⟨Z1190,(R Z2114 u97 97),Z3319,Z1190⟩⟩,⟨⟨(R u79 Z328 79),(R Z1444 u76 76),Z2357,Z3741⟩,⟨(R u79 (R u77 Z660 77) 79),(R u98 Z1735 98),(R (R Z2673 u50 50) u56 56),Z3950⟩,⟨Z1038,(R u98 Z1944 98),Z2997,Z4122⟩,⟨Z1248,Z2170,Z3434,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1302 18),(R (R Z2222 u111 111) u123 123),Z3572⟩,⟨Z406,Z1512,(R u63 Z2390 63),Z3806⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),Z2753,Z4039⟩,⟨(R u82 Z1113 82),Z2018,(R (R Z3122 u123 123) u128 128),Z4160⟩⟩,⟨⟨(R u12 Z158 12),Z1375,Z2257,Z3617⟩,⟨(R u12 Z515 12),Z1546,Z2499,Z3873⟩,⟨Z963,Z1850,(R (R u119 Z2855 119) u120 120),Z4062⟩,⟨(R u119 Z1159 119),Z2076,(R u63 Z3235 63),(R u119 Z1159 119)⟩⟩,⟨⟨Z277,Z1407,Z2329,Z3707⟩,⟨(R u12 Z575 12),Z1628,(R u119 Z2626 119),Z3907⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),(R Z2963 u125 125),Z4108⟩,⟨Z1213,(R u34 Z2125 34),Z3331,Z1213⟩⟩,⟨⟨(R u79 Z334 79),(R Z1469 u61 61),Z2363,Z3761⟩,⟨(R Z695 u13 13),Z1746,(R (R Z2696 u114 114) u120 120),Z3956⟩,⟨Z1057,Z1959,(R Z3013 u114 114),Z4128⟩,⟨Z1262,Z2177,Z3456,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1323 82),(R u12 Z2230 12),Z3578⟩,⟨(R u77 (R u65 Z443 65) 77),Z1528,Z2435,Z3833⟩,⟨Z924,(R u34 Z1802 34),Z2787,Z4045⟩,⟨(R u82 Z1120 82),Z2042,Z3196,(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z1390 u95 95) u123 123),(R Z2273 u76 76),Z3632⟩,⟨(R u12 Z522 12),Z1551,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3880⟩,⟨(R Z967 u81 81),Z1866,(R (R Z2933 u59 59) u61 61),Z4068⟩,⟨(R u119 Z1168 119),Z2091,(R u63 Z3265 63),(R u119 Z1168 119)⟩⟩,⟨⟨Z303,Z1421,Z2333,Z3721⟩,⟨(R u79 (R u77 Z645 77) 79),Z1632,(R u119 Z2633 119),Z3913⟩,⟨(R u82 Z1011 82),(R u34 Z1918 34),Z2969,Z4112⟩,⟨(R Z1230 u120 120),Z2140,Z3339,(R Z1230 u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z1478,Z2369,Z3765⟩,⟨(R u12 Z788 12),Z1765,(R (R Z2721 u55 55) u61 61),Z3960⟩,⟨Z1069,(R Z1982 u55 55),Z3071,Z4132⟩,⟨Z1273,(R Z2193 u59 59),Z3493,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1341,(R u12 Z2239 12),Z3593⟩,⟨(R u77 (R u65 Z450 65) 77),Z1535,Z2459,Z3847⟩,⟨Z936,(R u98 Z1827 98),(R (R Z2802 u114 114) u120 120),Z4050⟩,⟨Z1132,Z2055,(R Z3201 u61 61),Z1132⟩⟩,⟨⟨(R u65 Z221 65),Z1395,(R (R Z2299 u13 13) u61 61),Z3680⟩,⟨(R u79 Z551 79),(R u63 Z1566 63),Z2604,Z3884⟩,⟨(R u18 Z974 18),Z1886,Z2946,Z4074⟩,⟨Z1184,Z2102,(R u63 Z3271 63),Z1184⟩⟩,⟨⟨Z310,Z1429,Z2345,Z3735⟩,⟨(R u79 (R u77 Z656 77) 79),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2647,Z3944⟩,⟨Z1027,(R u98 Z1937 98),(R Z2991 u50 50),Z4118⟩,⟨Z1235,(R u98 Z2154 98),Z3392,Z1235⟩⟩,⟨⟨Z378,(R (R Z1495 u95 95) u125 125),Z2375,Z3786⟩,⟨Z793,Z1779,(R u119 Z2727 119),Z4022⟩,⟨Z1076,(R u119 Z1990 119),(R Z3096 u59 59),Z4139⟩,⟨(R Z1282 u81 81),Z2200,Z3536,(R Z1282 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
