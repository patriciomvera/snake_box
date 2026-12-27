import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 531455546046595094) (lf 15101305041) (lf 126456320278586)) (node (lf 113811198697611) (lf 1663171) (lf 7449960527) (lf 133057014022256)) (node (lf 50031738707979) (lf 495439944778039310) (lf 16443613405) (lf 50031738707979)) (node (lf 1044936280432230536) (lf 14430134471) (lf 13087473688) (lf 1044936280432230536))) (node (node (lf 11208351879) (lf 136902151184567) (lf 4353927054535982596134) (lf 136352327729216)) (node (lf 10403111059) (lf 56630687883271) (lf 64329148555347) (lf 10403111059)) (node (lf 990895282651873428) (lf 132505178595533) (lf 8658034785) (lf 990895282651873428)) (node (lf 495422350444281870) (lf 123709622509769) (lf 113260167282716) (lf 495422350444281870))) (node (node (lf 5033287691) (lf 549471593488007194) (lf 136904835915977) (lf 128656685744206)) (node (lf 5838659603) (lf 14564335817) (lf 136905641320661) (lf 5838659603)) (node (lf 4362313745) (lf 50033618231379) (lf 3178845) (lf 4362313745)) (node (lf 62126769446929) (lf 9150593986187708924056) (lf 102266258800686) (lf 62126769446929))) (node (node (lf 112160656171146) (lf 12953559197) (lf 129758144512170) (lf 16241279066)) (node (lf 119307280490633) (lf 1679437) (lf 4722911483303528431672) (lf 119307280490633)) (node (lf 15503646887) (lf 16443482325) (lf 113259361976336) (lf 15503646887)) (node (lf 102816619585683) (lf 15101305045) (lf 13087719478) (lf 102816619585683)))) (node (node (node (lf 1204363) (lf 101167352135846) (lf 63229100089443) (lf 136351925076026)) (node (lf 927837190347636870) (lf 1646787) (lf 7449731119) (lf 927837190347636870)) (node (lf 102265051635858) (lf 13893198023) (lf 16376496348) (lf 102265051635858)) (node (lf 58827831894059) (lf 1777753) (lf 123155503644696) (lf 58827831894059))) (node (node (lf 13356032135) (lf 12953526425) (lf 127008828350631) (lf 1597530)) (node (lf 14161240211) (lf 118210990497927) (lf 4501537042520552914994) (lf 14161240211)) (node (lf 1745010702) (lf 123709085573265) (lf 8657838145) (lf 1745010702)) (node (lf 97318524510351) (lf 119311441666201) (lf 10469810204) (lf 97318524510351))) (node (node (lf 11476770955) (lf 103366643826858) (lf 16712081641) (lf 14362034262)) (node (lf 100615582834835) (lf 15638012041) (lf 8121147507) (lf 100615582834835)) (node (lf 6509764625) (lf 133605092925651) (lf 3342691) (lf 6509764625)) (node (lf 106114751783057) (lf 51133398212635) (lf 113261375242286) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 576496490458316848) (lf 1941613) (lf 128657893703776)) (node (lf 972861642219094152) (lf 13758980237) (lf 136904835801273) (lf 972861642219094152)) (node (lf 127005338427527) (lf 1761367) (lf 126453501706256) (lf 127005338427527)) (node (lf 102266796662930) (lf 15101304989) (lf 123157516910646) (lf 102266796662930)))) (node (node (node (lf 1105927) (lf 1515577) (lf 133606435250403) (lf 117660629778496)) (node (lf 936828446616682632) (lf 1745097) (lf 132507057660081) (lf 936828446616682632)) (node (lf 6241624093) (lf 1712209) (lf 1056891) (lf 6241624093)) (node (lf 129205167022219) (lf 66526426882121) (lf 133051108442136) (lf 129205167022219))) (node (node (lf 110511187370119) (lf 1116998273120780440) (lf 127558852591782) (lf 15705071722)) (node (lf 117108525703317) (lf 8486430125394151096454) (lf 134706483585203) (lf 117108525703317)) (node (lf 794653) (lf 132505178579089) (lf 3350935) (lf 794653)) (node (lf 96768768688270) (lf 136903762026649) (lf 133051376877596) (lf 96768768688270))) (node (node (lf 13624270987) (lf 1548349) (lf 4501501009324950700106) (lf 128657222615126)) (node (lf 118209782161559) (lf 58829979639883) (lf 7986896999) (lf 118209782161559)) (node (lf 1315106070263595042) (lf 6241853525) (lf 3219847) (lf 1315106070263595042)) (node (lf 16174817457) (lf 549489738181656602) (lf 11677769774) (lf 16174817457))) (node (node (lf 5301723143) (lf 12953551024) (lf 15906726093) (lf 15435874405)) (node (lf 972878684850651272) (lf 14832738445) (lf 136904768684216) (lf 972878684850651272)) (node (lf 1368201) (lf 531473140380483606) (lf 136349106503696) (lf 1368201)) (node (lf 7852204085) (lf 1843415) (lf 133053121708086) (lf 7852204085)))) (node (node (node (lf 4764917767) (lf 66524279136281) (lf 827491) (lf 126456722931776)) (node (lf 1812127763) (lf 47834058006599) (lf 132506990543024) (lf 1812127763)) (node (lf 121506572181645) (lf 53331750412305) (lf 1007727) (lf 121506572181645)) (node (lf 128655344099466) (lf 66526963769369) (lf 100066027552796) (lf 128655344099466))) (node (node (lf 13490135177) (lf 32439015923739) (lf 66528037642313) (lf 117661569302606)) (node (lf 3691192343) (lf 14027399367) (lf 133605831098546) (lf 3691192343)) (node (lf 532497) (lf 132506252353681) (lf 3178821) (lf 532497)) (node (lf 35737416622125) (lf 136903761928345) (lf 14362001443) (lf 35737416622125))) (node (node (lf 86321394720907) (lf 33539064438813) (lf 130307900334251) (lf 15033172058)) (node (lf 963853893275631750) (lf 129206375243915) (lf 7986798647) (lf 963853893275631750)) (node (lf 12282355879) (lf 16443416787) (lf 100065222246416) (lf 12282355879)) (node (lf 1466419) (lf 53332555817045) (lf 133052584837166) (lf 1466419))) (node (node (lf 113809185431691) (lf 614467) (lf 7584211047) (lf 136354877866086)) (node (lf 50031738724379) (lf 44535523139655) (lf 8255332411) (lf 50031738724379)) (node (lf 1908913) (lf 119311441748167) (lf 100065759117336) (lf 1908913)) (node (lf 65424633258023) (lf 1843297) (lf 113262180548666) (lf 65424633258023))))) (node (node (node (node (lf 1138823) (lf 531454995955236886) (lf 15101272273) (lf 128655343566906)) (node (lf 113811198697607) (lf 1728707) (lf 7449960495) (lf 136355548954736)) (node (lf 102814874558611) (lf 495439394686681102) (lf 16443613373) (lf 102814874558611)) (node (lf 1400875) (lf 14430134423) (lf 113259898847256) (lf 1400875))) (node (node (lf 13355835527) (lf 12416639129) (lf 4353927054535982366758) (lf 13826023502)) (node (lf 12013723795) (lf 98531217821732469624815622) (lf 67627683438643) (lf 12013723795)) (node (lf 990895282651873420) (lf 114912858316945) (lf 8658034753) (lf 990895282651873420)) (node (lf 495422350444249102) (lf 136904298930391) (lf 117658213859356) (lf 495422350444249102))) (node (node (lf 5033517067) (lf 103916399648939) (lf 16712016103) (lf 131955220676686)) (node (lf 3691175943) (lf 15638077641) (lf 16443662549) (lf 3691175943)) (node (lf 6509797393) (lf 63228026216531) (lf 3318163) (lf 6509797393)) (node (lf 12953460911) (lf 51133398278219) (lf 105564793733166) (lf 12953460911))) (node (node (lf 1171471) (lf 105565801365660) (lf 129758144315562) (lf 16643981402)) (node (lf 119309428007061) (lf 14027432139) (lf 4722911483302723125304) (lf 119309428007061)) (node (lf 15503515783) (lf 14832803989) (lf 117657408552976) (lf 15503515783)) (node (lf 133603213631667) (lf 123709890928797) (lf 113261912113206) (lf 133603213631667)))) (node (node (node (lf 1597579) (lf 101167352135830) (lf 106993846205060452603936802) (lf 12885450816)) (node (lf 114908697043081) (lf 1679555) (lf 1974385) (lf 114908697043081)) (node (lf 102265051635850) (lf 13893197967) (lf 16376496316) (lf 102265051635850)) (node (lf 102816082649227) (lf 66526426882133) (lf 126454038577176) (lf 102816082649227))) (node (node (lf 7305658333200028598407) (lf 16711688377) (lf 127558852821190) (lf 15033172035)) (node (lf 14161436819) (lf 127007486173319) (lf 4501537041969656250418) (lf 14161436819)) (node (lf 237593) (lf 132505178595473) (lf 3162371) (lf 237593)) (node (lf 96218744414351) (lf 136903762043033) (lf 126454307012636) (lf 96218744414351))) (node (node (lf 13624254603) (lf 103366643826842) (lf 16175145161) (lf 123159664394326)) (node (lf 118207768879251) (lf 8560262142083443769480) (lf 8121147495) (lf 118207768879251)) (node (lf 6510092313) (lf 133605092909203) (lf 3178869) (lf 6510092313)) (node (lf 132504104607919) (lf 67626072694811) (lf 117659421818926) (lf 132504104607919))) (node (node (lf 3154239499) (lf 106115557171377) (lf 62129722712109) (lf 131956428636256)) (node (lf 972878684850667668) (lf 14832771277) (lf 136905574121688) (lf 972878684850667668)) (node (lf 127005875298439) (lf 47834326425623) (lf 128652524994576) (lf 127005875298439)) (node (lf 133053390700723) (lf 14832803997) (lf 126456051843126) (lf 133053390700723)))) (node (node (node (lf 1543626759) (lf 66524279136309) (lf 128658297348290) (lf 12885639232)) (node (lf 936845489248256140) (lf 1745101) (lf 132506789224625) (lf 936845489248256140)) (node (lf 86322065875085) (lf 53331750412365) (lf 1056887) (lf 86322065875085)) (node (lf 102266259726474) (lf 66526426882073) (lf 136349643374616) (lf 102266259726474))) (node (node (lf 10268844169) (lf 1531963) (lf 127008761233574) (lf 16107724912)) (node (lf 116558434312338) (lf 8486466154191170060422) (lf 134156727894226) (lf 116558434312338)) (node (lf 204817) (lf 132506252353737) (lf 3178789) (lf 204817)) (node (lf 96768768655502) (lf 136904298930377) (lf 136349911810076) (lf 96768768655502))) (node (node (lf 11476885643) (lf 35738222026805) (lf 4501501009324950700074) (lf 131955757547606)) (node (lf 118209782145171) (lf 50033081278475) (lf 7986896983) (lf 118209782145171)) (node (lf 1368103) (lf 7852499029) (lf 83572547584016) (lf 1368103)) (node (lf 16174686353) (lf 549489738181591066) (lf 126455514972206) (lf 16174686353))) (node (node (lf 43433863536647) (lf 12953518256) (lf 16175177933) (lf 128658296356966)) (node (lf 1269787) (lf 15906480269) (lf 1121530463204868280) (lf 1269787)) (node (lf 1908903) (lf 531473140380385302) (lf 85772107743256) (lf 1908903)) (node (lf 1499191) (lf 1843407) (lf 136351656640566) (lf 1499191)))) (node (node (node (lf 10134560903) (lf 66524816023577) (lf 958565) (lf 128655746220096)) (node (lf 10134659219) (lf 56630687899719) (lf 132506722107568) (lf 10134659219)) (node (lf 121508719730837) (lf 62127843434513) (lf 974959) (lf 121508719730837)) (node (lf 4094042157) (lf 123709622509781) (lf 102265050841116) (lf 4094042157))) (node (node (lf 900803498022609030) (lf 549472143847866410) (lf 136905372803303) (lf 13825163342)) (node (lf 5838675991) (lf 14564270279) (lf 2007157) (lf 5838675991)) (node (lf 794641) (lf 8265082710607389065360) (lf 3195205) (lf 794641)) (node (lf 35737416622097) (lf 9150593986187843240136) (lf 15033172003) (lf 35737416622097))) (node (node (lf 112710479093899) (lf 106115557187741) (lf 130307900137643) (lf 15435874394)) (node (lf 963870385950048390) (lf 129206509461643) (lf 7986667575) (lf 963870385950048390)) (node (lf 11745419399) (lf 14295916693) (lf 102264245534736) (lf 11745419399)) (node (lf 32439284441139) (lf 53332555817037) (lf 136351119769646) (lf 32439284441139))) (node (node (lf 96216999387271) (lf 680003) (lf 7584211023) (lf 131957099724906)) (node (lf 6107127827) (lf 43435743043599) (lf 8255266907) (lf 6107127827)) (node (lf 1515657) (lf 119311441748119) (lf 102264782405656) (lf 1515657)) (node (lf 65424633258007) (lf 6510321753) (lf 117660227125306) (lf 65424633258007))))) (node (node (node (node (lf 1204359) (lf 101717107957911) (lf 123709823844560) (lf 131953878499386)) (node (lf 783705509597364358) (lf 1859779) (lf 7449927759) (lf 136355683172466)) (node (lf 102814874558603) (lf 114912858300615) (lf 16443482301) (lf 102814874558603)) (node (lf 32438747504683) (lf 14430036119) (lf 117657945423896) (lf 32438747504683))) (node (node (lf 11208417415) (lf 16711622839) (lf 4353927053985891008550) (lf 14362001475)) (node (lf 14161207443) (lf 113812943986823) (lf 4501537042520553046098) (lf 14161207443)) (node (lf 990895282651824268) (lf 132505178595529) (lf 8657969249) (lf 990895282651824268)) (node (lf 495421800352890894) (lf 123709622509721) (lf 10469720092) (lf 495421800352890894))) (node (node (lf 9597722763) (lf 102816351084699) (lf 15638257865) (lf 133054732320846)) (node (lf 5838659591) (lf 15638143177) (lf 16712114389) (lf 5838659591)) (node (lf 6510092317) (lf 50033618214931) (lf 3162467) (lf 6510092317)) (node (lf 11879702673) (lf 67626206978131) (lf 11677491246) (lf 11879702673))) (node (node (lf 3154255887) (lf 1581121) (lf 1062978719843958954) (lf 15033213024)) (node (lf 119309428007049) (lf 14832738507) (lf 136905641238745) (lf 119309428007049)) (node (lf 100617059360903) (lf 16443416725) (lf 9664413712) (lf 100617059360903)) (node (lf 133602945163411) (lf 15101305037) (lf 117659958689846) (lf 133602945163411)))) (node (node (node (lf 1597587) (lf 101167352037526) (lf 106994141352965631956762658) (lf 13087801408)) (node (lf 114910844559497) (lf 1745091) (lf 132507057856721) (lf 114910844559497)) (node (lf 102264984453258) (lf 13893165199) (lf 16376365244) (lf 102264984453258)) (node (lf 129205167055019) (lf 66526963769431) (lf 128653061865496) (lf 129205167055019))) (node (node (lf 84122371432583) (lf 136902151184537) (lf 127558852821158) (lf 15033983072)) (node (lf 7748434236364146507923) (lf 127008023044231) (lf 134706483716307) (lf 7748434236364146507923)) (node (lf 237585) (lf 132506252353741) (lf 3187075) (lf 237585)) (node (lf 792729753094504590) (lf 136904298930389) (lf 128653330300956) (lf 792729753094504590))) (node (node (lf 10403045515) (lf 103366643761306) (lf 16712016073) (lf 14362124374)) (node (lf 100615582834823) (lf 1663051) (lf 8121147479) (lf 100615582834823)) (node (lf 6510092305) (lf 963886882651390098) (lf 3309941) (lf 6510092305)) (node (lf 132503030849681) (lf 67626072629275) (lf 11677679662) (lf 132503030849681))) (node (node (lf 5301723147) (lf 106115490054320) (lf 16175177963) (lf 133055940280416)) (node (lf 7969822186296669536392) (lf 15906513101) (lf 136905574121656) (lf 7969822186296669536392)) (node (lf 1450151) (lf 531473140380483654) (lf 131951059927056) (lf 1450151)) (node (lf 133053122240658) (lf 14832738461) (lf 128655075131446) (lf 133053122240658)))) (node (node (node (lf 4764852231) (lf 35737953558553) (lf 133056343859394) (lf 123158187999296)) (node (lf 936845489248256136) (lf 116561924391106) (lf 132506990739664) (lf 936845489248256136)) (node (lf 121506572230805) (lf 53331750412361) (lf 1056879) (lf 121506572230805)) (node (lf 128655344124075) (lf 66526963769429) (lf 10469269532) (lf 128655344124075))) (node (node (lf 110511187435657) (lf 33539064487979) (lf 1908841) (lf 16241942642)) (node (lf 116558702747794) (lf 8486466157489704943750) (lf 134156727894194) (lf 116558702747794)) (node (lf 532505) (lf 123709085524113) (lf 3309861) (lf 532505)) (node (lf 96218677297294) (lf 123709622395033) (lf 11677319203) (lf 96218677297294))) (node (node (lf 13624369291) (lf 35738222026797) (lf 4501501009324950503466) (lf 133055269191766)) (node (lf 118209782145159) (lf 58829979607051) (lf 7986896951) (lf 118209782145159)) (node (lf 30239724199943) (lf 14564368595) (lf 85771570872336) (lf 30239724199943)) (node (lf 132504104607889) (lf 549489187821797402) (lf 128654538260526) (lf 132504104607889))) (node (node (lf 5301985295) (lf 106115490054320) (lf 131957302051020) (lf 131956831289446)) (node (lf 3959660571) (lf 8707854109071898132620) (lf 8255332459) (lf 3959660571)) (node (lf 1515697) (lf 531472590289027094) (lf 10200834072) (lf 1515697)) (node (lf 31339772796967) (lf 1761487) (lf 105565599039546) (lf 31339772796967)))) (node (node (node (lf 13355786375) (lf 12953526455) (lf 1892455) (lf 131954281152576)) (node (lf 10403094675) (lf 56630687948871) (lf 1085497268139327664) (lf 10403094675)) (node (lf 121508719730829) (lf 62128917192781) (lf 70376932425838) (lf 121508719730829)) (node (lf 1433647) (lf 136903762043093) (lf 105563585773596) (lf 1433647))) (node (node (lf 1812062219) (lf 549472143847866394) (lf 132506789404873) (lf 123159127523406)) (node (lf 47832447000599) (lf 15638012103) (lf 13724904574675183108148) (lf 47832447000599)) (node (lf 794689) (lf 8855378520966094717072) (lf 3293509) (lf 794689)) (node (lf 62126769446959) (lf 8265118743802991411352) (lf 15435874339) (lf 62126769446959))) (node (node (lf 112710479126669) (lf 12953559227) (lf 129207851638955) (lf 15704342618)) (node (lf 119307280507029) (lf 927853687049044106) (lf 4722911483303528562776) (lf 119307280507029)) (node (lf 15503581351) (lf 14832836821) (lf 105562780467216) (lf 15503581351)) (node (lf 32439284424723) (lf 53332555816989) (lf 102266795671606) (lf 32439284424723))) (node (node (lf 113809185431687) (lf 811075) (lf 7584210991) (lf 133056611369066)) (node (lf 6107127819) (lf 495439944778072134) (lf 8255266875) (lf 6107127819)) (node (lf 1908921) (lf 14564384967) (lf 105563317338136) (lf 1908921)) (node (lf 531455546046693414) (lf 576514084792107088) (lf 12482986042) (lf 531455546046693414))))) (node (node (node (node (lf 1597575) (lf 100617327796375) (lf 1859683) (lf 133053390143546)) (node (lf 927820697673220230) (lf 11953940565911115726914) (lf 7449927727) (lf 927820697673220230)) (node (lf 85772310036618) (lf 14027448519) (lf 15906611389) (lf 85772310036618)) (node (lf 32438747488267) (lf 972895731106496662) (lf 10201284632) (lf 32438747488267))) (node (node (lf 13355901063) (lf 136901614297241) (lf 128108608643239) (lf 14362894422)) (node (lf 12013756563) (lf 127008023060679) (lf 4501537042520553046066) (lf 12013756563)) (node (lf 1812127759) (lf 114912858284177) (lf 8657969217) (lf 1812127759)) (node (lf 97318524510375) (lf 136903762043081) (lf 123155772080156) (lf 97318524510375))) (node (node (lf 10403029131) (lf 846779546229620890) (lf 136905372803273) (lf 136353267253326)) (node (lf 5838921751) (lf 14564270217) (lf 136355885498580) (lf 5838921751)) (node (lf 4362280977) (lf 63228026183699) (lf 3309923) (lf 4362280977)) (node (lf 16174686383) (lf 67626206978123) (lf 13087653934) (lf 16174686383))) (node (node (lf 5301739535) (lf 4362575921) (lf 129207784521898) (lf 126458870415456)) (node (lf 828746454143238280) (lf 15906480331) (lf 136905641107641) (lf 828746454143238280)) (node (lf 127005875364007) (lf 9003002018649834406036) (lf 123154966773776) (lf 127005875364007)) (node (lf 133603213598867) (lf 123709890863261) (lf 12214550582) (lf 133603213598867)))) (node (node (node (lf 106662426919046) (lf 100617260679318) (lf 106994141370980030466244642) (lf 113262583201856)) (node (lf 792713258540826760) (lf 1679561) (lf 132507057856689) (lf 792713258540826760)) (node (lf 1286173) (lf 936862535504150670) (lf 15839494332) (lf 1286173)) (node (lf 129204361715851) (lf 53332287348761) (lf 131951596797976) (lf 129204361715851))) (node (node (lf 10268778631) (lf 16711622809) (lf 1044962122311188646) (lf 15436636262)) (node (lf 86321931657363) (lf 7896134315035445444742) (lf 134706483716275) (lf 86321931657363)) (node (lf 532509) (lf 123709085556881) (lf 3293443) (lf 532509)) (node (lf 96768768688294) (lf 123709622493337) (lf 131951865233436) (lf 96768768688294))) (node (node (lf 11476787339) (lf 102816283967642) (lf 1925227) (lf 126458199326806)) (node (lf 118207768879239) (lf 50033081294923) (lf 8121147447) (lf 118207768879239)) (node (lf 811043) (lf 1744981) (lf 3187075) (lf 811043)) (node (lf 12953460881) (lf 549489738181656650) (lf 123156980039726) (lf 12953460881))) (node (node (lf 3154239495) (lf 12953551032) (lf 132507057873101) (lf 136354475212896)) (node (lf 972878684850667656) (lf 15906611405) (lf 136905573990584) (lf 972878684850667656)) (node (lf 1515687) (lf 396364601467912214) (lf 133050571571216) (lf 1515687)) (node (lf 133053390676114) (lf 1008927826794610844) (lf 131953610063926) (lf 133053390676114)))) (node (node (node (lf 2617434119) (lf 66524816023607) (lf 133056612294850) (lf 12885729344)) (node (lf 936845489248239752) (lf 1630279) (lf 132506990739632) (lf 936845489248239752)) (node (lf 121506572230797) (lf 62128917192783) (lf 1007735) (lf 121506572230797)) (node (lf 128654538793098) (lf 66526963769417) (lf 95667980976156) (lf 128654538793098))) (node (node (lf 13490069641) (lf 33539064487963) (lf 66528037642343) (lf 16644595832)) (node (lf 1237015) (lf 1646665) (lf 134156727763122) (lf 1237015)) (node (lf 794649) (lf 132505178546321) (lf 3326245) (lf 794649)) (node (lf 1450033) (lf 136904298930329) (lf 12885426211) (lf 1450033))) (node (node (lf 13624500363) (lf 35738222026781) (lf 130307900334283) (lf 136353804124246)) (node (lf 819738705199775878) (lf 129206509478091) (lf 7986798679) (lf 819738705199775878)) (node (lf 56628540203047) (lf 14832804051) (lf 95667175669776) (lf 56628540203047)) (node (lf 1080969475564880016) (lf 1810525) (lf 131953073193006) (lf 1080969475564880016))) (node (node (lf 96216999387275) (lf 581699) (lf 7584211051) (lf 133056342933606)) (node (lf 6107144219) (lf 1695823) (lf 8255332443) (lf 6107144219)) (node (lf 1450121) (lf 14564384979) (lf 95667712540696) (lf 1450121)) (node (lf 31339772796951) (lf 15034138830) (lf 13087752250) (lf 31339772796951)))) (node (node (node (lf 10134610055) (lf 106115288719513) (lf 4353927054535982596166) (lf 133053792796736)) (node (lf 12013707411) (lf 47834057990151) (lf 1990771) (lf 12013707411)) (node (lf 990878240020267148) (lf 62128917192721) (lf 8658034801) (lf 990878240020267148)) (node (lf 495422350444281894) (lf 119311441764505) (lf 13087506460) (lf 495422350444281894))) (node (node (lf 2885804043) (lf 549472143847800858) (lf 16175145191) (lf 126457662455886)) (node (lf 3691175955) (lf 13490512009) (lf 16712114419) (lf 3691175955)) (node (lf 6509797401) (lf 1728595) (lf 3211591) (lf 6509797401)) (node (lf 62125695688721) (lf 9150562459341049888920) (lf 100067235512366) (lf 62125695688721))) (node (node (lf 112159850864778) (lf 12685107357) (lf 129758144512202) (lf 16107044954)) (node (lf 119307280507017) (lf 1053955576127045770) (lf 4722911483303528562744) (lf 119307280507017)) (node (lf 12282290311) (lf 16443449557) (lf 13087408144) (lf 12282290311)) (node (lf 63225878470707) (lf 12839366271999003951132) (lf 105565330604086) (lf 63225878470707))) (node (node (lf 113811198713999) (lf 1630403) (lf 7449960551) (lf 136355146301546)) (node (lf 6107389979) (lf 495439944778072078) (lf 8255135803) (lf 6107389979)) (node (lf 1908873) (lf 14564384919) (lf 10201096216) (lf 1908873)) (node (lf 531455546046693398) (lf 15101305049) (lf 123157785346106) (lf 531455546046693398))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7060df81c10b85 0x7042ab81bd0ab9 0x1a1e23d82fc8383 0x11ec31f4689862e) (w 0xb0414a468b88f2 0x1a3e265841e8d1b 0x1a4633a847d0ba5 0x1a4423c84870bad)) (q (w 0x1a4e03281a08d23 0x19ba34ac1570849 0x21234bc667086e 0xb041e04699809e) (w 0x1a76208842a8d37 0x13721d4c3a90529 0x147234fc4370996 0x5bc10546a189fe))) (q (q (w 0x3a352c20f0d47 0x11e428e46a783ca 0x85c0fe46a98996 0xa04142845e8d57) (w 0xc8c19382948d5b 0x1ac60c681b48d5f 0x82a359c157033d 0x2dc10546b58192)) (q (w 0x1ae621a84dc8d6f 0x1aee27d84fd0bf9 0x1af626584cd0c9d 0x1afe23b847f0ce9) (w 0x1af433c84d70cad 0x176c26685ca8d7b 0x133426d85f28d83 0x195c26785e48d87)))) (q (q (q (w 0x133c2f546c58d86 0x136433c46c78996 0x682363c6c70be6 0x4e42b346c98312) (w 0x79c00746cb827a 0x1b3e21b84e28d9b 0x13c2368c46d0929 0x12fc25b46d38756)) (q (w 0x98412f85f48dab 0x1b6622384ea8daf 0x9ca36dc627001d 0x97c2ff46dd83a2) (w 0x1b86314800e8dbf 0x1b8e2fe8103020a 0x3a372c60d001d 0x17dc00746e78c5a))) (q (q (w 0x1bae1f082948dd3 0xe7c1d446ed87ca 0x1bbe1f9863a8753 0x42608580090211) (w 0x42e32384cf0bc5 0x1bc630884db0bbd 0x195a379c5e1001d 0x1bd630885e5042e)) (q (w 0x17a430a82170cdd 0x192c266866e8def 0x1bee29c82868df3 0x14c60a885310a6d) (w 0x13ba29bc04d0369 0x14c12446fd897e 0x6340d746ff8496 0x1c0e23984948e03))))) (q (q (q (q (w 0x1882382c18d08c5 0x19ba383c5df099e 0x187a384c5e9099e 0x9b2385c61109a6) (w 0x12fc25a470d8396 0x1c4620884608e1f 0x13aa389c34307a1 0x149c3104715897e)) (q (w 0x10ec32747178a3e 0x149433747198ca6 0x11cc24c471b8a3e 0x185429086208e3b) (w 0x14a4291866e8e3f 0x10fc218471f8e3e 0x14842f9472182ba 0x10ec2eb47238bd2))) (q (q (w 0x5e427847258ba6 0x87c13983b70e4f 0xd8c08d80b48e53 0x180c27f865c8237) (w 0x59c21843638d76 0x1cae0b381b48d77 0x1cb633b83430cb5 0x1cbe2e184890c1d)) (q (w 0x1cc613f82850865 0x14de0c585370499 0x193a399c5c7001d 0x3a39ac639090a) (w 0x148433c47378c46 0x62c0d847398cce 0x1cf60b9849a8e77 0x1cfe23f84790cf5)))) (q (q (q (w 0x5643a0c1c30365 0x135c26886548e87 0x19ac29086828e8b 0x784105471b8e36) (w 0xb1424d47478192 0xe342ed47498582 0x120c334474b8b96 0x77c11e474d8b9e)) (q (w 0x1d461cc84e08e9f 0x6923a9c1df0405 0x153c29547558312 0x54400085330eaf) (w 0x1d6e21a84de8eb3 0x23aec1bb0341 0x1d42295c52d0a56 0x854100452d8432))) (q (q (w 0x1d7e0ec81fe8ea3 0x164a3b0c1530401 0x176a10ac215042e 0x13823b1c6090312) (w 0xc9414a47658432 0x1da60ab81a48ecf 0x1dae029805508cd 0x1db6027805108cd)) (q (w 0x11823b7c1570345 0x55c0fe477188da 0x1dd625d84a68ee7 0x6823bbc46d0a11) (w 0xd7c263477980c6 0x1df605c81fe8ef7 0x77c0ff477f8432 0x1e0e0b681b08f03)))))) (q (q (q (q (q (w 0x9b23c2c46908a1 0x124423a4787843a 0x944234850e8f13 0x1e3616381808f17) (w 0x143a3c7c43d0929 0x974286479186c2 0xafc15e81808f27 0x175c0dd856c8f2b)) (q (w 0x18823cbc19d037a 0x10dc26f47998432 0x12540bc84988f37 0xd7c16382948f3b) (w 0x1e861d982948f3f 0x10823d1c3570529 0x77c25447a582ae 0x1ea610881fe8f4f))) (q (q (w 0x1eae275817d09dd 0x3a3d6c40708a1 0x1d5c29c45818b02 0x1d623abc2870002) (w 0x9ba3d7c1db03ba 0x1ece13887b182ea 0x83a3dac3330529 0x78c12747b783c6)) (q (w 0x1eee1af85088f73 0x1ef632480f90b45 0x1a9201bc0370529 0xd8425947bf83c6) (w 0x11341d384ea8f83 0x1f1627f865e8f87 0x14b23e3c4fb0cbd 0x78c25c452d899e)))) (q (q (q (w 0x1f2e264851c8f93 0x1f3616782d30ead 0x1f3e16182b90861 0x14723e8c4110965) (w 0x12ec26e47d38a4e 0x1f5e0e884968fab 0x1f6623d831705fd 0x1d5a3edc0ff07a5)) (q (w 0xa523eec3450682 0x1e823efc3b5075e 0xcb43da47a1875a 0xb4407b83d28f6b) (w 0xe6427147e189f6 0x4b42b947e3886e 0x1e0c0da47e58aa6 0x1f9e244851c8f07))) (q (q (w 0x174c3f4c4cb0a39 0x1fb60f184b48fd7 0x5840f485030499 0xd3421684b30972) (w 0x11841578291057a 0x5cc21947ef8822 0x10443f9c42b0fe3 0x12cc26182948feb)) (q (w 0x1fd43f78381054e 0x119c16d82d900aa 0x1fbe00484110b8e 0x1fbc25c819103d1) (w 0x15da3f7c0090822 0x4ec09b85570066 0x2f41b947f78b9e 0x1fee05b83728ff3))))) (q (q (q (q (w 0xdca3fec2730b85 0x1d7c25b47ff8726 0x1d7e05c838706be 0x1d7c2e5829d0ffd) (w 0x174c00480d70172 0x15dc10c84cf0fde 0x2c42cb475f8b7e 0x170a3ffc13101e2)) (q (w 0x1ffc1148801827a 0xfc43fb48038b9e 0x201609d85568fef 0xfc41cf87f71005) (w 0x171c3f782b10ebe 0x4e43fe47f78b92 0xcc2ab817b02ee 0x170c09785968ffb))) (q (q (w 0x3bc07482290162 0xfdc06d83af0ffa 0x171c158875f0012 0x1d7e3f785c90fee) (w 0x1fde2df84d906e5 0x1fdc1d880bd0aed 0xe241ce85cb053a 0x174c2df84c10f56)) (q (w 0x1ff623685d68fef 0x31c1b948038a3e 0x1fdc3af85da900f 0x15da3afc7ef0b92) (w 0x13043d583b1026e 0x4dc2e747f78b9e 0x234073480987e6 0x8a413980b1061e)))) (q (q (q (w 0x155c2e1859700f2 0x15dc09d813d0262 0x2361f985cf1012 0x2323fec5250ff9) (w 0x1d7c1fa82b301b6 0x2363f780090b8e 0x8a43afc26104dd 0x4c42e185970fdf)) (q (w 0x2024405c577027a 0xfda404c3f30b9e 0xe7c1c3480d87f2 0xac409b857701a2) (w 0x173c1fa808d0b8e 0x130c259480f87e2 0x1702409c4111023 0x130c25b48158d42))) (q (q (w 0x203a40cc1e3102f 0x73c139480f9026 0x207621a841e9037 0x1d7a40fc1310b2d) (w 0x170c2cb8821843e 0x4dc09e81310aee 0xfcc412c5cf1047 0x173440c8814904f)) (q (w 0x172c2e4848509ae 0x203c41388130ba6 0x1ff42e7408d811a 0x176c26087ab0f42) (w 0x171c04687fd9006 0x115c408408d8526 0x1fda046c08d101f 0x1eac2e382930f42))))))) (q (q (q (q (q (q (w 0xa741b947f78982 0x12e422c824e9023 0x8a440d48198d9a 0x173c09b880a904f) (w 0x121435085cc9017 0x20642e088090b92 0x174c2ed84cf0b8e 0x206405388169033)) (q (w 0x1fdc2e3808d001e 0x20a636681929033 0x1ff2415c4b908ce 0x205a3fec2930b8e) (w 0x1ff440c85bf03ca 0x234007882b0822 0x121428e408d8b8e 0x236407808c902f))) (q (q (w 0xf74407c25f0b2d 0x20ae111820c9033 0x9ba416c0cd02be 0x20c6114882f84b6) (w 0xe7c01682290ffd 0x4f42bb85570b86 0xfc42e781370276 0x57c3db439f811a)) (q (w 0x132c40a87fb0fff 0x3343ff88148ff7 0x132c3fd83930aee 0xf8c03047fb8b9a) (w 0x155c0168091080a 0xc0c188806300ce 0xd142bb87cd05fa 0xdd41c483910726)))) (q (q (q (w 0x1fec2df80c706e6 0xa7440685cf0b9a 0x1724242839f0b96 0x1fdc2ed84cb1012) (w 0xa4c2e885b50b8a 0x2340088003069e 0xa4216408d8ba6 0x204c3fe808c873f)) (q (w 0x1a7e34f85d6811b 0x1a443fbc4370d1d 0x101c34747fb8bae 0x1fee3fd85d28ffb) (w 0x20262428437083d 0x1fea406c1910d99 0x8a41394813880e 0x1a7e34f85d29067))) (q (q (w 0x172241ac21903fd 0x202241bc7fb053a 0xe4c3b24839853a 0x20ee1c483fc8ecb) (w 0xace1fa82b3061d 0x20f62bb80bb06e5 0xff241fc81d09e1 0x11c414a4841862e)) (q (w 0x2362e3808d1087 0x1eaa422c0ff07a1 0xa741b6484786b2 0xa543d088469093) (w 0x15142a78538908f 0xb341e74539850e 0x12c4112820a9097 0x16fc1c183770f56))))) (q (q (q (q (w 0x132c26c85cb0bb6 0x21362e9808d09ae 0x2342e383491085 0x13fc3df85c09087) (w 0x2dc06385bf0a3a 0x17343d5874b06e2 0x11c414a835506b2 0x171c29288430b96)) (q (w 0x1a442eb808d067e 0xc442024843909a 0x21460ba820c909f 0x3043e6884f05f9) (w 0xdb41ba8391018a 0xd3c1aa83570bb6 0x17142388295108e 0xcfc2e385d10b6a))) (q (q (w 0x17344268691011a 0x172c1f985c9053a 0x174c42185cf07e2 0x15dc0ea8832869f) (w 0x4ec09b85c30aae 0x11b41a74843827a 0x10b40b784f0869f 0x58421648478886)) (q (w 0x1eaa427c443109b 0x11c425f829506aa 0xaba429c5c7011a 0x2156215842d0052) (w 0x215e0b182ab0865 0xdb242cc0ff047d 0xe042e586c10e96 0x1fcc14b808d067e)))) (q (q (q (w 0x214e1a7841110a6 0x7a242dc3810119 0x119c286885d8486 0xd641ab82dd096a) (w 0x9c106834d0526 0x5cc0be8003000a 0x216c1f98855055e 0x10443f9808d0b8e)) (q (w 0x23642985cf069e 0x20ea1a7c43b09d5 0xf5c1fe483b862e 0x216e25f850890a7) (w 0x216c1f6813f0b2d 0x173c376885a90bf 0x155a430c5c70a4a 0x1a4428e4863829a))) (q (q (w 0xc02782b290cb 0x90c42081930b92 0xf941c484630b9e 0x1eac1eb82e505d6) (w 0x12fc42d850b096e 0x171c14a808d10c2 0x14f414348678bae 0x21ae20384b290d3)) (q (w 0x12ca436c29d0d1d 0x132c28f84070faa 0x1fec2eb85d3086e 0x1372437c5c9053a) (w 0x21c621b84cb0a3e 0xff2429c8530a1d 0x13fc2e088531032 0x174c26583170a3a)))))) (q (q (q (q (q (w 0x214e2eb851f0d22 0x3c16c819108c5 0xa5c1c380cf0196 0x150c2a3840f0d1e) (w 0xe542bb82870a7a 0x214c1c48399072e 0x171428e84ff0b82 0x127c2e385d10b6a)) (q (w 0x1a4421b84cb0a3e 0x113c2e982e10bae 0xfd42e785c90b9a 0x142a429c5db07e2) (w 0x20543ea84b70486 0x132c28f82d708c6 0x174c3a5886f086e 0x172c2ed86910bae))) (q (q (w 0x103c34747d590a6 0xa1c29e85430a8e 0x12ec43883910716 0x172414e86ed0a12) (w 0x17143ea85cf07e6 0x113c24f85d10b6a 0x176c21b869105c2 0x214c2e585d30bae)) (q (w 0x2342e3829510ce 0xcb43ce453d8b9a 0x1a4622484948d1f 0x17023eac06705fd) (w 0x203e07f80f7101e 0x173a40ac52107f9 0x1e743da8331100a 0x14f42e38295011a)))) (q (q (q (w 0x170c0ea85568a7b 0x7fa402c13d0276 0x13fc3ed4853818e 0x219e14e841e8fb7) (w 0x21be27f80f907a5 0x216c439c35d0f55 0x21d629e84c1011a 0x21b2404c4cb1011)) (q (w 0x15c16e4877886e 0x20e243cc46108be 0xf8428448398996 0x12ca43ec4c310f7) (w 0x204e2e9829d1026 0x205443fc3d70a11 0x204c40ac79d0622 0x172443d85cf0e96))) (q (q (w 0x207a409c5cb0bb6 0x173c40fc50907d6 0x14f443a881307e6 0x204e29e84c3011a) (w 0xfc42e784c3103d 0x14f6046853d1026 0x1422409c25b0495 0xaac414481f8dda)) (q (w 0x21d612181929053 0x220602b85c705b9 0x143a441c29307e6 0x171c441829505ca) (w 0x12e422f805710ea 0x23429e87110822 0x21543a586b89107 0x22162ed85c70d82))))) (q (q (q (q (w 0x175c16686890b91 0x1fcc41487f3052e 0x2202414c0570b8e 0x10fc21548818526) (w 0x1c4441488810612 0x234208845f0972 0xc2644185cf0a7a 0x12e402b88750a1d)) (q (w 0xc2414a82e50e22 0x234208845f0b8e 0x10ec24a43098a7a 0x20a625f85da8a7b) (w 0x176a43ac0f707a1 0x155a430c8610a3e 0x884277488180ce 0x105614284149107))) (q (q (w 0xd32443c09f0169 0x9fc15a434d8506 0xabe13f82ae856b 0xac216ec28105b9) (w 0xa0416f42b184fe 0x106e20d84bc85bf 0x103213bc2770545 0x53c20542a3829e)) (q (w 0x53e0a7840e8817 0x1f32206c5210a59 0x9ec3ee427984f2 0x103e23c841e84f7) (w 0x1f8a25ec4db100d 0xe3c3fc452d8a42 0x1f7626d851c8f9b 0x542000c52f0001)))) (q (q (q (w 0x14d40a8452f8a66 0xa1e29d828682a3 0xa1a299c54f0a89 0x150c00042878aa2) (w 0x14d62a188688003 0x102a151c27d0545 0x9f40a7440b84fa 0x9f620c82a2829f)) (q (w 0x53a151c4190815 0xa14209414f8832 0x1066142800e8817 0x3a29dc2ed0f11) (w 0x18d400745438c5e 0x153e319800e8a8b 0x3a2a8c59f001d 0x18c400747898c6e))) (q (q (w 0x157e2af800e8fc7 0x14b2355c4cf0d55 0xd6440f452d8996 0x171c0468309052a) (w 0x176c34787fa900f 0x107c1c4843509d6 0x23425a840706da 0x135c1848807067e)) (q (w 0xe2c29a468f8ba6 0xfcc41b438b8722 0xe462e983f10b96 0xe2c1c88547029d) (w 0x17142e885d710e2 0x176c2e983f10b96 0x117c17184bf0f3a 0x127c34784bb095a)))))))) (q (q (q (q (q (q (q (w 0x2ac170808d089e 0xc244038293069a 0xfcc2e4829d090a 0xe2e2e983f10b96) (w 0xe462df80c706e9 0xd3400282af0fe1 0xfcc42a82dd0526 0x1c4422f805707e2)) (q (w 0x234184838b0822 0x11fc28e438b8b8e 0x1fc627d851c8d1f 0x1e723fdc2ef0931) (w 0x14c0cb480788e6 0x21a605286a4906f 0x92c444c053020d 0x22360cb824e9117))) (q (q (w 0x8f2054c0090152 0xb441ea488f81fe 0xcb443085d69123 0x201c2eb486185da) (w 0x1f061ab87c09127 0xd6625a83590971 0xfc42e584d70d1d 0x17542e684fb0ba6)) (q (w 0x203c1ea48958716 0x130c259833f0a1a 0x171c20982950f82 0x13ec1f985c905a2) (w 0x225e1c585d50b9a 0x12cc414851f1125 0x21841c585c70826 0xe42414c895112e)))) (q (q (q (w 0xcfc1a680ab10d2 0xa7444b82931052 0xfcc2e585c909ae 0x1fc21c8c5d307e2) (w 0x120428e48298902 0x224e360851c90d3 0x21ea44ac4cd0a39 0x31413d489788ea)) (q (w 0xce444082fe9133 0xcfc43548818622 0x203c23483d508a2 0x1bb4261850d10f6) (w 0xb4424085c7052a 0x173427d83f30b92 0xd32435c38b0baa 0x2ac1a6487b814a))) (q (q (w 0x227618d87d49137 0x65a44fc16b0419 0x8a413748a1809e 0x229623487ac9147) (w 0x229e21d849510aa 0x22a612588370491 0x1472455c1610f6d 0xfc444948ad899e)) (q (w 0x175424084fb1127 0x22be1f985c90716 0x22c6130812b0b2d 0x15dc45881350b85) (w 0x14341768405076e 0xf94457885b097e 0x109c10448af90d6 0x97428748b389da))))) (q (q (q (q (w 0x22de27e851c916b 0x173245cc2ad0e65 0x220420248af915e 0x22ee2e386ec9103) (w 0x11cc45ec43f0929 0x21841c8851f0bae 0x101245fc8af10d6 0x14344588577076e)) (q (w 0x218429385c3097e 0x176c45d88af10d6 0x229c2eb48b1917e 0xb4445f85db1162) (w 0xfc41f985c90b9a 0xe441c585d50b8e 0x21ac43085150a22 0x1024252438b915e))) (q (q (w 0x21ae20384a490c3 0x229e14b80b706e9 0x16fc457c4d50a39 0x1bae2e386ea9163) (w 0x219a45dc0f907a1 0x13dc28e486788fe 0x230605d8370917f 0xd9409048c38726)) (q (w 0x203c07b850d0b2e 0x13dc3e5480f81e6 0x1724463c47b118b 0x17642eb85db07e6) (w 0x11ec28e48c98716 0x23363f985d29197 0x3a467c4c91181 0x76435b48d18042)))) (q (q (q (w 0x174c10d86ce8d6f 0x234e25d84a48d9f 0x155c130812d0b2d 0x228c37584050672) (w 0x172c1a188c30aee 0xe2c2ec84c907e2 0x230c09c85c29187 0x1bac20283390aae)) (q (w 0x233a375c8c90bb6 0x17642e583430712 0x21242e948c38716 0xebc46185769193) (w 0x171c14a86eb0736 0x23042bb439b8bb6 0x21261a188488dd7 0x2332461c4f50a39))) (q (q (w 0x232a466c297053a 0x233e2eb85db0992 0x173246ac4f90a39 0x101c466439b8736) (w 0x1f2e3e585da91af 0x48246cc8cb0bad 0x20a42ea48db81e6 0x237e1a184a491bb)) (q (w 0xeb4470c4c50f55 0x171c14a839b11c7 0x131423a85088737 0x239e43485d491cb) (w 0xf5c1f388750b2d 0x17641a184f70736 0x12ec28448758716 0x129446b830091d3)))))) (q (q (q (q (q (w 0x175c033847b11d2 0xcbc176832d0aae 0xd0c43a84050622 0x17241cd83f10b96) (w 0x17642ed84c909ee 0x9ba43ac5cd0716 0x23a612d88d7843e 0x11c420b88cd06d9)) (q (w 0x17642ed84c90b8e 0x1422466c39b0716 0xd0c46648eb898e 0xe2c2ec83f10b96) (w 0xf941c5829311d6 0xe242e685c90736 0x23423a487590ea 0x171c14a84c310fe))) (q (q (w 0xc5c2ec83fd119b 0x104444248ed8bae 0x176436088290baa 0x14fc13b48858b92) (w 0xbfc21c8015050e 0xc5c23d84dd0d12 0x170c410857684ef 0x133c2df813d026e)) (q (w 0xf742cb8277050f 0x175c2e285d107b2 0x176c34f841d05c2 0xff42e682d106d2) (w 0x14fe47685d7062e 0x117c3f982d91171 0x23418484110696 0x1a7c442853f0baa)))) (q (q (q (w 0x173447685d90bb6 0x984400453f8b92 0xf5c1ee850d0b2e 0x12ec2eb831707fa) (w 0x14fe2e685c90a7e 0x200624a833110c5 0x1182410c8e70b91 0x143c25688190326)) (q (w 0x2052431c3d710fe 0xc2404685db095a 0xb64431884a902b 0xcfc40a887908be) (w 0x171c410808d0612 0x205636085d90b9a 0xd2443f88a50965 0x2002410c2950986))) (q (q (w 0x143c13085c3087e 0xf742cb83d708e6 0x20862e388211003 0x22161fe83111179) (w 0x1e1444248a588e6 0x130c1a484b3080e 0x174c41088a5052a 0x120416888690996)) (q (w 0x117a3c2c5d90b8e 0x21fc43184ad05b2 0x1e7417587769043 0x212c22f4863895a) (w 0xa5441088631097 0x234184833f0692 0x176c2e387850baa 0x172429f88150bb2))))) (q (q (q (q (w 0x2064287453f8b9a 0x21042eb478587ae 0x117c171879c902b 0x2342e388791033) (w 0x218c3d187769043 0x1e1440a8821095a 0x17042ea808d0612 0x171c29f84ff09f6)) (q (w 0x14fe2ec85cd0b92 0x125c24a81d30675 0xbe41fe47a3887e 0x176a17cc36d079e) (w 0x1c43ab4815918e 0xbf41818315007e 0x137421a842b052e 0x203c1ea83470942))) (q (q (w 0x115414a84090ba6 0x1744234847308a2 0x13dc26485b50b8a 0x127c227841705a2) (w 0x13dc3e5403f8b8e 0x23ac14987a285fb 0x12042e985d508da 0x20542eb82fd090a)) (q (w 0xbf624f85c907ae 0x132418ac4f710d1 0x11b44028498868f 0xff418883470baa) (w 0x132427b88cb0bae 0x17242e782fd0bb6 0xbf62e685cf0a7e 0xd1e1f583ed0529)))) (q (q (q (w 0x170c13084a18a1e 0x171c098813d0b2e 0x12640e985568a7f 0x14fa3abc3110632) (w 0x12042eb85d508da 0x17342e488c508f6 0xcfc1e747a38bb6 0x1a1c0688297070e)) (q (w 0xb4443484cf0b7e 0xe642bb808d0baa 0xcfc42543cf862e 0x14fa3e5c3090822) (w 0x12ca1e7c5cd079e 0x130c1a487ad8f5a 0x11cc2ea829505a2 0x14fc2e38469011a))) (q (q (w 0x17241e785d70b92 0x23429f43cf8b9a 0xf3c27d85d5100b 0x17642ed874b0b9a) (w 0x104441043cf8f46 0x12042e985d70baa 0x1d2e2e4848508f6 0x17643a583fb079d)) (q (w 0xbf62e782fd0f46 0xf3e2e7883b0bad 0xfee27b88cf0b91 0x175427d828711b1) (w 0xa1e2ec85db011a 0x175411f81830e21 0x174413b82d10792 0x13fc1ec83db0b8a))))))) (q (q (q (q (q (q (w 0x5844154277883a 0x133c2df80d10793 0x12ec128869f04ee 0x1e1443f850f0b82) (w 0xf041dd8369050e 0xfec2ec88cd0526 0xf3c1eb83dd0b2e 0x17242ed85cf0bae)) (q (w 0x11b447342778712 0xa1e27b85db0992 0x1eea1ddc75707f9 0xa1c1dd43cf86ba) (w 0x1eb2143c3890b9e 0x13ec16884c306aa 0x23423985d5052a 0x1e721ddc5c708d2))) (q (q (w 0xeec1c483fd0622 0x173c14385d90e96 0x173417e82770b92 0x1754240803e850f) (w 0xf3c475403f88da 0x176c24f803f07f7 0xeec2e4403f8712 0xeee2ec874b0b9a)) (q (w 0xa5427f88010fd5 0xeec3c283cf0b82 0xf6401f85d90e96 0x9dc14383d707b6) (w 0x176c2e785c705fa 0x10aa01fc5cd0b92 0x9c213bc2a7087a 0x208c2df428783aa)))) (q (q (q (w 0xbf62ed88d9099e 0x12521ddc28f10f1 0xbf234fc2bd0572 0xb0c24b42fd9086) (w 0xeec3e5474b8932 0x126a1ddc5c70822 0xf4181475783aa 0x5c13c852b07a6)) (q (w 0x151c0a78373084a 0xff418985350df6 0xa7417c8341068a 0xc0a00bc5d3090a) (w 0xc4e14f83730026 0x1a723c2c41108bd 0x7c420d4445888a 0xd2425941f189c6))) (q (q (w 0x7c426e441b8986 0xdb41e1868883e3 0x138e0b0820c8787 0x10ac2a5843503e1) (w 0x101c2e9827d0a66 0x170c40d85568a97 0x242344c1450286 0x8a42bb47a385d2)) (q (w 0x51409f86890b86 0x1eee02c81228d13 0x21c23f5c2230415 0xaf421648018976) (w 0x97412642bd8866 0x12dc282824a901f 0xf1e1e383fc902b 0x21e2410c51706d9))))) (q (q (q (q (w 0x208e208878505ca 0x92c41dc4af0a15 0xfe417b83f69097 0x21a6154829490c7) (w 0x221616082c50da1 0xf6429a854d03e1 0x7c621b83fd07b6 0x1a1c0a782cf0a71)) (q (w 0xf6614b83171012 0x48a1edc2a70889 0x155c082805904be 0x1704344813b0b2e) (w 0xfe401f453589fe 0x33c29a8732807f 0x14d61cc85770196 0x4f407782290b85))) (q (q (w 0x4143dd40318062 0x4f42cb85570dae 0xc439986890276 0xe1c1a584ff0b82) (w 0x14e62e684f70bb2 0x14e22a6c6a30f6d 0xe642bb853507b2 0x174c0f88389072a)) (q (w 0xc5c01f82b707b6 0x17142e888430bae 0x175428b85db05ee 0x173427b85d909f6) (w 0x142a01fc86305fa 0x41412641f1895a 0x17621edc19107b3 0x13ec2ea84f7100a)))) (q (q (q (w 0x1cca256c2fd0b9a 0x2b229ac0cf0196 0x1ccc3668103015e 0x15dc29a83870552) (w 0xc5c1fe83890732 0x176c2e388430bae 0x218c27b85d907ae 0xa3c1f7825f07b6)) (q (w 0xfc256829107f2 0x13fc2e084fb0baa 0x21e2154c2fd0b9a 0xc42bb41f183e2) (w 0x175c18b83fd0732 0xddc39981f108da 0xf6c154834b0706 0xa3c14883ef04be))) (q (q (w 0x175401f83d7095a 0x13dc27d85c10bb2 0xbf443185cd09fe 0x176c17b85c707f2) (w 0xe241da86ea8063 0xe241da883c807f 0xaa619f88c883e3 0x92a054c0ab0151)) (q (w 0x1a742e942fd906e 0xc04168829d0baa 0xae42ab806705fe 0x12b618883350586) (w 0x105229ac2a30949 0x11b43688879087a 0x171c19988e70a73 0x21d414785db0992)))))) (q (q (q (q (q (w 0x173c2e684f705ee 0x132446c85d90062 0x17642e684f70bb6 0x1a260f182088d0f) (w 0x5062ab81410b85 0x175a375c25d0f65 0x10f436846cf8d9e 0x121424085d30baa)) (q (w 0x174c14f87fc8e67 0xeec13c845f086a 0xd14166846d0da2 0xf441e985d50682) (w 0xfa42cb80f70fc2 0xbdc2da85d107ae 0x17341f885cb056e 0xa7e1c583330e66))) (q (q (w 0x11a4168854b08a1 0x12542ea8341053a 0xb14442803f03e2 0xa7c20283890576) (w 0x1b042e5849f0bb6 0xccc39985cd07e2 0xc42e786870716 0x101c43685d2807f)) (q (w 0x101443c8823086a 0x1754442846d0da2 0xccc399803f09f6 0xa3c2ed82f70b8e) (w 0xfc42e586870716 0xfe01885cf0b9a 0x173a14fc4ad0715 0x175c23d80311126)))) (q (q (q (w 0x11ec14f4333807e 0x174c14e81f0853f 0xe2c15d82c50d3a 0xa7e14f840483e3) (w 0x12cc25a81e70699 0xd0641184110a02 0x3bc078809b0169 0x15dc1c986ce8137)) (q (w 0x9cc2e1809b068b 0x176c164817d02f2 0x221c40a42c98522 0x9c083834d01d2) (w 0xb2c15a8003000a 0xd1415ac291006a 0x165c20085c30282 0xbdc14883410592))) (q (q (w 0x7c414f83e90b8e 0x176c27f85c10baa 0x175c2e6833309f6 0xfc42e586c1007e) (w 0xc42e786870716 0xccc27f85c10dd6 0xb4417f40318b9a 0x5062688816807f)) (q (w 0x11bc22f41f18ba6 0xe9c1ce8294853f 0x10ac15d88548593 0xee41d882948667) (w 0xd74175868c8683 0xe760ba84f0868b 0x11b421d83bb892e 0x11b4442853e88a3))))) (q (q (q (q (w 0x93405381ec88df 0x22fc2ec44ad8492 0x784107453f8b9a 0x50627b81408a97) (w 0x211a228c4510061 0x22c2343c4a5080e 0x13dc22184f1044a 0x1b0611284f08d1b)) (q (w 0x11ec34646cf8886 0x17642e684510bae 0x11241dd44518062 0xcc07743bb88da) (w 0x13dc22881f08d1b 0xe6a0f8c5d90b9a 0x1c921cdc2910526 0x16fa228c48508f6))) (q (q (w 0x1ed43684725817a 0x14fe23d853e8e67 0x17542ec83150b99 0x110c2e941f183e2) (w 0x174c36785be862b 0x17640f884d109aa 0x20942df41f18062 0x1472367c5d909aa)) (q (w 0x17642e684f708a2 0x11bc2eb47bb8062 0x10aa237c1f10a7e 0x105c199853f86fa) (w 0x171c36787bb08de 0x11be2e781f105ee 0x174a367c4d11091 0x17642e6846f0282)))) (q (q (q (w 0x15dc1c488c08283 0x172c1a184d3076e 0x7c401881410746 0x1f2a0a0c5cd0bb2) (w 0xddc2e541f1811a 0x7c60f885d309ae 0xaec19983790611 0xde62e3869d0822)) (q (w 0xc24046887f03e1 0x16fa0f8c517058a 0x13b42e984d9044a 0x12fc17b81f106f2) (w 0x216a0f8c4bf0f56 0x171c220808d1046 0x5040f885cc811b 0xddc25941f18062))) (q (q (w 0x1eee0a585c288df 0xc642eb85570eae 0x155e1fe8311062e 0x171c20e841308dd) (w 0x165c13087ba8827 0x155c1eb83dd0a1a 0xeac2bb8413062a 0x50401884bf0712)) (q (w 0xc5626b83148827 0xc54237c22509d9 0x104c2e584db0b7e 0x173c0188141097e) (w 0x12fc3d541f183e2 0xc40a081f1062b 0x104e066889e83e3 0x17322abc1e30495))))))))) (q (q (q (q (q (q (q (q (w 0xadc00b41f183e2 0x1744227830906f2 0x127c17b85b50b8a 0x173c17c833f0282) (w 0x15da00bc1f10712 0xb241d5847110be 0x50401885cf0b8e 0x234154830885f3)) (q (w 0x172c1c482f7058a 0x173c1e18016811b 0xde42e9829d0712 0x50401881f1011a) (w 0xaa617c85cb05ee 0xee42bb81e30e49 0xdcc19f8309096e 0xe2427f88210b82))) (q (q (w 0xf5c3bb85d68613 0xa7418480170552 0xbdc04683790ba6 0x50401884bf03e2) (w 0x23742e682f90b96 0x50418a85cd03e2 0x226c25a40178062 0x107c203808d8966)) (q (w 0xfc42e5829d09ae 0x174c22884350736 0xecc25f84eb0882 0xc40a080170716) (w 0xc625d84ec802f 0x107a0a0c34306d9 0x239414a41f18812 0xbe627a868e8553)))) (q (q (q (w 0xc2614a847111d5 0xfba14fc2d7053d 0x88413743798522 0xf0e25d808c8737) (w 0x1d9a228c4e50119 0xf3c14a43218642 0x126a1e7c46d110a 0x10fc3eb45b582ea)) (q (w 0x17060f3824e8b7f 0x13c22e2c1d90955 0x11ba2e8c443045e 0x201c14a446f8886) (w 0x1c961a183708d1f 0x92a3abc6bd0a39 0x2ec39247678d9a 0xc223e5c4d30f77))) (q (q (w 0xfcc2e443098dda 0x23200bc80b002e 0x74424d47fd8a02 0x13b2404c449100b) (w 0x20242e1480b8456 0x175c29085db0a52 0xd7c27648098a4a 0x1f5c23982950456)) (q (w 0x170c2e382c10892 0x175c29085db0a52 0x9b240ac8090a4a 0x8ac27988178a06) (w 0x205422487d70922 0x176c29485c31012 0x173c29285d70a42 0x8ac40b84ec89e7))))) (q (q (q (q (w 0xd14275480983a2 0x77c3be43458a12 0x205e3f085d4902b 0x1252410c22b09e1) (w 0x1396239850909ca 0xe2c2bb87bb0bb1 0xe2428983b3076e 0x5c27983f10b96)) (q (w 0x20960be82728f77 0xb141c583fb091e 0x147c2e185d7100a 0x100c3dd85db0a46) (w 0x123e00b84f307fe 0x1732279c8090fad 0x5e4139448f891e 0x5c29385c30456))) (q (q (w 0x149c2e1848f1042 0x112427947bb802e 0xeec0f885d489e7 0x174c1c8829d0bb2) (w 0x144c21a843b088e 0x172c1f985c90a2a 0x170c29485cf07e2 0x123c3dd85d709e6)) (q (w 0x1ed42da41f1802e 0xe4627584f1098a 0x170c29485cf03e2 0x171c3dd85d709e6) (w 0x20920f8c48f002e 0x1bb2249c4050926 0x123c2e384930896 0x148c2e185210b9e)))) (q (q (q (w 0x7c42ed851f0bae 0x14544404493802e 0x200c2ea82d1091e 0x147c2eb84930fae) (w 0x17242e685230b86 0x176c29085cf07e6 0x165a247c01703e2 0x10041f486d1102e)) (q (w 0x1734249848f07ae 0x173c2eb83f30b92 0x7c42ed85210a3e 0xba402f4017802e) (w 0x123e37b84de83e3 0x124e01280a5001d 0x17ca2cbc4fb0bd9 0x634127421b8436))) (q (q (w 0x173620884668b6b 0x6822e7c1830361 0x6e429745d380ea 0x3ec07e80008bab) (w 0xf9c1f1829481f7 0xf8e198871c81fb 0x12ca2ebc4d111a9 0x9321afc35f06aa)) (q (w 0x1ec0d945db84be 0x1eee0e681b08e3b 0xd32401c41106bd 0x10ec381480986aa) (w 0x205e0ae842c8e07 0x6ca412c43f0935 0xd5443d4837839a 0x118417382dc907b)))))) (q (q (q (q (q (w 0x79c125484388ce 0x97c08181209093 0x48c04e812490bf 0xccc1628294813b) (w 0x6ba199c4111006 0x29c124486382ba 0xbbc3ce486d849a 0x1c96269872490eb)) (q (w 0x114a1e9c2d107a5 0x234c27548798312 0x21fe21a842090f7 0x3a3b0c7610865) (w 0x83a440c0a3003e 0x28c00745c58b8a 0x226e0f484b89127 0x161a44fc1670419))) (q (q (w 0x62433448a58296 0xab421948b18bfe 0x77c12785f89173 0xbbc1f748bd83b2) (w 0x67a460c50d0a16 0x62411d48c5836e 0x840118432918f 0x23360de81a09193)) (q (w 0x199a467c17d0935 0x111c24a48d382ae 0xb9442e846491ab 0x119623885090a16) (w 0x119414182c90119 0x12fc25a84b30156 0x119625f87ab06be 0xb9e23082e708cd)))) (q (q (q (w 0x19603a80650ac1 0xdc242ec8d30bd1 0x1572469c0c709b6 0x237630a88d98276) (w 0xc0a472c17509d9 0x239e3218675053a 0x187a475c0750c1d 0x2342476c56f0392)) (q (w 0x23460d881af009a 0x12a2477c24d10da 0xd8426344a98686 0xaba478c50f0a16) (w 0xa7430848f3857a 0x104421648f58c32 0x5d40b781ae91ef 0x23ee14b843291f3))) (q (q (w 0x48412580af03d9 0x1e463c884c691fb 0x23fe0ba816f0359 0xc6618c831f0c85) (w 0x161a18fc52d0c39 0x126a296c6630732 0x11b424b49018f6a 0x9e613c82fe9207)) (q (w 0x142a482c165041d 0xa742f14907897e 0xb4c167827a9213 0x243617784749217) (w 0x119a487c18d1085 0xb143c64911831a 0x244e11582728f1b 0x2456285890d0a19))))) (q (q (q (q (w 0xd3248bc25d04e1 0x56c38e491987e2 0x56c03d81ac9237 0xcd414a491d838a) (w 0x940d9491f865e 0x248e4498921803e 0xfba492c20d0412 0xd841a382eb0dda)) (q (w 0x24a60b984ec924f 0x24ae0d9804f0331 0x24b60ba816f11f2 0x9d2497c25d04d9) (w 0x143a13ac16f02da 0x125a493c50b124e 0x13fc45d49318876 0x24ce0ba849c9177))) (q (q (w 0x139249ac22b125d 0x12aa272c7a1065a 0xcdc14a49378686 0x24ee268841e9273) (w 0x24f616282bb0d39 0x147249fc4430859 0x5e40d9494188fa 0x147c3504943885a)) (q (w 0xabc002834c928b 0x252602a810c928f 0x252e30483930af5 0x25361c683930b11) (w 0x25342c9838f0cdd 0x192c1cc8584871f 0x253e10e8272929b 0xa4c19e49518386)))) (q (q (q (w 0x253432b49538522 0xf7445d438f871e 0x253602781ae87bb 0x7ba4aac1c304d9) (w 0x255e10682090146 0x70c139495982b2 0x25760ac820c92b7 0x257e01780cf01dd)) (q (w 0x17a4a6c94d0365 0x494287804705e6 0x5cc0d949618242 0x8b4137496382f2) (w 0x259e0ae840a92cb 0x92c126818b1125 0x1b2624186c892d3 0x124a20bc285082d))) (q (q (w 0xdec41e44938506 0x12e02581f086f7 0x23520f8c6cb11b9 0x3544824325864a) (w 0x5062698140907b 0x1d9243cc4fd10f1 0x1494465476589b6 0x14e614485389197)) (q (w 0x21ea3b0c4cf0ec1 0x15c16e487b89aa 0x21e216ec45f08c2 0x11f446648798906) (w 0x227623d889c919b 0xbe229cc28f0a71 0x11e43fb42f989a2 0x10441cf82ae8fef))))))) (q (q (q (q (q (q (w 0x24ac0d7439f8d3a 0x83246ec1590d3b 0x11242784905803e 0x25b625f892892d7) (w 0x232440c8810411 0x15c0c9496f8f82 0x25c6230845f00af 0x15e38880570f09)) (q (w 0x13b24b9c16d12ad 0xd0c1ea49758876 0x23ce479843292ef 0x25e632c87250c95) (w 0x203a4bdc1590411 0xdfc1de480f809a 0x25fe050824a92fb 0x125a3c3c1d10f0d))) (q (q (w 0x14083498188b2 0x26160d3826c9307 0x41a4c3c22b12a9 0x156436824d00aa) (w 0x1052436c18d11dd 0x78c124498982c2 0x1a24012820a9317 0xab4218498d83c6)) (q (w 0x1134278498f8816 0x264e22682949323 0x13c2482c0211209 0xc3a160c2c30582) (w 0xedc06c42a5854a 0x26560b281b48587 0x78412380a10415 0x265e3b686b0848f)))) (q (q (q (w 0x129a40ec29d1039 0x59c10440318062 0x266e0b088f29333 0x2572054c0a9096d) (w 0x55c2f1499d8446 0x3d42d2499f8c7e 0x1344204886681eb 0x268625f84ec90cf)) (q (w 0x13f40c4848308a9 0x18f416886589347 0x269e27e823e934b 0x3d24d4c4f90e9d) (w 0xb443ed40f581fe 0x26b612e82489357 0x19da4d7c25d0a15 0x2e42c249b189b2))) (q (q (w 0x13540ff49b3818e 0x4fc2a949b583be 0x11c02f41438286 0x6c24dbc1250242) (w 0x26e600180210332 0x26cc2bc80bb0bc9 0x4cc09b85669367 0x26f6290851c9377)) (q (w 0x1a124dfc3930f95 0xcac24d49c183be 0x2c006810c9387 0xa7403a8302938b) (w 0x31c10049c7890e 0x272e0b681b49393 0x103a4e6c1bd04d1 0x57c106440f880e))))) (q (q (q (q (w 0x2640ee820282bf 0x208622188208133 0x1b423d3c3430f4d 0x136c32a49cf8642) (w 0xb4433949d189aa 0x274e18082ff053a 0x7063cb81c10c39 0x1e5e24484830c81)) (q (w 0x275629385230d05 0x168c1f386270fbd 0x5dc04843a5874a 0x72413849d78126) (w 0x276610e89548393 0xc024edc1e3096d 0x6ca4eec29d090a 0xfcc31c49df82b6))) (q (q (w 0x278e0c2819e93c3 0x14c24f2c4830a39 0x40c36d45318426 0x27a615e829493cf) (w 0x6c24f5c0ff0c91 0x1dc39d418f831e 0x232646488f28e77 0x13ba42cc8590c91)) (q (w 0xe9407548f3876e 0x24fa4f6c10f023e 0x4d42c2493f82ba 0xb5e16b846293df) (w 0x10124f8c88f0c91 0x27c24f9c38907ae 0xd324fac65503be 0x8f21acc4b906b2)))) (q (q (q (w 0x18c2e741fb83f6 0x24ae49588628b9f 0x8fa4fbc1c31065 0x1ef411e49f98306) (w 0x18e423d865293f7 0x192c2b183f3039a 0x14aa4fec13d0272 0x1b1428e49ff8186)) (q (w 0x280e21f89029403 0x1a7423f815d0c9d 0x10ca502c46d0ca2 0x57420881b3061a) (w 0x11e431c86510c9e 0xc36329847b08ee 0xc823adc4bb0eb5 0xd1c39a85090986))) (q (q (w 0x126424b874b087e 0xc361868627140a 0x36a39ac4ff0c91 0x26e407780f1015e) (w 0x1a7449687490072 0x130c239846d052a 0x26e6313850d0a1e 0x193c0ae84110579)) (q (w 0x189c23882950f36 0x281c45b8650940f 0x12fc32b86c50986 0x17ec329850f0976) (w 0x143425f86f50a1a 0x22de30886530a4e 0x10b20fdc1fb0a39 0xd042784a0782f2)))))) (q (q (q (q (q (w 0x282611784730892 0x1eaa505c3390809 0x12fc42d84730f42 0x2402506c6570c4e) (w 0x173c0944a0f888e 0x3fc27f81fb047e 0x158c2f281c50c92 0x283432941fb8272)) (q (w 0xc340fd85230a4e 0x17ec0ef8655038a 0xfa409c85630bca 0x4f4325812f0b46) (w 0x13fc07f823d0c22 0x10120fdc5fb0c92 0x173e1db84c5123e 0x195c32983b71415))) (q (q (w 0x22da505c5230a4e 0x9440e2830d1372 0x4bc2d183e903f6 0x4d42c281390ac6) (w 0xc36308813d0c96 0x158c50589fd0a39 0x192c09a85850272 0x281432948b7827a)) (q (w 0x22dc28e850f08f6 0x7ec128830d13a2 0x18e432484ff1416 0x158c2d183f307d2) (w 0x4e4097864b0b0a 0x17942fd813d026a 0x77c4fd41fb8c22 0x12fc286430d89f2)))) (q (q (q (w 0x26e6108826e916f 0x27ee0be89031259 0x8a44fec12b0b09 0x20cc4fe4a058b46) (w 0x70c13882610b46 0x110c4d041fb83f6 0x282e243851c93fb 0x12244f04a0d89b2)) (q (w 0xb444d149e18b96 0x77404c823c9423 0x284e23488788133 0x80250ac27d10f1) (w 0x77c11d4a179366 0x286e0ea89c29433 0x27fa50ec6c90ca1 0x5543d749ff817e))) (q (q (w 0x4a250fc185030e 0x76446349ff93fe 0x2886232870f0ca2 0x13b421a8421080e) (w 0x13642438157097e 0x240c3294a238bca 0x15e2368056944b 0x11f424186530ca2)) (q (w 0x192a513c1fb0b96 0x4043244a29827a 0x28ae51486108203 0x6dc0de89310ca5) (w 0x624229819f08d2 0x288420384110ca2 0x131419044538c9e 0x18e4236853d068a))))) (q (q (q (q (w 0x11f424486530e32 0x119238cc64f0c4e 0x1d6c21649318822 0x273a3adc411096a) (w 0x143c1f58347087a 0x194c328863908da 0x189c23e84830912 0x120c38c8650939f)) (q (w 0x9b413087bc8e33 0x6dc09382010422 0x8fc510c19f034a 0x2892516c157090e) (w 0x108c0db8435086e 0x121c00980190346 0x68c0db8902944b 0x10d421b80150ca6))) (q (q (w 0x15240a78421084a 0x1ebc51282010a62 0x19445168187030a 0x121c2dc864d0c4a) (w 0x28844d3401582ae 0x28943ac414f8312 0x80c0c381850426 0x1934312823b03fa)) (q (w 0x520fec1570b72 0x53c32881fd03be 0x5624381570132 0x19541868261139d) (w 0x172c2f285fb144e 0x1e3a04cca2b03f6 0x143c32983470f9e 0x9f443c846908d6)))) (q (q (q (w 0x40400087af0a8e 0x8fc32887bd04c2 0x7740fa8a1f0eb6 0x16e4326862503b2) (w 0x54c327849f0c4e 0x26428e410182aa 0x17942fd80150c9e 0x1b1451581fb0b96)) (q (w 0x26632586570a42 0x2620a7c0130f5d 0x288a04cc5fb0e6a 0x7f62f289f50456) (w 0x193c109c4431015 0x172c51581fd097e 0x7f604c85fb03f6 0x17940fe89d10a39))) (q (q (w 0x14940fd85cb08fa 0x28ac04c84f30ca6 0x1ac00041fd8c96 0x21fc4d0430d80de) (w 0x101c32781570456 0x194432a84651262 0x7f428b84fd09f2 0x264279865308fa)) (q (w 0x7ec2e585e50bf6 0x66c4f140999456 0x7f64de86568337 0x1472212c0ab03d1) (w 0x13cc329846b8a4a 0x179426c848703fa 0x28ac32581fb0b96 0x194423688f08a63)))))))) (q (q (q (q (q (q (q (w 0x11f42418a270ca6 0x26412881fb0b96 0x192402083d48a93 0x104425c833f0f5e) (w 0x7642dc864d0c4a 0x6942f282010026 0x4e2fd81fb0b96 0x14c4327854903f9)) (q (w 0x22da0fec64b0d8a 0x24c42a4c907121a 0x28ac279809904a2 0x266298864f03fa) (w 0x172c298871908d5 0x7f4279865303f6 0x27420fec64b1456 0x1cd42f281fd0132))) (q (q (w 0x11b424c40998bf6 0x69401e814e83fb 0x7f43288189134e 0x6e432985630672) (w 0x8040db81bd0376 0x193431282690d56 0x55c24385230b72 0x11ae19c81fc807b)) (q (w 0x6f40dd86530ac6 0x1c661348531836e 0x67a3dec5230ca2 0x53a0cfc4870a62) (w 0x11540d282010082 0x11a40cf86510083 0x193431282350a1e 0x9440ab84870b72)))) (q (q (q (w 0x95c2d183e904aa 0xf60ab86ab007a 0x1020a7c5230e31 0x158c19c849908d2) (w 0x6f40dd81b90ca6 0x19440c48269036e 0x16e43268625029e 0x77c32a8a270a46)) (q (w 0x184437a803d0c9e 0x172c04c86570d8a 0x1062fd85e503f6 0x12620a7c5230eb5) (w 0x14cc19c827d1426 0x6ec2ea86530ac6 0x194413481b7037a 0x19540208153029e))) (q (q (w 0x19340ec81df03b6 0xf432785230b72 0x195c36286110dea 0x17940fd85cb0132) (w 0x231c3de40418bf6 0x195c30886f50082 0x17ec0fd85cb0132 0xaf40a980128083)) (q (w 0x189c2088471052a 0x289c11a823704aa 0x1b1437a803d0c9e 0x143c0fd85cb0cae) (w 0x168c1f4850d0986 0x94404c861104ae 0x17940ef86550082 0x14cc50a40138bf6))))) (q (q (q (q (w 0x11a400986510a5e 0x16e432681df0a1e 0x195c36286f5007a 0x9442f281fb0b96) (w 0x168c1f4825304aa 0x18442fd804104ae 0x130c4f440138132 0x129c32a414f8822)) (q (w 0x14bc29982a3029e 0x16e432686ab02a6 0x12ec328864f0c4e 0x1944287850d08e2) (w 0x4c4f283e9007a 0x95412b82530b46 0x1bd4291804104a2 0x172c2f285fb0c22))) (q (q (w 0x1b1432b809903f6 0x121c513864e8027 0x80201ec1fb0b96 0x1ed2020c23f024e) (w 0x49e23681fd10fa 0x193a020c0410349 0x19540a981570eb6 0x12d42818274833f)) (q (w 0x193c208875b0e22 0x562f28655002a 0x49e31381d1024d 0x67c02081830029) (w 0x17940ef81d90ca2 0x1060c48040802b 0x55c0ef81010ca9 0x562f280150082)))) (q (q (q (w 0x49c328818910b1 0x195400a851f0ca6 0x54200ac5e503be 0x18940cd81a5061a) (w 0x147c0cf85b90c9a 0x19542f281270ca6 0x1b1450b85e48083 0x1f6a080c2511146)) (q (w 0x192412c87af05aa 0x18941eb83e90b46 0x2012093c5b90c9a 0x130c3da8295087a) (w 0x189c287850d08e6 0x55c0aa864f024e 0x147428f86530202 0x94411a80410ca2))) (q (q (w 0x7643628657002a 0x77c32a81dd03b6 0x231413940158bca 0x1cc09440418422) (w 0x61c0c282390f5e 0x16e432686250082 0xfcc31c81f703ea 0x77c32a803d002a)) (q (w 0x7ec2e585e50bf6 0x7fa00ac0130132 0x94445185e51366 0x27c412889b913e2) (w 0x5400986c50bf6 0x564f589a88027 0x1dc428584070ee9 0x60c0c4865108da)))))) (q (q (q (q (q (w 0x114a01ec2510482 0xedc27584350842 0x168a020c9ef097e 0x94412b88b707d2) (w 0x10450f823e80e7 0x17942dc864d0c4a 0x1c3c203807313d6 0x7e4229404183b2)) (q (w 0x1cc2f2804109b2 0x18444f58073047a 0x27ac01e80148083 0x77c28e85270ca6) (w 0x10432a89d10bca 0x172c2f285fb13c2 0x1844009809903f6 0xf611688f2802b))) (q (q (w 0x11c4221840b0119 0x1e841d983ad103e 0x12fc11586fd1342 0x5400980990c4e) (w 0x27ac4d485e48083 0x26cc4dc878080e7 0x1794039825112ca 0x26612889a880e7)) (q (w 0x10432a89d100e5 0x17942fd8013002a 0x24e2009c5fb0e6a 0x253449140158662) (w 0x1060b3889f0412 0x2492039c1c713f5 0x7941a64101929a 0x1952093c4b306be)))) (q (q (q (w 0x32436d41518992 0x66e0bc89a082ab 0x268445b82c5068d 0x5640d9419f8dfa) (w 0x7760be884c83b7 0x53a0fac3370f1d 0x105c427414f88e2 0x7d60fa84a083ef)) (q (w 0x89c22083b909e1 0x7ee225829483f3 0x1f7a034c0690341 0xce4116c405100e) (w 0x168c2b1858507d2 0x189c0978139026a 0x1b6a11aca2b0c22 0x1dc10589ed014e))) (q (q (w 0x39401680df01c2 0x1740e280970126 0x38631384050fbe 0xbd441682d90111) (w 0x287402e847113ae 0x3843ef85cb00ea 0x28ac0098627080a 0x4bc2d185fb0c72)) (q (w 0x4d42c281390ac6 0xcc07840e58c22 0x100c48f80b10446 0x6f407242378c4e) (w 0x161411b80e10b96 0x4e409a85a30ac6 0x184400983f3025e 0x38611a86531456))))) (q (q (q (q (w 0xfa4072c12f0b45 0x386515861101c2 0x38440d8013043a 0x1afc39f8672846b) (w 0x19f42408644846f 0x95e10b85988473 0x96626684d30d09 0x9d600381650201)) (q (w 0x270a13ec18b07b1 0xa7434a42d5887e 0xf6626d885285b3 0x190a229c1c51235) (w 0x15b2250c48108ee 0xc6618c8561062e 0x18fa253c1730419 0x10c2297c489090e))) (q (q (w 0x1c9430945318886 0x31c10b81fe8a67 0xd7416283bc8b73 0x126a2eac4ef09da) (w 0x1896195844903a6 0x15e2326c36907ed 0x15f210dc2150436 0x26ca10ac2150f32)) (q (w 0x7140ed469586d2 0x1aae25f808c83b7 0x102c1a0847105ad 0x26840468443050a) (w 0xb5e1d883f5097e 0x19f627b84fb0cf9 0x13dc33e83db0a89 0x1bd6312866a8d7f)))) (q (q (q (w 0x19fa388c4870edd 0x15aa38cc68308da 0x186a39ac56d08da 0x11f4241861d08da) (w 0xcac0e981fc8e7f 0x1dd627d86688eb7 0x1d3423e846d0cd5 0x1d6e3ad866a8f03)) (q (w 0x1e3e22481d3092d 0x102c14284710681 0x26841d88443011a 0x1e6625f822f0f56) (w 0x1e5c23e846d0c85 0x13ec32047bd8912 0x6ec03448058c76 0x201e504878e80d3))) (q (q (w 0x202e244847d0c85 0x126a426c43f10a9 0x3340af48598896 0x230c33d415f844e) (w 0xd9444348798d02 0x228e1588386910f 0x1b4a461c62d1411 0x78c3f548c5894e)) (q (w 0x832486c0d10fd7 0x1cf611181d30e7a 0x255a48dc1870f5d 0xd8c28e492382c2) (w 0x24e63168806924b 0x255a4b2c16d092d 0x89c46249899312 0x1bfc20c48c581a2))))))) (q (q (q (q (q (q (w 0x269e0f1898d06b2 0x26e632480c70bcd 0x26f6142827f0855 0x19f432e84f50cc1) (w 0x270e08289e68cfb 0x1b324c1c0031305 0x4324e7c24b07b6 0x264a4f0c003000a)) (q (w 0xd0427884ef098a 0x278e02e811e9327 0xa541a084c509dd 0xaca191c3270646) (w 0x27140868949009a 0x29c35a42b393c2 0x1ad601a8096814f 0x255a4a4c2271325))) (q (q (w 0x264e27886fd02e6 0x82c106896d03dd 0x3c02d811f01ba 0xfb41138993105a) (w 0x7be0b880e680b7 0x16c05780c9041a 0x1d8c33f405b844e 0x1a36111868c8ec7)) (q (w 0xc52415c1531055 0x11f437a496d8756 0x16419189d68deb 0x1c924e2c6e700f2) (w 0x1bd43ee49e58712 0x192c00b866f07ee 0x24e433549e78d96 0x19bc2f489e70a4e)))) (q (q (q (w 0x27124f3c13d0d96 0x89c3a3862d02be 0x1b2c2d389e707ee 0x57e09e866f025e) (w 0xb522dcc4cd0b71 0x121c335866703a6 0xfdc28e82d588fa 0x1b2c2668523002e)) (q (w 0x57e09e815f0c96 0x271608281030dcd 0x279e316822f033d 0x143c1a383270549) (w 0xd6403e845908ba 0x92c1248103138a 0x1bdc429407d8c5a 0x1f40f181d90bd2))) (q (q (w 0x1b7c336866913ce 0x192c32c84f709f6 0x169c1fb85170466 0x4f40af812f0d96) (w 0x19ac29387dc80fb 0x57e00b86f51272 0x1e0433581f50ccd 0x1474316847d090e)) (q (w 0x136c365815f0e3e 0x4f432580170bd2 0x2740b082b282bf 0xbb4179895700b6) (w 0x252414783ed0a1e 0x67e3168227033e 0x199c28580570f21 0x121c3a687810cd6))))) (q (q (q (q (w 0x1c7c37c851d08fa 0x4f403e8017033e 0x3241ac415f82be 0x1044427419f8416) (w 0xa9609785a683eb 0x1eba0afc13d02be 0x61c0c2812900de 0x199400b823f047a)) (q (w 0x196407f862b0b76 0x57c128807d0bfe 0x4f432585e9018e 0x57e16a801680df) (w 0x275c05380790dcd 0xc8c416805b00ba 0x16e31682271292 0x57c02d871f0a39))) (q (q (w 0x4f403e806f0d96 0x1bf40ca82d680b7 0x89c333866d03ea 0x16c37c84d709a6) (w 0x1bc09e807d0c96 0x19a202dc13d054a 0x16c1fb406f8d92 0x1e6208899a80b7)) (q (w 0x16c053c4ff0cb1 0x16e09e807d0bfe 0x249a03ec3310751 0x1f9c31e415f8f9e) (w 0x201c335418587ea 0x1b2c0c2871f0a4e 0xeac2e841858c5a 0x133c26c866f0cce)))) (q (q (q (w 0x5c02d85e9030a 0x20ac0d14185827a 0xfd431e80750912 0x6140688017032b) (w 0x1cf20fac13d00b6 0x1f6068868d00fa 0x6f40dd866b0ace 0x18b400b818503ea)) (q (w 0x10b20c2c13d00b6 0x273a0fac17d02de 0x22e2159c62d138a 0xb56208816382c6) (w 0xacc16a876f0ccd 0x122409785a70dbe 0x5c1fa863d00ea 0x19a427b866d0bfe))) (q (q (w 0x16c32c818509f6 0x3c2159c13d0bd2 0xcc0be81e70236 0xd2426184b70eee) (w 0x1d2c1d48295124e 0x11b448183e303fa 0x6f40dd866b0ace 0xaca08dc62d036e)) (q (w 0x19b4334811b121a 0x17fc0c284f709f6 0x4f402d8659002e 0x8f4061891a8237) (w 0x24c40374185847e 0x94c0c3875880df 0x68405f80c304aa 0x199437b812904d2)))))) (q (q (q (q (w 0x94e2f4862b0b76 0x94c03788af0cd9 0x1d424487110cce 0x3fc27f83f50c7a) (w 0x14f2037c5e90cb2 0x54c0ab866702be 0x149c33588c30346 0x1224316806f0e3e)) (q (w 0x17a41fa863d00ea 0x199c498866c80df 0x17a438882530e9e 0x19aa0afc6c90cd2) (w 0x1c7c29383ab0776 0x944364866902be 0x18f403a848900de 0x196407f84ff07ea))) (q (q (w 0x57e3f4866680df 0x5c03780d10329 0x1be09e805b0236 0x1d409482670309) (w 0x19940dc80ff09fe 0x17a20c2c62b0b76 0xfd431e818500fa 0x159c0de866b0cb2)) (q (w 0x46c037862d0376 0x16e00b813d00b6 0x241a037c03301cd 0x120c3f8407d8f32) (w 0x9640a886568237 0x6160f188a882a3 0x19ea0cac22f12d5 0x165c2f341b98f8e)))) (q (q (q (w 0x94e26d82d88377 0x956005800d0a85 0x191a12bc2570b65 0x3c212cc5e3042e) (w 0x110c27642678162 0x193c26986768567 0x5142d042d78e8a 0x12cc21284b4828b)) (q (w 0xc8e416807885b3 0xb72193c83b0491 0x184a1f1c46d1032 0x1cbc28e44258fe2) (w 0x142e36b859c896b 0x13dc2cbc9310c3d 0x18ae50685c28b77 0x18ac332c4fb0c25))) (q (q (w 0x1872315c6190c36 0x283430c46df8fb2 0xc7430e46f58bbe 0x1ac04a827b03a6) (w 0xff4094831100c6 0xa6c15083c50796 0x16dc30b837311a6 0x7c401980c709b2)) (w 0x18542328621071a 0x184c27b861f0bbe 0xd7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(9,117660227911766),(10,1085484072456175761),(11,1425454),(24,616564264050608348550455377970),(27,954875284208885897),(30,1121530462734917785),(31,4058765631409378418702),(32,8523269561548874842287),(37,13624279181),(42,914334090999971996),(43,8966203116541158310062),(45,1008911881325453377),(50,113259361722383),(52,4058639516323945988113),(53,2620645213309323302779383785108458239225757743),(55,828746454143238289),(57,132503634911407),(60,73450914551752541345341574),(62,1121529912240865433),(70,1099011914909532372),(76,851243555451494426),(77,7969948304129068834952),(78,990895282651816076),(83,123153557487675),(84,73753441168057331587858579),(112,117660630597718),(114,117658213859393),(122,10469466139),(125,14942272563556993163270),(126,1013431425616593053),(128,7158165463547868733606),(132,12483526811),(133,1117005969500332110),(141,576525630670856239),(147,73753441132045029659304115),(160,517963990832963654),(161,83572548182045),(162,927827291655487553),(167,74055672636498179599646886),(168,136355683942519),(170,64684283546847403920375894),(175,69521499345714030058520672),(177,127008761372807),(194,8966171565502290649262),(199,1058442681200525451),(202,136905372663961),(205,136905506619569),(207,73450582433781526690152601),(220,131957099815024),(221,128655075270710),(224,8855301942176215605295),(228,106115489980561),(237,100617059180686),(238,127008761127095),(247,828754150925975700),(248,15033958544),(250,15503999161),(251,1121529363827581111),(252,1121523314298642585),(253,1085495617529675970),(254,132506923434160),(265,136905574113473),(266,1116998270905163831),(269,1116992773347090489),(278,8892344074404401528985),(282,117660227608662),(283,131957100691567),(284,1089999766509469807),(291,6936818046012461760659),(297,33249260510082084012220463),(298,126456924520550),(299,9150404801458388541468),(300,9150512902143969075257),(307,7969952807728763314312),(314,828762948562706567),(315,1085494518957662409),(316,149740858641067507412629379457710116945926),(317,2028466291749516060052333485178886),(318,846779546028187787),(323,132504104698001),(335,1085496717980852429),(337,194620672491619),(338,123155772080193),(340,75264487762129319485833410),(343,963883583378350214),(344,1035941177416278150),(345,136905574113464),(346,22199143316502619494680201824810320253914600120465),(350,127008761258150),(352,136903225057464),(353,75263934283242612441890950),(356,1121515618656944322),(362,1094503917571203207),(363,133056343752823),(364,1099011914909302966),(366,1062978719843991756),(367,128656686538890),(371,129207784546474),(380,70376462573671),(382,8633923006042299809963),(388,74962330098708305973674178),(390,14942159963120948363279),(393,35667370358692378021806087),(394,16712098008),(396,1080977169931051089),(399,594269251760900024081905549337),(400,1085484072456282306),(401,73450914551752541345341593),(402,1121528814205788361),(403,8966180594142089273514),(409,601709892007970333899510874306),(416,1121515617918664857),(418,9187577556774378152130),(419,121509458231453),(422,117661972979858),(423,1121530463808970968),(428,1094498968627724434),(431,133605831155925),(433,15704998011),(444,1008927826257715356),(445,14564352151),(453,1094498417932353582),(455,1117015867252736089),(456,9187564043776003080386),(461,136902151209143),(462,136904768684209),(463,73450914556265487358607560),(466,8302030247994227081244),(468,977399330331181209),(477,136905372819672),(481,1094498968628002933),(483,38690164563609463680532555),(484,127005875183766),(487,1085496717376848066),(489,4501487489728901668890),(492,47832514355250),(493,1058449279075721355),(494,436899197137412125),(497,132506923581646),(509,1117025764334338265),(517,15705358563),(518,544999333096251417),(519,8375353296349553287238),(521,1040432681274515591),(522,16242229475),(523,16242262243),(524,124804368777350),(525,133605831139541),(530,7084126249935340134464),(546,1094503917571088582),(552,75264598438093461523185876),(553,11745239175),(562,1121529913650462902),(565,1085496717913489553),(567,136905574113463),(583,41210611604507595967482957545220145248),(585,116009685147786),(592,131955220668523),(595,128105454166166),(596,36876591452328370083913778),(598,1089974476467519658),(602,62266764043574419060080704),(606,48384350666807),(625,127005942538390),(626,9187564039927376847042),(633,16712081601),(645,864795036599402524),(661,14351864145614343323654),(662,1116976276981891161),(663,126457662529583),(664,136904701427878),(665,7084067686645966045206),(666,876498424405501562999670620242),(667,846779546028261515),(668,8929309628392195866825),(669,130307833077937),(670,1121528814205984976),(671,1044962122311344343),(673,1035908187906162790),(674,1089951383434608754),(676,1121529913986072764),(677,842273746773524627),(678,1094477526070608022),(679,1080944184179867760),(680,702641815480746012),(683,1094478076094898330),(687,657604719695413264),(704,684627416971264024),(715,75264303281162388868317248),(730,1058448728716075162),(732,544983388030165042),(733,616565172479282289609859096640),(735,132506990731457),(736,1094477525197996179),(738,453136230334535913870138818642),(742,1094503917571096746),(743,75264672189037659263541393),(744,136904701575321),(745,495439392941662250),(746,75264635291046463315312792),(747,576523981604839483),(749,102815746990234),(786,136905372590225),(789,70730646814516507671265335),(806,15034073175),(818,105561371533376),(830,16242262139),(835,616563962999745065610640253010),(836,1094477526137757862),(837,126457662546031),(838,972878135094853777),(839,1085484072389116098),(840,136905372827856),(841,495422350444281873),(842,100065759387671),(843,9150621011627119288416),(844,783720353071489158),(845,9150593986187708997784),(846,1053944579198673062),(847,132506990485703),(848,576525630872182843),(849,100617260687510),(850,12282380438),(851,8965991418767879520390),(852,576527830633816167),(853,1121529913046384852),(854,15839617219),(855,954878033860771985),(856,1058448728514674830),(857,4058747597217511890986),(858,7674750854955567030412),(859,101167351095319),(860,8596759265629327753304),(861,1044962120432017583),(862,136354878636151),(863,599219805427435369604599210075),(864,136904768684215),(865,136351656632407),(866,136353804632183),(867,136354878374007),(868,481917598943272974),(869,15033565249),(870,8965991420966902775942),(871,4243215057748501389391),(872,132506923630800),(873,1121523864993988761),(874,136905506832562),(875,103914385440826),(876,1121530463808848073),(877,963850593868234838),(878,16174817464),(879,72542633163494654481006606),(880,80273610948698),(881,707150362641645626),(882,864771402066083904),(883,1008886590141939808),(884,837749804301860922),(885,1581243),(886,123709890822338),(887,15100231758),(888,963875885588340800),(889,819735405792378934),(890,69520318997290991126839343),(893,14315123807345938333762),(894,136905506881720),(895,103366643826827),(896,1058448728581857446),(897,1121528813870252237),(898,1062978718233223343),(899,1116998272918937664),(900,1117015865104982112),(901,1089988770453708864),(902,1085473625686343855),(903,136905506963634),(904,463901001410535438),(905,4501523518525920698394),(906,136905507012824),(907,136352327802993),(908,1117023007769755754),(909,136355549806721),(910,792729752825897095),(911,136354475802753),(912,132506654916783),(913,1117015865105063990),(914,517963990832963606),(915,136903694680241),(916,1121520015226888345),(917,1040432130981970062),(918,1089997560506671187),(920,15503745190),(921,8892389116998885998786),(922,1067432284041068560),(923,927821796849270862),(924,1117019166458519654),(925,842269899086766219),(927,1067458672252682287),(928,106114617491598),(929,106115154436238),(931,842274297670213779),(932,132505715417264),(933,132506990485680),(934,1053965469784858720),(936,4353724365610353369110),(937,4353949547791886106646),(938,4058765613814977445902),(939,9150621006130567921774),(941,8670978634769205428320),(942,4058576456033222402062),(943,12953518237),(944,69823804902845401987997718),(945,9150639005139001606187),(946,4722911482202070376473),(947,73449401725068866288173190),(948,4058747597217444741134),(949,129207784136843),(950,129207784038539),(951,4058747597217511890958),(952,132506923581610),(953,4353895502947090317359),(954,1053965466362183771),(955,134156593750236),(956,644075223075119146),(957,136355885498585),(958,531455546046693401),(959,545000429789265945),(961,11745443982),(962,1094504467595583690),(963,132504104698039),(964,1116972981198831736),(965,14764843069),(966,977391632407462054),(967,136905372827793),(969,134155184119995),(970,905332938857906342),(971,128656685785135),(973,38690090871222506590363704),(974,16175169744),(975,1103501219409182857),(976,1121520016837673154),(977,7674768884196946591880),(978,35667370430758769427669039),(979,302093037177474007727421743159),(980,833230805940977686),(981,16712106200),(982,604188189162989173466075062346),(984,12953551025),(985,1581244),(986,1085491219483205826),(987,1094477526070509718),(988,1094477526070542490),(989,1085463728873414798),(990,130305953226799),(991,133603213631638),(992,133605831188693),(993,136905573982409),(994,131949650640955),(996,1094498968359362743),(997,517963990832963609),(998,4353868498392762998809),(999,127007620407462),(1000,1099011915513651410),(1001,549504033309442113),(1002,495439944778072081),(1003,132506990739649),(1004,508960089509019662),(1005,50583642390587),(1006,576527829895405623),(1007,1013429226861772953),(1008,481935743771074589),(1009,1053922586415644778),(1010,85772108693528),(1011,576527830432210991),(1012,576527830633791591),(1013,1094477526070403222),(1014,1099011914909311159),(1015,12953297049),(1016,576525630872313947),(1017,15503999174),(1018,133606435250374),(1019,544997684231815238),(1020,4353827965996116664345),(1021,1085489020191482032),(1022,8966185097194175643860),(1023,1094477526070378631),(1024,1103448436743397464),(1025,1094503917571219669),(1026,128656685883470),(1027,1121528811386773649),(1028,119311374639250),(1029,131955220668463),(1030,73450914385104509913620614),(1031,869297543829381259),(1032,4353895520541424082966),(1033,869297544366366874),(1034,4353949547791953354777),(1035,127558852821167),(1037,12953518225),(1038,70424282919606135317782607),(1039,1099008066551611586),(1040,136904701575361),(1041,73450951463264434129584322),(1042,132506654998704),(1043,12953264273),(1044,576525630670856271),(1046,12282175623),(1047,106115422945437),(1048,106115422724249),(1049,12953452697),(1050,4464643520833666621462),(1051,1085463728604979342),(1052,4464621029227030569039),(1054,968374537145409671),(1055,616559428347311871236395253830),(1056,4722875442960026763343),(1057,1058470171071824010),(1058,549489738181656635),(1059,136904701657304),(1060,1094478076094660755),(1061,8966180594142089273498),(1062,72846304045474638944862402),(1063,136904701657271),(1064,100617193570454),(1066,70126220951341723301773506),(1067,127008761307271),(1068,132505111437488),(1069,136905507045596),(1070,8486511180284925698087),(1071,990894732896010387),(1072,36876591452328371157786706),(1073,127005405601962),(1074,8855473078960982540406),(1075,4243233079294843084879),(1076,7933054826979652026503),(1077,8375371313497647243346),(1078,8670843516337842946223),(1079,414381198463688733),(1080,544999334170386520),(1081,136905574031573),(1082,132505983910093),(1083,36574175502955781330493519),(1084,73148867577753135123136622),(1085,616564265231199967617458257975),(1086,133606502310101),(1087,8596714223584733315110),(1088,58639691477378641496760458),(1089,1121530462130938039),(1090,132506923507913),(1091,134702188167317),(1092,94018714427538),(1093,6936818042713121456274),(1094,8633918497494601515146),(1095,549489186345279538),(1096,4501487489178541875226),(1097,873796744135131270),(1098,576527830633791575),(1099,9003092100538791796940),(1100,2028466291749516060052333485285386),(1101,8966135548799832473746),(1102,62127709175825),(1103,1040432681274695830),(1104,128654538793103),(1105,569517707998579937309006938246),(1106,83569394008129),(1107,896299346894184530),(1108,1053945679448522926),(1109,1094501715594895510),(1110,576527830633791543),(1111,576527830231138359),(1112,8634085135073625366571),(1113,75264635322574957228515506),(1114,129757137608891),(1115,136905506914492),(1117,414381199000559645),(1118,62265952296756033513513011),(1119,576525631207882843),(1120,1099001468609331356),(1122,136903627563161),(1123,4501487472134567903279),(1124,8523413693231168536719),(1125,549504033309335631),(1126,508942495175229454),(1127,132505111306416),(1128,7158129430352400441490),(1129,48384350765111),(1130,1121528814205796553),(1131,106115490046105),(1132,105562780737600),(1133,990895282651824155),(1134,1053944579668443311),(1135,36876591452328370553708631),(1136,16711876821),(1137,16711950549),(1138,136905574121649),(1139,594280739692173395134704599054),(1140,869297544701911193),(1141,927847080649941007),(1142,8929021365024385925136),(1143,7158183480145401471146),(1144,136355684122812),(1145,1121530462734844057),(1146,8486466149785069477952),(1147,1094503917638443174),(1148,12416573610),(1149,127008760971335),(1150,599229476871020902566990135449),(1151,101716571013262),(1152,8892375602350840627376),(1153,132506923630768),(1154,101167351849095),(1155,136905507045564),(1156,7600878270131204579382),(1157,2028466291749516073564784185065478),(1159,8670987641421523443850),(1160,1058470170803527855),(1161,16711688368),(1162,134156526633148),(1163,12953542832),(1164,123709286932626),(1166,96218677125255),(1167,1013426478418247825),(1168,96768768532615),(1169,1089998115900424375),(1170,1053944575976980590),(1171,1062964424447901884),(1172,136905573728423),(1173,8634116660276386717862),(1174,128655344214191),(1175,106115422945456),(1177,1085497268139327673),(1178,136902151200944),(1179,36876591447815424607707186),(1181,4243246590093725286470),(1182,1094503917571219657),(1183,136904701657263),(1184,576527830432489519),(1185,1040455770481934478),(1186,4464643552723530899515),(1187,7896161342680993431751),(1189,9150422813659485626426),(1190,96768768655499),(1191,12953510064),(1192,12953510063),(1193,1080981022584717456),(1194,106115490054319),(1195,1089973376754573478),(1196,1089973376754573487),(1197,12953518255),(1198,101167352111254),(1199,972895729361297543),(1200,990895282651824272),(1201,15637799054),(1202,132506990739623),(1203,128658095595687),(1204,58639839069350577686372486),(1206,136905506873497),(1207,1099011914909589718),(1208,1062978719843827886),(1209,1089973376754573489),(1210,1121530463808970936),(1211,4501523517975896342554),(1212,8265105178570498179094),(1213,101167352135855),(1214,8265118742702674083991),(1215,846779546229465235),(1216,8892389116999019921579),(1217,10470252679),(1218,7121289990348647784615),(1219,136902151209135),(1220,1089995916877168823),(1221,1094478076094898346),(1222,1094477526137757831),(1223,8634121186418619629703),(1224,136903694819512),(1225,1121515066954809527),(1226,824254950485901447),(1227,8670987630975357599883),(1228,1040432681274720431),(1229,8523413693231168675974),(1230,100617059246230),(1231,8486430115490425069607),(1232,136905507012792),(1233,486447588594638895),(1234,1008919573410086987),(1235,73450139594831816683872402),(1236,517946946456313882),(1237,481935743771074619),(1238,106115422896298),(1239,134156257861819),(1240,1089997561647743031),(1241,117659959230487),(1242,517946396499173398),(1243,8117486230120816607376),(1244,117659958722583),(1245,15033565209),(1246,15571148995),(1247,544998782938046489),(1248,9150674997644418801715),(1249,7896048723000072126550),(1251,463918595677175855),(1252,531472588544073766),(1253,97318524502158),(1254,4722875425365692973103),(1255,601709890642780653209114591366),(1256,133055269232695),(1257,579425455678879381446652977166),(1258,136355549028417),(1259,114358941237388),(1260,106115490046127),(1261,1099011913835569335),(1262,463918595744325646),(1263,96768768458887),(1264,12483518599),(1265,8117490716677812420753),(1266,977344347165614102),(1273,123709017530457),(1275,12953444505),(1276,770182610516664346),(1278,136905507004600),(1279,117570471175457089848983562),(1280,9150548930944343949422),(1281,132506923622576),(1282,963876435545784406),(1283,127008761061542),(1284,1121528814272790681),(1285,576527830432407599),(1287,75264524615080672010715312),(1288,3984978655114472939567),(1292,4501523500931586908202),(1293,1085495067438227601),(1300,123159664312385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5c14dc1310b39 0x1f61b4807d0543 0xc7622e8457064d 0x4a41888063061d) (w 0xa5c1e283cb07fa 0xc74063837311a6 0xe34098859d04be 0x187c035807d0c42)) (q (w 0x184c27f84f70bea 0x186426c86150c9a 0x1f62035c6f50bbe 0x1bea03ec317078e) (w 0xb3c16983cd13fe 0xe541cb831d8fb2 0x18841f1861d00fa 0x182c2db861708ca))) (q (q (w 0x13dc30f860f0bbe 0x97c42543278c26 0x4a409880f30b3a 0xf161e382fe86e7) (w 0xf1e243887f0da1 0x18741e383110789 0x55c26c848700fa 0x2fc061827880fb)) (q (w 0x11b41e383730622 0x16dc30b831d0c3a 0x55c26c84870c16 0x13dc30f84ff0bea) (w 0x1f41ca8397080e 0xc9c203896d0c42 0x23ac30984f70c3e 0x1ac30883f50c1e)))) (q (q (q (w 0x1bd42ef86190c2a 0x16c2ef85c30c56 0x1f640381f080d7 0x149430e871f0c1a) (w 0x1ae02d806b0c2a 0x183414f83410775 0x12fc1a786de817f 0xfdc1d58847082e)) (q (w 0x186c035861505a2 0x16c2e188eb0c1e 0x186a061c05b0c26 0x1c1c30985c30236) (w 0x1092061c05b0186 0x120c06183f50de2 0x30e02d85c30c36 0x177c25a84d50b2d))) (q (q (w 0x16c061806b0b76 0x184a08dc05b0c26 0x1c1c25a427989ee 0x12e440682e6853f) (w 0x1fcc1538381052a 0xfdc2fa841b05aa 0x184c208860d09fe 0xa7e14f82790c3e)) (q (w 0xa7a16ac15311f5 0x30c035805b0236 0x273c08186e48237 0x167436b83db10ae) (w 0x187c2fa84110262 0x184c30684f709fe 0x187431281f0853f 0x18442e187dd08fa))))) (q (q (q (q (w 0x46c14f85df07ea 0x16c30a806b0186 0x177c0638532853f 0x184414f8621071a) (w 0x16c30a811b07ea 0x12f414b87f2863b 0xe3418e861f0822 0xfd4308829f0c42)) (q (w 0x177c30a80c30236 0x1872035c06b00b6 0x1ac38f852500fa 0x1ae02d860d0c2a) (w 0x1fa203ec3ab0df9 0x24a410440c3890e 0x22fc309411b844e 0x16c2e1848709a2))) (q (q (w 0xa7e02d861f0c32 0x184218eca0b0b85 0x16c113864d00fa 0x1fac2fa407d80d6) (w 0x30c30c432789fe 0x34430983270b86 0x1f4310864d0c22 0x1f602d806b053e)) (q (w 0x170c24388bf0c3d 0xfd430884d70c26 0x135c18e40c38c32 0x1f41fa86190c22) (w 0xa844d3429f80b6 0x184c27f85f50e8e 0x30c14f82230543 0x1ac30a807d07ea)))) (q (q (q (w 0xec4046407d80b6 0x1b4a061c6fd097e 0xfdc14fc2270892 0x16c30a85250c3a) (w 0xc76035807d0e3e 0x131450483210f39 0x102449b411b8236 0x184428985110c32)) (q (w 0x46c0ec8613053e 0x1854292861d063a 0x1834035807d0e3e 0x12fc093432780b6) (w 0x102c193861f0dfa 0x46c14f82270c36 0x1854292861d063a 0x1834035807d0e3e))) (q (q (w 0xd1c131412780b6 0xc9442d890703c6 0x49c05f846d082a 0x149430e831d0236) (w 0x183430a807d0e3e 0x22ca03ec06b00b6 0x2fe25584bb03b2 0x46e21988a70419)) (q (w 0x1f411389fd03ed 0x2fc252412780d6 0x13dc1a1884f080e 0x1844113861f0e16) (w 0x30a05fc613118a 0x231411380bf0822 0x1f4035805b024e 0x344271807c817f)))))) (q (q (q (q (q (w 0x1ac1fb822300d6 0x184c26687f08187 0x120c06183f50c22 0x188438f85c30c36) (w 0x266a093c05b017e 0x10c0d241f78826 0x3ec000830d07aa 0x76425582a30a8e)) (q (w 0x6405b80c10416 0x46c0a0872502a6 0x6627b8343083a 0xb6c372874712e1) (w 0x16dc00c873f08be 0x184422785c30c16 0x66209861307ea 0xd0c39286b70955))) (q (q (w 0x133400c840709ee 0x18841fa8611071a 0x30c11186130c3e 0x2fc035807d024e) (w 0x187200cc05b0c2a 0x67c0f180571282 0x10441fa85c30542 0xfd430884cd0446)) (q (w 0x188409380c30032 0x1ac03e80bf0e3e 0x17aa00cc05b0c2a 0x17c2021c4d509a2) (w 0x19fa021c0431362 0x227202bc67b09e6 0x4c42d2405b85a2 0x1f6363851c80d7)))) (q (q (q (w 0x1804302879b0c11 0x30e11486dc817f 0x3ee33184cf0bcd 0x155208dc0f30251) (w 0x198a093c1310276 0x196a0a0c67f09f6 0x19ea0cfc67309f6 0x8320d2c6050312)) (q (w 0x1582105c27302da 0x6214fc643037e 0x1d7c09342a1904e 0x159a150c0190542) (w 0xa8e2d38827025a 0x8a400c875f0542 0x4b42d340198032 0xb6e26686468543))) (q (q (w 0x41a150c2a10acd 0xa8a186c24b0dfe 0x87c36e42a38ebe 0x163c0a5861c863b) (w 0x13dc27f8606864b 0x4f409b857c864f 0x17f427c866086e7 0x13fc2bd4395864e)) (q (w 0x133c34143978b0e 0x13dc2c843bb8bde 0x13fc2ee43c58b0e 0x14fc42343c78bce) (w 0x188425f846e8797 0x135c3858619099a 0x109600c8372879b 0x15ca22bc2610f65))))) (q (q (q (q (w 0x115c22ec1370262 0x120e23685be88df 0xfe40ce801908b9 0x12f610e826e896b) (w 0x138e2c183990c8d 0x12f21e9c4fb07a5 0x641b984b504c2 0x155225ac3f9033a)) (q (w 0x50e0a185730292 0x244a0a4c09f0165 0x4dc2a944f9839e 0x87436e45338276) (w 0xb6e16d86388a7f 0x165e33184cd0c91 0x16ee2d984cd0b45 0x182e2c1813f0b41))) (q (q (w 0x189632984cd0d05 0x18ae2c7813f0b5d 0x1bf41af844d0779 0x11b44b8464d9342) (w 0x180426586088d6f 0x34c06a84188dbb 0x132426586768dbf 0x1bde26886848deb)) (q (w 0x19e237cc8710b55 0x1a0a37ac6f50dee 0x1d5237bc6810992 0x13fc31d46fb80ea) (w 0x1f14302470b8bf2 0x1cf607b85fc8e5f 0x119a39fc161140d 0x135c2d1405580aa)))) (q (q (q (w 0x132c33f47458b56 0x7060ce81c08e8f 0xf2a34ac1f30d29 0x28c4bf43cb8886) (w 0x1d5626d89c88e9f 0x94a1b4c3690799 0x13dc3d34253890a 0x2a60f380a8879b)) (q (w 0x283a3acc4fd118d 0x8944c947818522 0xc9e35f83268f23 0x1382034c48900d1) (w 0x12240d046bf8a42 0x1e9e26188968f33 0x1e021e6c4db0799 0x13342b847818512))) (q (q (w 0x73c4a747af8ac6 0x156c27f85648f8b 0x1f6614184b28f8f 0x15523f5c97304e5) (w 0x4ac2d748078266 0x1f9409588069033 0x201e14e865a8fcb 0x190a380c1590e01)) (q (w 0x20ae3458675090a 0x20ee0b387310081 0x212e33384850c79 0xa821c6c38d10e1) (w 0x20642c74127824e 0x213e35486668543 0x16c2429c1bf0d25 0x10242bc5910256))))))) (q (q (q (q (q (q (w 0x9ca020c21d0386 0x120431f4897843e 0x180427f865a914f 0x17fc27e86689167) (w 0x3e607c83d289fb 0x63a25ec25d0979 0x213c335418f80ee 0x230e392861e9173)) (q (w 0x152e0f086a30a95 0x1340ac88ff0d11 0x1a8e0f1818b049e 0x2332332c6650c35) (w 0x13dc31d48c58306 0x3440aa48c78c8a 0x1ba427f86e082ab 0x23ee05780e68dd3))) (q (q (w 0x160247fc4ff0c25 0xd2425b415582aa 0x23fe47f85f48693 0x183a14dc13d0535) (w 0x4f430c4907827a 0x184c448860e921b 0x4f4372491b8c36 0x24c609e88fe9253)) (q (w 0x24e630484ff0cc5 0x25062a1847f0fc5 0xaee15d82bf01d9 0x19ca15fc8f50c1d) (w 0xdc16548a7914e 0x121432048f58896 0x154a453c8a708fe 0x18420a6c14d0296)))) (q (q (q (w 0x20042864949827a 0x25ae09a85829003 0x207a4b6c1750365 0xd2240fc28f08e2) (w 0xd2c25c43498986 0x26d24c9c1e512ff 0x102449d499b8422 0x26c60c58782934f)) (q (w 0x226a4e2c6330529 0x27261428283001a 0xb724f3c25104d1 0x133c2f649e988da) (w 0x27b610a85de93d7 0x27be250847b0cf5 0x177a3ccc1890f31 0x1dbe47586190ede))) (q (q (w 0x27c609c812f0aa9 0x18fa4fac4cf1051 0x21124fdc6470996 0x22b433749fd867e) (w 0x26943ed48ad8bd2 0x26ec2c449ff8cd2 0x241c31e45338a66 0x26ee09e861a920f)) (q (w 0x4f43094a098cd2 0x283609a85889417 0x27fc32c4a0f8c2a 0x285609785a49427) (w 0x285e2ce812b0af9 0x15ca50ec12f0b59 0x22943094a1f826a 0x27ae4f5867e914b))))) (q (q (q (q (w 0x184c2b2818900d1 0x16240a3856680d3 0x120430d4147829a 0x764447414d8c1e) (w 0x28860c485d2911f 0x1962353c07b0d4d 0xbac3fd4a239416 0x183c24286188ff7)) (q (w 0x21d61758874944b 0x228e00280a31145 0x289e09d82870ac9 0x1862515c4490d81) (w 0x1902516c6210996 0x160a250c4a113de 0x5a320c63d026e 0x199c25a895192a2))) (q (q (w 0x19ec07c85ae93df 0x8ac393891281f3 0x28be09b85868e4f 0x19d250fc12f143d) (w 0x70c48944cb8996 0xb441eb87da9463 0x163a519c63d0cd2 0x249251ac8cb026e)) (q (w 0x1d1c33949258466 0x183c09c85608e8f 0x198c2918612946f 0x1c5c4ea861c9473) (w 0x169c4d2886e8e2f 0xa9430a486f8cd2 0xd8c42242a58536 0x120433449a58466)))) (q (q (q (w 0x3444ce49d58c7a 0x28ee1f88019133b 0x23a265c4cb0d05 0x24a402c8077038a) (w 0xcfc1c380cb019e 0x6415282a7134a 0x7c44ff8373006a 0x32c0744a3d87e2)) (q (w 0x3443464a3f815e 0x269419f8a3f1136 0xd1c01a8a3d0816 0x8cc1eb89ff06e6) (w 0x288c1f882a503e2 0x11b43a5468d87e2 0x28f6425815e8e97 0x1044177841b07dd))) (q (q (w 0x27f43e84a419046 0x13fc1eb88230a02 0x1c7c3378a3d1487 0x28f634684ff07e2) (w 0x28f4522c3f10cb1 0xde61478378947b 0x1d2a523c4ff1089 0x1dc4944a49839a)) (q (w 0x13fc516851c9497 0x293628082d8945b 0x293e41184111476 0x293c415813d1459) (w 0x282c1b980191492 0xfb41f58295147a 0xfc438f81f1054a 0x1872346c2330d1a)))))) (q (q (q (q (q (w 0x1a32516c5250a52 0x26ac085468d862a 0x191c28f86429357 0x19fc28f867a947b) (w 0x198c28f865e9493 0x18f42908646949f 0x157e096855e94a3 0x6243b185210cd1)) (q (w 0x19620c4c233002e 0x232a529c6630a42 0x3ee32c865f01f6 0x232e28f831b0ae1) (w 0x28c1c384290d39 0xfbc3e0834903d2 0x10a61f881cb0ff6 0x1ac3e0c45d13fd))) (q (q (w 0xf5c21480191426 0x12e2214c23307e2 0x10a4205889b1146 0x10a61f883790466) (w 0xfbc3fd81d5024d 0xfc4346842906ae 0xd2445181e88853 0x290443a83ef06ae)) (q (w 0xfc41bc82330852 0x49e41381268853 0x1ac32c47c18f82 0x1a823e0c7c100d7) (w 0x290441587fb8e36 0x1f0452086c707e2 0xfc403583f107ae 0x10a634684291147)))) (q (q (q (w 0x984509c1cb04e1 0x12da52ac68d0852 0x35c05185bf0a02 0xa9c1c38431004a) (w 0x10f61f88019087a 0x1404051869f070d 0x102c259889b0972 0x29544fe8347087a)) (q (w 0xd8c214868d07ae 0x289c32c443d8466 0x10a413083f1087a 0x724299443d8d1a) (w 0x128438d89248b7f 0x1a7c4d589ea8d3f 0x1a7c07d863a8d3f 0x8cc1eb8363087a))) (q (q (w 0x7443a540fb87e2 0x1a7e4fb85be887b 0x1fea492c26107e2 0x104452647fb9016) (w 0x5c3fd86c71046 0x10f41f88233124a 0x98434f443d868e 0x1a7c00c8a2e8d3f)) (q (w 0x10a407d843d0cb2 0x196207dc3f10d1a 0x4ac2c4442988ba 0x1a7e22e85a78b4e) (w 0x1fee1f880fb133a 0x5c00c84b50b4d 0x169e1f880fb0ff6 0x27fa3c3c2610f0d))))) (q (q (q (q (w 0x1e1c07d47fb896a 0x16fa3c3c68d0b4e 0xfc407d892591ae 0x26ae34685a704c2) (w 0xf5c4d587fb002d 0x24923fdc3f101f6 0x1aa44f7492584c2 0x12d4337866b1486)) (q (w 0x13fc3fd8925002e 0x1c6c34680fb0b4e 0x2102354c3f10f0e 0x18ec32c865f0a5a) (w 0x235c3c3871b0d52 0xfc407d85a704c2 0x3ee18a868d07ae 0x183a1d0c3a10dd9))) (q (q (w 0x24f44274145828a 0x42c42083ba8a5b 0x3ec1ff82a48217 0x221449e88b88777) (w 0x13fc38f866f13fe 0xd1c1ff83d706e6 0x3ec1dd83ed0752 0xeee07d83ff1446)) (q (w 0x3ec1eb83a110dd 0x169c1f48a328b4f 0x1a3643a83ce8b4f 0x19bc27f8a4102bd) (w 0x1a34335847b0e36 0x3ec2d383f10c7a 0x57c296834682bf 0x19bc346871b0cd6)))) (q (q (q (w 0x13fc07d85a707e2 0xeec1eb87c082bf 0x14ca296c15f07f2 0x57c1fc8261050e) (w 0xfb41d483bb0a5a 0x19022d3c0fb0a5a 0x1c6c27f810b146a 0x16fc00b410b87f2)) (q (w 0xea42d3810b096a 0xf5c29683ed04c2 0xfe41dd80fb0712 0x2674451410b82be) (w 0xfbc1e088750032 0xeec07d835d06f2 0x5a296c15f07f2 0x14b421e84b5124a))) (q (q (w 0xeec0af83f90216 0x42c1d0806a8217 0x4dc32c406b81f6 0x1ac1f683a90b0e) (w 0x1ae08580fb0742 0x2692085c3a310dd 0x14f420584b3067e 0xbbc17584bf07ae)) (q (w 0x1ac1d1835d07de 0xc5c192415f81f6 0x57c51683fd028a 0x1ac08583ab0712) (w 0x18aa0a2c3d701f6 0x57e30583fd062e 0x57c29280f90c85 0x57e109840a81f3)))))))) (q (q (q (q (q (q (q (w 0x42c0a284f301f1 0x1ac1d5838907ae 0x4fc2d240f981f6 0x3e432c83ab0b0e) (w 0xd1c07d806b0746 0x3e607d806b074e 0x13fc23180ff13f1 0xbbc172842904a2)) (q (w 0xe8c1ae83ef1182 0x3ec03583ab097e 0x1ac1d3834701f2 0xf4c318406b81f6) (w 0x12cc07f850108be 0xa0c14086290c46 0x1ae1eb806b050a 0x285a07cc8290c35))) (q (q (w 0x7040d040fb943e 0xf5c3f0410b80ca 0x166c30185f90bfa 0x4ac2c1413f80d6) (w 0x177a109c5a1028b 0xc5e47586190ed2 0x1c72192c27d0ecd 0x40c00743a182d2)) (q (w 0x22321d4c105074f 0x3543db43bb8d9a 0x14c1d3416b82d6 0x17fa1e9c98b0aae) (w 0x10621f6c5f5027a 0xe0c3db43fd8206 0x14c2214c9db02c2 0x5a4219443d82ba)))) (q (q (q (w 0xe9c1924169855a 0x52c2c1432584fa 0xff21d3c63d0c1e 0xd844ed43fd820a) (w 0xd843d5435786ae 0x14b609b857a86c3 0x169e03583f107d9 0x17fc2dfc1310b35)) (q (w 0x14b2305c06b07e2 0x4ec2ad81c90032 0x17fc2d3860b04c2 0xd1a305c06b07e2) (w 0x1fc430d462b8f86 0x1a364a686cc8c83 0x19ea354c3f10549 0x19ba38ec65f1052))) (q (q (w 0x4f42f44767827a 0x97c22983248ed3 0x6409e8a0c8f0f 0x182c1f481f10f0e) (w 0x53432047878d52 0x23620a6c7070e3e 0x10940c688ef038a 0x1e1c3098615029a)) (q (w 0x182c354825f07d2 0x163427d8586829b 0x97444589ac884b 0x182c375814c8c83) (w 0x6340e188ee829b 0xbbc22f478784ba 0x1f0620d83ef05ca 0x159a3f8c1750335))))) (q (q (q (q (w 0x1964334866b00b6 0xd861ae83608acf 0x1fee22489331341 0xe9c04b81430acd) (w 0x110c4d0817502f6 0x1eac1bb84b30816 0x141c17582f10ff6 0x12fc1b088c107de)) (q (w 0xeac3d5414387e2 0x50e0a684bf0286 0x90c3d583770da9 0xfbc28382e508c6) (w 0x21cc1f884bf1182 0x53425f860b0286 0xbbc16487aa8287 0x12fc3058143135e))) (q (q (w 0x53425f862b029a 0x2fe36e80be8287 0x1ac09f83e907d9 0x155c444898a827f) (w 0x5364c987ed0a0a 0x14e2ab80531315 0x1edc1c286df0fe5 0x10a2164c1670d46)) (q (w 0xbae0f186ff0a0a 0xeec45580d3020d 0x5ae0b582c905d6 0x4fc0b5840b0299) (w 0x20f40cb414d8286 0x97c1e9898b00a6 0x50c09f81e3029a 0x64436f87be80a7)))) (q (q (q (w 0xfbc17782e508c6 0xfc40a183570f82 0xf4c06a87fe827f 0x14c2d3813f04be) (w 0x267429640538286 0xfc42ff84b5002e 0x14a09fc06b0286 0x14e0a1813f097a)) (q (w 0x18c209fc52113e9 0xfc4316813f08be 0x1bcc28084bf0c6e 0x188c2fb87c90966) (w 0x2c00682810c52 0x14c14280070506 0x1354342405380d6 0x23e4106406b899e))) (q (q (w 0x5e44a6414382b2 0x6d20a6c1590d82 0x784103800f003e 0xb2600f899482d7) (w 0xb9629284f30d01 0xbae3c084470739 0x238414a42ef8766 0xbc6348863508e6)) (q (w 0xbc43d084730d21 0x1ed2177c63505de 0x5a178c63511c6 0x6c400b435792da) (w 0xbbe17882ee86c3 0xa54178c2850fb1 0xe9e42d84bf08e6 0x80a1ddc2850f69)))))) (q (q (q (q (q (w 0xecc1d343ef82ae 0x12fc36c83a68853 0x13043d544298852 0x10a61778429075a) (w 0xbaa231c29d06e9 0xbc41f286ed0f42 0xf642f142eb897e 0xbac21444cf8c72)) (q (w 0x5cc0d742eb85de 0xb444e9865085df 0x14b628a81a08a0f 0x1522abc25d0959) (w 0x17440214055831a 0x1ac4e883ab03e6 0x159c09a85908acf 0x10c410806a8b4f))) (q (q (w 0x10e0f985a70c3e 0x10c1d181370cd9 0x159c2c889d100d6 0x1ae19687028087) (w 0x17420f9c3f105ad 0xe8e09a8591076e 0x16443e281330add 0x17c41d1861f0e52)) (q (w 0x9a20f9c1f30086 0xfc40a843a38422 0x24bc4ac41f383e6 0x10c2f884b5002e) (w 0x5c0e181f30cda 0x8840f9866d096a 0x159e30f80430be2 0x18d42b380410de9)))) (q (q (q (w 0x17c430f84b5002e 0x1060f9866d0086 0xd3a021c0190b21 0x4f40204567898a) (w 0x1474020c1f30cda 0x169e3f3864483e7 0x169a305c0750251 0x4e430f45a78082)) (q (w 0x1a8e06381288c57 0x1012021c14b0085 0x11f43e946d58fbe 0x1c0e23e88528db3) (w 0xb9629082e50d09 0x7140e1862b0add 0x18ae1ca867d0e02 0x1c0631584b50bb1))) (q (q (w 0x2c442f882d064d 0x97c1f486d5123e 0x4e42d885910ade 0x1bac30f812f026a) (w 0x19f423887010cda 0xc9e31a83950cc2 0x1052021c0430cd9 0x19f416e885703f2)) (q (w 0x143c1f283e90dda 0x18d419383f311e2 0x4bc2d8839504be 0xc0a021c62b0086) (w 0x62c0a1432780ce 0x784050824e8287 0x1c0614b83748cc3 0x18523c0c8710c31))))) (q (q (q (q (w 0x1c4c30f44b5896a 0xb741f2850e8e27 0x9f402a47bf87e6 0x273a02ac3f3121e) (w 0xb541ba47c18752 0x10c43b742d58406 0xb0419083bd06fa 0x131400b801909e2)) (q (w 0x6dc0b681c702ea 0x14542248497068a 0x1854516860d0e3e 0x83400c897c8643) (w 0x5b40e384c50582 0x125c1a282251456 0x183438f84490642 0x28b43488615145a))) (q (q (w 0x51a190c71f0c2a 0x1e3c24b81c70032 0x14a4293866b0892 0x126a0a3c71f0642) (w 0x652190c44911ca 0x283431683458682 0x1854293866b08e6 0xdca1bac71f028e)) (q (w 0x14a4239860d068a 0x1c7c0a38375145a 0xd162248390828f 0xd161a283ff09c9) (w 0x4cc202891f0ab9 0x4ac2ce83e90c1a 0xdd60a387ab098a 0x268c4d0892d0b85)))) (q (q (q (w 0x102c30d844305a2 0x11a423886d704be 0x216c25f88b7011a 0x4ac2ce88c30c26) (w 0xe241ff87a1075a 0x184430680bb06ea 0xfcc307861307e2 0xb8c2024375828e)) (q (w 0x102430d847108be 0x105437682951276 0x12fc21a844d0c3e 0x13c430c82bf11c2) (w 0xedc11785d10f56 0x183428a83750afa 0xdd60a383f307e2 0xa3c149832d0d1d))) (q (q (w 0x13960fd87328723 0x139443e88df0c3d 0x11b41c882dd080e 0x184430685130a22) (w 0x51c1f9861307e2 0x1862294c3750e2e 0x144c288885510c2 0x18441a183f30c1a)) (q (w 0x170e0a3861307e2 0x10fc30c82bf134d 0x187c20b85c3086a 0xfcc28a82910986) (w 0xdd438b814707e2 0x170e25d85290c36 0xb2c2ae8297064d 0x112c480817703a6))))))) (q (q (q (q (q (q (w 0x14a430d82d10a2a 0xfcc30786130976 0xdd438b85c30f6a 0x1ed434781470c1a) (w 0x1c5c30681470b86 0x3dc285432786ea 0x1eb430f450b81fe 0x142c1ea833f0686)) (q (w 0x1434234861b05a2 0x144419385090eee 0x184c1f886110a2a 0x1c5c0a383f30c1e) (w 0x26c07d432786ea 0x112c24d817702ea 0xfa41f086ed0802 0x1c5c0a3860d064e))) (q (q (w 0x4cc2be432786ea 0x11cc0e987df0aba 0x1c5c30684950936 0x51c193840306ea) (w 0x1b3c1af861e8a53 0x186434781fd0816 0x14a421f844b02f2 0x1c5c19383890806)) (q (w 0xfc4308860d06ea 0x51c1f9860f0c26 0x144c28884a4864f 0x26f4204825486bf) (w 0x18a4318834306be 0x10a41a280070c4e 0x19e21bac3f10892 0xd7c1488409109a)))) (q (q (q (w 0x127c1a18417098e 0x10a632b86370976 0x74c252c1390ae1 0x130c14a844b1202) (w 0x1c6433184290d0a 0x11cc23683750c6e 0x149c29183f307e2 0x10a628684bb0a1e)) (q (w 0x102433a844310a9 0x19ec20b828f06be 0x1a041a1863308ea 0x1444343435f8ca6) (w 0x118c33a45298a26 0x1b042f780c70a52 0x11c43d089c5089a 0x1314340834306be))) (q (q (w 0x18cc3218653116e 0x12ec21487170cbe 0xfc4289850f0a1a 0xfa4193852707e6) (w 0x1f2c2c7435f828e 0x17bc3c88389076e 0x12ec25f8681079a 0x163a214c65f0c0a)) (q (w 0x1eac1db844d826a 0xc9c29387170852 0x10a60a383f101c2 0xc8619084030f55) (w 0xb6406389c10405 0x54c0ac89670be6 0x268c00b81c70d3a 0xc8438c864705a2))))) (q (q (q (q (w 0x118e23483f30a26 0x14a630485f70689 0x118c31483451471 0x149c3bb85090a52) (w 0x148c21483f101c2 0xd12231c147064e 0x100c1ce45298c52 0xe762248495092e)) (q (w 0xce425245c38a06 0x129629181790932 0x1a144ab83cd0be5 0x1ed40b681750986) (w 0x18242528495092e 0x140c2e186370cc6 0x38421484630976 0x148c1f8835f04be))) (q (q (w 0xd7e0a383e9064e 0x148c214c12f0b65 0xb44288897688c7 0x118c2818320894b) (w 0xc860a3832706be 0xc9c1af839d08c5 0x1f8a190c321028e 0x188c3df825510ce)) (q (w 0x1c005800d0c4e 0x12543768415086a 0x143c20088d50a7a 0x95624f83f307e2) (w 0x111c37688670c61 0xffc28084eb086a 0x3dc252452388da 0x143425d8374894b)))) (q (q (q (w 0x118c175825508da 0x19cc25285aa86eb 0xffc2808523069e 0xbac12a846d06ea) (w 0x189c1a2425588c6 0x188c1a242eb87e2 0x954294434f87e6 0x118c19082eb069e)) (q (w 0x51e1af8327028e 0x51c12ac12f0b5d 0x51e193852706be 0x27b2175c43b1379) (w 0x1ab4318421b8436 0xc9e3da853c8643 0x10ec1afc9bd10a9 0x10ee18882fe86eb))) (q (q (w 0x1472193c567064d 0x11fc3344463828e 0x11b4356892688ff 0x117c17182dc894b) (w 0x11b44e686428a47 0x76412486ff032e 0x18e42e7825907b2 0x97c287850d07e2)) (q (w 0x51c2f1862307d2 0x99451b89070b92 0x4bc2d081350b06 0x14a64b5860e8a4f) (w 0x13bc441853d844e 0xb6c02085e30982 0x247c28e84d309b6 0x18e4311880b0806)))))) (q (q (q (q (q (w 0xaba260c3f307e2 0x20ac2e484310742 0x4bc2d045679016 0x14342e1c60f04be) (w 0x13dc32284c30f26 0x5d42b3851d0e16 0x18ec200817d02de 0xfc416d89530522)) (q (w 0x25aa2b3c3f3147a 0x9cc0c0860f0066 0x143412885268ce7 0x13dc32284c30d12) (w 0x183c00b84c10e16 0x100433981cf038a 0xfcc51e89530c76 0x99c2d044c18ace))) (q (q (w 0x149e09a812f0b06 0x5b4139860f02e2 0x159c1f984030982 0x9cc293860e8983) (w 0x159c260817f02f2 0x1d52260c3f30806 0x149e0b385e304b2 0x159e42a82b90855)) (q (w 0xbb417187850611 0x57448f87cf067a 0x128441585c90982 0x19ce1f986231016) (w 0x191233ac70b0a39 0x201428e4685917e 0x18ec34284110d0f 0xfc416d8673147a)))) (q (q (q (w 0x9cc51b468587e6 0x13040bc81f5123e 0x188c1f886850ace 0x9bc51b468587e6) (w 0x12ec28184df0422 0x1914260891f011a 0x147440284f70a46 0xfc416d863b0c46)) (q (w 0x18fc21b8673147a 0xfcc32386430d0a 0x1306260891e89bf 0x14743858787146d) (w 0x28f41f882db0c46 0x137c20583f30ce6 0x26b430746918d0a 0x78c38181830272))) (q (q (w 0x1fa40d1870b133e 0x1a4400b829f00ca 0x18fc3398a3d0ac2 0x10541f986470c86) (w 0x188c260868509be 0xb6c28e429f87e6 0x149a260c3f307e2 0x3241e444df82a6)) (q (w 0x59c3aa85e28193 0xf843fe452782a6 0x10441f883f31046 0x12e412187be8ce7) (w 0x1fcc4a3847105ce 0x101449e83331006 0x13dc32284110ce6 0xfc4260870b100a))))) (q (q (q (q (w 0xa7c51e863b0c46 0x512173c3f30c7e 0xfa437685a1056a 0xfcc1f8862307fe) (w 0x130612e85c28667 0x1a1620283891001 0x4ac0be809b0b05 0xf8419985a102fe)) (q (w 0x130434283ff07d2 0x147438584f70c8a 0x18ec32182e7083a 0x28f41f882db0c8e) (w 0x183a173c29f07e6 0x1f742f1425984b2 0xfa42d0433393b6 0x4b42d0441d825a))) (q (q (w 0xb9c20e85608983 0xb6c33a441d87e6 0x19d61f983f1147a 0x97c28784710d0d) (w 0x188c3ef83f105b6 0x1582342c40507e6 0x19d434285a1025a 0xa7c51e8583083a)) (q (w 0x158409983f305ce 0x265a173c3f305ce 0xfcc208884302ba 0x71451b441d831a) (w 0x19d60c681af11d2 0x19d42d080f70251 0x171233ac0630c76 0x23242038675016e)))) (q (q (q (w 0xd0c0c6872b02ce 0x22f22e2c63b0c72 0x232420389370236 0x191416d86b100c6) (w 0x18e42f180c7031a 0x202c0ae85c88ceb 0x160c2e286751056 0x18ec20e8645137e)) (q (w 0xfc416d86470c72 0x172441584a10a32 0x10761f982e71016 0xd0c39289f31089) (w 0x18e4063863b0b8b 0x250a33ac3f307e2 0x69c42146859192 0x7641ac800904e6))) (q (q (w 0x149c101860f0422 0x18e406382db09be 0x54c20883f307e2 0x19d432284110d0a) (w 0x146414f83f10bc6 0x202c2e4882b0942 0xfcc20e85f905ce 0x10442e28644834f)) (q (w 0xfcc31d83f10c72 0x227c111858285b7 0x1a1416d80b70176 0x10742fc81a702ce) (w 0x202c250882b0b92 0x18e414f82e70a32 0x26620d3c3f307e2 0x77c2f1429f844a))))))))) (q (q (q (q (q (q (q (q (w 0x101c25581d9053e 0x18e4322834309a6 0x1c2c0d3863b127e 0xa7e1f983f10bf2) (w 0xb6e26980c70ea5 0x17e2173c2210a79 0xfc431c863b079a 0x2794277441d87e6)) (q (w 0x18e40d3841d0976 0x31c1f9863b07e2 0xfc431c89590bc6 0x51a26fc3f30c8a) (w 0x14f628e85278456 0x190c14f868b09be 0x1914269870b034e 0xa7e1f983f10c72))) (q (q (w 0xb6e2f1899f05b5 0x1e441db82730a51 0xb6c173895702da 0x18e432285f9034e) (w 0xfcc14f801707e2 0xaca173c92305b7 0xb9c2f1841d0976 0xb6c1f98645034e)) (q (w 0xa7c00b880b0a7a 0xfc431c864509a6 0xa7e1f9870b034e 0x183a159c527034d) (w 0x8bc2c181350456 0x158216dc3f3034e 0xb6c1f9881b0266 0x10761db872685cf)))) (q (q (q (w 0xfcc20e82e70b05 0x4d430742e7834e 0x23ca173c3f305ce 0x69c1738583097e) (w 0xa7e1f982db053e 0x18fc26b868b0a39 0xb6e1f983f10c72 0x1e82173c3f30c86)) (q (w 0x12fc38a841d903e 0x137e1f98623100a 0x137c17382b31341 0x8ac13742e7834e) (w 0x14f60a3852984ba 0xedc39280bb0b05 0x14f416d45c58712 0x190c173864509ee))) (q (q (w 0xa7c0d383f30c76 0x10ac203887a85b7 0x89c2f180c70e02 0xd0c26984f7076e) (w 0x18ec1f886390c8a 0x1c0421542e787e6 0x21ac31c864509a6 0x18e432284d30976)) (q (w 0x10ac2e284ea8857 0xd0c17385830176 0x18e431d864509ee 0xb6c0d383f307e2) (w 0x1aec054880885cf 0xdbc2f1829713b6 0x2a61c4863911a6 0x1284054833f0665))))) (q (q (q (q (w 0x139c2c1839f0176 0xfc431c83b70766 0x137c16d829f07e6 0x1c5417382b3034e) (w 0x1912054c1a705ce 0x2a427885c51342 0xfcc1f886390c76 0x69c22180a9834e)) (q (w 0xb6e13981468567 0xacc345851d02f2 0xace1f980a90c86 0x18fc2f184270d11) (w 0x2a415984d709b6 0xfcc1f88639053e 0x12fc20e86fc8567 0xb9e1f98623100a))) (q (q (w 0x1bf41f883ad08a1 0x2a40d382e70566 0xb9e20e84ee8567 0x1a2c49787d30c1d) (w 0x134c1f9844302f2 0x191427b83f10c72 0xa7c054863b0566 0x5f41f98643034e)) (q (w 0xf5c1e840a98152 0x4a41b58302834f 0xace28382fe853f 0x97402a82850f0d) (w 0x9bc12d897280ab 0x96c0e442ff84e6 0xea42e084148667 0x63c48e800f121e)))) (q (q (q (w 0x8d40c681c510c6 0xcac24c436b8c4e 0x1ec016809486df 0xcc0be88fa8753) (w 0x189c13e89690db6 0x7341d489c30936 0xf460e4861101ca 0x1844097825f0b45)) (q (w 0xf460e683d11066 0x107607088970025 0x192c4a481cd1065 0x73420e83d10672) (w 0x184412e828687a3 0xf461e88585026a 0xf44070853f0025 0x9cc12d8a0487a3))) (q (q (w 0x8d40ea8287083b 0x109c09a8610884f 0x6419c88ce8857 0x1146215858507a2) (w 0x109c26fc12f0c21 0x1640198096884f 0xd407e86d489d7 0x141e049809505e6)) (q (w 0x141c1f984eb0111 0x1f7a29ec6270032 0x7c04b80ef05e6 0x1264283853d005a) (w 0x109c2d180190672 0x189c215858508a2 0x9c21e8c1d307a2 0x8d611a81cf083a)))))) (q (q (q (q (q (w 0x88c500441d89be 0x51c01980f1045e 0x278c3ef4427846a 0x13ec213442b87fe) (w 0x1924044836b0ca2 0x2bc1e8865308f6 0x168c09a85850db6 0xdae11a8611083a)) (q (w 0x1ad21f3c3e713c5 0x47c07e8401038a 0x25a407444278c4e 0x114607e811d006a) (w 0x22c0d9816f01e1 0x109c22886d5038a 0x189c215836b01c2 0xf9c1e880a907e6))) (q (q (w 0x4d42c286db015e 0x10742d182350c22 0x22c1d180f0884f 0x189c09086d504a2) (w 0x3a2045c0af07ce 0x3f408e80350e9e 0x10ac07081470116 0x4d42c286db015e)) (q (w 0x6f4313841d0b46 0x184421385cb0ca6 0x275a045c3d1046a 0xdac045811f0802) (w 0x189c36d80af0856 0xf44054841d0b46 0x184409a858507e6 0x5d4078408b846a)))) (q (q (q (w 0x3f4200803509d6 0x1614313842b023e 0x10742d18059026a 0x176a07ec2350c22) (w 0x13ac0bb8091009e 0x16407e80b1123e 0x168c07086270116 0x184409a8585083a)) (q (w 0x1c44327404f846a 0x5e448284310bca 0x8c031840501c6 0x172c04b81b70042) (w 0xb4010c09100f6 0x4d42c280b1123e 0x10742d182350c22 0x3ba045c04f0c4e))) (q (q (w 0x7c04583a502ea 0x13c0168091012e 0x4d42c280b1123e 0x10742d182350c22) (w 0x46436a408b8c4e 0x2c448f808b00ba 0x161420e85a30c4e 0x22e11a8611026a)) (q (w 0x6f420089e70241 0x25b40ba85cb012a 0x3a41088025003e 0xb4045842b01e2) (w 0x189c09a8585009e 0x18440a383d10ca6 0x13e20e85a3046a 0x9400f860b06ad))))) (q (q (q (q (w 0x100c07880e9016e 0xb41e880a901e6 0x270c30881350b0a 0x38420e85a3009e) (w 0x5d4073408b846a 0x1740488097003e 0xb4313808b0daa 0x270c30881350b0a)) (q (w 0x38420e85a3009e 0x7c048408b846a 0xe94200811701d2 0x4d42c2802d0116) (w 0x168c02789c30c22 0x22e11a80e1083a 0x44c08a891f0041 0x1614016808b0162))) (q (q (w 0x189c02789c3026a 0x168c11a861101c2 0x8d43088a29083a 0x158c09d864a8043) (w 0x20c4009402d8042 0x158c09c8611105a 0x4b42d1404f8042 0x13e0108563009e)) (q (w 0x158c02781330b09 0x5d4417404f8042 0x194403c864e8117 0x195c28f86c90fd2) (w 0x87c394865305fe 0x17ec00984ff063a 0x172c0db84890116 0x168c2c289f71066)))) (q (q (q (w 0x18e4096813300ce 0x842b183f30c92 0x1842009c04f005a 0x842b180130272) (w 0x8603f83f68027 0xb602e8331012d 0xef2027c023055d 0x110c38a40798032)) (q (w 0x57450388628117 0x38e1a086fc81c3 0x126a07ec25d1425 0x13a089c173060e) (w 0x20940d9842f0572 0x9c208ac43f02ba 0x5424d411783a2 0x47624386b28233))) (q (q (w 0x1c840d987cf009d 0x26e4094411f92ce 0x9e613c861e846b 0xc02132c26508c5) (w 0x115c0a342ff8622 0x15b218ec819060f 0xc742c7812d104e 0xc1e0a383070b5e)) (q (w 0x6218ec4111085 0x16bc2c7861d0666 0x4c409b813d0ada 0x1f52199c66b0276) (w 0x2614123435785a2 0x70c10e8100848f 0x15b21b5c63302b2 0x5644b6807b0272))))))) (q (q (q (q (q (q (w 0x50c0f0854f12ba 0x564107836b0c3a 0xdae226861c8287 0x8241d1c223043a) (w 0x4e430e43a582b2 0x1dc0e183d18ada 0x81c0da81af02d6 0x5ae0a18633074a)) (q (w 0xe8c4cc82370a39 0x5ac0a38243031a 0x124c20587c8874b 0x62c0c6868902ce) (w 0x1bdc3a183a487cf 0xe8c1f3868109ea 0x5ac0c6867b0286 0x6ac0d48100874b))) (q (q (w 0x5ac1d18633074a 0xe8c0d588808353 0x6ae0a186330316 0x70c39f823708c5) (w 0x13d420b86f70366 0x50c1d183e70d02 0x5ac0d5818d0cf6 0x153c12384628357)) (q (w 0x6ac0b38165046e 0x13d437b818b0352 0x50c1d183e70d02 0x5960b5818d0cf6) (w 0x10244088389107d 0x19842a741a9853a 0xe8c0a1898d07ce 0x153a123c8790357)))) (q (q (q (w 0x224a069c0d301aa 0x59c21982090556 0x105c12384a1046e 0x50c0d583a30c66) (w 0x1984164854e82cf 0x59a123c143031a 0x194c2698247028e 0x6ac340814301a6)) (q (w 0x18cc449897a81a7 0x6b20b3c3a30286 0x8240e189870486 0x50c0b38025003e) (w 0x9606981650746 0x96012818b02d5 0x17d2069ca150c25 0x166a0a1c609042e))) (q (q (w 0x18820b2c5a50fb6 0x133423141678852 0xe4c3fc416782ce 0x6ae268804082d7) (w 0x1820d6c33f07a9 0x11604a8097008a 0x1b42123c2e30f45 0x1ac2155c1fd02f2)) (q (w 0xb260c681b102da 0xfa4171c12f0b61 0x8a409583c48727 0xe4c13c825d04de) (w 0xe4e1ca83e90b62 0x23f21d1c6eb0729 0x4bc07985b104be 0xe5409a81290b22))))) (q (q (q (q (w 0x10c2f880c70726 0xfc432a83a304f2 0xe4e1f988c700ea 0x634256825f05c5) (w 0x9e402183930bb2 0x10e33e83950746 0x19b400c81370789 0x4f413c42e38086)) (q (w 0xb8c0c6862b0aae 0x19f41ca80430cda 0x15940e2886c8087 0x18a450a813904be) (w 0xe5433e804309ee 0x9e4314878685c7 0x13dc33e839505c6 0xfcc32c42e38086))) (q (q (w 0xed418443939416 0xfa432c43a5875e 0x231a1f3c0d31416 0x5c28c83930ba6) (w 0x10c27b83a305c6 0xe542568183036e 0x107612f8a148727 0xe8c13c83950726)) (q (w 0x621c9c04309ee 0x128c12988c707e6 0x1b4c32489b90406 0x145c09a83c5045e) (w 0x5c0ab83a304f2 0x10c27b85e705c6 0x145c05c875084a7 0x80c2518420884f)))) (q (q (q (w 0x80e0ab85170a32 0x80c4dc83f10031 0x94c21a8427078a 0x5c0ab83a304f2) (w 0x10c27b85e705c6 0x55c28b82008407 0x9e410b82e3002e 0x10c27b85e70746)) (q (w 0x26e45058a448403 0xe8c10186630402 0x1fca100c04309ee 0x97c28784ad08b2) (w 0xe8c1ca80d307ce 0x13dc100865b0cfa 0xc1422f42018086 0x7f450184150a46))) (q (q (w 0x8041c9867d08da 0x12b403a88c48403 0x282c12f86590dde 0xb8c00b839501a6) (w 0x80432f83a304f2 0x1e2100c04309ee 0xec41db83ab0772 0xb8c00c420385c6)) (q (w 0xf9c2e7856484a7 0x13bc12986290272 0x9e410082270406 0x80e02184f70746) (w 0xe8c13c841d11e1 0x10c27b83950406 0x271a101c67d08da 0x23340c18467059a)))))) (q (q (q (q (q (w 0x2a41f880750c92 0x88c0fb42538cbe 0x94c32d41f78402 0x80c1f983f103ee) (w 0xb8c00b83a304f2 0x6433e804309ee 0x97c1ed41f785c6 0x32420986e101a6)) (q (w 0x19f411181f7082a 0x8041d1804309ee 0x116c1874043872a 0x10c09a83c48193) (w 0x212021c3a304f2 0x24d40e78699101e 0x90c0d74085803e 0x81c04281c3130e))) (q (q (w 0x7de16b851c810b 0x2dc0d4813502a9 0x24442e341558dca 0xfcc49486e68353) (w 0x24440aa87e28403 0x106410080890e6e 0x5562a181ab0a8a 0x5544a084870351)) (q (w 0x78c04287310a86 0xa0420c8207040a 0x1e2042c1e1001e 0x1b6a03cc37f0586) (w 0xfc402186e10952 0x4dc2c041558a8a 0x12ec0aa86e70032 0x8140ec807909de)))) (q (q (q (w 0x150c0d5828d0512 0x81c007873103c6 0x5e4018407983c2 0x6cc3f184f50812) (w 0x150c0d580791222 0x81c10281d90e62 0xa040f185450832 0xc604281e1001e)) (q (w 0x8dc03cc0430a39 0x1cfc0a381c705ae 0x1ac413a8741082e 0x354482820703c6) (w 0x2192042c2050062 0x14cc0e781d3028e 0xb5c16281810086 0x81c0f182c50862))) (q (q (w 0x214013801b01aa 0x264401880cd040a 0x1e844c840d5840a 0xc4003828f01aa) (w 0x97c46d40d5840a 0x5c03a80fb0252 0x6a612e826e82ab 0xaa414980b302a9)) (q (w 0x1184298841482ab 0xa54238850f0486 0x6a40aa82e7098a 0x78437683450152) (w 0x3340038207016e 0xc40f18205004e 0x162a013c0d5010a 0x283a042c667026e))))) (q (q (q (q (w 0x14cc40d80d586e6 0x814066802702ab 0x134c02040278062 0x1e60a380788063) (w 0x74c279834503e1 0xcc424e40cd8016 0x37c3cf803b08e6 0x13b40668181058e)) (q (w 0xc10384491456 0xee10280270016 0x336408872d06e1 0x3641f8820502a9) (w 0x37e0f080270006 0x14da0c0c25d0735 0x6ae00b8027040e 0x6ac0f0c25f0549))) (q (q (w 0x53401341818302 0x37c0c083b7002e 0x13c40bf809a81bf 0x3ec47983b7098a) (w 0x48c1798474829b 0xf6c1f481050a1e 0x9bc01d8027029a 0x640aa4027840a)) (q (w 0x67410280270077 0xe14219402781be 0x9c12e82a481bf 0x532082c02704be) (w 0x9c082825d04be 0x23c0f84027840a 0x41616b8462811f 0x276401dc21d0075)))) (q (q (q (w 0xfd4029414d84ba 0x404356819882ab 0x56410e894d035e 0x4020c0c14d0386) (w 0x56410e895905e2 0x6044ec85030386 0xb4421d414d829a 0x5b43f889568303)) (q (w 0xee0a6803a8357 0x1d8c0c485210bfd 0x6262798a50829b 0xcd419486230529) (w 0x80e257820e8403 0x13c2102c2eb0c65 0x11b430242078f42 0x14fc054803a84a7))) (q (q (w 0x9d6013820c84df 0x8220fdc1fb1201 0x97407d427584ea 0x4b42ae427984be) (w 0x1962140c9f10b3a 0x13ec50442a98eea 0x1f8a161c3f91416 0x1bfc454809d08a6)) (q (w 0x15ac48f86d500ba 0x4d409c84c30b1a 0x19f412f83e90a1a 0x186c50e863106c6) (w 0xea2171c2c30552 0x159448f88a9038a 0x4e426186e3084a 0xfa4286824b026a)))))))) (q (q (q (q (q (q (w 0x18a430980d304be 0xb0c15482e309f6 0x1bac1b182330cfa 0xb940a3423386c6) (w 0xb8e01d81468587 0x25ba172c4bf0965 0x6240a3430582aa 0x80619782008313)) (q (w 0x1e9a187c7c5028d 0xbac19343298526 0xc9e41588e685d7 0xfba198c9bd0acd) (w 0xedc1d2434589b2 0x42e405810a8727 0x4521cac29111e9 0x289418b4115838e))) (q (q (w 0x14e02982b4862f 0x5aa15ac28b0721 0xcdc1ca43918992 0xe5604189de866f) (w 0xefa1cdc4430815 0x13ec31843a3851e 0x13ec2d243a58c52 0x232c18343ab8b5a)) (q (w 0x15c428f856c860f 0xc044038648877f 0x1944a842b38566 0xbde3e2826f05ee) (w 0x1faa1e2c4ff047d 0xb342e643db897a 0x87610e83da87cf 0x12f41b187e704dd)))) (q (q (q (w 0x16cc28f85ae87b7 0xc1c1ab8a4887df 0xc1e1878a4f077e 0x1ebc266805b0cfd) (w 0x165c31287c50026 0xfc429f830707b6 0x16e13784890076 0x1a4c44e818307cd)) (q (w 0x18943e287af037e 0xec1f8853f0d7a 0x16c10e826f0912 0x16e07a873c8077) (w 0x16cc2d789450b35 0x12f429f812d0b4a 0xee01d826f0912 0x2dc3f2821f0415))) (q (q (w 0x15942aa80f70252 0x25443e282f70076 0x147c304403b88ae 0x8840d541bf8c0a) (w 0x5b413a41ab8076 0xec110894f0356 0x17dc3ac86308077 0x1974034863a8357)) (q (w 0x5bc10140698bfa 0xec15241dd83ba 0x1db4164420387e2 0xe040ae84328417) (w 0x243a10ec7d10822 0x27dc042420b8416 0x20aa042c667121a 0xfd40aa821d0eee))))) (q (q (q (q (w 0x21210ec489002e 0x122400b848507e2 0x87e21f8816810b 0x3ac0ec877f0b1d) (w 0xe042a784b9013e 0x25342f7838506fa 0x7d40bc81010866 0x5a428d881702ba)) (q (w 0x11ec3198489002e 0x214208821f0d06 0x216244801708f6 0x21604284bf0439) (w 0x11cc36683490529 0xa9c156869d129a 0x71c390815d092e 0x229c31880eb887e))) (q (q (w 0x120400b80850942 0x229a042c3f50912 0x1284042862301d6 0x3ae1fa8797002e) (w 0x183c09b89f70b05 0xfc4042863d027a 0x10441f1408587ea 0x21400b852f1016)) (q (w 0x3ea042c3f501d6 0x1dac12640eb8242 0x25b407641019086 0xe1c00e80230052) (w 0x5b4477401d819e 0x492014c18b0a6e 0x11e0868109008e 0x1eca084c3f10d3d)))) (q (q (q (w 0x5a61b9845d04b6 0x52c1cc87070d7d 0x5e4398868c843b 0xc9210fc15d102e) (w 0x87c00c422184be 0x38210fc3f102d2 0x87c37380190316 0x20d2070c1e707e2)) (q (w 0x2e41e5866f0e12 0x87c2f480e10b12 0x58c0f181d907e2 0x58e16f82f481c3) (w 0x87e25c83810fe5 0x3fc44840e181c2 0x7a40b0843284df 0x87c070834b0702))) (q (q (w 0x58406f820c854f 0x9cc1b940df83ea 0xab638d8363115a 0x258c1748097010d) (w 0x5e44b885230f0a 0x3b4156814f02fe 0x272421f817902fe 0xaf414a842d097e)) (q (w 0x10cc1be817d1392 0x2141f883f5085a 0x27c00480050836 0x38406f889b0146) (w 0x3b615384b3043e 0xa54239843f12c9 0xc74156417f84ee 0x5b40ae80190326)))))) (q (q (q (q (q (w 0x12fc076817f03ea 0x106c04283f107ea 0x226c00489c90966 0x37e07082a701be) (w 0x2d6443897f0169 0x12e2070c76b0219 0x2142076c34b03ce 0x11c075417f82da)) (q (w 0x436026810c8327 0x21e0028009010d 0x79e059809f12fd 0x18220fac8290ac9) (w 0xd8c414852104de 0xbbc08c8086843f 0x284208cc1c70362 0x182213bc7590f16))) (q (q (w 0x9dc2bd85dd081a 0x66408c8019002e 0x12e444d81d90012 0x1b1c4e4821f067e) (w 0x87c528851c843f 0x282210fc6c706c6 0x9de1ee85ad0ebe 0x46600481990231)) (q (w 0x24b413b833f1136 0x19fc206858d0032 0x272410f85ed0c06 0x9de0b880ee843f) (w 0x71c4968199129a 0xa9c13b81ae854f 0x46444d83770706 0x161c00c892d038e)))) (q (q (q (w 0x87c2f38663081a 0xfd4042815507e2 0x6b444d421f9392 0x1bea08cc9c90232) (w 0xb4408c801710ba 0x18f433485ff01fe 0x2141f8821f0cb2 0x12fc1b183f50836)) (q (w 0x14ca08cc0df05b2 0x5c00c81ab002a 0x5cc0be820903b2 0x143c24c849704a2) (w 0xe0419b85328357 0xbc4259829506ee 0x6ac23980190a06 0xfc40aa841b11ba))) (q (q (w 0xa5400a8858835b 0x5544db82028413 0x18bc3f486368407 0x11cc0d682030412) (w 0x237400c81e70356 0x37c20d808502aa 0x4641f882e306c6 0x74c06885328357)) (q (w 0x4640d583f102fe 0x12fc3e183a681a3 0x34620d815501a2 0x14341c1817f0359) (w 0x34425d84b305b2 0x6f451040d182aa 0x132c36e89fb0e8e 0x19ac0a5858e8233))))) (q (q (q (q (w 0xd8c25a81190db2 0x71429941198076 0x46400b88dd02ff 0x3441fa80df010a) (w 0x1e4208cca3b07e2 0x46417281ab86ee 0x1f638d807c8233 0x12fc042836301be)) (q (w 0x46406883f105b2 0x19bc34b848e81a3 0x466363871b0cd6 0x17720d6c7670c41) (w 0x1e6c32341438286 0x27dc12c42038c7e 0x21c427180190406 0x18f431f86430c8e))) (q (q (w 0xf12101c71b0d8e 0x1f542b2421f81fe 0x117c0c182cd043e 0x9b4128850308c2) (w 0x6441381c30632 0xb6425d820308ba 0xfc404280df01a2 0x80e3af85bf07ea)) (q (w 0x80e101822908dd 0x22cc27f879b0cc5 0x1c6c36380bf00fa 0x1814350865e80fb) (w 0x1c6c363807d017f 0x1b1c47f851c80fb 0x85c1e3851c843f 0x99210bc6c7043e)))) (q (q (q (w 0x85c331862109fe 0x1c6c363807d0286 0x21410182d90976 0x162203ec3f101be) (w 0x46410882190546 0x17a4335866f0f36 0xfc438d807d0cce 0xb6425d80df0d8e)) (q (w 0xdcc01d8a0e80fb 0xec08cc3f11476 0xfd406883e300fa 0xb940d5846480fb) (w 0x1eaa03ec0d100fa 0x34625f82e506ee 0x50e2ef877d0af9 0x5543c981e10a19))) (q (q (w 0x50a0d5c3f100fa 0x272c4684143827a 0x1361278107009a 0x62c007802f01d1) (w 0x3b420d80b5009a 0x12c41c1828300fa 0x1361f880190356 0xac48d807b0d95)) (q (w 0x92c0ad802f01e6 0xa0c026825f064a 0x8cc1c08383067e 0x1f41f880190416) (w 0x1360d584b107ea 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048975366),(9,1753174),(10,1085484072456175761),(11,1425454),(12,15033811097),(14,65289927304993809825431687),(16,1008923976020402319),(18,1080966727188471920),(19,1121499123834839191),(20,873801694353678475),(22,8892253978219175354504),(24,16241320023),(27,954875284208885897),(29,1581239),(30,1121530462734917785),(31,4058765631409378418702),(32,16241320050),(33,1982587),(34,7674764365754650468488),(35,8117414171427132833938),(37,13624279181),(38,73450582442805770254287001),(39,963883583378350223),(41,2709856361877761168782390861778742111221522577),(42,1058469620443734191),(43,1053948423730757738),(45,102265050603547),(50,113259361722383),(52,70729761370807567756509231),(53,1121528813870391501),(55,828746454143238289),(57,132503634911407),(60,133053792829550),(62,133605831139514),(66,16309215343),(67,113259563843727),(69,136905507004632),(70,1099011914909532372),(71,8265006132916888109192),(76,851243555451494426),(77,7969948304129068834952),(78,990895282651816076),(83,123153557487675),(84,16107970638),(90,74055672586947587306913941),(95,8855274895287939629166),(97,16174817433),(100,71637525718743957326094478),(102,73148498120432111843926038),(104,136905506963671),(105,12886179930),(106,15033958552),(111,133606166773975),(112,1058470169729523858),(113,9187573035580014395545),(114,117658213859393),(117,8117432186925086867604),(118,1094498968694907027),(122,10469466139),(124,70729244573705740785147968),(125,12886179992),(126,132504104689839),(128,8670987641421590651050),(130,8929260077250348269678),(132,14429683864),(133,8855365002466603425834),(134,102264984453263),(137,1085481323005870247),(138,8892371099301103386799),(139,16174817468),(140,14429978807),(141,10402054158),(142,463901001410535466),(143,4888640140242279998579472374038703),(147,123158255599769),(159,4464594004330261635127),(160,136355146326136),(161,58035154640957051719057458),(162,113259898847261),(163,1572993),(164,116560246276245),(166,74962034901242087692312619),(167,74055672636498179599646886),(168,136355683942519),(170,16309264599),(175,1121530463339176129),(177,584378428820651199977258844298),(178,837755298772500508),(179,9150449837458487885911),(180,12550602849),(181,4464643538427195088921),(191,123157182013592),(192,7711234477599582969870),(194,8966171565502290649262),(196,1085490669324083278),(199,1058442681200550027),(201,66498004475307903805456530),(202,136905372663961),(205,136905506619569),(207,128658296496230),(210,8855491099955487432747),(211,995362593965752346),(212,12953542840),(213,134156727894231),(214,136354475802744),(220,131957099815024),(221,128655075270710),(223,1117024661466521658),(224,1080969473349263407),(228,106115489980561),(237,100617059180686),(238,9039999097833140969622),(243,8966135551550356127893),(247,828754150925975700),(248,15033958544),(249,1089941486756053102),(250,5313238818859021623312),(251,8929260077246053302382),(252,1121523314298642585),(253,8892344070006086582448),(254,132506923434160),(256,1013426478417846350),(258,136904701403248),(259,9187523507529656582328),(260,8892285518812213018769),(261,1058470171071963311),(265,113260167888974),(266,1116998270905163831),(269,1116998272919207993),(270,614076294640049960713724559385),(272,8965991420966634496134),(278,8892344074404401528985),(281,15704932475),(282,963870381855424526),(283,131957100691567),(284,1089999766509469807),(291,923349533773119624),(297,1067482316786237498),(298,131951865233473),(299,9150404801458388541468),(300,9150512907648506642489),(307,7969952807728763314312),(311,4501487489178541875259),(314,1121499123901980838),(316,12685107352),(317,2028466291749516060052333485178886),(318,846779546028187787),(320,12886179984),(323,132504104698001),(333,12886179937),(335,33248670146713332513718286),(336,131951865561200),(338,15033958556),(340,128657893843040),(341,16175161552),(343,963883583378350214),(344,1035941177416278150),(345,70730646913560511880224782),(346,16175079629),(349,7416487435122425118868),(351,8486466157489234174016),(352,136903225057464),(353,133049564938337),(356,129205167054990),(362,571996606812477373198469840918),(363,133056343752823),(364,1099011914909302966),(365,12349472897),(366,1062978719843991756),(370,136905506963666),(371,9187577556224152453304),(373,9187564045975429062872),(376,16376553667),(380,70376462573671),(382,8633923006042299809963),(383,941312800562135054),(386,134156727894237),(388,74962330098708305973674178),(390,846779546229506194),(393,35667370358692378021806087),(394,16712098008),(395,69520835551190734189486122),(399,594269251760900024081905549337),(400,15839289450),(401,73450914551752541345341593),(403,72544035606954758604668942),(404,1094506666551681237),(408,8560329705974331482318),(409,131956429250672),(416,1121515617918664857),(418,463901001544753174),(419,121509458231453),(422,117661972979858),(423,136905372737614),(428,1094498968627724434),(431,8560329705974331457736),(432,96768432914478),(433,15704998011),(436,864791741755744320),(437,131954281480304),(439,1085497266461343889),(441,12886147169),(442,75264524642109967228846280),(444,123160135016604),(445,14564352151),(453,1094498417932353582),(454,4464634545523806445655),(455,1117015867252736089),(456,4464630027628312977433),(457,8929282601297477386393),(458,113811266068615),(459,102264782938136),(461,136904903041251),(462,136905372827873),(463,73450914556265487358607560),(464,1040428282691068039),(465,9150562459341049929880),(466,15705071739),(468,7674638264415126954119),(469,128653330440220),(477,1085492319867273425),(481,1094498968628002933),(482,409860555399315482),(483,102266796204086),(484,127005875183766),(486,4280162589091381600311),(487,1085496717376848066),(488,131954281414768),(489,73449401725068868234485894),(492,47832514355250),(497,132506923581646),(502,123158188736570),(503,1117024659453255708),(509,1117025764334338265),(510,1022419930287661190),(517,15705358563),(519,8375353296349553287238),(522,16242229475),(523,16242262243),(524,124804368777350),(525,133605831139541),(542,136904701427887),(546,1094503917571088582),(553,11745239175),(555,1581213),(561,105561304514670),(565,1085496717913489553),(575,1053965465556934752),(577,132506923622593),(585,116009685147786),(592,131957100494959),(594,1085496716839944380),(595,128105454166166),(598,1089974476467519658),(608,113260167282705),(615,7896134305131719491634),(626,8892389113149722820802),(633,16712081601),(636,16711688337),(638,1053965470590263392),(645,864795038411391003),(657,1062978719844016334),(659,16711622785),(660,16711688379),(661,14351864145614343323654),(662,580990743364321294),(665,15033630864),(666,876498424405501562999670620242),(667,846779546028261515),(668,8929309628392195866825),(669,130307833077937),(673,1035908187906162790),(676,1121529913986072764),(677,102816619348115),(678,1094477526070608022),(680,702641815480746012),(687,657604719695413277),(723,8929151943575593697327),(730,1058448728716075162),(732,544983388030165042),(733,1117010365802012700),(735,102265051160634),(737,927847089039695950),(744,136904701575321),(746,75264635291046463315312792),(747,576523981604839483),(773,43433863626774),(800,869297544366358674),(806,75264598406567164418392216),(818,128655746359360),(825,8966176092743968465090),(834,8523413693231168610470),(836,1094477526137757862),(839,1085484072389116098),(842,83568722632727),(845,9150593986187708997784),(846,1053944579198673062),(847,15033663640),(849,47832447008782),(850,12282380438),(851,601697498747260694643942219914),(852,14429978780),(853,1121529913046384852),(855,954878033860771985),(859,1085496717980680366),(860,8596759265629327753304),(862,136354878636151),(865,136351656632407),(866,136353804632183),(867,136354878374007),(868,481917598943272974),(870,8965991420966902775942),(871,4243215057748501389391),(874,8302025739450220822681),(879,1022435325195247754),(880,80273610948698),(883,1008886590141939808),(884,837749804301860987),(885,1581243),(886,123709890822338),(888,963875885588340800),(889,819735405792378934),(890,136355684073591),(892,69518990556991509095972892),(898,1062978718233223343),(901,113262180917326),(902,1085473625686343855),(903,136905506963634),(905,599221011954885490436028760090),(906,136905507012824),(909,136355549806721),(910,8855491068070053412943),(913,1117015865105063990),(915,16711876801),(919,131953878589552),(921,8892389116998885998786),(922,1067432284041068560),(923,927821796849270862),(924,1117019166458519654),(925,842269899086766219),(930,1035945572509343772),(932,132505715417264),(933,132506923376816),(934,1053965469784858720),(935,103366643605651),(939,9150621006130567921774),(941,8670978634769205428320),(942,4058576456033222402062),(944,69823804902845401987997718),(945,9150639005139001606187),(946,4722911482202070376473),(948,123157516656694),(952,132506923581610),(953,4353895502947090317359),(955,134156593750236),(956,644075223075119146),(957,136355885498585),(958,531455546046693401),(960,69520318722564816183689280),(961,11745443982),(962,1094504467595583690),(964,1116972981198831736),(966,977391632407462054),(970,905332938857906342),(971,128656685785135),(972,3947959048583220944910),(974,16175169744),(976,1121520016837673154),(978,35667370430758769427669039),(980,833230805940977686),(981,16712106200),(984,12953551025),(985,1581244),(986,1085491219483205826),(987,1094477526070509718),(988,1094477526070542490),(989,1085463728873414798),(990,130305953226799),(992,73450914385105060206190726),(995,102264246067216),(996,1094498968359362743),(997,517963990832963609),(998,4353868498392762998809),(999,127007620407462),(1003,132506990739649),(1005,50583642390587),(1006,576527829895405623),(1007,1013429226861772953),(1008,481935743771074589),(1009,1053922586415644778),(1010,10470228112),(1014,1099011914909311159),(1015,12953297049),(1018,133606435250374),(1019,544997684231815238),(1029,131955220668463),(1030,73450914385104509913620614),(1033,869297544366366874),(1034,4353949547791953354777),(1035,127558852821167),(1037,12953518225),(1038,70424282919606135317782607),(1042,132506654998704),(1043,12953264273),(1044,576525630670856271),(1045,131956832059503),(1046,12282175623),(1048,106115422724249),(1049,12953452697),(1051,1085463728604979342),(1052,4464621029227030569039),(1053,1040432681274704047),(1059,136904701657304),(1060,1094478076094660755),(1061,1035951073422860384),(1067,133051377188978),(1069,136905507045596),(1073,127005405601962),(1076,7933054826979652026503),(1080,544999334170386520),(1083,36574175502955781330493519),(1086,133606502310101),(1087,8596714223584733315110),(1095,806211409616011323),(1098,576527830633791575),(1100,2028466291749516060052333485285386),(1101,8966135548799832473746),(1104,128654538793103),(1106,105563317608538),(1107,128658297176175),(1110,74961665777177539824697440),(1111,576527830231138359),(1112,8634085135073625366571),(1113,126456320450662),(1114,129757137608891),(1115,136905506914492),(1117,414381199000559645),(1120,1099001468609331356),(1124,8523413693231168536719),(1126,508942495175229454),(1127,132505111306416),(1129,48384350765111),(1141,927847080649941007),(1142,8929021365024385925136),(1143,7158183480145401471146),(1147,1094503917638443174),(1148,12416573610),(1149,6789108968389319221384),(1151,105565599522880),(1153,132506923630768),(1155,123159128309838),(1156,7600878270131204579382),(1157,2028466291749516073564784185065478),(1158,126456722931809),(1160,1058470170803527855),(1161,16711688368),(1162,134156526633148),(1163,12953542832),(1164,123709286932626),(1165,70729761370772379223457818),(1167,1013426478418247825),(1168,96768768532615),(1169,1089998115900424375),(1172,864771402066083937),(1173,8634116660276386717862),(1174,128655344214191),(1175,106115422945456),(1176,105565599522913),(1180,136351925100664),(1184,8634112134683976319087),(1189,9150422813659485626426),(1190,96768768655499),(1193,1080981022584717456),(1194,106115490054319),(1197,12953518255),(1199,972895729361297543),(1200,990895282651824272),(1201,15637799054),(1203,128658095595687),(1206,101716570980494),(1208,1062978719843827886),(1210,1121530463808970936),(1212,8265105178570498179094),(1216,8892389116999019921579),(1217,10470252679),(1219,136902151209135),(1220,1089995916877168823),(1221,1094478076094898346),(1222,1094477526137757831),(1223,8634121186418619629703),(1229,833229156942012438),(1232,136905507012792),(1236,517946946456313882),(1238,106115422896298),(1240,102816082411659),(1241,117659959230487),(1242,517946396499173398),(1245,128655746220129),(1246,15571148995),(1250,1080980472493310064),(1251,463918595677175855),(1252,133603750527158),(1253,97318524502158),(1258,1053965471932342368),(1259,114358941237388),(1261,1099011913835569335),(1262,463918595744325646),(1263,96768768458887),(1264,12483518599),(1268,1085496717980844236),(1275,12953444505),(1281,132506923622576),(1284,128657894408298),(1287,123158188458080),(1292,4501523500931586908202),(1293,1085495067438227601),(1297,15033958490),(1304,16711688367),(1307,113262583742542),(1309,14429905049),(1311,7969961800084342595720),(1315,50583642456123),(1316,1117024664687747178),(1317,58034896359533268515733601),(1321,136354475286618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b402688310c81 0x1360d584b100fa 0x82c083c2330a39 0x4f418b41e1828e) (w 0x4f448d4203941e 0x1184127823301e6 0x140c1018a0f0306 0x19040f08017061a)) (q (w 0x3b41fa808507e2 0x37c06886c700fa 0x188418f857c83c3 0x283a101c6150c32) (w 0x78412f87b302d2 0xcfc03e83f1009a 0x12c42a681ab0962 0x13603e83830356))) (q (q (w 0x11cc00a82b90675 0x5a613f84970936 0x90c11888f90031 0x4020d5c50f116a) (w 0xac414784750322 0x9c411841918006 0x1b34011896d0032 0xfc413f81690322)) (q (w 0x3441fa80df0836 0x140c03e87c90972 0x1ecc11841e18966 0x34403e87c9019e) (w 0x7841c384b30a06 0x85c0ff86f2842f 0x1b1c25c81d901da 0x37c068807d0f92)))) (q (q (q (w 0x7841c380b70422 0x14dc00c80d683ff 0x7841c381ff0006 0x5bc0be81ab0a06) (w 0x3b40aa83f102ea 0x1f2425984b901a2 0x26a001c07d009a 0x14dc4a6825f02ee)) (q (w 0x4fc3f141e18032 0x1b9c37087370de6 0x3b41f883f50f12 0x4fe03e87c901a2) (w 0xa40b8825f0135 0x82c09f800b03c2 0xfc41fa8019019e 0xc03e804d0836))) (q (q (w 0xfc40a18a0e8053 0x91407540cf83b2 0x86c06741438202 0x1b1c25c892f019f) (w 0xa400180df01a2 0x78603e804d0f92 0x79c03e83f50285 0x75a0a1c1550836)) (q (w 0xa5434782f313ae 0x106c0a1853b0596 0xe143d981550a1e 0x35c00d801f000e) (w 0x1f407687c90052 0x13425c81e102f2 0x7e12e80ce8037 0x1f2436384b90036))))) (q (q (q (q (w 0x37c068807d009a 0xa40f0817f0052 0x5fc4ef401b87e2 0x9fc0c886cd0046) (w 0x112c0b440238a1e 0x9fc23981c7052a 0x8e28780230053 0x4f4310821d0af9)) (q (w 0x8c12e821b141e 0x12e41fa815507e2 0x1f43e484b30976 0x6c1c380df01a2) (w 0x15e2011c41b009a 0x1472067c58b0ee6 0x86c067877d0376 0x2032067c6c7028e))) (q (q (w 0x106c080847110d2 0x143c13f807d07ea 0x1ecc06740d782aa 0x8c00b801f01ae) (w 0x1b1c25c81d9010a 0x37c068807d0f92 0x7e026801b070e 0xa40c8895f0d99)) (q (w 0x6406f81550a1e 0xe1c13f83f1003e 0x13425c80030036 0x8e20d83f500fa) (w 0x2d415d801d0561 0x7c00c802304be 0x12cc001801b070e 0x37c20d83f1009a)))) (q (q (q (w 0x6ba001c07d07ea 0x5dc073401b83de 0x97c05a837f0036 0x140c0d582430836) (w 0xddc25c87c90966 0x55403e80d10006 0x4f4101401b87e2 0x86c50782c5092a)) (q (w 0x761f883c10d36 0x140c00e801b0031 0x37c20d83f104ba 0x1f43e484b301a2) (w 0x4fa00dc00306ee 0x8a44aa401d86ee 0xac03d81f0803f 0x9f400e802f02b6))) (q (q (w 0xdfc1f8801f0d52 0x82c00d800306fa 0x1d2200ec3f500fa 0xf041478475038e) (w 0xfc41fa820b003a 0xc068807d0836 0x760aa801b0a1e 0xd1200fc01901d5)) (q (w 0x17cc33c85930172 0x7c136821109c2 0x1c6c23a8101048a 0x7641c483f50e92) (w 0x1f2436384b30976 0x6c28780df00fa 0xddc25c801702aa 0x641e0828f03ce)))))) (q (q (q (q (q (w 0xfc4068841b003a 0x1de4015401f8006 0x11d40808183101a 0x8e0b681b7002e) (w 0x8c1e781d1019d 0xa2414782c7003e 0x7400c80170782 0x1f240ec801b0a1e)) (q (w 0xddc1bf837d0972 0x2140aa83f10006 0x1f41fa80df0836 0x1a9c107400381a2) (w 0xa140ac81db0dbe 0x1e54158401b8006 0xe1c3c683c0803b 0xfc41fa8231003a))) (q (q (w 0x51c498851c803b 0x19641e285fe803f 0x2bc05680f3003e 0x60c22983f1003a) (w 0x143c12881c5035e 0x32c06a401d8d8e 0x98c25784c3003a 0x1164287885b0a12)) (q (w 0x5541f881af031a 0xd2c00d8411010a 0xc1428453001e 0x23ea00dc1c5031e) (w 0x354152801d8196 0xa14229800f07e2 0xc00d816f02e2 0xfc40f881c5031e)))) (q (q (q (w 0x7e00c80d48037 0x13c200dc01b07e2 0x3a011c43d06fa 0xe84019894d003a) (w 0x7c415280d5038a 0x102c142815d07e2 0xa92014c0030036 0x263c1be8419147e)) (q (w 0x5ec118894d0862 0xfc4014817502fa 0x6c205815d0232 0xdf404540298006) (w 0xa400d840b087a 0xe1f8801f0006 0xfc400dc9f70031 0x102c4b3892a803f))) (q (q (w 0x7e00f80028053 0x422015c2610211 0xe0018457003e 0x1eca00fc1c30051) (w 0x11c09040298056 0xbe06385ea8057 0x26a023c5170f99 0x10441b140398072)) (q (w 0x13602184bf060a 0x1f6147822f01c5 0x1f4042c3470b7d 0xfcc2ff8137072e) (w 0x134300829d0bf2 0x10c2fb80030026 0x89402383c6809b 0xc00983970baa))))) (q (q (q (q (w 0xee404240478086 0x1eac1ff85ff008e 0x13402184bf0bee 0x13fc11588a4808f) (w 0xd1c03e85d5008e 0x11c27f86590006 0x11e02184bf05e2 0xde41de812704c5)) (q (w 0xc1ae80471182 0x12fc3d58043097e 0x207438a40478086 0x11c1f983ff0e16) (w 0x14641b184111166 0x101c00180130a2e 0x11e02184bf060a 0xf1a026c9f703e1))) (q (q (w 0x145c28c88b30f4a 0x21601d80d480fb 0x11640d7801700fa 0x1e84326840702f2) (w 0x216c2388341086a 0x5cc274800305e2 0x12fc02387ab0886 0xd0406a407d8086)) (q (w 0xbc43d584710f42 0x268442d822b097e 0xd8c021804700fa 0x234c484802e808f) (w 0x24e2017c37106da 0x26341e94047808e 0x134299407d84be 0x92c1b28148809b)))) (q (q (q (w 0xfcc0b1408b8242 0x1012056c32f00ba 0x20aa05ac3b30582 0xc8427240cb87e6) (w 0xf84453844f08da 0x32e06583f307ca 0x2c006855f0aa1 0xe437640cf800e)) (q (w 0xf841f482290fbe 0x27742b040d187ca 0x27742d540d78ad2 0x19406b84c1025a) (w 0xc6c09685ae81af 0x38e1f9864481bf 0x34a073c6650a39 0xadc48540d387d2))) (q (q (w 0x1bb40388a4701d7 0x16542d0859b02ca 0xfa41eb83f30b52 0x1f6a076c3f10026) (w 0x1c4075c8bb01d6 0x16dc30785f50dda 0xfcc076812f0c2e 0x2c1f8801307ae)) (q (w 0xfa4031809100c2 0x1c6069840107ca 0xb3c15b88990251 0x1bb452380ff05a6) (w 0x167c2d0859b02ca 0xf5c1f985a90b2a 0x3b61f8801307d2 0x17d406280eb0dd9))))))) (q (q (q (q (q (q (w 0x183430b85b70c1e 0x3b402d812f0252 0xfc41f9801300e2 0x16e06983e907ae) (w 0x101c046850105b9 0x10d426b8071883e 0x32c0298619057e 0xf841f483f30ce6)) (q (w 0x18441ff840107ca 0x3ae30686ed07e2 0x186c07580430e25 0x184430780f70fc2) (w 0xf5c1f883f30b3a 0x16ba069c0d307d2 0x1684376847b0a72 0xfcc20083e90b3e))) (q (q (w 0x3ac24085ac81d7 0xc428e812f0b42 0x3ae1f483f30086 0x1d142dd81f90b31) (w 0x1bb4240851d09b6 0x167c2d085ad0756 0x51c1f483f107e6 0x10d414e807081db)) (q (w 0x32c02987450b56 0x168407686ed0ce6 0xfcc075812f0b3e 0xf941f083e907e2) (w 0x34c0a383ff0802 0xfc406980e500b6 0xc32029c05b07d2 0xfa4140405b8e9e)))) (q (q (q (w 0x3fc2cd405380a6 0x1834376407181ee 0xfa42cf86ec8197 0xa0401a80cb025e) (w 0x17f201ac05307d2 0x33a029c0f500e2 0xd41f480d1104e 0x69c1a18856806b)) (q (w 0xfc41f480350026 0x4ac2c340cb8086 0xdc02240cf8b4a 0xbc43f28037839e) (w 0xd420087b30a0a 0x1161f483e107ca 0x1ecc12e80710195 0x1141f48035019e))) (q (q (w 0xd3405287b6808b 0xc32038c9db02c2 0x3ea02dc05b0a96 0xd61f48035008a) (w 0x229a022c3690de1 0x32e2368417022a 0x17bc34282231311 0x1a04415815d079a)) (q (w 0x4c23d80cb0cbe 0x5c28684bb07e2 0xd428783f30f7a 0x229c49185e28197) (w 0x191423683cd125a 0x4c06580a90c76 0x5c28684bb07e2 0xd428783f30f7a))))) (q (q (q (q (w 0x94c30140cb81f6 0x32c2fc848108f6 0x32e01a850f07e6 0x32c067c03100f1) (w 0x4a065c3f10026 0x10541f140cf819e 0x98c06540d1914e 0x196c43b86628197)) (q (w 0x18c03a836081a7 0x3ae097860c81cb 0x167a076c91f0da9 0x3ae14080ed01d6) (w 0x20ac00b815d029d 0x12840b340f58912 0xfcc075847106c6 0x143c07d83f10026))) (q (q (w 0x98c28684c3116e 0x126a07bc0cb006a 0x10fc40b81c7023e 0x4263cb88a7002e) (w 0x18dc31884cd1051 0x3aa08ac6290c46 0x143c28684730986 0x32c07d803504c6)) (q (w 0xce436a40cb81ee 0x21f43da82aa81ef 0x1ed43ce411988da 0x4fe23981fa824f) (w 0x32c3d882710195 0x6fc3cc8a488287 0x122436283630a3a 0x21c42b4414980ea)))) (q (q (q (w 0x35a0a7c56d0ae2 0x52447b814f01be 0x5c3f2809b0712 0x73c0b6817702f2) (w 0x4c0db826b0386 0x574342409b8076 0x37e208897101af 0x247c20283a3006d)) (q (w 0x26c41980378fca 0x50c28181270152 0xfcc25d84bf0986 0x32c01d89c907e2) (w 0xe419e409b806a 0xe6413822912a6 0x1f940e780e50251 0x14c20280391366))) (q (q (w 0xe61f9803b07e2 0x7a404b800900c1 0x73c40d84b702f6 0x1f7c01b87e506aa) (w 0x11c422c80390806 0xb6428489c90232 0x32c1f8809b0076 0x7444124039806a)) (q (w 0x20cc0db814880c3 0x5c4e48329006e 0xec16c8039003e 0xd406583f10136) (w 0x20cc19c87e4803f 0x102c00f81d100c2 0x26c01d82d90072 0x73c3f2401f8196)))))) (q (q (q (q (q (w 0x26c00f803d1226 0x20cc0a2401f8196 0x7c2d080a903a2 0x84a00fc0cb07e6) (w 0xbec094403787e6 0x16641a1839107aa 0x4ac2d285b10b66 0x1f9201cc0430076)) (q (w 0xd0c137858d08d6 0x4c01c85870b22 0x26cc00f804300a6 0x20cc01b83f10076) (w 0x1f2a01cc0cb09e6 0x15ec2fe86071296 0xfc400984f30072 0xe60658833003e))) (q (q (w 0x20cc2bd812b0b35 0x1f742cc403d8196 0xa84095847b07de 0xec41980131226) (w 0x20cc42b406187e2 0x291c08889a88137 0x161c2b985790686 0xe401e809b00c2)) (q (w 0x32c01d8833006e 0x4c00f804300a6 0x1a8c2ee403787e2 0x70c30580168073) (w 0x14c01b81d10152 0xe4c2f6403d8196 0x2dc06380ef0bc2 0x1f9401c86c9007a)))) (q (q (q (w 0x5dc00b80a900ea 0x70c0e781d102ea 0xfc40098037036e 0x7c02980cb0076) (w 0xec09a8612803f 0x5a01bc0ff0bce 0x23ac2ae803983b6 0x156201ec0630bbe)) (q (w 0xec1308271039e 0x4d40948133007a 0x7c1f98037806e 0x1d401c8552807b) (w 0x3fc094813900c6 0xe601d857d0b0e 0xfcc01e85830af2 0xd443678534807b))) (q (q (w 0x15042a383df06a6 0xb3c169852b0002 0xd0c13783d5148e 0x15d42bf859101fe) (w 0x2ec06085830b0e 0xfcc1fc803d018a 0xc4021801f021e 0xda000c3f10026)) (q (w 0xfc400983f30176 0x130c0594037803e 0x8f4128850d0326 0x2dc35281d903ca) (w 0x15e407f803b0072 0xfcc01b85830b0e 0xe5a000c0350002 0x7741064037806e))))) (q (q (q (q (w 0xdc000403982c2 0x5c20880d68003 0x14243bb87bd1056 0x11ec31980f4806f) (w 0xdc054882b01be 0xf61f983f1006a 0xf41f183bb0555 0xfc41f980370986)) (q (w 0x4242504037806a 0xfc41f98037007b 0x14e0a387dc806f 0x14c47f8135072d) (w 0x115c1f880370026 0x21f42724053803e 0x14c000406188da 0x26e4da859080a7))) (q (q (w 0x187a060c4db1029 0x85404d80c1026a 0xfc4009869500a6 0x26e00f84570002) (w 0x6cc41584591191 0x5c496807311f2 0x5bc03c81750f7a 0x64a060c01309b6)) (q (w 0x11c414a800d0166 0x26c262801f08ae 0x1e2062c0350a1e 0xdd445340cb89b6) (w 0x31420b80cb0942 0x41f8801307e6 0x7c04d845700a6 0x110441580ca818b)))) (q (q (q (w 0xa241478207088e 0xfcc28780c1018a 0x41f88013006a 0x26c00f845700a6) (w 0x2a423d836a818b 0x8143d082ea81af 0x35c24580d100d6 0xfcc06285030196)) (q (w 0x14c00083f10026 0x1ae00f809b08ae 0x30406b897501a1 0x115c01a806b0a12) (w 0x4029801f0136 0x115c03c83f307e2 0x4c00084db00a6 0x17d2000c01f07e2))) (q (q (w 0x115c000857b026a 0x7c3f78001803e 0x17c01980e880a7 0x48409280090142) (w 0x1dec14980b10056 0x174076406b898e 0x401a812512c2 0x1ae4218409b803e)) (q (w 0x68c08581530ec6 0x278401c82af0d8a 0x1014091838901ba 0x70414782ed05e6) (w 0x12ec0a383f108ea 0xe61f98065033a 0xe423987b50da9 0xfc400983f3022a)))))))) (q (q (q (q (q (q (q (w 0x130c2878053028e 0x44b080370a1a 0x48a01cc01f006a 0xed415782f313c2) (w 0x71c202843108ea 0x57434e853b02f2 0xfc41f98039002e 0xd4287801f0002)) (q (w 0x1044191889a8073 0x24641f883f30072 0x7c0008961015e 0xe601a850d0986) (w 0xdc02981470eae 0x4286806b07e2 0x119a050c035003e 0x48c025805f0092))) (q (q (w 0x10dc207404981c2 0x11c414e872f0092 0xd8c02388b308da 0xe435e80a10e16) (w 0x4c1f98961015e 0x143c286806b07e2 0xe601a801f0002 0x3431b86e91129)) (q (w 0x11c407680070016 0x41f88013006a 0x3b2023c053028e 0x2740864049822a) (w 0xbb417980910246 0xe401980470092 0x143403584c3006e 0x4c01a83f30a1e)))) (q (q (q (w 0x51c00f800107e2 0x13c218403980a6 0x25c205817902da 0xbb4179808d0122) (w 0x11d2023c28f0526 0x140c178804701ee 0xcc01a83f107e6 0x223c25c40478002)) (q (w 0xa1414186290bee 0x24402882f48093 0x3b448f805d015a 0xd8c023887d0092) (w 0xcc128801f006a 0x61c13d40478002 0x34c30086710b7a 0x271c01781a10532))) (q (q (w 0x444168303064e 0x5c4b88089080e 0x6dc0e2838900c6 0x24435e82cd00a2) (w 0x37c17a8097080a 0x11c402e832f0152 0xd41f982e1056a 0xdc00f83f10026)) (q (w 0x22ca008c0010066 0xc44017c51d13ba 0xfc400980350daa 0x1d402981470002) (w 0x1ba4024404b8152 0x126003800b001a 0x5c03086c50095 0x5f406d8921073e))))) (q (q (q (q (w 0x3c4052822302ea 0x130c05880e906ce 0x4407687df0522 0xd41f98033008e) (w 0xdc024801f0002 0xba008c3f104a2 0x20e42b84047828e 0x2fa025c31b0ad2)) (q (w 0x101c1e1404f828e 0x13c18d804b029e 0xc442028389075e 0x19435e8013008e) (w 0x19c18d802e808f 0x21c1ac402f828e 0x1fdc0a98407036a 0x8f4211818303b2))) (q (q (w 0x3fc14e8437047e 0x1f1c2b485710aca 0x1af4009802f0ab6 0xbe023801707a2) (w 0x2dc06383c90bbd 0x11e07f81390252 0x184a025c1390be9 0x19c02580470272)) (q (w 0xf242ac40478026 0x5a025c0b7018e 0x18c03a80e51396 0x8fc0c1804b0252) (w 0x156c3e3856501fe 0x2a40178013008e 0x401a83f107e6 0x8b2017c03700a6)))) (q (q (q (w 0x186a023c001006a 0x1a4033803f0272 0xacc198811f002e 0x1234248831100ce) (w 0x15941378734807f 0xd8c245803f0ab6 0x1841b3833f146e 0xcb4261887d0162)) (q (w 0xbc02384030f6a 0xfcc01b80490022 0x14c00083f1006a 0x4600f803904a2) (w 0xbe2ef81390ab1 0xfc40088053019d 0x5d40bb8266806f 0x280c4de873307f6))) (q (q (w 0x344084843f08da 0xd41f883f3006e 0xde008801f0002 0x3c4157817d0861) (w 0x2c44a9803308a6 0x57420287cf0612 0x202c31980170726 0xfcc23d84a11056)) (q (w 0x7c000803507e2 0x147401b80a90022 0xc402981470086 0x461f880130022) (w 0x7c015800d0135 0x4401a850d098a 0x65441585d68057 0x18d42fb88470a86)))))) (q (q (q (q (q (w 0xde14280070016 0xdc14a822f0169 0x51c1f9802b015e 0x143c17688b700a6) (w 0x7c00083b7080a 0x4401a850d098a 0xae28187aa803f 0xde29185d10829)) (q (w 0x18c03a8963002d 0x8bc2e884f10566 0x12841db84050622 0xfcc054802b006e) (w 0xd400883b7080a 0x6541f8801f0002 0xc540008011076e 0x60008011076e))) (q (q (w 0x6540d4882b0209 0xfc41f9822f0ba2 0x13c2008c0430002 0x12b40138225094e) (w 0x20ac0fb401f8492 0x9e27884430892 0xae3d582450115 0x412f803512c1)) (q (w 0x178423d87dc806f 0xcd4100891f138a 0xdc20282ed0672 0x51c02182250026) (w 0xac12581030166 0xfc422b850f003e 0x131418a801104be 0x9c01a80010f56)))) (q (q (q (w 0xfc41f98457028e 0x3ea00fc3150086 0x4600f83150022 0x11ec25084711389) (w 0x139c13c850c803f 0x9e1db8001006a 0xbc44d082e70735 0xae1f884bf0d56)) (q (w 0x9d400989b30199 0xde221817305ae 0xe616b80cd0025 0x161c2c886cf0b15) (w 0xac01c80130176 0xfc41c483b7075a 0x11c420b4039804e 0xe44de835f0f42))) (q (q (w 0xac01b83b307e6 0xe241db8027075a 0x143a013c3f10002 0x401a802704f2) (w 0xd3a015c0a9076e 0x44015839d004e 0x422008c0010a52 0xfcc05483f108da)) (q (w 0x143c45a85c2804f 0x401a83f3004e 0x4240e38a02804f 0x5c1f883f301a2) (w 0x952015c0270912 0x63430e84ad04be 0xac250802500aa 0x9c23d8489002e))))) (q (q (q (q (w 0x54403c800107e6 0x437583f10022 0x9e076858e804b 0xae07d80f70501) (w 0xfcc030828513d1 0x18dc1d28894806f 0xac01cc1470c4e 0xfc41f980370212)) (q (w 0xd412f80250022 0xae15a800104ba 0x91a01bc12f0b75 0x1e1420881731192) (w 0xeaa01fc28f073e 0xfc2318047825e 0x122407d82810066 0x16bc37c85b28093))) (q (q (w 0xfcc1c58049025e 0x1261f8828f0152 0xba423d8705020d 0x4bc04b86cd0b5e) (w 0x1240e2873b08a6 0xcc48f84050712 0xfc401b80fb0502 0x51c12f80250022)) (q (w 0xac054800104ba 0x142425d828b0526 0x1b413d4037806a 0x246c26e829f0872) (w 0x186c33282d10626 0x16dc30b8613028e 0xfc3c0404988f6 0x247c20283890092)))) (q (q (q (w 0xfcc07d82810066 0x1844170828b0526 0x1fd415f403f87e2 0xb2400b4049852e) (w 0xfa025c06311d6 0x114310861d0a16 0x12ec01b86110c26 0x9400883f10a12)) (q (w 0x412e803504be 0x39a01bc02b0152 0x11c28e403f828e 0x102c03886c5007e) (w 0x11c4281801f011a 0xfcc1478293006e 0x97c012801107e2 0x2a4000825d028e))) (q (q (w 0x5c4078401f8056 0xd6c06c82230d12 0x2943dc89191306 0x1a944ed845906f6) (w 0xde1f881e30fda 0x1b340778493096d 0x1cec22988f9035e 0xfe01982f1031a)) (q (w 0x5a023c12f04ad 0x9a40db81bd007e 0xa043ef8255008e 0x11d4178803701f6) (w 0x94401280110a06 0x412e814704be 0x3ea01bc01f0056 0xdc43e803f81d6))))))) (q (q (q (q (q (q (w 0x97401a825f004a 0xafa01bc01f0002 0xfa023c297088a 0x412e825f006a) (w 0x3ec17f86d4809f 0x13c19480490096 0xdc306861d08f6 0x97c01580a9003e)) (q (w 0xd41f883f304ba 0x1f2200fc0250002 0x15f2015c98b08b2 0xc0418887650daa) (w 0x1448c802b0bbe 0x183c1f88611028e 0xfa015c60d07e6 0xa54023802b0f82))) (q (q (w 0x11b4238804b01ea 0x143426184bb0a1e 0x183c3068001003e 0xfc401a802507e6) (w 0x11407c80110c42 0x51c30886130c1e 0x1eca015c3f107e6 0x78c02d4037803e)) (q (w 0x18cc013856c807f 0x1d409c8135119a 0x60c0c680170152 0xdc015846d08e2) (w 0x7c287850d0986 0x9e01a8001004a 0x9c12484af0201 0x7c286800107e6)))) (q (q (q (w 0xf52013c025006a 0x1d427d82d1053e 0x1160098075046a 0x11433f85b90bd9) (w 0x1a8c01740458026 0x5b40da80630026 0x11400b88ef038a 0x9240ec83f10152)) (q (w 0x28da017c24d01e6 0x74c0e38017008a 0x3cc017847303f6 0x143c124824d03b2) (w 0xf401c802b0986 0xfcc01a801f0a1a 0x440128037004e 0x15aa017c3f10002))) (q (q (w 0x4fc287404583ea 0x143401e80390986 0x9c1f98035003e 0xfc40088025006e) (w 0x443628106808f 0xfcc1f88027007a 0x41228037028e 0x114c0074049805e)) (q (w 0xbcc4eb404b8316 0x74c023404f88ea 0x247c02588a1009e 0xf401c84c30a1e) (w 0x9c1f980350a1a 0xbc1f88011006e 0x7c02480251092 0x1d74022404b8002))))) (q (q (q (q (w 0x964267404f8d8a 0x13e0a38065009e 0xaca023c1c7008d 0x1a14022831b00ce) (w 0x56c02380a90e3a 0x13c00b818b001e 0x21240ec84af0096 0xbc0c180490496)) (q (w 0xe401581470d8a 0xd400f850d007a 0x9401b802707e6 0xae1f880010022) (w 0x1f41e981751241 0x78c3528185007e 0x9c01e80390056 0x44012801f006e))) (q (q (w 0x4600083f107e6 0x1af200fc0310025 0x16d2012c6f50006 0xc02140278d9a) (w 0xbe05385fe8057 0xc60a3852100ad 0x164201ac0811361 0x4b409985b11062)) (q (w 0x8a403740378ade 0x1043d4881a807b 0xec2f885910172 0x28c04f8037007a) (w 0xde01d81ed03b2 0xf609688270add 0xf601e88310b61 0x2e442b811b1025)))) (q (q (q (w 0xdc2c8803b0be2 0x2a43364037807a 0x176401b8075026e 0x45a01bc03d0b22) (w 0x19b201bc03704b6 0xfcc01b85b10262 0xdc02185a6806f 0x4433640378bb2)) (q (w 0x600080370586 0x19b400c81370b21 0x51c0f940018002 0x40a5861e806f) (w 0x17642448036807b 0xf42c840018002 0x10c00080e2806f 0xde01b866d0003))) (q (q (w 0x601b80010031 0xde02182c303e5 0x201ec74b0949 0xdc336403f838e) (w 0x23b441940378022 0x4f409d85910c3e 0x63368001026e 0x1214322804187e6)) (q (w 0x8e450180370cee 0x104322847b0d02 0x201fc03f006e 0xfc340847b0152) (w 0xf40fe4001806e 0xf60018000806f 0x15da01fc13d0b11 0xa1c0e4858f08fa)))))) (q (q (q (q (q (w 0x11600885e88083 0x11e2f785250bd1 0x12632f85250cb1 0x13cc0d285251161) (w 0xc2025c017029a 0x12c0a340318a4a 0x1bac0a3404b833a 0x12e008804b009f)) (q (w 0x51a018c0310cd1 0x6dc296405183a2 0x7b4004819680a7 0x51c01d8055895a) (w 0x1c6c2a481eb0a92 0x6740a3803b0022 0x1540f5405180a2 0x4a02ac1470076))) (q (q (w 0x1c8c02a800307b2 0x7640ce803b09e6 0x1440a3826d0422 0xc115871a8007) (w 0x44028814704da 0x17fc29086088007 0x944025823a80a3 0x14428881d90006)) (q (w 0xc0a3825d09e6 0x57c17240518022 0x7a40f580ab097e 0x51c01d871b04ba) (w 0xe001801100a2 0x472028ca190001 0x642994055836e 0xb6a02bc011033a)))) (q (q (q (w 0x15c0ea8a1b02fa 0x15e0088189028e 0x16e28a851108a9 0x12c02d82d114a5) (w 0x51c279803100ae 0x1d4025805280b7 0x604529405380ae 0x13cc03a85150932)) (q (w 0x16c2348053028e 0xc600880570062 0x17fa029c2fd1359 0x51a02bc6050a4a) (w 0x3fc024405b839e 0x674001805300ae 0x77c1208031028e 0x4025851100ae))) (q (q (w 0xc02980310a92 0x1260088147033a 0xec0188011008d 0x1260248047828e) (w 0x14438784bf02bd 0xc025851100ae 0x12412e82510062 0xe0088047028e)) (q (w 0xc01880110e35 0x4402d85328007 0xc6008819d0032 0x440a382610d3d) (w 0x11c293826c808f 0x51c0ce80190062 0x120c0a340318022 0xc00880310e36))))) (q (q (q (q (w 0x1c8c02a8036808f 0x11c39c81470076 0xc438d87710306 0x1ada024c0030022) (w 0x6740a3804904ba 0x44018871b0006 0x144c43f87d68093 0x1c6c001846d0a2a)) (q (w 0xc4391873902ae 0x101c0a3803b0022 0x1ca001c0470092 0x5c38d870d009e) (w 0xc600881470006 0xc40018987002d 0x1cc1394031828e 0xc00b825d0e36))) (q (q (w 0xc600881470062 0x70c0188913028d 0xe0a38003002e 0x4415240318a3a) (w 0x1260be80f0808f 0x14ca01fc03f0af9 0x8400c404b89f2 0x13e00188ae8043)) (q (w 0x105a028c4110001 0x130c0004053893e 0x15e24f841480ab 0x202dc00305f1) (w 0x127c16b405d86b2 0x18616c800080bf 0x7a021c49f0085 0x884000401f893e)))) (q (q (q (w 0xe00188ac80c7 0x2032c3150001 0x66c0004027804e 0x19e09880448003) (w 0x177c13081c90031 0x1662034c0110ed2 0x112033c06900ce 0x19e0338579026e)) (q (w 0x19c2ac813b0089 0x19e494862c808b 0x1a6003800b001a 0x1e003800b00cd) (w 0x2e00c8021106d 0x3a020c0410061 0x7341d4809300b2 0x1ae12d827080cf))) (q (q (w 0x245a036c47f0ccd 0x13f4001406f82ea 0x19a4335847700de 0xe4ad8a310076) (w 0x72c13980fd1259 0x260440b40038006 0xfda037c43f10c6 0x4400c403d807a)) (q (w 0x8ac000827280e3 0x1ce00880d48003 0x1a435740018002 0x714019807f012a) (w 0x1d600c803d009a 0xec41db80191462 0x82a000c00100ca 0x19648882c90616))))))))) (q (q (q (q (q (q (w 0xc203cc13b0ad9 0x4f430e407d846e 0x21e266816a8103 0x9ca02fc05f0061) (w 0x22619581cb119e 0x22e1fc80c30a65 0x5c1fc89f70a65 0x7c4045807908fa)) (q (w 0x1ec525407987f2 0x22e22c850880f7 0x24c1d480591251 0x7c403d829b06e6) (w 0x124481407b87f2 0xb414680b1079e 0xfe40f880330536 0x1ea024c1c706e6))) (q (q (w 0xfe40f88007002a 0x1c0068208800f 0xa6c019802d0092 0xfe40e381f106e6) (w 0x562648030800f 0xb603780570415 0x1260298817114d 0x8e0ba81790045)) (q (w 0x634250843f0091 0xb4415404990c6 0x20ea016c049114e 0xfc400c82270046) (w 0x9601280308047 0x1ac139899b0bfd 0xec02280b9039e 0x35434f85890a66)))) (q (q (q (w 0xfd404c803c8077 0x1261f8865901fe 0x275423d80370cd5 0xac024804f0c7a) (w 0xde1f883f5007a 0xdc2ff802d0061 0xf4015803b0032 0xea016c3f107ea)) (q (w 0xfd41f8803d1476 0xb61f8802d0bd2 0x199c2f480230cdd 0xec26884d50992) (w 0x8e1fa83f1007a 0x8c01681c50099 0xfd401e803b0032 0x114c494402387e2))) (q (q (w 0x23a016c01903e2 0x7c402c80770066 0x640f881c5054a 0xfc400c89f707e2) (w 0xb4019801c806f 0x6c0f882a5006e 0x282200ec3f10046 0x11ec2408081000e)) (q (w 0xac00d8015120e 0xfc40118019007a 0x8bc0d6400787ea 0xfc400d801d000e) (w 0x1c01480d4800f 0x24c4017400787e2 0x7614b8086802b 0x352011c00707ed))))) (q (q (q (q (w 0x1c1c783890e4e 0x2ec4bc40298022 0xa40038013026e 0xae15480308053) (w 0x7600e80510ec1 0xb601786eb01a9 0x11e400b80890cd5 0x743334017890e)) (q (w 0xf406a8533002e 0x86405e802d0062 0x1b0c02281370cde 0xa400380850026) (w 0x1d3400180d4802f 0x1b0c09b80170056 0x4400380850026 0x5e008803f0007))) (q (q (w 0x1a7c29982610081 0x133400886eb072e 0x5c00385850b26 0x1c02f40038006) (w 0x1cc0258002802f 0x7c01840038022 0x76a00ec043000e 0x1fc164401f80fe)) (q (w 0x7c400180190046 0x12ac20382d48053 0x1141a180c703be 0xfb4011801f1446) (w 0x146400180190052 0x1c009801d0a36 0x574005402383e2 0xc00c80070666)))) (q (q (q (w 0xfb40ef82d48053 0x1141a180c70052 0x11dc483801f1446 0x8c50480530902) (w 0x7428d80030032 0x760f880070026 0xdbc3dd81130191 0x1c0e6832b0016)) (q (w 0x2e001801900fe 0x26ec00e805b1219 0x19c0048198803f 0x2600187bb0656) (w 0x640f8802103b5 0x7402180168047 0x241c0058080802f 0x1e4486848508f2))) (q (q (w 0x7e00f801d002e 0x1b442584790eb5 0x7c33381f1002e 0xa00bc011003a) (w 0xc038801713ee 0x6e00d8002802f 0x7600180070045 0x640e2815d0365)) (q (w 0xc00381f10042 0x640058008803f 0x22c03040098006 0x11c03a805507d6) (w 0x640e281b1002e 0xc00381f10042 0x7400f800900fa 0xf400981ad099a)))))) (q (q (q (w 0x540348017008e 0xc00381f10042 0x2600d80170002 0x1c4a08039001d) (w 0x20c1fe80268017 0x3e142840b0592 0x67c0dc838d0281 0x4c48a84bb004a)) (q (w 0x1e0c1218237000e 0x2c1ca8083038e 0x194000800700ba 0x11c01e8035001e) (w 0x6400b8009003e 0x3403140018006 0x11c00b8001000a 0x600180190012))) (q (q (w 0x194154806d0061 0x135c1528035001e 0x5c01e801f0cce 0x192c00480030032) (w 0x2437580070002 0x22 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h31 h79 h84 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1366 u31 31) u155 155),(R u111 Z2463 111),Z4059⟩,⟨Z342,(R u98 (R u65 Z1692 65) 98),(R u63 Z2820 63),Z4162⟩,⟨Z638,(R (R Z1983 u47 47) u167 167),(R u126 Z3220 126),Z638⟩,⟨(R u84 Z1021 84),(R u111 Z2207 111),Z3927,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z126 65),Z1427,(R Z2616 u179 179),Z4077⟩,⟨(R u65 Z443 65),Z1766,Z2920,(R u65 Z443 65)⟩,⟨(R Z720 u80 80),Z2040,(R u63 Z3270 63),(R Z720 u80 80)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2254,Z3949,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1473 u31 31) u157 157),Z2681,Z4109⟩,⟨(R u15 Z525 15),(R u98 Z1836 98),Z2994,(R u15 Z525 15)⟩,⟨(R u16 Z791 16),Z2065,Z3742,(R u16 Z791 16)⟩,⟨Z1202,Z2275,Z4018,Z1202⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u126 Z1542 126),(R (R Z2748 u119 119) u125 125),(R Z4130 u109 109)⟩,⟨Z606,Z1905,(R Z3094 u188 188),Z606⟩,⟨(R u84 Z952 84),(R u98 Z2160 98),Z3906,(R u84 Z952 84)⟩,⟨Z1273,(R u126 Z2367 126),Z4037,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1389 u95 95) u123 123),Z2499,Z4063⟩,⟨(R Z352 u79 79),(R u98 Z1730 98),(R u63 Z2826 63),(R Z352 u79 79)⟩,⟨(R (R Z667 u79 79) u109 109),(R u111 Z1995 111),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R (R Z667 u79 79) u109 109)⟩,⟨Z1038,Z2223,Z3931,Z1038⟩⟩,⟨⟨(R u65 Z130 65),(R u84 Z1437 84),Z2636,(R Z4084 u109 109)⟩,⟨(R u65 Z450 65),Z1781,(R Z2935 u185 185),(R u65 Z450 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2046,(R u63 Z3274 63),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1158,Z2258,Z3953,Z1158⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1495 u95 95) u125 125),(R u84 Z2691 84),(R Z4114 u109 109)⟩,⟨Z541,(R u98 Z1841 98),(R u63 Z3019 63),Z541⟩,⟨(R u16 Z795 16),Z2093,Z3774,(R u16 Z795 16)⟩,⟨Z1216,Z2285,Z4022,Z1216⟩⟩,⟨⟨Z310,(R (R Z1628 u31 31) u160 160),Z2753,Z4136⟩,⟨(R Z613 u80 80),(R u98 Z1938 98),Z3117,(R Z613 u80 80)⟩,⟨Z962,Z2170,Z3912,Z962⟩,⟨(R (R Z1282 u81 81) u90 90),(R u126 Z2371 126),Z4041,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z1394,Z2525,Z4068⟩,⟨(R Z401 u80 80),(R u98 Z1736 98),Z2901,(R Z401 u80 80)⟩,⟨(R u16 Z687 16),Z2011,(R u63 Z3232 63),(R u16 Z687 16)⟩,⟨Z1069,Z2231,Z3937,Z1069⟩⟩,⟨⟨Z176,(R Z1443 u90 90),(R (R Z2645 u119 119) u123 123),Z4094⟩,⟨Z498,Z1795,Z2948,Z498⟩,⟨(R u16 (R u15 Z781 15) 16),Z2053,Z3328,(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2265,Z3958,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1500,(R Z2721 u181 181),Z4119⟩,⟨Z548,Z1866,(R u63 Z3029 63),Z548⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u34 Z2128 34),Z3868,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u84 Z1226 84),(R (R Z2299 u47 47) u173 173),Z4026,(R u84 Z1226 84)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u126 Z2787 126),Z4141⟩,⟨(R Z617 u80 80),(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128),(R Z617 u80 80)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2193 u47 47) u171 171),Z3916,(R u84 (R u82 Z999 82) 84)⟩,⟨(R u18 Z1303 18),(R u127 (R u111 Z2414 111) 127),Z4047,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1404,(R u34 (R u18 Z2551 18) 34),Z4073⟩,⟨(R u1 Z417 1),Z1751,(R (R Z2909 u119 119) u128 128),(R u1 Z417 1)⟩,⟨Z715,Z2020,(R u63 Z3238 63),Z715⟩,⟨(R (R Z1074 u81 81) u86 86),Z2242,Z3944,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z187 84),Z1464,Z2664,Z4103⟩,⟨(R u15 Z518 15),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),(R u15 Z518 15)⟩,⟨(R u16 (R u15 Z785 15) 16),Z2057,Z3632,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1184,Z2269,Z3995,Z1184⟩⟩,⟨⟨Z275,Z1508,Z2733,(R Z4124 u109 109)⟩,⟨(R Z560 u79 79),Z1888,(R u63 Z3036 63),(R Z560 u79 79)⟩,⟨(R u84 Z948 84),(R u98 Z2151 98),Z3901,(R u84 Z948 84)⟩,⟨Z1235,Z2330,Z4031,Z1235⟩⟩,⟨⟨Z330,(R u34 (R u1 Z1666 1) 34),(R u63 Z2811 63),Z4156⟩,⟨Z628,Z1959,(R u63 Z3137 63),Z628⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2198,Z3923,(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1356,Z2435,Z4053,Z1356⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1367 u31 31) u155 155),(R u111 Z2466 111),Z4060⟩,⟨Z345,(R u98 (R u65 Z1694 65) 98),(R u63 Z2821 63),Z4163⟩,⟨Z650,(R (R Z1984 u47 47) u167 167),(R u126 Z3221 126),Z650⟩,⟨Z1023,(R u111 Z2209 111),Z3928,Z1023⟩⟩,⟨⟨(R u65 Z127 65),(R u84 Z1428 84),(R Z2619 u179 179),Z4080⟩,⟨(R u65 Z446 65),Z1770,Z2930,(R u65 Z446 65)⟩,⟨(R Z721 u80 80),Z2041,(R u63 Z3271 63),(R Z721 u80 80)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2255,Z3950,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z213 1),Z1478,(R u84 Z2682 84),Z4110⟩,⟨(R u15 Z529 15),(R u98 Z1837 98),(R u126 Z2997 126),(R u15 Z529 15)⟩,⟨(R u16 Z792 16),Z2076,Z3756,(R u16 Z792 16)⟩,⟨(R u84 Z1213 84),Z2281,Z4019,(R u84 Z1213 84)⟩⟩,⟨⟨Z300,(R (R Z1547 u86 86) u90 90),(R (R Z2750 u119 119) u125 125),(R Z4131 u109 109)⟩,⟨Z607,(R u98 Z1932 98),(R Z3096 u188 188),Z607⟩,⟨(R u84 Z953 84),(R u98 Z2161 98),Z3907,(R u84 Z953 84)⟩,⟨Z1274,Z2368,Z4038,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1390 u95 95) u123 123),Z2511,Z4065⟩,⟨Z392,(R u98 Z1731 98),Z2859,Z392⟩,⟨(R (R Z668 u79 79) u109 109),(R u111 Z1999 111),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R (R Z668 u79 79) u109 109)⟩,⟨Z1063,Z2226,Z3934,Z1063⟩⟩,⟨⟨Z139,(R u84 Z1438 84),(R (R Z2641 u119 119) u123 123),Z4085⟩,⟨(R u65 Z452 65),Z1791,(R Z2938 u185 185),(R u65 Z452 65)⟩,⟨(R u16 (R u15 Z778 15) 16),Z2047,Z3317,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1167,Z2259,Z3955,Z1167⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1496 u95 95) u125 125),(R u84 Z2692 84),Z4115⟩,⟨Z542,Z1850,(R u63 Z3023 63),Z542⟩,⟨(R u16 Z796 16),Z2106,Z3842,(R u16 Z796 16)⟩,⟨Z1217,Z2295,Z4023,Z1217⟩⟩,⟨⟨(R u15 Z314 15),Z1643,Z2757,Z4137⟩,⟨(R Z614 u80 80),(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),(R Z614 u80 80)⟩,⟨Z963,Z2185,Z3913,Z963⟩,⟨(R (R Z1283 u81 81) u90 90),(R u126 Z2374 126),Z4044,(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1398,(R (R Z2537 u81 81) u114 114),(R Z4069 u109 109)⟩,⟨(R Z403 u80 80),(R u98 Z1739 98),Z2904,(R Z403 u80 80)⟩,⟨Z702,Z2013,(R u63 Z3233 63),Z702⟩,⟨(R (R Z1070 u81 81) u86 86),Z2233,Z3938,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z184 84),Z1447,(R (R Z2646 u119 119) u123 123),Z4096⟩,⟨(R (R Z509 u66 66) u90 90),Z1796,(R (R Z2959 u123 123) u125 125),(R (R Z509 u66 66) u90 90)⟩,⟨(R u16 (R u15 Z782 15) 16),Z2054,Z3488,(R u16 (R u15 Z782 15) 16)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2266,Z3959,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1501,(R Z2722 u181 181),Z4120⟩,⟨Z554,Z1867,(R u63 Z3030 63),Z554⟩,⟨Z917,(R u34 Z2134 34),Z3895,Z917⟩,⟨(R u84 Z1227 84),(R (R Z2300 u47 47) u173 173),Z4028,(R u84 Z1227 84)⟩⟩,⟨⟨Z319,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u126 Z2793 126),Z4153⟩,⟨Z618,(R u98 Z1950 98),(R Z3123 u128 128),Z618⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2195 u47 47) u171 171),Z3918,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1341,(R u127 (R u111 Z2416 111) 127),Z4048,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1413,(R u34 (R u18 Z2561 18) 34),Z4074⟩,⟨(R u65 Z434 65),Z1754,(R (R Z2910 u119 119) u128 128),(R u65 Z434 65)⟩,⟨Z716,Z2021,(R u63 Z3241 63),Z716⟩,⟨(R u18 Z1087 18),Z2250,Z3945,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1469 u31 31) u157 157),Z2678,(R Z4104 u109 109)⟩,⟨(R u15 Z519 15),(R u98 Z1827 98),Z2965,(R u15 Z519 15)⟩,⟨(R u16 (R u15 Z786 15) 16),Z2059,Z3633,(R u16 (R u15 Z786 15) 16)⟩,⟨Z1190,Z2270,Z3999,Z1190⟩⟩,⟨⟨Z282,Z1529,Z2736,(R Z4127 u109 109)⟩,⟨(R Z564 u79 79),Z1894,(R u63 Z3037 63),(R Z564 u79 79)⟩,⟨(R u84 Z949 84),(R u98 Z2152 98),Z3902,(R u84 Z949 84)⟩,⟨Z1236,Z2331,Z4032,Z1236⟩⟩,⟨⟨Z332,(R u34 (R u1 Z1668 1) 34),(R u63 Z2814 63),Z4158⟩,⟨(R u15 Z631 15),Z1971,(R u63 Z3138 63),(R u15 Z631 15)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2200,Z3924,(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1357,(R u16 Z2448 16),Z4054,Z1357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1370,(R (R Z2487 u80 80) u128 128),Z4061⟩,⟨(R Z347 u79 79),(R u98 (R u65 Z1695 65) 98),(R u63 Z2823 63),Z4165⟩,⟨Z652,Z1985,(R u126 Z3222 126),Z652⟩,⟨Z1025,(R u111 Z2214 111),Z3929,Z1025⟩⟩,⟨⟨(R u65 Z128 65),(R u84 Z1429 84),(R Z2620 u179 179),Z4081⟩,⟨(R u65 Z447 65),Z1779,(R Z2933 u185 185),(R u65 Z447 65)⟩,⟨(R Z723 u80 80),Z2043,(R u63 Z3272 63),(R Z723 u80 80)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2256,(R Z3951 u109 109),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z221 65),Z1490,(R u84 Z2683 84),Z4111⟩,⟨(R u15 Z530 15),(R u98 Z1839 98),(R u126 Z3003 126),(R u15 Z530 15)⟩,⟨(R u16 Z793 16),Z2077,Z3765,(R u16 Z793 16)⟩,⟨(R u84 Z1214 84),Z2282,Z4020,(R u84 Z1214 84)⟩⟩,⟨⟨(R u15 Z308 15),Z1606,(R Z2751 u125 125),Z4133⟩,⟨Z611,(R u98 Z1936 98),Z3111,Z611⟩,⟨Z960,(R u98 Z2163 98),(R Z3908 u109 109),Z960⟩,⟨Z1277,(R u126 Z2369 126),Z4039,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1392 u95 95) u123 123),Z2512,Z4066⟩,⟨Z398,(R u98 Z1732 98),Z2897,Z398⟩,⟨(R (R Z670 u79 79) u109 109),(R u111 Z2002 111),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R (R Z670 u79 79) u109 109)⟩,⟨Z1064,Z2229,Z3935,Z1064⟩⟩,⟨⟨Z172,Z1439,(R (R Z2642 u119 119) u123 123),Z4086⟩,⟨Z455,Z1792,Z2946,Z455⟩,⟨(R u16 (R u15 Z779 15) 16),Z2051,Z3318,(R u16 (R u15 Z779 15) 16)⟩,⟨(R Z1176 u95 95),Z2261,Z3956,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1497 u95 95) u125 125),(R u84 Z2693 84),Z4116⟩,⟨Z546,Z1852,(R u63 Z3024 63),Z546⟩,⟨(R u16 Z797 16),(R Z2112 u109 109),Z3848,(R u16 Z797 16)⟩,⟨Z1218,Z2296,(R Z4024 u109 109),Z1218⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1654 u95 95) u128 128),(R u126 Z2781 126),Z4138⟩,⟨Z615,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z615⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2191 u47 47) u171 171),Z3914,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u126 Z2375 126),Z4045,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1400,(R (R Z2538 u81 81) u114 114),Z4070⟩,⟨(R Z404 u80 80),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2906 u119 119) u128 128),(R Z404 u80 80)⟩,⟨Z704,Z2016,(R u63 Z3234 63),Z704⟩,⟨(R (R Z1071 u81 81) u86 86),Z2235,Z3941,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨Z185,Z1452,Z2647,Z4098⟩,⟨(R (R Z510 u66 66) u90 90),Z1798,(R (R Z2960 u123 123) u125 125),(R (R Z510 u66 66) u90 90)⟩,⟨(R u16 (R u15 Z783 15) 16),Z2055,Z3495,(R u16 (R u15 Z783 15) 16)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2267,Z3981,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1502,(R Z2724 u181 181),Z4121⟩,⟨Z558,Z1872,(R u63 Z3031 63),Z558⟩,⟨Z934,(R u98 Z2145 98),Z3896,Z934⟩,⟨Z1228,(R (R Z2302 u47 47) u173 173),Z4029,Z1228⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1658 u80 80) u128 128),(R (R Z2802 u86 86) u114 114),Z4154⟩,⟨(R u15 Z621 15),Z1955,(R u63 Z3135 63),(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2196 u47 47) u171 171),Z3920,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1343,(R u127 (R u111 Z2425 111) 127),Z4050,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u84 Z1425 84),Z2594,Z4075⟩,⟨(R u65 Z437 65),Z1763,(R Z2911 u128 128),(R u65 Z437 65)⟩,⟨Z717,Z2025,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z717⟩,⟨Z1129,Z2252,Z3946,Z1129⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1470 u31 31) u157 157),Z2679,Z4105⟩,⟨Z522,(R u98 Z1828 98),(R Z2990 u62 62),Z522⟩,⟨(R u16 (R u15 Z787 15) 16),Z2060,Z3639,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1191,Z2271,Z4005,Z1191⟩⟩,⟨⟨Z288,(R u126 Z1530 126),Z2745,(R Z4128 u109 109)⟩,⟨Z595,(R Z1900 u109 109),(R Z3092 u188 188),Z595⟩,⟨(R u84 Z950 84),(R u98 Z2154 98),Z3903,(R u84 Z950 84)⟩,⟨Z1247,Z2333,Z4034,Z1247⟩⟩,⟨⟨Z333,(R u34 (R u1 Z1669 1) 34),(R u63 Z2815 63),Z4159⟩,⟨(R u15 Z633 15),(R (R Z1979 u47 47) u167 167),(R u63 Z3139 63),(R u15 Z633 15)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u111 Z2201 111),Z3925,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1363 u31 31) u155 155),(R (R Z2456 u47 47) u176 176),(R Z4055 u109 109),(R (R Z1363 u31 31) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1381,Z2488,Z4062⟩,⟨(R Z348 u79 79),(R u34 (R Z1729 u2 2) 34),(R u63 Z2824 63),(R Z348 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),(R u111 Z1989 111),(R u126 Z3223 126),(R (R Z666 u79 79) u109 109)⟩,⟨Z1037,(R Z2220 u123 123),(R Z3930 u109 109),Z1037⟩⟩,⟨⟨(R u65 Z129 65),Z1430,Z2624,Z4082⟩,⟨(R u65 Z449 65),Z1780,(R Z2934 u185 185),(R u65 Z449 65)⟩,⟨(R u15 Z735 15),Z2044,(R u63 Z3273 63),(R u15 Z735 15)⟩,⟨Z1156,Z2257,Z3952,Z1156⟩⟩,⟨⟨(R u65 Z225 65),(R Z1494 u95 95),Z2690,Z4112⟩,⟨(R u15 Z531 15),(R u98 Z1840 98),(R (R Z3015 u90 90) u114 114),(R u15 Z531 15)⟩,⟨(R u16 Z794 16),Z2083,Z3773,(R u16 Z794 16)⟩,⟨(R u84 Z1215 84),Z2284,Z4021,(R u84 Z1215 84)⟩⟩,⟨⟨(R u15 Z309 15),(R u16 Z1620 16),(R (R Z2752 u119 119) u125 125),Z4135⟩,⟨(R Z612 u80 80),(R u98 Z1937 98),Z3113,(R Z612 u80 80)⟩,⟨Z961,Z2166,Z3909,Z961⟩,⟨Z1280,Z2370,(R Z4040 u109 109),Z1280⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1393 u95 95) u123 123),Z2513,Z4067⟩,⟨(R Z400 u80 80),(R u98 Z1735 98),Z2898,(R Z400 u80 80)⟩,⟨Z671,(R Z2007 u119 119),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z671⟩,⟨Z1065,Z2230,Z3936,Z1065⟩⟩,⟨⟨(R u84 Z175 84),(R u84 Z1440 84),(R Z2643 u119 119),Z4092⟩,⟨Z486,Z1794,Z2947,Z486⟩,⟨(R u16 (R u15 Z780 15) 16),Z2052,Z3325,(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2262,Z3957,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),Z2700,Z4118⟩,⟨Z547,Z1854,(R u63 Z3025 63),Z547⟩,⟨(R u18 (R u1 Z840 1) 18),Z2117,Z3866,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u84 Z1225 84),(R (R Z2297 u47 47) u173 173),Z4025,(R u84 Z1225 84)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2782,Z4139⟩,⟨(R Z616 u80 80),(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128),(R Z616 u80 80)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2192 u47 47) u171 171),Z3915,(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2377 u109 109),Z4046,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1401,(R (R Z2539 u81 81) u114 114),Z4071⟩,⟨(R Z405 u80 80),Z1746,(R (R Z2907 u119 119) u128 128),(R Z405 u80 80)⟩,⟨Z706,Z2019,(R u63 Z3237 63),Z706⟩,⟨(R (R Z1072 u81 81) u86 86),Z2240,Z3943,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z186 84),Z1453,Z2652,Z4100⟩,⟨Z512,Z1799,(R (R Z2961 u123 123) u125 125),Z512⟩,⟨(R u16 (R u15 Z784 15) 16),Z2056,Z3496,(R u16 (R u15 Z784 15) 16)⟩,⟨Z1182,Z2268,Z3987,Z1182⟩⟩,⟨⟨(R u65 Z239 65),Z1503,Z2732,Z4122⟩,⟨(R Z559 u79 79),Z1881,(R u63 Z3035 63),(R Z559 u79 79)⟩,⟨Z935,(R u98 Z2148 98),Z3900,Z935⟩,⟨(R Z1232 u86 86),Z2329,Z4030,(R Z1232 u86 86)⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1663 1) 34),(R u63 Z2808 63),Z4155⟩,⟨(R u15 Z622 15),Z1958,(R u63 Z3136 63),(R u15 Z622 15)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u111 Z2197 111),Z3922,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1344,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4052,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1426,(R Z2615 u179 179),Z4076⟩,⟨(R u65 Z440 65),Z1764,Z2912,(R u65 Z440 65)⟩,⟨(R Z719 u80 80),Z2031,(R u63 Z3269 63),(R Z719 u80 80)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2253,Z3948,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1471 u31 31) u157 157),(R u84 Z2680 84),Z4108⟩,⟨(R u15 Z524 15),(R u98 Z1829 98),(R u126 Z2992 126),(R u15 Z524 15)⟩,⟨(R u16 Z790 16),Z2064,Z3644,(R u16 Z790 16)⟩,⟨Z1192,Z2273,Z4017,Z1192⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u126 Z1536 126),(R (R Z2747 u119 119) u125 125),(R Z4129 u109 109)⟩,⟨Z600,(R Z1904 u109 109),(R Z3093 u188 188),Z600⟩,⟨(R u84 Z951 84),(R u98 Z2157 98),Z3905,(R u84 Z951 84)⟩,⟨Z1248,(R Z2355 u62 62),Z4035,Z1248⟩⟩,⟨⟨Z336,(R u98 (R u65 Z1689 65) 98),(R u63 Z2817 63),Z4160⟩,⟨(R u15 Z634 15),(R (R Z1982 u47 47) u167 167),(R u63 Z3140 63),(R u15 Z634 15)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u111 Z2203 111),Z3926,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R Z1364 u31 31) u155 155),(R u111 Z2462 111),Z4056,(R (R Z1364 u31 31) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
