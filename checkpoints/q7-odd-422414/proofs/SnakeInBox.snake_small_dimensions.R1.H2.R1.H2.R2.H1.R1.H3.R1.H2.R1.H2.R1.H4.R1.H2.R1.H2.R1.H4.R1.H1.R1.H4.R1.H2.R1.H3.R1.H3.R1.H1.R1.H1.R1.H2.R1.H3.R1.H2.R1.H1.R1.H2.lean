import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15435874339) (lf 90119) (lf 90119)) (lf 102816082665643) (lf 1728595) (lf 206716307046488)) (node (node (lf 13892968583) (lf 128656685744206) (lf 13892968583) (lf 13892968583)) (lf 102816619602099) (lf 121510733439131) (lf 3309867)) (node (lf 119307280490633) (lf 4094074909) (lf 1612345848116297798) (lf 3490145)) (node (lf 88521156264080) (lf 58829979623499) (lf 9298240007367613317292) (lf 86871619387416))) (node (node (node (lf 1237127) (lf 14362722350) (lf 1237127) (lf 1237127)) (lf 4094042157) (lf 5704933397) (lf 139104597409980)) (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 8389369941) (lf 3408183)) (node (lf 50029859659795) (lf 21475328048) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 1482921) (lf 1679437) (lf 132506722107568) (lf 86871887822876))) (node (node (node (lf 5033517067) (lf 15369420854) (lf 5033517067) (lf 5033517067)) (lf 166029410254886) (lf 14564384967) (lf 3449251)) (node (node (lf 46732801122323) (lf 16913309820) (lf 46732801122323) (lf 46732801122323)) (lf 101717107974297) (lf 778331) (lf 3506497)) (node (lf 120407194820755) (lf 56630151028807) (lf 1630362445917470794) (lf 3449251)) (node (lf 88859811120682653817520134) (lf 15906480269) (lf 66528306159701) (lf 138548935098396))) (node (node (node (lf 918828891648401546) (lf 133053390143546) (lf 918828891648401546) (lf 918828891648401546)) (lf 91882494582086001678942224) (lf 136903762043033) (lf 3490077)) (node (lf 10256524826167014998022) (lf 103916399648939) (lf 106993846205060452603936802) (lf 3490127)) (node (lf 8117414157133615939724) (lf 7047159881) (lf 68727060930605) (lf 85771570872336)) (node (lf 15637749927) (lf 7583965263) (lf 2040051) (lf 136350046027806)))) (node (node (node (node (lf 1335431) (lf 16107044899) (lf 1335431) (lf 1335431)) (lf 102816082649227) (lf 120410953392339) (lf 68727329366077)) (node (node (lf 927837190414745734) (lf 138552290541646) (lf 927837190414745734) (lf 927837190414745734)) (lf 133603213631667) (lf 990912328639266970) (lf 3440943)) (node (lf 7969714099905612644488) (lf 8389107741) (lf 128108608643239) (lf 3309923)) (node (lf 417827) (lf 58829174300683) (lf 62129722499121) (lf 100065759117336))) (node (node (node (lf 9740205152083657170950) (lf 126455514972206) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686315) (lf 14564368595) (lf 3129438)) (node (node (lf 5570453523) (lf 138553095848026) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 8389369885) (lf 3522871)) (node (lf 50031738707979) (lf 680003) (lf 132506789404841) (lf 3375473)) (node (lf 1876149) (lf 5167996941) (lf 64329148555315) (lf 100066027552796))) (node (node (node (lf 1269899) (lf 133053121708086) (lf 1269899) (lf 1269899)) (lf 96768768688294) (lf 14430134423) (lf 3383707)) (node (node (lf 117108525670547) (lf 136354877866086) (lf 117108525670547) (lf 117108525670547)) (lf 1116994424628740264) (lf 6376087583) (lf 3195205)) (node (lf 120409073868947) (lf 118210990497927) (lf 130307900137643) (lf 3375485)) (node (lf 100617059360903) (lf 12322848423588720623686) (lf 68727597867061) (lf 100066161770526))) (node (node (node (lf 13892722827) (lf 1753155) (lf 13892722827) (lf 13892722827)) (lf 132503030849681) (lf 977398781112287384) (lf 3490079)) (node (lf 87421443301511) (lf 103366643826858) (lf 1876069) (lf 3277139)) (node (lf 157232243359766) (lf 15638012103) (lf 139104396091627) (lf 102264245534736)) (node (lf 15637749897) (lf 5436448785) (lf 1990887) (lf 12214255651)))) (node (node (node (node (lf 89070240874630) (lf 16643981347) (lf 89070240874630) (lf 89070240874630)) (lf 6862972516324592599178) (lf 133605361344659) (lf 1711436585663037500)) (node (node (lf 1225023082331250696) (lf 15436791910) (lf 1225023082331250696) (lf 1225023082331250696)) (lf 8929061901273685835922) (lf 120410617757850) (lf 3211569)) (node (lf 7969822190145161560200) (lf 103916399599773) (lf 1908841) (lf 3178857)) (node (lf 1466531) (lf 129207314784459) (lf 1657386792527724592) (lf 119856968712216))) (node (node (node (lf 110511187435657) (lf 136351119769646) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 16443449557) (lf 3219847)) (node (node (lf 14161191059) (lf 15705350250) (lf 14161191059) (lf 14161191059)) (lf 30239992635415) (lf 139103053766861) (lf 3506491)) (node (lf 102815008792731) (lf 11953940565911115726914) (lf 132506789159081) (lf 3359091)) (node (lf 56628003282983) (lf 14027432139) (lf 1666395090623021106) (lf 14362574876))) (node (node (node (lf 13624369291) (lf 113262180548666) (lf 13624369291) (lf 13624369291)) (lf 3288719377) (lf 5973385241) (lf 3457297)) (node (node (lf 954862087250813074) (lf 136355146301546) (lf 954862087250813074) (lf 954862087250813074)) (lf 33539064487979) (lf 6241853521) (lf 3342661)) (node (lf 86322065875085) (lf 1035941177416278150) (lf 129207784521898) (lf 3359103)) (node (lf 8486322021408760414342) (lf 114912858300615) (lf 139104664576213) (lf 14362591262))) (node (node (node (lf 11745353873) (lf 16107044931) (lf 11745353873) (lf 11745353873)) (lf 1466419) (lf 51133398278171) (lf 3227941)) (node (lf 118207768879239) (lf 102816283967642) (lf 958565) (lf 3391835)) (node (lf 10805829787) (lf 14027399305) (lf 139104127639725) (lf 15369109520)) (node (lf 58827831877675) (lf 101553901283135817486237712) (lf 1892535) (lf 13825064995)))) (node (node (node (node (lf 4764917767) (lf 100067235512366) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 1744981) (lf 139104664527037)) (node (node (lf 11879587985) (lf 16644751480) (lf 11879587985) (lf 11879587985)) (lf 11363716799950764785684) (lf 8389369947) (lf 3309875)) (node (lf 32437673631771) (lf 139100905906333) (lf 66527500755017) (lf 3359083)) (node (lf 1384611) (lf 129207314768011) (lf 132507057660081) (lf 131951596797976))) (node (node (node (lf 1138699) (lf 113261912113206) (lf 1138699) (lf 1138699)) (lf 26941189349415) (lf 16443416725) (lf 3293443)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 1396146124410372118) (lf 139103053652125) (lf 3375425)) (node (lf 102814874558603) (lf 1745101) (lf 59930565173323) (lf 3252619)) (node (lf 56628003266567) (lf 14832771277) (lf 16309313715) (lf 128653330300956))) (node (node (node (lf 112711552835723) (lf 15369453626) (lf 112711552835723) (lf 112711552835723)) (lf 7583703085) (lf 136903762043093) (lf 3277079)) (node (node (lf 30238650343447) (lf 138554572243056) (lf 30238650343447) (lf 30238650343447)) (lf 1414163272303001642) (lf 193520355442768) (lf 3342663)) (node (lf 121508719730829) (lf 5973286983) (lf 68726792478797) (lf 3473791)) (node (lf 7046832169) (lf 114363102478534) (lf 139104664330421) (lf 126454441230366))) (node (node (node (lf 13892837515) (lf 119860592590926) (lf 13892837515) (lf 13892837515)) (lf 63225878470707) (lf 12765570287955625000986) (lf 3162407)) (node (lf 7896026205551422750854) (lf 4094124061) (lf 2007269) (lf 3318163)) (node (lf 88521357598865) (lf 8560262142083443769480) (lf 132507057627309) (lf 133050571571216)) (node (lf 58827831861259) (lf 132505178579089) (lf 66528306077785) (lf 14630469667))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15436374118) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361732267) (lf 63228026200147) (lf 16712114409)) (node (node (lf 13892968607) (lf 131955220676686) (lf 13892968607) (lf 13892968607)) (lf 102816485367955) (lf 121510733373595) (lf 3326251)) (node (lf 119309428007061) (lf 8389107765) (lf 1612345848116297766) (lf 3514795)) (node (lf 1335331) (lf 58829040082955) (lf 1974385) (lf 10200834072))) (node (node (node (lf 1368199) (lf 119858445107246) (lf 1368199) (lf 1368199)) (lf 3288702989) (lf 6241853525) (lf 139104597278908)) (node (node (lf 3422740499) (lf 131956025983066) (lf 3422740499) (lf 3422740499)) (lf 12685090997) (lf 6241820701) (lf 3424567)) (node (lf 32437673615371) (lf 2621488) (lf 108807751488355205353373736) (lf 3309933)) (node (lf 1876137) (lf 5436448843) (lf 1085497268139327664) (lf 10469269532))) (node (node (node (lf 1155211) (lf 126456051843126) (lf 1155211) (lf 1155211)) (lf 97318524510375) (lf 119311441649815) (lf 3482023)) (node (node (lf 46732801187861) (lf 128658296356966) (lf 46732801187861) (lf 46732801187861)) (lf 101717107875993) (lf 778319) (lf 3522881)) (node (lf 102815008776331) (lf 56630151012359) (lf 1630362445917470762) (lf 3539321)) (node (lf 100617059377319) (lf 8707854109071898132620) (lf 66528306159669) (lf 10603487262))) (node (node (node (lf 918828892453707914) (lf 136351925076026) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849709) (lf 136903762026649) (lf 3359007)) (node (lf 10256632912558071889926) (lf 103916399648923) (lf 1053968771944571042) (lf 3211601)) (node (lf 8117414155484147122316) (lf 5973286921) (lf 110016382146554406048989228) (lf 86871082516496)) (node (lf 12416589993) (lf 5436465169) (lf 2040039) (lf 138549069316126)))) (node (node (node (node (lf 1204363) (lf 16107462768) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 118211795902611) (lf 68727329235005)) (node (node (lf 1187857) (lf 14631485530) (lf 1187857) (lf 1187857)) (lf 133603213598867) (lf 120960977617050) (lf 3457327)) (node (lf 7969822190145161576596) (lf 95509714816837451367415836) (lf 15638257831) (lf 3342691)) (node (lf 811043) (lf 99739700883462732043010058) (lf 62129454063665) (lf 102264782405656))) (node (node (node (lf 84122371432583) (lf 128654538260526) (lf 84122371432583) (lf 84122371432583)) (lf 12684992683) (lf 14832804051) (lf 3162371)) (node (node (lf 10134659219) (lf 15435874405) (lf 10134659219) (lf 10134659219)) (lf 16443154581) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 85232590957988797898440714) (lf 811075) (lf 128108608430249) (lf 3441009)) (node (lf 1026919682631073954) (lf 6241787981) (lf 1666395641519816786) (lf 102265050841116))) (node (node (node (lf 1400971) (lf 136351656640566) (lf 1400971) (lf 1400971)) (lf 1450033) (lf 972895731106496662) (lf 3326217)) (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 1116994424628740248) (lf 6375989279) (lf 3227973)) (node (lf 120409073868939) (lf 127008023109831) (lf 129758144512202) (lf 3391869)) (node (lf 127005875364007) (lf 1504253957957607498) (lf 66528305913909) (lf 102265185058846))) (node (node (node (lf 10671497351) (lf 1876035) (lf 10671497351) (lf 10671497351)) (lf 132503030833297) (lf 1117012018828214424) (lf 3522847)) (node (lf 100615985504407) (lf 103366643826842) (lf 827491) (lf 3293523)) (node (lf 1288081172555055126) (lf 13490512009) (lf 132507057873101) (lf 113259361976336)) (node (lf 8560118009301034123400) (lf 7583965257) (lf 1990871) (lf 12215148598)))) (node (node (node (node (lf 1105927) (lf 16644333688) (lf 1105927) (lf 1105927)) (lf 8633859947400709554314) (lf 981902380739747986) (lf 1711436585662906428)) (node (node (lf 9731940489) (lf 15705227370) (lf 9731940489) (lf 9731940489)) (lf 1482805) (lf 1810525) (lf 3244337)) (node (lf 1269787) (lf 139100906021037) (lf 66528037642343) (lf 3211625)) (node (lf 1859747) (lf 129207314800843) (lf 1657386792259289136) (lf 10201374744))) (node (node (node (lf 110512261177481) (lf 138550143057966) (lf 110512261177481) (lf 110512261177481)) (lf 15906349229) (lf 14564368533) (lf 3227907)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 170427993702438) (lf 121510733389981) (lf 3522875)) (node (lf 120407194837147) (lf 1679561) (lf 9150666052579048063144) (lf 3391859)) (node (lf 56628540153895) (lf 14832738507) (lf 16443662515) (lf 119857237147676))) (node (node (node (lf 13624500363) (lf 14362820666) (lf 13624500363) (lf 13624500363)) (lf 7583703087) (lf 8120901705) (lf 3277077)) (node (node (lf 954862087519248530) (lf 138554169589866) (lf 954862087519248530) (lf 954862087519248530)) (lf 33539064487963) (lf 1585318752055656528) (lf 3162439)) (node (lf 121506840682645) (lf 1035945575462789254) (lf 1941613) (lf 3383707)) (node (lf 1384489) (lf 14027448523) (lf 139104664576181) (lf 119857371365406))) (node (node (node (lf 13892837521) (lf 16241279043) (lf 13892837521) (lf 13892837521)) (lf 63225610018867) (lf 51133398212635) (lf 3260709)) (node (lf 100615985488019) (lf 1548349) (lf 1876195) (lf 3490139)) (node (lf 87971601793174) (lf 15638143177) (lf 130307900154029) (lf 126453501706256)) (node (lf 32438747488267) (lf 132505178595533) (lf 1761463) (lf 13825761358)))) (node (node (node (node (lf 4765048839) (lf 102266258800686) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 5973385299) (lf 139104664395965)) (node (node (lf 14027071633) (lf 16913186940) (lf 14027071633) (lf 14027071633)) (lf 12416622771) (lf 6241869853) (lf 3326259)) (node (lf 50029859676187) (lf 1135011022027194524) (lf 66527500754985) (lf 3391851)) (node (lf 1417379) (lf 981897982156300426) (lf 132506990739664) (lf 133051108442136))) (node (node (node (lf 1812045835) (lf 14362787894) (lf 1812045835) (lf 1812045835)) (lf 1360113478899417126) (lf 9003002018649834406036) (lf 3326211)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 12416639155) (lf 1135028616763703500) (lf 3408193)) (node (lf 120407060603019) (lf 1876181) (lf 59930565173291) (lf 3375481)) (node (lf 56628540137479) (lf 15906513101) (lf 1099011914909499570) (lf 131951865233436))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 3288670225) (lf 119311441764505) (lf 3293463)) (node (node (lf 30238247673863) (lf 136355683172466) (lf 30238247673863) (lf 30238247673863)) (lf 1414163272303001626) (lf 193520221225040) (lf 3162443)) (node (lf 6936696433977169445004) (lf 7047028807) (lf 68726792478765) (lf 3506559)) (node (lf 7046766601) (lf 1712209) (lf 9298276040563618513076) (lf 128653464518686))) (node (node (node (lf 13892968587) (lf 13825253454) (lf 13892968587) (lf 13892968587)) (lf 63225610002451) (lf 12765570287955624935450) (lf 3211559)) (node (lf 1253401) (lf 8389107771) (lf 1892455) (lf 3375457)) (node (lf 88521223381137) (lf 1663051) (lf 9298240007368016167116) (lf 136349106503696)) (node (lf 90067113590792198824411146) (lf 132505178546321) (lf 1693419988130267224) (lf 14631067738))))) (node (node (node (node (node (lf 1138823) (lf 15704342563) (lf 1138823) (lf 1138823)) (lf 102815948431499) (lf 63228026183699) (lf 2072701)) (node (node (lf 783713206245867654) (lf 133054732320846) (lf 783713206245867654) (lf 783713206245867654)) (lf 133603213615283) (lf 120410684874907) (lf 3359023)) (node (lf 119309428072601) (lf 4094009373) (lf 1612345848116068390) (lf 3539297)) (node (lf 319523) (lf 58829979639883) (lf 62129722695761) (lf 10939990040))) (node (node (node (lf 1630343) (lf 11677769774) (lf 1630343) (lf 1630343)) (lf 7315267629) (lf 7852466261) (lf 139104060407996)) (node (node (lf 5570224147) (lf 133055537627226) (lf 5570224147) (lf 5570224147)) (lf 12416622741) (lf 8389369933) (lf 3473719)) (node (lf 50029859659787) (lf 581699) (lf 136905372803303) (lf 3342701)) (node (lf 1482925) (lf 6241755211) (lf 1990771) (lf 10940022812))) (node (node (node (lf 10403029131) (lf 128655075131446) (lf 10403029131) (lf 10403029131)) (lf 11879702699) (lf 14430134471) (lf 3514795)) (node (node (lf 10182981059645284720658) (lf 131956831289446) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 136901614280857) (lf 778271) (lf 3547567)) (node (lf 120407194820747) (lf 12027628456416746422278) (lf 1630362445917274154) (lf 3187075)) (node (lf 96218610196615) (lf 1695823) (lf 68727329415253) (lf 10940039198))) (node (node (node (lf 10671497355) (lf 138550948364346) (lf 10671497355) (lf 10671497355)) (lf 97318524493969) (lf 136903761928345) (lf 3408159)) (node (lf 87421443301523) (lf 103916399583387) (lf 1089997568963535010) (lf 3260753)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 110016824868412175078228012) (lf 95667175669776)) (node (lf 15637815465) (lf 62127843434513) (lf 2040023) (lf 11677319203)))) (node (node (node (node (lf 1335435) (lf 16241279011) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 133605361377491) (lf 68726792364093)) (node (node (lf 10035389090457605734408) (lf 1753189) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 8929061901273753084066) (lf 120960977551514) (lf 3506479)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 15504007367) (lf 3424615)) (node (lf 1368227) (lf 120410416455883) (lf 1657386792527921232) (lf 113259898847256))) (node (node (node (lf 110511187370119) (lf 131953073193006) (lf 110511187370119) (lf 110511187370119)) (lf 15906218155) (lf 16443416787) (lf 3187075)) (node (node (lf 10403094675) (lf 15436914790) (lf 10403094675) (lf 10403094675)) (lf 9002857885867424759956) (lf 139103053766869) (lf 3391803)) (node (lf 87421711769747) (lf 630857) (lf 136905372803273) (lf 3457393)) (node (lf 1368103) (lf 7315529805) (lf 1666395641519816754) (lf 10469531676))) (node (node (node (lf 1663115) (lf 138550679928886) (lf 1663115) (lf 1663115)) (lf 3288719405) (lf 1777753) (lf 3178765)) (node (node (lf 99516339658901) (lf 131957099724906) (lf 99516339658901) (lf 99516339658901)) (lf 1116994424628641944) (lf 6376104025) (lf 3260741)) (node (lf 1286173) (lf 118211393151111) (lf 129758144512170) (lf 3416479)) (node (lf 127005338427527) (lf 1504253957957607494) (lf 112434676543674628493180980) (lf 10603749406))) (node (node (node (lf 11745239175) (lf 15435874371) (lf 11745239175) (lf 11745239175)) (lf 132503030800529) (lf 1794139) (lf 3178789)) (node (lf 118208171548823) (lf 103366643761306) (lf 860261) (lf 3342675)) (node (lf 157236471259162) (lf 14564335817) (lf 132507057873069) (lf 14362476560)) (node (lf 1400875) (lf 5436416017) (lf 1990839) (lf 12482723875)))) (node (node (node (node (lf 4764803079) (lf 16912449571) (lf 4764803079) (lf 4764803079)) (lf 8633913990596238000266) (lf 1089988771796639890) (lf 1711436585126035516)) (node (node (lf 11879456909) (lf 16107880560) (lf 11879456909) (lf 11879456909)) (lf 4094074931) (lf 6241869909) (lf 3162419)) (node (lf 17044376608787) (lf 139100906021021) (lf 62129454243913) (lf 3309929)) (node (lf 368681) (lf 120410416439435) (lf 13577312604388730732592) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 102266795671606) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486540) (lf 16443482325) (lf 3260675)) (node (node (lf 12013723795) (lf 16108003440) (lf 12013723795) (lf 12013723795)) (lf 170427993702422) (lf 139103053766813) (lf 3277117)) (node (lf 102814874558611) (lf 1745097) (lf 9150634525732254580904) (lf 3424627)) (node (lf 30239724199943) (lf 15906480331) (lf 134706483585203) (lf 10469810204))) (node (node (node (lf 9887797121270329483274) (lf 119859250413626) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62125695688721) (lf 5973286937) (lf 3162391)) (node (node (lf 1237015) (lf 133057014022256) (lf 1237015) (lf 1237015)) (lf 33539064422427) (lf 193520355475544) (lf 3211591)) (node (lf 121508719763613) (lf 1646665) (lf 68727060930667) (lf 3408255)) (node (lf 3288670247) (lf 14027448519) (lf 139104933028053) (lf 10604027934))) (node (node (node (lf 13892968593) (lf 16643981379) (lf 13892968593) (lf 13892968593)) (lf 32439150206995) (lf 50033349713947) (lf 3309861)) (node (lf 118208171532435) (lf 4094124085) (lf 1908965) (lf 3244381)) (node (lf 88521357631641) (lf 14564270217) (lf 139104396091597) (lf 128652524994576)) (node (lf 58827831894059) (lf 132505178595529) (lf 1117025763931635894) (lf 1753123)))) (node (node (node (node (lf 1122439) (lf 11677491246) (lf 1122439) (lf 1122439)) (lf 4094009387) (lf 6241820755) (lf 139104127525053)) (node (node (lf 7674638256168252833928) (lf 14630559834) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058227) (lf 51133398229021) (lf 3391797)) (node (lf 50031738724379) (lf 21475328048) (lf 66528037642313) (lf 3457387)) (node (lf 1482915) (lf 1053955576194228362) (lf 132506990739632) (lf 136349643374616))) (node (node (node (lf 2885902347) (lf 119858981978166) (lf 2885902347) (lf 2885902347)) (lf 166029477404714) (lf 119311441748167) (lf 3350935)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 12282388647) (lf 995415378645057692) (lf 3440961)) (node (lf 120409073885339) (lf 125358554317000) (lf 59930564976683) (lf 3408249)) (node (lf 88858040197222780681601030) (lf 15906611405) (lf 2007157) (lf 133051376877596))) (node (node (node (lf 112710479126669) (lf 128655343566906) (lf 112710479126669) (lf 112710479126669)) (lf 7583703081) (lf 136903762043081) (lf 3375385)) (node (node (lf 30238650327059) (lf 138554706460786) (lf 30238650327059) (lf 30238650327059)) (lf 1414163272302936090) (lf 1859683) (lf 3359055)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 59930564993069) (lf 3539327)) (node (lf 12416524455) (lf 5436465229) (lf 9150688575524852891828) (lf 131951999451166))) (node (node (node (lf 11745353863) (lf 15369617486) (lf 11745353863) (lf 11745353863)) (lf 92484965266054652776169490) (lf 12765570287405265141786) (lf 3326247)) (node (lf 1261056275853262856) (lf 68723570860085) (lf 57731273482311) (lf 3408225)) (node (lf 88521290514584) (lf 50033081294923) (lf 8855504637150434525356) (lf 138548129792016)) (node (lf 90068884478223274941366282) (lf 941365585509941392) (lf 206716307144808) (lf 1876003))))) (node (node (node (node (node (lf 1204359) (lf 15704809578) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 12470404363979179180050) (lf 68727329366109)) (node (node (lf 927828394321723526) (lf 136353267253326) (lf 927828394321723526) (lf 927828394321723526)) (lf 102816619585683) (lf 120960977617098) (lf 3408175)) (node (lf 6789122479188201341064) (lf 8389107757) (lf 1612345298024710182) (lf 3162467)) (node (lf 352291) (lf 50033081278475) (lf 62129722695729) (lf 95667712540696))) (node (node (node (lf 1122313) (lf 15369355310) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 5570256915) (lf 136354072559706) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 6241755165) (lf 3506487)) (node (lf 50031738740763) (lf 614467) (lf 132506789404873) (lf 3285391)) (node (lf 1876141) (lf 7315497035) (lf 64329148555347) (lf 95667980976156))) (node (node (node (lf 11476770955) (lf 131953610063926) (lf 11476770955) (lf 11476770955)) (lf 11745452199) (lf 118211661586583) (lf 3547567)) (node (node (lf 86321931657363) (lf 133056342933606) (lf 86321931657363) (lf 86321931657363)) (lf 136901614182553) (lf 6376087631) (lf 3178821)) (node (lf 120409073901723) (lf 118211393167559) (lf 1630361895557480490) (lf 3219847)) (node (lf 127005338443943) (lf 44535523139655) (lf 68727329415221) (lf 95668115193886))) (node (node (node (lf 11745239179) (lf 13825065027) (lf 11745239179) (lf 11745239179)) (lf 132503030849705) (lf 1117012018962530504) (lf 3440927)) (node (lf 118207768879251) (lf 102816351084699) (lf 1089999767986790562) (lf 3162451)) (node (lf 1302559) (lf 14564270279) (lf 110016824881924623227781164) (lf 100065222246416)) (node (lf 15637881001) (lf 7583965261) (lf 2039991) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 16241680498) (lf 1335443) (lf 1335443)) (lf 129205167022219) (lf 120410953375891) (lf 1711436585663037532)) (node (node (lf 1225023082331250700) (lf 1876182) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 8929043885775664726162) (lf 990912328639266970) (lf 3522863)) (node (lf 7969822190145161576584) (lf 139100906021045) (lf 1044962122311188646) (lf 3457383)) (node (lf 1400995) (lf 129206509478091) (lf 1657386792527921200) (lf 14362542104))) (node (node (node (lf 92919001391241) (lf 133052584837166) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 14832836821) (lf 3195139)) (node (node (lf 12013707411) (lf 15704342629) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 121510733455517) (lf 3440955)) (node (lf 87421711769739) (lf 696397) (lf 136905372803241) (lf 3482023)) (node (lf 30239724216359) (lf 7315628109) (lf 1666395641519685682) (lf 113260167282716))) (node (node (node (lf 11476885643) (lf 12482797626) (lf 11476885643) (lf 11476885643)) (lf 3288719401) (lf 8120901717) (lf 3375377)) (node (node (lf 117108525703317) (lf 133056611369066) (lf 117108525703317) (lf 117108525703317)) (lf 1531963) (lf 6376104017) (lf 3293509)) (node (lf 10478164998020038557708) (lf 963883583378350214) (lf 129758144315562) (lf 3539325)) (node (lf 8486285992611741450374) (lf 1504253957890457670) (lf 139104933028083) (lf 113260301500446))) (node (node (node (lf 13892722823) (lf 15704342595) (lf 13892722823) (lf 13892722823)) (lf 797232803100295312) (lf 51133398278219) (lf 3195173)) (node (lf 100615582834823) (lf 846779546229620890) (lf 893029) (lf 3359067)) (node (lf 157236471259158) (lf 15638077641) (lf 139104127639757) (lf 119856431841296)) (node (lf 58827026571307) (lf 7583965201) (lf 1892567) (lf 12483584058)))) (node (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (lf 8633913991695749628042) (lf 1089990970819895442) (lf 139104664527069)) (node (node (lf 14026940557) (lf 16242098290) (lf 14026940557) (lf 14026940557)) (lf 7852236853) (lf 6241869901) (lf 3277107)) (node (lf 17044376608779) (lf 139100905971869) (lf 62129454243881) (lf 3342697)) (node (lf 10773348927599370633250) (lf 129206509461643) (lf 132507057856689) (lf 128653061865496))) (node (node (node (lf 900812294115631238) (lf 12214362166) (lf 900812294115631238) (lf 900812294115631238)) (lf 1433647) (lf 14832803989) (lf 3285391)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 170427993604118) (lf 139103053717661) (lf 3350935)) (node (lf 120407060603027) (lf 1876169) (lf 1925227) (lf 3342709)) (node (lf 56628540203047) (lf 13758980237) (lf 16309313747) (lf 126454307012636))) (node (node (node (lf 86321394720907) (lf 12483076154) (lf 86321394720907) (lf 86321394720907)) (lf 3288702993) (lf 8120901657) (lf 3211543)) (node (node (lf 30238247673875) (lf 136355548954736) (lf 30238247673875) (lf 30238247673875)) (lf 32439015923739) (lf 193520355475536) (lf 3260743)) (node (lf 121508719730837) (lf 5436416071) (lf 62129722712109) (lf 3441023)) (node (lf 7046766631) (lf 13893198023) (lf 139104933028021) (lf 15369224222))) (node (node (node (lf 11745353867) (lf 14362984526) (lf 11745353867) (lf 11745353867)) (lf 63225878454323) (lf 12765570287955625001034) (lf 3326245)) (node (lf 118208171532423) (lf 4094124077) (lf 1941733) (lf 3342685)) (node (lf 88521357631633) (lf 15638012041) (lf 139104396091565) (lf 131951059927056)) (node (lf 58827026554891) (lf 132505178595473) (lf 2039929) (lf 1753251)))) (node (node (node (node (lf 13355786375) (lf 113261375242286) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 7852433491) (lf 139104597410012)) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 68725718605853) (lf 3359031)) (node (lf 32437673615379) (lf 2621500) (lf 66528037642281) (lf 3178861)) (node (lf 1417385) (lf 1053962173263995018) (lf 132506990543024) (lf 138548666662936))) (node (node (node (lf 5033385995) (lf 12214640694) (lf 5033385995) (lf 5033385995)) (lf 166029477404710) (lf 14564384979) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 16912449637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828762948696850582) (lf 1135028616360984732) (lf 3473729)) (node (lf 102815008776339) (lf 1630279) (lf 58830516477995) (lf 3424633)) (node (lf 88859811084653856798556166) (lf 14832738445) (lf 68727597867123) (lf 136349911810076))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 7583703057) (lf 119311441666201) (lf 3244315)) (node (node (lf 30238650327047) (lf 138555109113976) (lf 30238650327047) (lf 30238650327047)) (lf 1414162721943142426) (lf 63229100089443) (lf 3457359)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 68727060930637) (lf 83572547584016)) (node (lf 11342766217) (lf 5436465225) (lf 9298262528114529304756) (lf 133051511095326))) (node (node (node (lf 13892837511) (lf 126457662455886) (lf 13892837511) (lf 13892837511)) (lf 92487031319405306755432466) (lf 121510733439179) (lf 3162411)) (node (lf 1261056275853246472) (lf 68723570860061) (lf 57731273482279) (lf 3440993)) (node (lf 88521290514576) (lf 58829174317131) (lf 9298226494919463764140) (lf 85772107743256)) (node (lf 90068884532266470469812234) (lf 1080978823360118928) (lf 206716307144792) (lf 1335397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238612f82530ec9 0x140a1e4c4c30791 0xcf2471c1850316 0x1d4c33148e586da) (w 0x23a63a0868891cf 0x1ae2475c4570f29 0x115c3cc48ed8ea6 0x49c0b548ef91ae)) (q (w 0x1b0a479c4c111e3 0x23d619186c38c8e 0x1b02475c8eb1191 0x23de33483230c8a) (w 0x1af447cc7410e7d 0x23f619185fd11f7 0x1a1247fc45f0679 0x1d0437f49018ea6))) (q (q (w 0x241626c89038e7e 0x131426c49078bfe 0x242e12f85929213 0x24243ec87630a26) (w 0x1bea486c6ff0e56 0x1d6c314490f91ce 0x244633486450eb7 0x1d44314491382de)) (q (w 0x245e39d89158c92 0x17fa48cc7530e75 0x1d4248dc6410e7e 0x18a448ec6fb0ea6) (w 0x1aaa490c4d9123f 0xfbc3b949238ea6 0xfbc3b14925918a 0x1b3c37c8674924f)))) (q (q (q (w 0x17fa494c331032e 0x190c387492b922e 0x17f2497c507125b 0x23b434249318e76) (w 0x246648c869e9267 0x17f249ac393090d 0x1d4c3944937922e 0x19aa49dc7511273)) (q (w 0x1ce4390466b8c8e 0x159619885650d96 0x1ca249ec1b70475 0x94c191493f9202) (w 0x228c24d87ba9283 0x18a4323875c9287 0x251e17c87ba928b 0x25263e3820b0f95))) (q (q (w 0x5b24a5c4c11115 0x13143e9494d824e 0x7d411e494f8982 0x254e0ba87b092a3) (w 0x424aac6b90645 0x1a524abc1910516 0xbec18e46958e8a 0xc76129823b1266)) (q (w 0xd941a883f30679 0x256e026854e92b3 0x18824aec0d902dd 0x1ae24afc22b045a) (w 0x15a42cd49619246 0x25962b4854a92c7 0x1bf63a5874d0df9 0x5cc07580ed1075))))) (q (q (q (q (w 0x25a6041887692cf 0x1dc4b5c7f70021 0x2064041883892db 0x25c603b801092df) (w 0x20ca4b9c8190fd6 0x1c024b8c81712e2 0x25d636087018e06 0x1cbc36f497789ae)) (q (w 0x1b8638186e092f3 0x1904351468d8d1a 0x243e48784d692f7 0x25f63a5874d0d75) (w 0x25fe09b813b0021 0x1ac2377c7530ddd 0x1d3435649818c8a 0x26064c086f29307))) (q (q (w 0xc824c2c7fb0021 0x205c008497792ee 0x26263f78010930f 0xf624c5c12d025e) (w 0x103c008434b8696 0x1d5e3ab8628931b 0x12324a2c9450d51 0x23fa4c7c4b1071a)) (q (w 0x72c124445b88b6 0x208c041887891ff 0x261403c88789323 0x2656321868a9327) (w 0x424cbc6bf047e 0x130c3fb887700f2 0x266e1eb844a9333 0x20824c6c98d0921)))) (q (q (q (w 0x22a24cec8770106 0x1d4c34f499f8982 0x268e47d85fe9343 0x187a4d0c9a10d71) (w 0x198a4d2c4f709f2 0x25ec33346639272 0x26a605980f8934f 0x1d624d5c7eb0021)) (q (w 0x18a434589ad8e5e 0x1a3a4d7c23f0d17 0x12c419e468f8c8e 0x26ce3a6874a9363) (w 0x1a5a322c6450cd1 0x19a6339827f0c6e 0x26d644787f70355 0x18824dbc6c70661))) (q (q (w 0x6aa4dcc4f709f2 0x19da40bc8c1102e 0x5ca31ec1970c7a 0x26ee09f867781ca) (w 0x26f603c8077103d 0x51c0a1813f1309 0x27061058248937f 0x270e0a1813f0021)) (q (w 0x5ca4e2c20b0a9d 0x1d4c36e49c78282 0x1bc24e4c6fb0dbb 0x149444849cb8e9a) (w 0x23a435149cd912a 0xf64026808491d3 0x1f44264888a939f 0xbec17c87c093a3)))))) (q (q (q (q (q (w 0xc84476875093a7 0x275618487518c52 0x275e42d82f90f6d 0x27663de82f910c1) (w 0x4247bc8f702dd 0x1fcc00849db8fce 0x277e26287d093bb 0x1f6a4f0c4c50fb1)) (q (w 0x27963ef89e389be 0x12a426d49e7898a 0x1f5a4f4c7a10fc6 0x13143e247d7898a) (w 0x25664ac85a08f8b 0x14d20e7c18d039d 0x27ae2cf859d06de 0x27b61b683730b41))) (q (q (w 0x153a4f7c6430e59 0xb724f8c22b0466 0x68416549f383ea 0x94419142cb859a) (w 0x9444cb8322859b 0x112a4fac1b7132f 0x1d0439a49f78802 0x24e649c871893f3)) (q (w 0x253a3a9c7530e61 0x67c18d8131027a 0xba417882a30592 0x183c2a9859c93f7) (w 0x17fc2fe84cd0a22 0xc6a4fec7490e76 0xbac0b982a302ea 0x15fa4ffc0ed028e)))) (q (q (q (w 0x79c2d0859d0776 0x14d42d04a018346 0x27ac2bf83330776 0x17cc50082c90352) (w 0x51c4c84a038bde 0x5240408010940b 0x1314261894f0f9e 0x8dc26184c1140a)) (q (w 0x163449c8542940b 0x27943ee85550a26 0x84a49cc7db13c2 0x63c502c04f140a) (w 0x3b40ba8172940f 0xc7c47687189413 0x1f742aa854311db 0x28243ed89e113ca))) (q (q (w 0xbac17982a30636 0x17bc0f684c5140e 0x28141754a078bd6 0x280c0f182c90546) (w 0x1f8a502c5f3031e 0x2814503899f13fe 0x27fe2f982cb098a 0x28160cf81a50591)) (q (w 0x1244503c3b30739 0x28360418a0b8916 0x249a507c2371322 0x1f3c3ee893900ea) (w 0x280c50787e10fc6 0xb2400581e30426 0xa6c14780bd05ce 0x131426184c113fe))))) (q (q (q (q (w 0x17ac2f781ed031e 0x852493c5f3140a 0x17cc50289270096 0xa1c1754927831e) (w 0x84c10b822b140a 0x12c03f808312d6 0x20c10b4939831e 0x21dc49c804f028e)) (q (w 0x63c493894b13be 0x78c13749278986 0x6dc0fa831c9273 0x214444488811106) (w 0xc7641c887f103e 0xb260cc819d0591 0x27ec09f829b051d 0x27ee2f982c90bd6))) (q (q (w 0x1cc0db89970edd 0x130c26088791322 0x284603f801093ff 0xc72164c5f30592) (w 0x1f403589391406 0x12426182c913ba 0x281449389fb0bde 0x27fc41e431d8be6)) (q (w 0x17bc18e8141113e 0x284218ec4c10be6 0x252c3fb88770282 0xc762618049063a) (w 0x122c0b981550635 0xaec05e80b5140a 0x214c17882ed0536 0x1924342823d03ea)))) (q (q (q (w 0x1db412883230d72 0x130c449899d12d6 0x1cc03f8079124e 0x4144cd42bb863a) (w 0x3d420781730922 0xaec2f982c90596 0xc7a082c31d00f2 0xc2415dc61312fa)) (q (w 0x249e3d782c98952 0xb2c4428a090b7e 0x221c44485f30bd6 0x227a49cc4c310ee) (w 0x17bc4cb883d036e 0x208c3b7894b0be6 0x24e40418073020a 0x112a082c4c1063a))) (q (q (w 0x12441c683d708b6 0x1d8a18ec40f01ce 0x1bc49cc7c713ea 0x1ec49c497d8102) (w 0xc744be801100d2 0x16324fdc5f30f92 0x253a501c5550a26 0x1f3c3e287d713f6)) (q (w 0x17bc4f084c50986 0x25f43e749fb93be 0x25fc4bec4c50986 0x16fc4fd82c90f42) (w 0xb2c3e489e10fbe 0x1f8c2f985ef0bd6 0x1f844ef894f0f8a 0x1f2a082c4c5020a))))))) (q (q (q (q (q (q (w 0x7b4138827905e2 0x1c6439885470b5a 0x115c2ff873b0c92 0xe54008831d0f02) (w 0x1f2426187cf06f6 0x13142f587df0be6 0xfd450187dc93f7 0x280e1dc83db067a)) (q (w 0x1ca45018445139d 0x1cc4034807b0c92 0x103c20485ab0022 0x27ec248848d0802) (w 0x16fc26187cf12fe 0x273e26285eb0fbe 0x16ac509c7530e51 0xf6420084091406))) (q (q (w 0x1f7c2df8491091a 0x167c3ee4a038bd6 0x150412582550aa6 0x28563428719047e) (w 0x112c1bc84090679 0x17fc2fe844d0a22 0xf4c50a86490e76 0x1a8250ac37b071a)) (q (w 0x16b415987330e9a 0x280c09e87cb04f2 0x1f1c3b181b7142a 0x204037801d0042) (w 0x1f5c4a789cf069a 0x1f2426187cf0f8a 0x16fc2f789e10be6 0x13144ef85eb0fbe)))) (q (q (q (w 0x154c2cd87dc939f 0x1c0a489fa9407 0x12fc217844a942b 0x1244245838d07ae) (w 0x285e07a8141081e 0x281a50cc73b0c01 0xbc4248848b0096 0x9e42008851028e)) (q (w 0x281e2d685ab04e2 0x286e07b80f50021 0x287644a85eb11a9 0x287e3bc85eb0ed9) (w 0x231a2bfc4f70afd 0x225a510c5ef0bd6 0x288e51088910bd2 0x289614d82a305d5))) (q (q (w 0xb6a513c9b30e79 0x9e4514c31f12c2 0x23a647482b29457 0x28b613c81f50482) (w 0x28be03989970ed9 0x224443b883b036e 0x130c4ce85e30bce 0x84a518c5e513be)) (q (w 0xbac1788a338456 0x4165188104946b 0x1e403f89c31469 0xbc40258a329463) (w 0x1d143154a3385d6 0x65c001866d146f 0x28ee0f781f71473 0x17fa51ec5110bf9))))) (q (q (q (q (w 0x155c2914a3f8b82 0x3fa520c4ed032e 0x159c2e285ab0842 0x29040ca81db0a2e) (w 0xe0c1988451147e 0x3840fb85430a8e 0x1c7c31786590006 0x18dc33686c70e22)) (q (w 0x1b5436b862d0c62 0xd6c00c83450da6 0x140c28384ed064a 0x1ccc351870d056e) (w 0x190432e873b0e36 0x1a1c34486490c7e 0x137c26284c30d0a 0x1f2c039876881ff))) (q (q (w 0x1ac3b7419590a2 0x420edc147137e 0x1f3c3b1814900de 0x1240ed894f0f8a) (w 0x130c260819505e2 0x9040f68997098a 0x28b413d827301fe 0x287a0edc2710312)) (q (w 0x1f7c4428073132e 0x76e26184c503b6 0x22043ed8a3110b9 0x233c26184c504f2) (w 0x9c411b81db100e 0xe0e22b85fe83b7 0x277c2618a2f10ed 0x76e0ed84218bd6)))) (q (q (q (w 0x225428bc3d30b41 0x100412a85110922 0x137c2d8876d0a06 0x21dc44b814700e6) (w 0xc7a2e2c24b1296 0x26fc176863185e6 0x137c503463780fe 0x222444288790b7e)) (q (w 0x17142f28637110e 0x1ccc34f86490d72 0x190c38786a10c7e 0x130411f81ed0d4a) (w 0x1a2412084210986 0x76c15986a30c82 0x1cc4cb87748b8b 0x65231bc4c31102))) (q (q (w 0x18dc0fa85c5132e 0x1a8c32086890482 0x131426181db0566 0x18de2df87e08b8b) (w 0x27943ef85e50b5a 0x10842e289df0fc6 0x1a8431f8733098a 0x1e820edc1db0566)) (q (w 0x1f7c4e785bf0592 0x13143f187db0fc2 0x10864ef85eb0bca 0x10822e2c74d0e65) (w 0x10864ef85eb13ce 0x27740a0840f141d 0x26f44c8881f00fa 0x17fc48c82b28cb3)))))) (q (q (q (q (q (w 0x1e1c05f845704e2 0xc74245817302a6 0x50407a840f142e 0x20cc41880110b7e) (w 0x1fc41788270fce 0x17942f586590106 0x130c4ce8991137a 0x76e0ed84210982)) (q (w 0x17fc2d687530e75 0x1e1c05f845704e2 0xc74245817302a6 0x50407a840f142e) (w 0x20c400884df0b7e 0x20bc41387e71066 0x1964041807f1056 0x26444de85e50bd6))) (q (q (w 0x108426084c3133a 0x28c20edc1db036e 0x21dc42984218106 0x1a9626189df0fee) (w 0x200c4f0842110b5 0x9e435285ef10fe 0x108651184c304e2 0xc7419188eb1345)) (q (w 0x1dcc008814104a2 0x20c039807f1052 0x278444f88ad00f2 0x17bc464887f1006) (w 0x1b5e26184c10bca 0x225411e824b0b3d 0x183c1f785530a76 0x124424983d309b6)))) (q (q (q (w 0x16b42d784010916 0x1a14398874b0dfe 0x1cfc324863f0c82 0x1db42ff873b0e7a) (w 0x1fc4b5814100e6 0x14ee261887700f2 0x3940b982c912a5 0x267429d84570f1e)) (q (w 0x1e403f896b0282 0x252c4ef84c310ee 0x22442f188991136 0x108451186d71126) (w 0x178c44c442183b6 0x288c44d88910b7e 0x23242df88ca8a77 0x108429d85e50bde))) (q (q (w 0x16b20edc1db1446 0x1ae413886490e62 0x122c0a98323017e 0x103c50b825102e6) (w 0x1d9c008814101ea 0x1cc03f85bf09be 0x212c421884900f2 0x20e43e4884512de)) (q (w 0x17ac3f5884d107a 0x76c2f985e50bde 0x108626284c30982 0x27f436bc24b0645) (w 0x1cec2fe8513112a 0x7d412046ff8d72 0x9c415f86a5035a 0x192434287310b5a))))) (q (q (q (q (w 0x3cc2df84df0dfe 0x25ac44c88971122 0x1fc2f385ed0be2 0x21dc4ce883b00f2) (w 0x10844ef88931136 0x4160ed81050986 0x28c20edc6b90599 0xc740084421850e)) (q (w 0x1ec3eb87c50f02 0x19643e746ff8106 0x23ae2f788988cb3 0x179444849199192) (w 0x246648c89538bc6 0x225a31bc6370fc5 0x22624d1c5e10bca 0x268c46d89cf8bd6))) (q (q (w 0x20ec2f6889693cb 0x17cc2f5884893fb 0x24cc19049fd93fa 0x18ac0014933847a) (w 0x16fc2d7462b8c5a 0x281e3a686868c5b 0x27f444c85bf0591 0x18c2507c2af0bce)) (q (w 0x258416e4a178d72 0x287e17d8961863e 0x20c2476c8ed0a8d 0x249a517c86303ea) (w 0x2212493c5bf0986 0x130c41c4a318986 0x290e26188869483 0x122a522c4c31111)))) (q (q (q (w 0x130c43c4a47828e 0x2041084a498982 0x12344f4813d12fe 0x183c24984cf099a) (w 0x1f842df86fb0e92 0x154c3ef87e30bca 0x1544025854b045a 0x130c3e7894f0726)) (q (w 0x1f5c3e284c509ca 0x4144ef85ef0bd6 0x133e1fa833c899b 0x10241de83d90b02) (w 0x27a6248848d088a 0x902525c27905bd 0x292c4a48a4d836e 0x133432486850d56))) (q (q (w 0x1f7c4f085f30f92 0x8b44f4811303da 0x1f14272854b0aa2 0x4141c985ef0bd6) (w 0x1f5c26284c30f9e 0x1aca266c9df129e 0x16fc30946478c8e 0x12a417f86128d67)) (q (w 0x2644526889e949f 0x287e50f8a4494a3 0x26361c9807f1319 0x12c0c78105143e) (w 0x18fc34385ef14a2 0x130426181ed0d5a 0x1fc40f4a1f899a 0x287c0a0801100fa)))))))) (q (q (q (q (q (q (q (w 0x17bc528804b031e 0x7b4356863f0d0e 0x287e26684c10986 0x8b427283930a95) (w 0x6dc10888ad10fe 0x294450f82370482 0x130c26081050bde 0x16940f6818f099a)) (q (w 0x1ab431f8687059e 0x13742a54a1f8096 0x84429d822d0b5a 0x8dc12081b70726) (w 0x4144a5899d10ee 0x7b40c784cd0986 0x18fc3438279059e 0x1abc32087350d5a))) (q (q (w 0xe0c3c646af8096 0x16fc52787af1412 0x44c4c68a45110e 0x17942f78a1f14a2) (w 0x1d24343804b0d5e 0x1ab4324863f0e76 0x130c26081050d56 0x1abe0f6818f099a)) (q (w 0x12c4c682fb1489 0x1cd6266818f020a 0x1cd639a82fb133d 0x44c39a82fb1135) (w 0x9e43578a4b05b2 0x143427246af83da 0xef41dc854b07b2 0x5cc1758155097e)))) (q (q (q (w 0x10ac20a80b7017a 0xe4c0a38491091a 0x252c447887710a6 0x1cd626684c3020a) (w 0x82c0448177124d 0x2634522888710a2 0x1c00580f502e6 0x1cd42f284c3020a)) (q (w 0x13340c785a50d5e 0x1e345048926933f 0x192439d89278706 0x207c0db82410d0a) (w 0x221c43f807d0b7e 0x12c4c68011148a 0x17940f684c3020a 0x169435787350bde))) (q (q (w 0x267e4cf84cd031e 0x13c0a08a1110a1 0x1334261899f028e 0x227a4cfc18f0d5e) (w 0x29462f78a1f93fe 0x1cd44cf8a538982 0x16940c784cd0d5e 0x252c2f9883c8d5f)) (q (w 0x29560418210933f 0x8b44f48147009e 0x27a627283930a96 0x17cc2f788411072) (w 0x283c3d84a57831e 0x295c41d889b0266 0x267c26184cd0b4a 0x283e08284c10d5e))))) (q (q (q (q (w 0x10ac20a800b14a9 0x8b45078491091a 0xb3c2f884e50a96 0x21dc39a883b0726) (w 0x1abc4cf8a57111e 0x130c26081050b4a 0x2662357c18f099a 0xe4c248841100fe)) (q (w 0x1fc4b54a0f820a 0x283c027814114ab 0x13342618877112e 0x22e44f44a0f8d5e) (w 0x41450785eb110a 0x13ec0c784cd0986 0x22924f4c6af1446 0x27a4507c94b0bd6))) (q (q (w 0x1542357c4c10d5e 0x22e4407839309ca 0x6dc28349e9910a 0x5040a28a5494af) (w 0xe4c2a885b70922 0x283c4f485eb10ee 0x13040828a2309f6 0x16de35784cd0986)) (q (w 0x12343a484930c1d 0x266439881410c92 0x20ec13c807f0b5a 0x154c27d85f10a76) (w 0x15442a784dd09ca 0x226c43b87350726 0x130c082888f0fee 0x13342db85a50d5e)))) (q (q (q (w 0x64c27984e48a77 0x18fc39e89268e6b 0x122c249860f0e96 0x16fc2a68553081e) (w 0x291426185e5110e 0x17bc39a85510726 0x1abc2d284cd0a76 0x8fa39ec5b7020a)) (q (w 0x1d24324868504a2 0xbb417d8850924f 0x6dc493861105e6 0x1ac03e876b103e) (w 0x15342a9873d0022 0x1fcc2f98a410732 0x179444385bf10fe 0x15441c98a450986))) (q (q (w 0x133429d85ef0e6a 0x16dc08286af0b4a 0xb6c49187488e7b 0x1ebc13c82ff149e) (w 0x44c0a3813310a2 0x291444385bf0e7a 0x1cd42a883931482 0x14ec2f985e50bde)) (q (w 0x1abc26684c3020a 0x1842082c5b70b4a 0x29444cf453b85f6 0x130426681051296) (w 0x13c0288550820b 0xf6c36b85a0899b 0x167c1b783fc8b6f 0x1342a846af8b3a)))))) (q (q (q (q (q (w 0xe4c43b473d8096 0x8fa493c4c31296 0xfbc0db8595127e 0x1f43b5881f04aa) (w 0xaca2cac4c300d6 0x6dc12983231342 0x97c191493f903e 0x163439686430d7e)) (q (w 0x24fc038876b07de 0x1874176885104f2 0x16544ee840f0916 0x154c2b488830a26) (w 0x17bc261887f0a9a 0x1aac17c82d88b2b 0xfbc48587290c92 0x1abc13c88830a26))) (q (q (w 0x82c122876b10a2 0x190e0f684c300e2 0x1924357c5131431 0x167c34284571106) (w 0x26404d82410f1a 0x207c04481b702f2 0x122c25a87af0c86 0x290408289dd081e)) (q (w 0x28c42f28a430be6 0x17bc261887f0bd6 0x9542c9464383da 0x27d440f472d87de) (w 0x242e035807d0ed6 0x5cc2ca85490c86 0x130c3f9887f1436 0xe642f78735020a)))) (q (q (q (w 0x290c2f98a410722 0x17ac1c98a310bca 0x15a42a64595924e 0x92c2d088a28c87) (w 0x180411f85110a26 0x1924320873b0d12 0x267a49fc69f0d46 0x16544f4c4c1143e)) (q (w 0x1f3a2cac9270bde 0xe4c50cc4c3098a 0x16f430f4a1f929e 0x291617c8a289487) (w 0x1fce3f983930ff5 0x112c159844d127d 0x6dc42a80bb04f2 0x227c4c889bf130a))) (q (q (w 0xf5c4cf8a0f114e 0x17941c9807f07a6 0x130c3f98a1b0bde 0x249c2ca80510982) (w 0x242c008493f943e 0x2924520887f0282 0x1fcc2f785f3127e 0x165402884c10986)) (q (w 0x25522caca1f124e 0x15a430f47f38c92 0x249e03c898c9217 0x20ea49fc4c50f01) (w 0x424c6c5e70bca 0x51c0a0821100fa 0x15c40258a1b02e6 0x1cd42a8854b031e))))) (q (q (q (q (w 0x16c250fc5eb0bde 0x17842724a4f84f2 0x17c42724a518bc6 0x64c2724a558bda) (w 0x17bc4f4894e94b3 0x63c2a849e99296 0x17bc2f589270e6a 0x164450985b0924f)) (q (w 0x20ec44a825504f2 0xf641ed876d112e 0x154c2b488530a1a 0x13742798a550e6a) (w 0x4142a8854f05e2 0x27a42ca84910802 0x1cb42fc85aa9427 0x1bec394873309b6))) (q (q (w 0x1a1434386490c7e 0x226444a8255047a 0xf6c1fa876d112e 0x1cd419e850d07b2) (w 0x263c26e84f314a2 0x12b424984910802 0x27a40828595091a 0x187417582108a1b)) (q (w 0x7b4286854b0ae2 0x3c20880bd1426 0x1234493899d1332 0x1fc04180730922) (w 0x1654082817100f2 0x26c2286c3c513d2 0x249e243872d895a 0xa3a4d8c4c310ed)))) (q (q (q (w 0xde417585330342 0x1f400e83ff0422 0x1874008833d00d6 0x111421f840f0812) (w 0x13dc2b885690ade 0x1244246818f0096 0x1cd40b885510a96 0x17cc2f285ef0bd6)) (q (w 0x1654082850d1362 0x103c248417193d2 0x44286c14907ff 0x12c03a806f0422) (w 0x292c08986fe8a67 0x29343e389490102 0x1aac39f860108ae 0x1cac32486410d0a))) (q (q (w 0x1d8c1f7858d0e52 0x1f7c3ee85130a66 0x27a426287c90fc2 0x27842f285f30f8a) (w 0x15c42a9855103da 0x1f5c52c854b0ad2 0x16544ef85ef0bd6 0x5c60b88a19020a)) (q (w 0x16540828a1f1361 0x5ca299c17113d2 0x26640a08491016e 0x414299807f143e) (w 0x5c60b889e90b2a 0x14ce262897d0f91 0x27a4248840f0022 0x12c4f085f30f8a))))))) (q (q (q (q (q (q (w 0x17ac3eb8a590aa2 0x16540b889df0bde 0x27842f985328d57 0x14ce0b889df0bde) (w 0x112a37fc7c50021 0xcf41a383d906da 0x2cc24384ad0e57 0x1aac29986ff081e)) (q (w 0x15442a5804b0ade 0x28642f785eb14b2 0x27a40b889df0fae 0x257a0b8c1050b2a) (w 0x854299c1a50bba 0x12442438149095a 0x1aae21885dc8b2b 0x85422581a512be))) (q (q (w 0x17ac2f281490166 0x15f4310473f881e 0x112c05f89ed05c2 0x131447687da9293) (w 0x5c42f789e113ce 0x23b617989df0bd6 0x2bc14185dd1291 0x91447682eb016a)) (q (w 0xcf429982150426 0xf5c39f848b095a 0x7b42ca837b071a 0x1f143eb8171020a) (w 0x103c2f585e51432 0x23b22cac9df129e 0x170c07f473f86f6 0x1f1c0db8a15047e)))) (q (q (q (w 0x1f6c3e487e10fbe 0x21404e824b098a 0x279c2f285f30f8a 0x17ac0b885ef13c2) (w 0x1cfc0c383d3013e 0xbc405a844b06ea 0x18c256833d07ae 0x12d40be838d0626)) (q (w 0x28643eb831d020a 0x524245859505da 0x253c4ef86ff081e 0x180447c890c80c7) (w 0x1f743b1851307de 0x27842f284c50fc2 0xad207fc9df0bde 0x3fa0bec31f1342))) (q (q (w 0xdcc2cd806300ea 0x187419e844b089a 0xbc417684ad016a 0x1f5c08281490916) (w 0x1bfc2ca89df081e 0xf5c1e9894f071a 0x25fc24540639432 0x39c22540ff896a)) (q (w 0x14441bc473f88b6 0x1cec07e8601004e 0xad434f86490cba 0x1f7c3e5845704f2) (w 0xcf426287c90fc2 0x354059848b095a 0x17942f981050896 0x103c39f893f0bd6))))) (q (q (q (q (w 0x9e4ef87d7129e 0x136c2a083ef1405 0x192431f86fb0e36 0x3f6262869f0d42) (w 0x19b232ec24b12a9 0x101c0cb86e70e8a 0x1cc42a385b103e2 0x92432e86490e32)) (q (w 0x3f415981ad0366 0x170c2e0833d06e6 0x122c4fd8493095a 0x1f54226837b08da) (w 0x17943f087cd0f86 0x1f7c2f987c904f2 0x291207ec5eb098a 0x1f2c13c80fd0226))) (q (q (w 0x1f243ef87a10ec6 0x17cc3eb84c50fb6 0x5c42f789e113ce 0x1f1407f89df0bd6) (w 0xf4c4a7838d020a 0x28b207eca1900ea 0x3f4013465d836e 0x1f7c3e5865d0f8e)) (q (w 0x18c26287db0f92 0x5c41c683d307ae 0x27842f585f31432 0x103c2ca809f0bde) (w 0x9e4a786ff13be 0x2cc25684b10e55 0x103c0138491090e 0x253c4ef81050dfe)))) (q (q (q (w 0x1cca013ca190fae 0x7d42d88a4d140e 0x1f7c3e587c704f2 0x279c26287db0f92) (w 0x16ac2a98a4280c7 0x3f629982128167 0x20426289390f91 0x17cc50c802700de)) (q (w 0x9e4ef85ef13c2 0x28cc176830f051d 0x12442008063095b 0x124025807b009a) (w 0x5c408280270016 0x17cc50c87c5129e 0x277c2f789e10bd6 0x124c2de8622804f))) (q (q (w 0x16560a4848a80c7 0x187a37fc72f0e39 0x1fea38cc6250552 0x9e416d471d8982) (w 0x1cc6260899e8e57 0x1052399c74d0e35 0x137c4f247c5885a 0x154c31247cd9232)) (q (w 0x1fee32382d88faf 0x23b632086a30565 0x1fce11e87f30d09 0x1db4261899d04a2) (w 0x243601389b100e6 0x6dc448852b0a1d 0x1924342823f035a 0xf5c39683210d72)))))) (q (q (q (q (q (w 0x20ec17989b509ce 0xc4c4ab84910916 0xa0c05e842105da 0x7b40fa86a510a6) (w 0x1db40a08251121a 0x1e403f80730022 0x224c44787f7046e 0x130c4a5899d1362)) (q (w 0x10860138171020a 0xc740b980730301 0xbb418a889f10fe 0x216c26084c3137e) (w 0x1c2f78105115a 0x1dc2295c02701ea 0x604529831d132e 0x108407a817300e6))) (q (q (w 0x282c52446a5804e 0xbb418a80bd0d4a 0x8dc0b88105146a 0x112a352c00f0016) (w 0xf5c396885f13da 0x103c248848b04aa 0x21544288859032a 0x3d40b381050d4a)) (q (w 0x108429581b7004e 0x65626184c10496 0x6540a089bf10a9 0x8fc00380270982) (w 0x656210852b036e 0x267c0b9831d0301 0x13044e182ed062a 0x2104520883500e6)))) (q (q (q (w 0x1c00780f5032a 0x10842f98027020a 0x290403c8a10832b 0x17cc25647eb8fd6) (w 0x130c42844ad8bd6 0x440248079095a 0x1fde0138171020a 0x1fbc486c14705e1)) (q (w 0x1c7601381910e3a 0xf1403f84c11325 0x1fc42847ef9492 0x1c7401387f70986) (w 0x1fdc0a384ac8fef 0x9c0b881050fde 0x27d442044ad8e3a 0x1cc0c0831d0ee2))) (q (q (w 0x124424583b3073a 0x5cc00585f302e2 0x1dc6013842101ea 0x130401389ff133d) (w 0xbb405e83150ee2 0x1c740b881051466 0x108411b84ad0a56 0x166c2a985408e3b)) (q (w 0x12441e9885f06f6 0x21442888513081e 0x130c26f850310aa 0x218443181b70982) (w 0x17942f9871d106a 0x18fc38d852b0bd6 0x1a24320870d0d0e 0x108411b84ad032a))))) (q (q (q (q (w 0x4fc2608854832b 0x12b40ca852b8282 0x8dc210802703ea 0x168446647f783da) (w 0x8fc1f7824b1273 0x190437d868909b6 0xdcc34f86a30c92 0x115c13c844b0566)) (q (w 0xf4c1eb84930e5a 0x1244245879710ba 0x504207831d0d4a 0x1cc50d80110eea) (w 0x2284440807900fe 0x233c26084c3036e 0x22c442288d11186 0x4140f687f7100e))) (q (q (w 0x17942f9802702e2 0x190621085eb0bde 0x29340db827911d1 0x17cc42288c3119e) (w 0x1a260b885eb0bde 0x151449285530b35 0x18fc37d871b09b6 0x136e34286870c92)) (q (w 0x92c12a85a11189 0x1cb41b984db047a 0x124c08288ad0ee6 0x19042f78771089a) (w 0xdec003800f01fe 0x112c1e98073020a 0x122c1d9839d07ae 0x3d4248800b02e2)))) (q (q (q (w 0x1a24210840f004e 0x283a12ac6410842 0x227a26dc4c10cba 0x130445046498982) (w 0x954324873109b6 0x95621085ef02e2 0x1ab452584c1141d 0x1cc452686870c7e)) (q (w 0x95408981410c92 0x190421085ef004e 0x65438e885c84ab 0x9c12a852b02e2) (w 0x95621a8624832b 0x8ac4af822d0a66 0x3c0ca8213034e 0x17940b881050016))) (q (q (w 0x65611b84210bd6 0x51c51981a5051d 0x63c02582170426 0x220210bc5eb0be6) (w 0x136e261801100fe 0x1974295c4c310fd 0x136c008807f1462 0x17cc3f585eb0bde)) (q (w 0x9c3f78217095a 0x23a226dc23702e2 0x9e42958a4d036e 0x17bc01380791462) (w 0x1974407452b8bd6 0x14ac26d88071006 0x1fac3f78217095a 0x5c411b8641032a))))))))) (q (q (q (q (q (q (q (q (w 0x17ac2f785f3004e 0x1d1437341958842 0x602256c6c7042f 0x103c0b9831d01fe) (w 0x276c4138a1b0282 0x1fc04180730fce 0x130c32c8991137a 0x41421081950982)) (q (w 0x9e013816702e2 0xe2c36387450db5 0x16fc44440ff8662 0x1fc04189da820b) (w 0x6561c9849082e3 0xc76178818f1469 0xe2e41682510eed 0xe2a210c23704a6))) (q (q (w 0x155430a438b91c2 0x1036206849089b7 0x1c32295c5550b21 0x10bc19e45338e82) (w 0x19061a383d88c7f 0x166c2cf81e50a69 0x2ce05985408c93 0x4232cc6ff0a89)) (q (w 0x28dc363465d8f0a 0x42342c3310006 0xa2417841998332 0x10c6218861e8513) (w 0x138a343c1b71121 0xcc19e44e389e6 0xfbc26c40338346 0x1a7e1c983d88d13)))) (q (q (q (w 0x65a351c6231065 0xecc24546698cd2 0x1d3433246a58922 0x1b1e2df892a8d5b) (w 0x1d5236dc91f09a9 0x1b9e31484771396 0x13962f585ef09c9 0xdf61be83870d09)) (q (w 0x122c24380510739 0xad44d3816e80a3 0x1c36184831e870f 0x1c6e15085b50bb9) (w 0xb5e2a382d70b61 0x10ee22384430875 0x1682221c5550a81 0x1ab437844478a4a))) (q (q (w 0x1ab6093847b11e2 0x180412585110b41 0x46c23d46f18646 0xaa4174471d870a) (w 0x241430047318542 0x11ea3a0c51308ae 0x1d5431447718932 0x15be2b7854a8eab)) (q (w 0x1e1628a83eb0b19 0x18a23f3c9450569 0x1b7c39787598eb2 0x1fae488816a8dbf) (w 0x16323f7c2f305d9 0xf7c26c47f787c2 0x23a648888f091c3 0x1e9a478c4a90db5))))) (q (q (q (q (w 0x126424d8833062a 0x1a8e24c86a3120b 0x1d2e3a5874d0ea9 0x126436d49118c1e) (w 0x1a8e24986a2927f 0x1c3a368c6d10661 0x144c2808629135a 0x1bf4307470f905a)) (q (w 0xb7c323875c8dfb 0x1b1435449458c52 0x1b1601283d88d53 0x20824a4c91f09a5) (w 0x1b141a9494b8bd6 0x24ec314435387b2 0x253e28985009277 0x11ea365c6cb0661))) (q (q (w 0x1b3c198495f824e 0x25f626486288d9f 0x148a2b2c2250ac9 0x75e280850703ae) (w 0x1bca256c4ad0661 0x52c24846f38e06 0x1c3e387882892ff 0x15342a580530735)) (q (w 0x264e47d831e9323 0x135a4cbc61f1065 0x247624c897d123a 0x138a4bec91f09ad) (w 0x13e42ee44e38326 0x177e27c85de8bbb 0xa3a273c19309cd 0x63c108428f8322)))) (q (q (q (w 0x8560c782148423 0x742109c18f0425 0x64414841d1831a 0x176e27c85da8523) (w 0x15f2146c1910519 0x13dc2c0457d89ee 0x15ee27b857a8b03 0x5c229ac4f50a69)) (q (w 0x13e4355417180f2 0x26660c98a548d57 0x139238dc4f90e35 0x61c0fe44e58326) (w 0x1486276852083fb 0x7fa2e6c4f10b99 0x13b429141ff830e 0x9fe0c4827e8a47))) (q (q (w 0x6f213ec18904f9 0x13bc2b341bd830a 0x158e27785628acf 0x7ea203c329080d) (w 0x6140e041fb830e 0x6fe0c281be8383 0x13821a2c3250689 0x13144ae44e18316)) (q (w 0x1dc6260877092bb 0x28ea4cec4c51299 0xc9c1be499f830e 0x24fe260893e86fb) (w 0x247207ec18f01f9 0x18e4001491d898a 0x18ee31d80028c73 0xa317c62f0005)))))) (q (q (q (q (q (w 0x18d400146338c66 0x18d633681968007 0x65a336c66f032d 0x19cc0cb466f8ce2) (w 0x65e33a81968ce3 0xcc214cc69d0531 0x1b3419846738d92 0x18a63ae86288663)) (q (w 0x194214cc74d0531 0x1c0c33046518e5e 0x19d63a287068cc3 0x195234ec7450da5) (w 0x1d1433c46558e8a 0x19fe3a2867e8cf3 0x19b2317c7470c5d 0x1d1c339466d8e8e))) (q (q (w 0x18ce39c86328ce7 0x1b2a337c7390cdd 0x1c9c37246c98e72 0xe39380028d97) (w 0xcc2338c7270ce1 0x1be432d43318e4e 0x1b3637c86ea8cb7 0x1b3a31cc6f90c71)) (q (w 0x1adc32546cf8df2 0x19f635b867c8c97 0x1a6a341c6b70d05 0x1adc31d469b8d6e) (w 0x6360c680108c77 0x420cec19d0021 0x60c00841938326 0x63e0c780108307)))) (q (q (q (w 0x420c8c1910021 0x1ffc008419b8336 0x1b4e40180108d6f 0x42372c80f0021) (w 0x1e9400846eb9016 0x1c0e40980108df3 0x6aa008c8070021 0x340d540098012)) (q (w 0x3e00781aa801b 0x6ae275832b09c1 0x1c6a270c4f309cd 0x132435644e7885a) (w 0x3400481908d5b 0x1c6e17c831e8e0f 0x1c9e28c851b1251 0xc6a397c04f0425))) (q (q (w 0x2ec18e47398456 0x245435c431d8016 0x1d1e2ba86488e8b 0xe7a3a6c16d0f8d) (w 0x15fa1cfc3d9009a 0x1d762cd85a10462 0x20b422186ff0eb1 0x8cc2be47a59056)) (q (w 0xc1c31e47ff8c46 0x201e49d858c9007 0x104a405c7450645 0x1b7c1e5480f816e) (w 0x204e0ec863c8dbf 0x34007800913b5 0xdf6202837c9277 0xc7a3a5c74b0c25))))) (q (q (q (q (w 0x154c2cf49a78e8a 0x16ac29c860e935b 0x1d4229cc9b308ee 0x8b42c049b185e6) (w 0x270e2a58551137b 0x269a4efc0230319 0x15a44c849e185e6 0x158c367872293cf)) (q (w 0x17bc41449e9844e 0x19b4389852093eb 0x27ee0a3848c8e27 0x121402486c513b5) (w 0x1cfc07889da93ff 0x15842af89289407 0x5140a089da940f 0x1ffe3ff861e941f))) (q (q (w 0x28461bd81130919 0x8424e1c3931385 0x15b42ce4a1385ca 0x286617d8750942b) (w 0x265e2de85bf132d 0x177250dc2a90c49 0x9c41754a1f8552 0x2b40684a2d8226)) (q (w 0x1b9a518c16502c2 0x287c3124a33870a 0xecc2a54a1f8c3e 0x150410f85668767) (w 0x24ea51bc547146b 0x2414312493b904e 0x252c41749058926 0x29061f083ca9477)))) (q (q (q (w 0x206c179821b05b9 0x170c3518623032e 0x124c3f288250b7a 0x290c23785aa9487) (w 0x29041c284730356 0x147c28e86cf0e12 0x20942c685910a26 0xf8424a8497103a)) (q (w 0x1d5c4fc86290c8e 0x2454394875b0dc2 0x265e4cb892a9487 0x124c4188a430aa6) (w 0x124c4cb8830948b 0x25261f08948932f 0x1c8451b85a71255 0xe1451984030d92))) (q (q (w 0x1502524c7550e66 0x15a4415838509be 0x265c4148a4b8aa6 0x291441688210bde) (w 0x265e40f87550e66 0x15a42cd85110c01 0xf7c1ee8a491056 0x23e438084d307b6)) (q (w 0x207441287570eb6 0x20c44a4882d1066 0x208c40f8a3b132e 0x18c431249979066) (w 0xe141e54a458926 0x20b42b4882b1493 0x1b8452285531486 0x20c4314875b0d86))))))) (q (q (q (q (q (q (w 0x12e419e4a4389a2 0x1b5c2cf4a4d896e 0x135a528c4d707b6 0x292c5284a5387c2) (w 0x17bc4148a53105a 0x1d6c36187330e02 0x290c40f86290eaa 0x28ec4108823103e)) (q (w 0x17ac4174a439066 0x265e52189969497 0x206a521c63d0e49 0x10bc2184a55949e) (w 0x9b4135893a8863 0x296616b847c9277 0x17f252dc4d10795 0x144c0d54a5d8a3e))) (q (q (w 0x65c14a85ad0bfa 0x157c367870914ba 0x113c30786130ac2 0x27e447c89b308a6) (w 0x16fc3ab87551292 0x29762aa860e9293 0x26cc24c85bf1292 0xf144cb49498eaa)) (q (w 0x1f94418894908da 0x294a4a4c825103a 0x65a4cbc75b0e02 0x15a45284a5f83aa) (w 0x184c113856294a3 0x20cc2df82278c1e 0xf74364872114a2 0x20b440e882509ae)))) (q (q (q (w 0x1d544d986290d86 0x20ac418844f08a6 0x158e390856294a3 0x17bc41484df146d) (w 0x1922530c7550e66 0x28f42cd4a638bde 0x29842df860f0aa6 0x26cc3ab88f9105a)) (q (w 0x1c8441883850eaa 0x135c1ed83dd0d92 0x2084229844f14a2 0x1c044a4881d104a) (w 0x28f636d88310eb6 0x15a4415838514b5 0x20ca528c4991066 0x1b0c5288499148a))) (q (q (w 0x28f43ad86290dc2 0x1bc251ec949105a 0x1d6c38084d907b6 0x1b0c47c88310de3) (w 0x252441686290eae 0x166a4a4ca3b147a 0x167251dc36906ca 0xff21b7c59f06de)) (q (w 0xce42cd859d1276 0x17ec2888a1f066a 0x189430f85bd0552 0x1bd4255493b9062) (w 0x2a420346f58d92 0x152a51ec5ad0b56 0x2082522c56b0722 0x1b1c4184a518bde))))) (q (q (q (q (w 0x296e41085eb105e 0x5b43e3806b141d 0x44c26c83e30eca 0x137c2a0837b091a) (w 0x15a441585ef1052 0x124c1e2893b0aa6 0x23e4314866b1042 0x1c043aa87330eae)) (q (w 0x208c52d88330eb6 0x136249dc5a51292 0x1c0449d882d07c2 0x24ee4108a4b0eb6) (w 0x27d41e684fd0bf9 0x1b8451e85bf09a2 0x1d5c3ad89f911f2 0x12942df89b7042e))) (q (q (w 0x113c229881d104a 0x283e4fa882089fb 0x16342c983af0ac9 0x284c24545658a26) (w 0x1534216822b0732 0x242c50f86250a96 0x14dc2b2882d0ad2 0x124c418881d104a)) (q (w 0x284e27d87351066 0x16f4525c6310c45 0x26dc10b8a3d14b7 0x298626f881d104a) (w 0x29961d783a50a81 0x27e431486c314c1 0x137c532882b0eae 0x27bc5078a131056)))) (q (q (q (w 0x20cc3aa87590e66 0x208424985a509fa 0x113c22989491046 0x20bc418893b09a2) (w 0x1b6c27ec8210bd6 0x1b3c39182269277 0x89c1ee84d6844f 0x114c40e88250a6e)) (q (w 0x283e2df8583089e 0x1564530c4ad1479 0x183c507882b09be 0x1d6c4fc89b30e02) (w 0x17bc41487570eaa 0x2074412882f0b7e 0x13f42f5844f08a6 0x20c449d89491042))) (q (q (w 0xb941158210941f 0x112a533c48b0c4a 0x299c3968a3b1406 0x11fc50f4a03904e) (w 0xe441cc8a030812 0x17bc39a854b0a9a 0x15742a0447f8ad2 0xf2a501c63506fe)) (q (w 0x1ba419883dd06fe 0x28ee40e8825147a 0x18aa501ca03136d 0x1f9c4ed827b0072) (w 0x207406a80e701e2 0x120450f4a678fca 0x3f42a082f10aa6 0x18ac40d80390712)))))) (q (q (q (q (q (w 0x16c4138827b04f2 0x299c22584010812 0xcfc1a181b31406 0x17e42e185010a06) (w 0x137c2f988191476 0x1ccc37085ef1052 0x1d543ad853313f2 0x20bc23f882b0eae)) (q (w 0x1f9440e8825104e 0x20842278453089a 0x20c449d84570f0e 0x283c41989491046) (w 0x265a07ec8210bd6 0x3f607e882d09fa 0x177227ec5bf14b9 0xc4c109493b8542))) (q (q (w 0x16d4175494985e2 0x4f417545b58c46 0x280e14e828e932f 0x28ee1788a0f85da) (w 0x29761b6837312c5 0x299e107813905d9 0x276e07880e713b5 0x105418ec0bd0639)) (q (w 0x29ae1ce848c94d3 0xcf2536ca5b1255 0x26f2537c4b3095e 0x26f62a58551077a) (w 0x3f4538c5e51041 0x29ce303854081fb 0x2ca21ec43d0911 0x122c246840106f6)))) (q (q (q (w 0x12262b5854a8167 0x117622e84590679 0x15442b9804f0421 0x118c19e45738a96) (w 0xee4472446388ca 0x27c43124465885e 0xbec18f48e58ae2 0xf1c5398a3c93e3)) (q (w 0xe442b74a7383ae 0x175c18786228adf 0xbb405c828e94eb 0x27e42d54a7785d2) (w 0xaa42ef4a798eae 0x15c418c86248553 0xdf6201837c8ae3 0x124c24d85710f4d))) (q (q (w 0x177e1ed85a08ae3 0x121a53dc11302e5 0x188253ec3bd076a 0x10407f4a7f8aee) (w 0xf641b3835281ff 0x2a06214893486a7 0x8423a6c1710e99 0x19b43484a83845a)) (q (w 0x162c191469184c2 0x10d42168934950b 0x2a261ed897c950f 0x1232545c1130e99) (w 0x10bc5404a8d94de 0x12261c784889503 0x24d4246840f1515 0x2ec4ff4a8b8726))))) (q (q (q (q (w 0xe4c49a848d13ff 0x240e48184d4951f 0x2a4636a83e70ce5 0x1b52549c5130c01) (w 0x2a441a24a958ce6 0x97431e4a9189ae 0x1b441918a9784b2 0x207441284d707ce)) (q (w 0x1cec2fe85c30fca 0x114c48a86b90df6 0x20a44168513089e 0xeb426b4a998bde) (w 0x1bec3a4860f044e 0x24542c1881d104a 0x20c441985370b7e 0xd1c1e88a62844f))) (q (q (w 0x112c20086e69537 0xdec1cb89db1536 0x15a423f854b1046 0x113c229844d044e) (w 0x1b6c54c84570f0e 0x13944178a711062 0x89e07e881f104e 0x144c281801b1521)) (q (w 0x2074412882d0e1e 0x245437d84df01fa 0x113c22987570a66 0x11fe2f788290db6) (w 0x1b9e28d81b30a05 0x17f428885b709ad 0x11fc39d86fb0d72 0x2343b245b7922a)))) (q (q (q (w 0xea410d83d907ee 0x15042a1837b0746 0x19b4325855d0052 0xd1436a86d90ce6) (w 0x1404281833f0036 0x1b9c2db85c30bf2 0x114c227845708fe 0x193c29987330db6)) (q (w 0x137c48a87570eaa 0x206441482271056 0x207441285f30bde 0x20c407e881f0fca) (w 0x236410882f14e2 0x89e08981490e99 0xea620881490921 0x1046281801b0689))) (q (q (w 0x1d7223fc3f3099d 0x133e19e83f50a5a 0xcf22aec3f50c81 0x10c62b48a5d0862) (w 0x16de199833908cd 0x232320c28b05e1 0x245c300408d9296 0x1b5634b827c8c9f)) (q (w 0x27bc2a1878501fd 0x1d543ac87a50e66 0x3f440e882509be 0x27d4415882d0aaa) (w 0x1cd42b989c281ff 0xe4c246813d0bde 0x1294250849301fe 0x126441184a90f4e)))))))) (q (q (q (q (q (q (q (w 0x3f440f808d1066 0x208207fc821105e 0xfcc1fa833d0812 0x124c4138a8f126a) (w 0x207c04684991046 0x1024267457381fa 0x44c246848b071a 0xd7c25644cf82da)) (q (w 0x20c42df85fb147a 0x19142e284d9099e 0x1d6c3aa86fb0e76 0x17bc41484df122a) (w 0x124c40e8825104e 0x126441184a50942 0x20844158833011a 0x2982256c0fd103e))) (q (q (w 0x179441885bf08a6 0x20a426f87550b8a 0x209441084ad0bde 0x126425284a1103a) (w 0x15cc4158833011a 0x3fe419882f01fe 0x5c2256c1f90a8d 0x1f1c099848b081e)) (q (w 0x124c25487a701fe 0x126441180fd103e 0x17ac410808d1066 0x2a4c41840ff9042) (w 0x245439d88290bca 0x8420b8c821105a 0x24142a5854d072e 0x18ea1cbc5690ae2)))) (q (q (q (w 0x140439284050036 0x159c52c81f90a06 0x166c10f881b0a22 0x15d42a08547120a) (w 0x20741ec839f06f6 0x208c24b86050fca 0xe7e41584df0b06 0x21421d812d017d)) (q (w 0x102c06485bd04e2 0x1d342d585b10016 0xfc4239846f0116 0x15d43718541067a) (w 0xd7c2cd86730aa6 0xd1c1a685010a22 0x13641ed839f067e 0x1bcc39985c50a66))) (q (q (w 0x1d543ab86fb0c8a 0x20ac26f89150eb6 0x1cd40b88583072e 0x20944138a511052) (w 0x20bc24a8497103a 0x208c24d87a71042 0x207c046849301fe 0x114c2b2408581fa)) (q (w 0x179441840c989a2 0x245439480c902e3 0x20a439a8397105a 0x207441285370bde) (w 0x23441184950c0a 0x5c2064c0fd103e 0xd3641484df0e1e 0x6c281851302e1))))) (q (q (q (q (w 0xd644db869d068a 0x2074412882d069a 0x20840468495092e 0x1d5c29984df01fa) (w 0x5bc3e341719052 0x20621a6c0d501da 0x100421686a314aa 0x1e1c1a6844b0be6)) (q (w 0xcf42f2883108ae 0x209c1cf83f307ea 0x20ac26f844d1046 0x16ac2378a36869b) (w 0x1c5439181d70bf2 0xcfc28083610d9e 0x14cc0b88583069a 0x191437987330b8a))) (q (q (w 0x137c3ad87550eae 0x32441585ef1052 0x20744128821010a 0x3fc30280fd103e) (w 0x208c4178495092e 0x1cec2fd4085811a 0xce42ba8a1e8193 0x5b40a087c682e3)) (q (w 0x1d6c32281130e9a 0x207c04684930916 0x27fa0ebc08501fa 0x171426c80b307b6) (w 0x24543aa86fb0e66 0x89a059c82b09be 0x133438282110cd6 0xf6c246855109b2)))) (q (q (q (w 0x124c547839311ca 0x21407e881f011a 0x2cc528873501fe 0x3fc046849303ae) (w 0x20a407e881f010a 0x2a2a059c82f14a2 0x17941aa8a130cc6 0x188c54387c5067a)) (q (w 0x133405d821105ca 0x15bc472848d0aa2 0x124c41389350726 0x21407e881f0c0a) (w 0x294439a882901fe 0x234059842309a2 0x17e4208850081ff 0x26dc34e8217147a))) (q (q (w 0x20842f2883108a6 0x14cc532881d104a 0x1d543ab87330b8a 0x11b407f882b09be) (w 0x2944414808501fa 0x2340598423105e 0xce42be40859296 0x13645428600811b)) (q (w 0x245438088f90d72 0x5ca059c75b0eae 0x245435740fd81e6 0x75e4c082dc81ff) (w 0x89e13e869b0da1 0x1ea21a6c0d9070d 0x126424d884d062a 0xe7e09689aa872f)))))) (q (q (q (q (q (w 0xbc21fac2f90ea1 0x147c50344118416 0x4bc1cf443b8a3a 0x11be10782f0873f) (w 0x18d2239c303063d 0x18e2267c24d049e 0x159a268c121024a 0xbd418f451d875a)) (q (w 0x93412781968adf 0xbb414e82f08ae3 0x198e1f187668ae7 0x188a351c20b05d9) (w 0x2ec24346af853a 0x16ec2fa46d9891a 0x4fc4d5470f89c6 0xed41cd474d8286))) (q (q (w 0xbaa3aec5510a9a 0x263442547658516 0x2b40b2478788ae 0x7840e847a582c2) (w 0x1bc03489aa8f4f 0x1f1e0e382488f8b 0x1f9617680b905d1 0x198a40dc22f0b3d)) (q (w 0x20644b7866380e2 0x46c264816c903f 0x209e396848a904b 0x150a414c2790b59) (w 0xa84147482b8aa6 0x2d401081909063 0x67c13189ea9067 0x241614e831a91cb)))) (q (q (q (w 0x271a48bc0b50321 0x82451d493581ea 0x1544541854a9297 0x260607a817292df) (w 0x263617c84b50f61 0x28e24e1c3930aa1 0x12f20d8c1b90362 0x271e3118621077a)) (q (w 0xd124edc4df0b55 0x16ba4fac325152a 0x1a3c11d49ff8b8a 0x284e13c82b2940f) (w 0x28e251bc2a10c41 0xaa2528c32b09d6 0x16fc2fe42a98c36 0x29564f6833c8c37))) (q (q (w 0x296609984b50919 0x12324a4c94905d5 0x25fe4bf84150856 0x1052513ca270c21) (w 0x9443b74a5d8856 0x29c626f85ac94c3 0x2a0e2a683b50aa1 0x1352345c68b0481)) (q (w 0x15b42a64a858952 0x1fee3fd8628950f 0x18e43404a8b85f6 0x243724a8f83f6) (w 0x19da548c8b9001a 0x6341244a938282 0x2a560068009031e 0x277e124804913bd))))) (q (q (q (q (w 0x3c54a4a998fca 0x2a6654c82ec952b 0x10ac20b4a9b8402 0x10d42ee44178902) (w 0x17f254ec6250c42 0xeec2bf4a27944e 0x17fa54fc59d0b42 0x2f424849039206)) (q (w 0x2a8e15182e89543 0x7760f181dd0491 0x104a552c31314ed 0x9542ee44138856) (w 0x2a9e2bb88e484ab 0x176a14dc29b1545 0xfbc441425584aa 0x126c3e045db87c6))) (q (q (w 0x115c3bf4aa38932 0x115c3c8477f8f7e 0xfbc3a04791914e 0x2aa624d87aa8e83) (w 0x2602555c5690b39 0x4fc4c04aad825a 0x63c2078a0c9303 0x82c104814700fa)) (q (w 0x2abe0a382ec941b 0x2ac6512828f05d5 0x2a8c3d984a91151 0x2ad608288849567) (w 0x50c55bc04b05d9 0x20ce41982ea9573 0x210a55dc5cf0c41 0x2ae44194abd89be)))) (q (q (q (w 0x2ae6026840c9067 0x1d7255fc3bd0af9 0x82c2a8475d8416 0x1c3e2f4870e9583) (w 0x16ec10585e909c5 0x2b0e3b280bb0fca 0x2afe3108abf0c45 0x12042094ac5854e)) (q (w 0xee439684bc8827 0x2a1a1dcc435149a 0xce41fe42038406 0x774025821487fb) (w 0xc40844481833e 0x1a7634e8634897b 0xf341b180150051 0x561f1809109b2))) (q (q (w 0xa62b48a1b1215 0x24631083b90c49 0x1b7a1b1c5250b39 0x18821dcc4c7070a) (w 0x1f421e6c5d7061e 0x9c36d46df8bca 0x2b1e2b486209437 0xcf2564c38508f5)) (q (w 0x4f42454acb87f6 0x201e2aa8806959b 0x1f4a567c1f50a85 0x124c3124ad18932) (w 0x137c497875895a7 0x2b5622b878e925f 0x17cc4b54ad79132 0x2b6e025824895b3))))))) (q (q (q (q (w 0x256a56ec5f30fa1 0xf04030495b841a 0x2b862978a9e95bf 0x13cc27181c71529) (w 0x124c3eb859089c7 0x2b96066811095c7 0x25da573c5d90679 0xb14572497785f2)) (q (w 0x3a44d542c588c6 0x13cc4cc4ae581ca 0x139627984e49333 0x105a154c4350551) (w 0x3ac57244178176 0x1326264895e95cb 0x2a9a383c00f0e0d 0x131c38e495f834e))) (q (q (w 0x2a9e265816c8e3b 0x298a528c18b14a1 0x61c5474a638bca 0x2b860cf8ae0951f) (w 0x10ea162c1a90589 0x6140d8443b89da 0x1c9e27687268363 0x290200ac4c30029)) (q (w 0x130c5294a418986 0x2b0e1458ac294a7 0x252a472c1a711c9 0x131c519494b8016) (w 0x2ba6116857c9467 0x122a49dc5b31275 0x137c2814aeb8926 0x2bbe00d81bc95db)))) (q (q (q (w 0x2bc644483e30ef9 0x2bce3b083e30f5d 0x92456d822d0429 0x15fe199857e845b) (w 0x2bd627a84f70b39 0x73e0d085f1039d 0x8cc11588ff11c9 0x15fe2bf853491cb)) (q (w 0x5ca47fc04f13bd 0x14c10840eb81d6 0x2be62a68af78a96 0x16062a68a830b01) (w 0x2bee463851311b5 0x2bf6461851311a1 0x24006800f0e05 0x16fc44d4aff917a))) (q (w 0xe142a34b01912e 0x2c161058a989607 0x9562bb825514fd 0x22f445c85bf1181) (w 0x261c2df8a909183 0x24006800f0e06 0x8c19182 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,7140235206648326593729529116819473),(19,95),(20,1139543212648267957),(25,954875282531164297),(40,8634067138824709456076),(49,139100838338653),(66,11677712430),(70,1080994218402029740),(72,9335115476167445512380),(89,66528037552216),(100,1855549574715605080),(117,824246703410593945),(126,824246703410593939),(127,544997684231782488),(130,9298086821201158496334),(184,9335169527061703000269),(190,32989040230422),(193,80273610948643),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,1058466323049865370),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(213,194620672491619),(216,2089335797133173826439968242941962),(222,10846928735012546469894),(223,10847144907794660253702),(224,10847144912192706764806),(231,824258249289425030),(232,1035927981128999046),(235,1562782060006162458),(237,27649237009),(238,101716571013289),(253,10994520702001000833034),(254,10994736874783114616842),(255,10994736881380184383498),(257,1085496717980590253),(264,837765199746654346),(265,1053937981860438154),(266,1053944578930204810),(267,3187027),(275,16617053857906804222975521130776256530),(278,8744810635517526139046),(298,76473708765689468830515373),(318,11289668611578937106450),(319,11289920815357093109778),(324,1094477526070542490),(326,1089973376620331187),(327,1089971177462849682),(328,1089973376620322962),(332,15385107008019447037972),(333,102816753819818),(340,134706416558269),(349,68727262117948),(354,75263159357832243644145800),(356,8389558301),(357,136351858475160),(358,21475221521),(363,7505387856700126030729720984199195),(398,1053958323832209555),(408,14794739153262386675778),(418,1468216364308684806),(421,1040449725382910154),(422,423368604898287641),(425,8486479672687237652682),(433,1121528814205984944),(439,132506990485680),(446,2332724719933924086383570313297926),(449,206716307144729),(451,423368604898287638),(453,131953073455153),(459,6973711533054328791094),(463,6715331001493094449206),(468,1094495119531794579),(473,1062978719844114637),(476,58829979648079),(484,1504246261309063238),(486,1139547610761617589),(506,51681006321693),(510,959381633421082768),(511,986406529451376787),(515,1522266157712302098),(518,1094495120404332698),(520,1058448728716075162),(521,995413179554291858),(523,133055739748507),(528,131951059410991),(536,9335137998015148269772),(541,2535600816102142132265419658395682),(542,66499000730108219589451930),(545,13356005721448725102666),(547,1121528813870252208),(557,1026940026482163865),(558,1121521666105204940),(561,1121521666105114777),(562,125359158403281),(567,1058448728715903115),(569,21475860533),(575,1085492868750647503),(576,1053944579802652841),(580,1085496717980852429),(598,13355924648406880313355),(606,65289410570967669760229521),(612,12765561280205473407007),(614,129207784136843),(615,14315123789751940145186),(616,122407096840658888262115334),(621,14020088508102268911676),(624,16242262243),(625,70730536080009972552138919),(626,1859799),(627,136355885244595),(638,114852565094406983399596124),(646,986406529451647123),(651,1085495067438309552),(654,13429788193594314203180),(656,13282160193960348811304),(657,13282196226605859799080),(661,13577366650333239574576),(665,3449191),(666,1117020816129196200),(668,567652471836953652352421959925243681923154),(669,1711436585663037499),(686,1085485721589465289),(689,14610325769466728251436),(690,4103505916690493054526937070523963172245274690),(691,13429788193594314162220),(695,21475319861),(696,14905419600110645796898),(697,102816485294234),(701,1135039063399416012),(702,1080994218401956012),(703,623996741945458426917663637672),(704,9298240006267967209642),(714,990912328639144083),(730,76473524199153047258488986),(731,136354006221005),(738,3416435),(742,13724936101522781667380),(749,131955220422673),(750,1117027414004367540),(751,132506721845329),(781,1693422187489157224),(788,3539038),(789,14351864145614343323654),(790,13651153631026661179442),(791,14499438098204019736582),(792,2621629),(793,14647012050793696149510),(794,14315123789751604543522),(795,9298275992726473170974),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,1026942225639637192),(800,1094477525197996179),(801,1139543212648317098),(802,3514655),(803,3547451),(804,74962293209726508034818248),(805,3350793),(807,66527433572440),(808,3481873),(810,3186967),(812,1914089222441615402),(813,3318039),(814,684627416971264024),(816,3514653),(817,6715403060181677498422),(820,2312442300355490579888528234397714),(821,3547423),(822,14499591230488700059682),(823,14647165183078376472610),(824,14794739135668052885538),(825,14499591248083033849922),(826,3187043),(827,720663361889706131),(828,3186983),(830,3350823),(831,3186987),(833,3350827),(834,2028448957264014187361744988487686),(835,1035945565730758695),(836,1585329197550338065),(837,51680200966182),(838,2744623),(839,3547439),(840,2271877479334687806636249575604240),(842,3186995),(845,3350835),(846,12064621012759039246370),(847,1058466322915647686),(849,1058449279075868826),(850,120410617782426),(852,3547447),(853,1117027414004408500),(854,3394610777814538117142),(855,1139544860908757171),(857,14020088512500852293692),(859,80273610948709),(865,3547457),(866,114363102478471),(867,563016481593081944),(868,14647165200672710262850),(869,3285329),(870,3318099),(871,14942313105852063088706),(872,15052993570294320398402),(873,1035908187906162790),(874,14757656497436332810258),(875,2621617),(876,120960977551507),(877,6308986968),(878,3383631),(879,16711401502),(880,3514703),(882,1089951383434608754),(883,13208413748962376736809),(885,1080944184179867760),(887,3383643),(888,13873392827809613463640),(889,3514715),(890,2515266406971510306941989988876316),(892,702641815480746012),(894,1589839395724034140),(895,3481963),(896,3514721),(897,1116972981198831736),(899,1026919683100868776),(902,21475860509),(903,614092012926716688527107997874),(905,2271889873848535090615370251567138),(908,139104060407989),(909,21475319837),(910,104576031414278396255133725),(915,2454431560583041301546289728946210),(917,11585073225236054728730),(918,1139536064883155144),(919,1053937981860438171),(920,134702725243050),(921,3416427),(922,16242229475),(924,1135011022027186332),(926,15772434571),(927,68916704763853643288092819),(928,4464621029226761625617),(930,2629726),(931,626472622171585122908373622984),(933,563013731404709948),(934,6899902026121131114550),(936,6308724784),(937,3383667),(938,3407966),(939,3440734),(940,3473502),(941,3506270),(942,71032730812578761746538634),(946,1094478076094660755),(952,1558314196654440474),(959,1116978479696125980),(962,1657386792527913033),(963,100061531258905),(968,1117012564556595289),(978,8117414157133615882380),(979,1049465169229701254),(994,932345188222902326),(995,1040428282691272873),(998,8053940323),(1003,139102986403949),(1010,103366643761299),(1011,51680737902614),(1013,51679127093270),(1015,102815746965565),(1017,3221610538),(1019,1657386792527921231),(1021,423371354281492522),(1023,9335151511563212128460),(1025,123617277192007761833295906),(1027,4612194984016132948048),(1029,770096),(1031,981902380739747991),(1033,123616539322239865447612450),(1035,1135006073687965820),(1037,1085497266528559277),(1039,819742548792098862),(1042,157236269932573),(1043,9335079442422691332250),(1044,13651113095330338922551),(1045,1630433364417462314),(1048,1103514961828012178),(1049,846779544954421399),(1120,76171477310752275358351477),(1136,1585318751787147337),(1137,196819561537571),(1138,74962292998031483535220909),(1139,3383583),(1140,423388396711567382),(1141,16644890744),(1142,231450889044006),(1143,1117024659184681049),(1144,68725785690141),(1145,1288079525166702614),(1146,3547184),(1147,51680267984918),(1148,3449209),(1149,3088705),(1150,66528238960688),(1151,792729752087707787),(1152,3383599),(1153,544999332895227992),(1154,1135011021960085660),(1155,544999332895195216),(1156,193519952723999),(1157,1139544862318485724),(1158,986391134678106271),(1159,157786227572816),(1160,563013732344250460),(1161,6308487190),(1162,3383390),(1163,98416425255046),(1164,983142),(1165,231455318769752),(1166,68725584298015),(1167,2891870),(1168,6308954192),(1169,3383611),(1170,1080990364070625361),(1171,9335079442422691348680),(1172,2028448957264014187371642338213922),(1173,66528238878808),(1174,3481959),(1175,4243233078744483151910),(1176,226507516444776),(1177,32988570443818),(1178,986406526632845459),(1179,66528238960734),(1180,8634121175970641477738),(1181,136355885252787),(1182,11142297321521979711530),(1183,8389353560),(1184,21475762223),(1185,1080983767806247005),(1186,423370803921633306),(1187,1080949679992578107),(1188,76473192009122789901680778),(1189,8929066404873044705419),(1190,1288081176581857311),(1191,13208413754460270772294),(1192,1360145915297792047),(1193,2039910),(1194,3375152),(1195,1094477525801844870),(1196,596757225119620152176533700742),(1197,129758144094347),(1198,157233854013465),(1199,9335169526511208620205),(1200,32989308600346),(1201,1139543212648366288),(1202,1139543212648317130),(1203,720663361889706038),(1204,117659489525838),(1205,117657543196806),(1206,963866538196222086),(1207,8670987639222433071242),(1208,9297875165763708354606),(1209,6715330995444370554926),(1210,2892097),(1211,3468402261007538716701),(1212,3481935),(1213,3449143),(1214,6308986960),(1215,599229175598864247485581377675),(1216,968376734960574611),(1217,3416379),(1218,981864992377716826),(1219,1134987379708313724),(1220,837749804301860922),(1221,6862904954082770862138),(1222,9335047917225567035451),(1223,1139531116141191322),(1224,8707921672962785788108),(1225,3088444),(1226,3481903),(1227,986391685037965469),(1228,1859767),(1229,7969961829225025069206),(1230,157236270161951),(1231,2170465435547780508135207559380998),(1232,2629943),(1233,2039922),(1234,16980418780),(1235,770108),(1236,7896026205551691227270),(1237,819735405792378934),(1238,132505111232621),(1239,51680268116006),(1240,12684345392),(1241,3416445),(1242,117659825176744),(1243,14315123807345938333762),(1244,16980418748),(1245,842261101920067731),(1246,9298240006267967611082),(1247,842260551895662682),(1248,1058448728581857446),(1249,1058470171944542378),(1250,1062978718233223343),(1251,9335151499467107565724),(1252,2892111),(1253,3416411),(1254,1121524414682103910),(1255,16644989048),(1256,119861130018911),(1257,138548934582331),(1258,68725785362461),(1259,1035930179346415677),(1260,1089973374874959933),(1261,13651113095330943262802),(1262,927821796849270862),(1263,792729753094414482),(1264,1548382),(1265,8633787858466026315806),(1266,983154),(1267,76473450479738995181469900),(1268,2271899778577775247328590166507581),(1269,74962293209726508034556072),(1270,132505715417264),(1271,3481969),(1272,21475860539),(1273,11585037196439035699226),(1274,30226244894692669781499910),(1275,972895730300797011),(1276,3449203),(1277,990912328102273183),(1278,933942),(1279,1878064824006098994),(1280,76171219020309195453202601),(1281,1089975025887764626),(1282,136351858475181),(1283,1950085030084952102),(1284,968361341596418201),(1285,8634062630277010899082),(1286,8080642281020750913695),(1287,73146911988722182323912850),(1288,120960976511003),(1289,1396179110363324454),(1290,1085496718383251629),(1291,3375293),(1292,68725785452592),(1293,753752),(1294,16107061360),(1295,9335169527061367455956),(1296,14429339750),(1297,933990),(1298,102816753819802),(1299,4612231017761222754364),(1300,32989308665882),(1301,517946946456313882),(1302,103366642786331),(1303,9150422825756194070571),(1304,544757697290793403921059741836),(1305,481935743771099215),(1306,7383693401798483610300883088785451),(1307,1139540460714762419),(1308,2028404384168011861222355525255174),(1309,8929066404872709161106),(1310,111838108835827811588194388),(1311,1693419988063027285),(1312,183626025787466),(1313,13466573562360965169186),(1314,1085496717980950733),(1315,990912328639144095),(1316,12322906978081263190095),(1317,175938840985820),(1318,1139536064882999453),(1319,13651108582383788974135),(1320,29922832695026112912244742),(1321,193521630543951),(1322,8892357583554284716208),(1323,13208332681418425950255),(1324,1139531115805270173),(1325,175938840789109),(1326,1089992620221554834),(1327,122105197364106410166902818),(1328,981863889644167215),(1329,8892393618398818992328),(1330,1630361895557636173),(1331,1058449279075721355),(1332,73148646126798443791212718),(1333,70730278001249820706291850),(1334,11807055738834237767768),(1335,1026942225773822109),(1336,13651113095330943262770),(1337,10215804678950112822160356924273177021203743819307332139276236253135757384),(1338,1139547609687875765),(1339,8929070911221921120426),(1340,522480785271013458),(1341,87971601760283),(1342,130306826453197),(1343,1139544862318100653),(1344,1058466323519676623),(1345,129207784546474),(1346,1585335794620104733),(1347,1085496717980573866),(1348,14026522716),(1349,563001634427650090),(1350,8412701696994047139994),(1351,163425616307353245215308726278),(1352,8929034874177625145458),(1353,986376289995923603),(1354,8412526042313250930856),(1355,15089945614031377539106),(1356,846779546095444138),(1357,846779546095444141),(1358,9335169527061367193780),(1359,9298244509318241452204),(1360,986399381082292371),(1361,138548934844507),(1362,76473487157030168680571050),(1363,157235464626202),(1364,837755298839748666),(1365,1139543212648366256),(1366,968361891486474387),(1367,986391685037899935),(1368,73146948904731627220058258),(1369,138553096110173),(1370,9298248997517256466510),(1371,103366643630219),(1372,1094495120403939467),(1373,1139547611231781052),(1374,8486321992267675230262),(1375,9335151511563211866284),(1376,1058470170803527855),(1377,9003105586046356021395),(1378,76473413581726355199271084),(1379,1139544862318485692),(1380,104576031423286146071388186),(1381,8892357580805304320145),(1382,990912328639144093),(1383,13355929156955920621615),(1384,981871588574732318),(1385,139104060145757),(1386,117657945710681),(1387,136353804386393),(1388,100615112966278),(1389,96768768655499),(1390,12282216478),(1391,1067447679351627914),(1392,9298280541963685331113),(1393,111230510303786039700488240),(1394,716156463526002742),(1395,9335156008563756302517),(1396,1080994218401956011),(1397,120410617364573),(1398,13208386729564038815782),(1399,10847005300604660940839),(1400,1135020365459718225),(1401,927827294809628700),(1402,16175112368),(1403,71335294344893546842390699),(1404,8707921672960638042284),(1405,9150675058121249792105),(1406,9150639029324163661929),(1407,1116991675178483832),(1408,1135040161366614133),(1409,13355924648408021327914),(1410,1058449279075877039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24006800f0325 0xa043834b0789e6 0x23642df88d49613 0x19c633886b49617) (w 0x17f235ac5bf1095 0x2a841754b0d8a26 0x45431d4aa18292 0x4f42464115822e)) (q (w 0x2c4618484da961f 0xbc417683111611 0x15602a814e9627 0x2b1258aca970da1) (w 0x105c3114ac5834a 0x2342ee44e789ce 0x2a7a046cabf153a 0xdec248457f8afe))) (q (q (w 0x2c660a489de962f 0xbaa58dc2790569 0x14c2064b1d861e 0xbcc557404f809e) (w 0x8043f2440d83da 0x3c004818e955f 0x3400489dc963f 0x1eca43ec87d001e)) (q (w 0x137c44f4b218232 0x2c860938b209647 0x2112592c0d90f1d 0x2612593c83503ea) (w 0x182594c6f90936 0x1160b2815f008a 0x18608e81270f41 0x20e2592cb251075)))) (q (q (q (w 0x1b4a524c8451492 0x22b4006800f0012 0x2a460078a90915b 0x1a3611e868d0795) (w 0x2322503ca070c51 0x8ea595c84b036e 0x94c1904b2d83da 0x39c078818e965f)) (q (w 0x56c02e84ba81e3 0xd8429044bb82be 0x2cce12888f69663 0x1aa42fe84ff1425) (w 0x2cd648a86290e76 0x24520ebc1d708f5 0x12843674b37804e 0x200e18188029673))) (q (q (w 0x20ce098883302e5 0x1b441f3856509ad 0x2a6259dc44f08a6 0x2a5c39b4b3d8466) (w 0x17f422782970b9a 0x1b422e6c31f0c02 0x154239bc4a50942 0x114c4704b3f8732)) (q (w 0x2ce62528b3891c3 0x6fa5a0c28305d5 0x4d44b54b43802e 0x19de0968676968b) (w 0x26d25a3c4010b55 0x140a5a4c313061e 0x2bbe289894f15de 0x2d2e31a8679037d))))) (q (q (q (q (w 0x150a5a6c73b0b99 0xe4c36c4b4f8dfe 0x2d4e03d896a96a3 0x25aa5aac3930d89) (w 0xbec4d34b5780fa 0x2d6e091862a96b3 0x158a545c0271515 0x2d3c3ac45638cde)) (q (w 0x98c4da4b5d8aaa 0x13144d34b5f84ce 0x153a5b0c7d1098b 0x1ae21c7c56b071e) (w 0x2d9618f8b63966e 0x2da64298b6785f6 0x11ea5b5c3e30ed9 0x5b229ec6150a7a))) (q (q (w 0x2b5c4904b6d8cd6 0x127c4454b6f804e 0x2dce56b86da96e3 0x16825bac0270bc2) (w 0x37c3154b7786ca 0xc5c18c89b496f3 0xc662948aaa862f 0x15dc312836f1499)) (q (w 0x2df6125880a96f7 0x164426b855315a5 0x1afc36089ef0e02 0x21da569c3ef0646) (w 0xacc23f82d3154e 0x8b429881ad0b42 0x19ac354833d136a 0x17442e985750ad2)))) (q (q (q (w 0x223c31186250c52 0x2da444d883b10a6 0x6842f481d096ff 0x16ec407810c9703) (w 0x26d427180350902 0x15a411680231702 0x54c4f6836f0c2e 0x2dfc25a84b7149a)) (q (w 0x226c4478b7b134e 0x1f445be89e116d2 0x97c5694153804e 0x1db44f08153112a) (w 0x2da444d817b004e 0xddc1b885a082a7 0x17f42898a2286ef 0x164c2fc8908896f))) (q (q (w 0x27bc38084b707de 0x1af435f86c111f2 0x17843b68899063e 0xc5c1338265112a) (w 0x92c2d287d105e6 0x12d44e88b7c862f 0x26d42e98623096f 0x2da444d826304ce)) (q (w 0x27bc1f7859089c7 0xc8c13286bf0eda 0x174c2a98231136a 0x12dc12586230c4a) (w 0x226c18b84e3112a 0xbcc5b0431796d2 0x44406380f8896f 0x27b401a8023021e)))))) (q (q (q (q (q (w 0xcf44da822d0902 0x17442e985750ad2 0x226c5bd86230c4a 0x168201ac88f16d2) (w 0x8c2f487a71512 0x27441b78569045a 0xd424984b5149a 0xd65b4889b111e)) (q (w 0x288a240c513126d 0x9c24084e38b4a 0x22542de85cf1132 0x12065b4889b0c46) (w 0x2d32407c3e71629 0x202c48a85130d72 0x27442f0889909c6 0xd444a8481096a))) (q (q (w 0x22340a98317096e 0x16945b4889b0fea 0x54e2f48890806b 0x18a218bc02707e9) (w 0x214c3d8811916da 0xd601a87d1004e 0x1e9a1fac36f0e59 0x9c5be44818046)) (q (w 0x138e01389e0896f 0x173c44c8ad71255 0x2dd249bc0270b7a 0x138c49b86230926) (w 0xd601a8b691136 0x92c4e8c0270ea1 0x2a2633c863493df 0x2d2a569c0271015)))) (q (q (q (w 0xacc58d801703aa 0x2c5617a82f704f2 0x1d6c5a6c6451339 0x202c59a8b1496c3) (w 0x1aa43fa888d1132 0x1d542e285ad0c52 0x2c5641d889704f2 0x122c2a4813713bd)) (q (w 0x224c5b0888b090e 0x100458a85f70f9a 0x1d542e285ad0b5e 0x188c2de8625046e) (w 0xbcc41d889704f2 0x2d944298b691136 0xd43e88027096e 0x2c5601387548a93))) (q (q (w 0x1f44514c1191451 0xbe441d889704f2 0x214c01a85490f62 0x189c0bd8ade8a93) (w 0x694150815f02c6 0xa3400580b9015e 0x16cc31140b98522 0xbe43d880b90523)) (q (w 0x214c2a48b6505e6 0x225a05ccb691136 0x214c1388279006a 0x2c940be45499076) (w 0xd20bec83b0fa2 0x5f4179889b0522 0xd65b485490172 0x222c245811302d1))))) (q (q (q (q (w 0x16bc20087d111e6 0x19142e286230b7a 0x225c58d86a70d42 0x2c940be82f3006a) (w 0x226c41d88530172 0xd62a487d116d2 0x49c16d8b4d0d61 0x2e63e884b51116)) (q (w 0x1f4405c8a290f61 0x1ae4473816c8173 0xe141f84169824e 0x2a5c37181fd04b6) (w 0x1b443398681032e 0x10420d83a30d9e 0x132423c84d509ae 0x260c4e586fb05be))) (q (q (w 0xc8c4a6866511ce 0x222c1aa812702d2 0xbd43d884b5149a 0x21a405c82f705f2) (w 0x8dc3fa888f111a 0xd401384930fa2 0x2da444d88530a92 0x1060138628806b)) (q (w 0x25b205cc6c3063d 0x25aa0b4c17301ca 0x1f40b48077025a 0x5f601a816982ea) (w 0x2da444d89370c45 0xa462de890a83fb 0x25141f1803f0795 0x92404181ed10ee)))) (q (q (q (w 0x284c31a81ad0c56 0x1b8406b80db04b6 0x1d6c3f3880b0d52 0x5dc013876d0c52) (w 0x9e43fa888d10d2 0x5cc0968b5686ab 0x4a609489448a93 0x18d431580390a91)) (q (w 0x35c06d8a1303aa 0x1f9c40586a901aa 0x223443480270c52 0x36e1aa82790fea) (w 0x152409680ab02bd 0xd5403e807712d6 0x1e3c25b81fd112e 0xbcc01a883b02fa))) (q (q (w 0x214c5b282f505ee 0x1ec417c89a68157 0x2ae01388530156 0x1c120bec2f916c9) (w 0xf6c01384d70172 0x25a205cc4930b3e 0xc7c360870114a6 0xd56038876c83fb)) (q (w 0x268a2a4c02716e5 0x269c17a82f701b6 0x15240b4878f004e 0x20ec4298169096e) (w 0x36e0558493006a 0x9a43b683e312d1 0x124c0138977006a 0x214c06d87b10156))))))) (q (q (q (q (q (q (w 0xfbc1aa45498496 0x9c4bb8549112a 0x1ec40558493006a 0x1526125885301b6) (w 0x1684011850b0f4d 0x2e41ed8569045a 0x2254360870109ae 0x226c01381fd063e)) (q (w 0x2ac249803516d2 0x214c06d87b105f2 0x126c4be40358a92 0x2e61298a188157) (w 0x214c0138b591135 0x141c1ad852281b7 0xef419e41fd8a06 0xaca2a4c59f13da))) (q (q (w 0xf2c43b45b3835e 0x47e08f8b5a8d43 0x1fea371c0dd16f1 0xb4412047fb83ea) (w 0x18a434786a90566 0x2d940a988f3836e 0x20ec01a8821004e 0x7cc094415390a6)) (q (w 0x170405284070c72 0x1d542e285ad0b62 0x14742a241298d9a 0x3ec01f8b6f1282) (w 0x47c05080e10c72 0x4a40d581f5128a 0x18f432d86750e4a 0x16cc0da81970c6a)))) (q (q (q (w 0x1ccc36186a91426 0x9e43aa86290fce 0x21a44798153112e 0x208441d87f5111a) (w 0x9c06d8605006a 0x214c5b282f505ee 0x284c44b41299132 0x6dc31486a90bc2)) (q (w 0x214c0948953004e 0xd601a88211076 0x65c0d585c30b59 0x15a42cf41298e12) (w 0x16ce59287d082a7 0xd22a4c42f0a91 0x1ac4b5465b8bda 0x14bc4da472580ca))) (q (q (w 0x24de1fc8aca91e7 0x26d216cc1f505b1 0x25aa135c26d04d6 0x98c472494d8042) (w 0xb0416189b504aa 0xbcc51b82be8583 0x124c35681d701aa 0x99c12189b50052)) (q (w 0x49c0f68569006a 0x2b5c378424390a6 0x245439d86b91132 0x6408f42c3804e) (w 0x146c31a816f02da 0x6b40f8892f0a06 0x27ac2a9822d0a86 0x18a433581a10526))))) (q (q (q (q (w 0x1d5c29987550e66 0x263444546ad89be 0x2d7c12187510052 0x1a82121c8530496) (w 0x90c0a983db07a6 0x15a4321854b06f6 0x90e3ad86e112be 0x85656d82150491)) (q (w 0x1b5c35689b50386 0x1ae416082431126 0x22444af89150586 0x17c42f6899913fa) (w 0x223c44688690fa2 0x9c15788530fea 0x90e44c8895006a 0xb062cf836f0121))) (q (q (w 0x1ae40b4871b0f61 0x214c12189150586 0x179c44a80db004e 0x17341914243806a) (w 0x2cea161c6b90e76 0x97412c82f50c7a 0x2a2457745cd8c02 0x137c12e825905ea)) (q (w 0xb0c2998323063e 0x144c48a87570d72 0xabc3fa888d1122 0xb0e4298899006a) (w 0x1bec28985cd0989 0x21a448a873b0e52 0x173629b87f5111a 0x173412f83550fa1)))) (q (q (q (w 0x214c2f888911016 0xd44108605004e 0x9c16143559132 0xd5444985f10c0a) (w 0x208412180db006a 0x2502121c0350bce 0x26c431042c38e8a 0x2bdc32143558ba6)) (q (w 0x27ac12583550e6a 0x9c44781a1034a 0x90c06d8569046e 0x844115825486ab) (w 0x1cd4321854b00a6 0x90c11b83550cb6 0xd42f880db0ad2 0xd561298ad28423))) (q (q (w 0x90c10885cd912a 0x1a862f880348423 0x1b22356ca430acd 0x140443b84190682) (w 0xfdc1fc833d0e42 0xdbc3b685670a22 0x944126859d0b3e 0x154c1d3880b0496)) (q (w 0x225c26f8acf0a8e 0x223443485830cb6 0x22440fa8605111e 0x1d5c29987550e66) (w 0x255232dc853004e 0x245432d889504a6 0x168232dc893004e 0x196a378c52707f6)))))) (q (q (q (q (q (w 0x90c06d82110d42 0x151a06dc0350bce 0x84626f87550e66 0x229a0fec71703f9) (w 0x2a7a121c8df0932 0x1ce4178465b8402 0x26b446b46a185d6 0x18cc32f812a8e73)) (q (w 0x18ce1d6860e8257 0xc2a32fc25b0645 0x19c614a830b8ce2 0x1dda3a2c3090f5d) (w 0x176e2ed876b07c2 0x21e20edc91503b5 0x136424c880b87c6 0x12643a548e589aa))) (q (q (w 0x25b602e833c8e97 0x2c7a3a8c2530ea1 0x6dc4d74977801a 0x18a433588249307) (w 0x263645c8a908c53 0x24ca4d3c3e11241 0x14442ef49ad84a2 0x2b421c80d28bbf)) (q (w 0x1df424c876e935f 0x28a656887e29363 0x28de3dd830911b1 0x1b42521c03d03fd) (w 0x432251c4a70946 0xc0431e44a781e2 0x13c427685fa9523 0x184c1d689e89597)))) (q (q (q (w 0xe8c23d49e98c1e 0x125c3aa897d1396 0x222c31487b0959f 0x2b7e09c8b4495a3) (w 0x2bbe0068b091639 0x213257bc8030e6d 0x49c41a4b1f927e 0x28be51788d0966b)) (q (w 0x11e2071c65701c5 0x220a1bec47b06fa 0x57232bc8810aaa 0xc344da4b3b88ca) (w 0x2400786ea968b 0x21c44944009801a 0x123a006c8091166 0x1c725a6c37b0926))) (q (q (w 0x8a44bb471d8936 0x1c743d5422983ca 0x6dc5764b5790ba 0x217c586886296b3) (w 0x243c4124b5b90b6 0x7d4466490f8936 0x26743f14b6190be 0x192c00a4b6990ca)) (q (w 0x22d400440158946 0x1e3422b88868013 0x1e3622b88628c97 0xf8c3bd84570ebd) (w 0x1d7e26a84d70c96 0x2db63cf845711bd 0x2bc23c5c78d0f15 0x1e3626c84d50932))))) (q (q (q (q (w 0x1e343af849916d9 0x192c1f088ee96df 0x184a325c4d509ae 0x2dce44d88991602) (w 0x2be24b7c39312dd 0x1e444724af98ad2 0x1d7c5b789b11152 0x23965b488a88f23)) (q (w 0x11aa5b4c52f03d5 0xf8c3bc446b8672 0x1b1c46a4b6f910a 0x11443684b7591b2) (w 0x22625bcc3e707d6 0x235a5bdc5f30bce 0x2aa442a4b7596ea 0x23345858a709553))) (q (q (w 0xfbc2954b7d91aa 0x2e062aa891096ff 0x15425c1c4a909f9 0x12a45794b85831e) (w 0xfbc3dd4b8795e2 0xaac4d74b898ec2 0xa8e1518ac4935f 0x27aa261c4c311c1)) (q (w 0x69412a48e195ea 0x158e277856284ab 0x2562356c4ef0d59 0x132c489495995ea) (w 0x243e260890e8997 0x2b22314c4c10c51 0x2bd42a449eb898e 0x1306260874a8a93)))) (q (q (q (w 0xf2a1bec4c706f9 0xcd41fe44c787c6 0x235c5be88c487fb 0x10ac19c8a6a8e97) (w 0xbc2535ca0b082a 0x5c45734ac58322 0x2b260d4872d0c46 0x14e64e585c50a71)) (q (w 0xafa573c5110b45 0x6420e7c29d039e 0xc36a4b7d850e 0x15fe2bf88e08dab) (w 0x1c9a1bbc377006d 0x6c4fa4b8b852a 0x137c46949f58a06 0xb6e08c82da971b))) (q (q (w 0x2b6a02cc0590785 0x277c55c4b8f8386 0x63c2c0404f809e 0x8ee129823a9573) (w 0x26ea5c8c17701f9 0x17cc44a4b9382f2 0x2e5e2f980da972b 0x26f61c989bd0db1)) (q (w 0x2bba5ccc13b1519 0x2bba5cdc2ed0626 0x212102cb9b040a 0x263c19e42c38586) (w 0xbcc4994aef868e 0x2e765be82ea9737 0x1be609f81310df1 0xbb2161c2c31729)))))))) (q (q (q (q (q (q (q (w 0x2e7e5cb820913c2 0xb0a106c20d167d 0x2e72161c049173e 0x2cfe48a86b90c62) (w 0xbc25cfc2c3172e 0xbc25d0c20b050e 0x1f425d1c191031e 0x191444587b1104a)) (q (w 0x4fc5d2c5f30eb6 0x2b640a48ba7826a 0xb0e5cb8b9f0586 0x22525cfc4b50915) (w 0x103c44c4ba9881e 0x2eb62f988989757 0x2ebe09f81430e05 0x25f443b872516d5))) (q (q (w 0x1ec2392c00b00f2 0x1c96392888b0936 0x1774023843902c5 0x188c17682eb0542) (w 0x1b6c3c68493062a 0x3aa023c9150df6 0x1e402340eb82ea 0x1c940758ad700ca)) (q (w 0x76c41140478bda 0x194023876f00ee 0x16c2023c5f30fa2 0x20aa075c1890316) (w 0xbb4312816383da 0x224c44d84df062a 0x24fc2498891112e 0x1ccc3ad870109aa)))) (q (q (q (w 0xeb411346db8eaa 0x14e448885ad080a 0x2dcc44d8b010606 0x1d243ab89f90eaa) (w 0x225c4468869122a 0x6840b18a9c844f 0x14e6102831505da 0x226c24c82271239)) (q (w 0x225c44984df0a72 0x113c2298891111e 0xabc3aa87330db6 0x2dca113c5ed059e) (w 0x24543a4889b0932 0x83c533864305e6 0x11c1618ad1044e 0x17cc44585ed0e6a))) (q (q (w 0x73e51281ce808f 0x89e5d0820b1589 0xcf2023c047167d 0x99c5c745398e8e) (w 0x190c11582548db7 0x11c06d472595f2 0xce41f98538808f 0x11e2f980468a73)) (q (w 0x1d1e13381c30491 0x1d5648a86b914d9 0xbb4029800b12fd 0x17cc02389e1173a) (w 0x14e0c88948808f 0x2bd41fac61d07e9 0x11e0238b968c3b 0x432357c2a10d5d))))) (q (q (q (q (w 0x11a3c6c36706d6 0xcc1bc40478bda 0x11fc1ec40338a62 0x50c09c8ba49047) (w 0x11c5d3804715b2 0x5240a58ad89057 0x1dba023c0471056 0x11c06d480b9016)) (q (w 0xf4c1cd40478be6 0x245626f8b029057 0x252248ec0471759 0x52c4bf49e1850e) (w 0x10044ed497f8016 0x13d427b859a94cf 0xda61b4835089eb 0x17f2536c40f0b29))) (q (q (w 0xe544bf4a5b94b6 0x110622083d892ff 0xbc2562c1b70565 0x9cc1594a0d941a) (w 0x211c56288c495a3 0x2ae60cd8ab8958b 0xc2456cc5bf0575 0x2ae60c98ab895f3)) (q (w 0x226a416cac51059 0x1ec444988951622 0x4fc0a186ea958b 0x2cfe05880d09623) (w 0x234c44489eb1151 0x8b6116859e96e7 0x245a50cc0271431 0x6dc3454b8f81ee)))) (q (q (q (w 0x6cc15b468b804e 0x21e41f088a29743 0x2e9e2b4836e974b 0x2eb63e783e10fb9) (w 0x1d9a3a2c7451111 0x1c1a5d8c773036e 0xbb417582850402 0x2ed60988a089767)) (q (w 0x222444086570a85 0x2ede104818e8caf 0xc7c12582f31531 0x2cb61258b2c9773) (w 0x2eee46281b7108d 0x1d5a5dec2970615 0x2ee41914757804e 0x9c48f864a9773))) (q (q (w 0x247e55a88868c97 0x5aa481c0271205 0x9c0b7416b804e 0x136601384d882df) (w 0x5b226ac02709a9 0x9c23d416d804e 0x11e6013847888f7 0x135a23bc02708ed)) (q (w 0x9c26944d7804e 0x11f6013847c89a7 0xf3a1e5c0270795 0x9c48943cf804e) (w 0x23de01388f69227 0xe1a4eac02713a9 0x9c3444387804e 0x1b1e01386c68d13)))))) (q (q (q (q (q (w 0x24aa3f3c0270fcd 0x9c3ad492b804e 0x1d6601387588eb7 0x1faa4a2c0271289) (w 0x9c04247eb804e 0x24860138920810b 0x24ba403c027100d 0x9c53c492f804e)) (q (w 0x241e013890694f3 0x25f23a0c0270e81 0x9c524497d804e 0x1a36013868c9493) (w 0x75a488c0271221 0x9c5ae41d7804e 0x14f6013853c956b 0x2e23fdc0270ff5))) (q (q (w 0x9c05540b9804e 0x84601382108157 0x260a503c027140d 0x9c5674983804e) (w 0x2cce0138b32959f 0xd323afc0270ebd 0x9c3a8434d804e 0x3fe01380fe8ea3)) (q (w 0x2e025aec02716e9 0x9c2634b75804e 0x2a160138a84898f 0x193a3c8c0270f21) (w 0x9c478464f804e 0x11e013804691e3 0xb0a0edc02703b5 0x9c4d342c3804e)))) (q (q (q (w 0x2ce01380b2934f 0x1d52474c02711d1 0x9c48e4755804e 0x75e08e81d6804f) (w 0x92248ec02303a1 0xe1444944818902 0xd2e1c6834a9703 0x2efe22884550da1)) (q (w 0x135a02cc57900b1 0x5b25e0c3dd092e 0x4f45894bc38232 0x107405386849627) (w 0x2f16401831e814f 0xf431d4bc78e6e 0x8fc11e80a1002e 0x239c480816f02da))) (q (q (w 0x206e2bb881a9203 0x5ca4e4c9c909ad 0x1b925e4c13102ee 0x1b925e5c173025a) (w 0x1bea5e6c06b00ca 0x3943724bcf966e 0xf644424bd181d2 0x2f56335804097a7)) (q (w 0x2c52237c14308dd 0x2c47f4bd79366 0x574080809c91ff 0x19ac0b7410180ba) (w 0x2f6e0fa894497b3 0x2f7622585ef06a1 0x1d525efc2f313a1 0x225a5f0c42f089a))))) (q (q (q (q (w 0x22e45f088db08ba 0xec44154be18672 0xdb41b3869e9057 0xc7c0ea880286cf) (w 0x1ec0c8469f8646 0x2dc5054be38102 0x1b7c3f040b78292 0x2f9626f88d08dbf)) (q (w 0x29da5f3c2670109 0x24741244be98536 0x159e38f8566923b 0x16ee2dd89990e1d) (w 0x18f2387c0d30211 0x179406d471f84ae 0x2fb625b85a097d7 0x25f25f7c2f30989))) (q (q (w 0x25d426b4bf187b6 0x2fce271862292eb 0x26425fac5690121 0x27ca4c8c54b0762) (w 0x98c54d49f3823a 0x164c59b87289537 0x2fde1058bb88b27 0x22225fcc25f0641)) (q (w 0x154c2de86090c42 0x171458a4bfb85e6 0x2ffe13c87e697fb 0xf2a600cbd70c21) (w 0x27fc58a4b819702 0x300e4bc875893ff 0x1c5c5984c058796 0x2cc640186c70bfa)))) (q (q (q (w 0x1fd4446889b1602 0x9444e84c07912e 0x302e1bd847a9813 0x26d2606c16d0fa1) (w 0x9243e38509142a 0x2d02284c20b16be 0x25aa50ac96b15be 0x2d0603580651726)) (q (w 0x36a32cc6590eb1 0x1fbc1904c0f8262 0x226a3f7c2510d86 0x27ec18a888b0932) (w 0x1c124fdc49302c2 0xf8c4fd84d70fde 0x10c025804d10ee 0x1db4074896b00f2))) (q (q (w 0x36c4dd8b4102e6 0x303c0b4882102ea 0x3a624c84d48087 0x2f5402181131819) (w 0x2254135809c82d3 0x27ee089816c8fdf 0x2d125a0c06d0109 0x25c59d43118622)) (q (w 0x16fc31986d0812f 0x135c13f8453089e 0x18f4249869509aa 0x8840af830b0c6a) (w 0x1bec18f82f3052a 0x239c04f89b30d72 0xe1c47b80f90cca 0x354010889902de))))))) (q (q (q (q (q (q (w 0x22340888109058e 0xb3c41d88690fea 0x1f4401a81d3029a 0xe1e49b85cc8223) (w 0x19c0f1809d1042 0x3e40cc810f00ae 0x44406380cf111e 0x18ce0bd802f02d2)) (q (w 0xe1c04e837912d9 0x208408781e303ce 0x18cc0368021004a 0x5ec4478111019e) (w 0x1b42087c169005e 0x17fc35c84271202 0x40423188990646 0xf74249889504d6))) (q (q (w 0x13541ed83df07c2 0x23d4382874309b2 0x223c43487f5111a 0x11340b481a102f6) (w 0x78e29485a08223 0xdcc08380cf08cd 0x25c2d0426b83ce 0x5ec13581eb0206)) (q (w 0xb1c5b44103805e 0x92c12988950206 0x8c41088770222 0x223c036806f0042) (w 0x272081c169005e 0x24da163c05d07f2 0xdce0bd8097019e 0x180406a8bd90e85)))) (q (q (q (w 0xdcc2d0851104d6 0x223c16384631132 0x11340b4802f02f6 0x2262135c7d1021e) (w 0x223c02e84630166 0x9ac44a810f089a 0x19c597882086e7 0x1c1417981990d86)) (q (w 0x25c4848161018e 0xdcc04e83db08ca 0x5ec447826b112a 0x40c2268169005e) (w 0x57204bc7d1021e 0x1a42498199018e 0x444382887709aa 0x99404a882111ea))) (q (q (w 0x113408180970496 0x1f440b4817b021e 0x113450d40958086 0x301a081c493012f) (w 0x9fc13085a5036e 0x1a54349860507ce 0x18d4337830b0d9e 0xadc11081d5032e)) (q (w 0x113c191831f056a 0x226426a84d708a6 0x24c4da8293058a 0x56c24983bf00b6) (w 0x25ec35c86fb02be 0x239c04f80c711f2 0x5bc56f80f90cce 0x1fd444680d50042))))) (q (q (q (q (w 0xb3c41d808b10d2 0x10c3e8817b029a 0x3e601a80950622 0x124c04980970211) (w 0xc440bd815f02b6 0x25e07c8035012a 0x3e61ed83e10fdd 0x94c04e89371129)) (q (w 0x135c38288f50496 0x1bc410887701f2 0x3e6447802b00da 0x124c07c8ab712d5) (w 0x3344da805b02c2 0x5a404b80cf018e 0xd40bd80950622 0x25e21b80d2812b))) (q (q (w 0x34e19a836d0e1d 0x1d6207cc025069d 0x1554600410f8dfe 0x8cc1188b048223) (w 0x8c6496875882d3 0x135a119c3551041 0x2f4147426196f2 0x9ae1f784d684cb)) (q (w 0xadc14a80a30cd1 0x1b0c354831f0566 0x2b4c020825d04b2 0xb1616787f5111a) (w 0x20ea1a7c3e109b1 0x23b2162c035058a 0x9741858757052a 0x1ae418f83230442)))) (q (q (q (w 0x1fd4446814d166e 0x1b3a1b6c605059e 0x135c23c83eb0806 0x2c544e5849b159e) (w 0x44c0a38c0c86e7 0xde41b9888a86f3 0xacc13882eb0226 0x1d5c3ad897b0c8a)) (q (w 0x884180825d032e 0x1bec18f832305e6 0x21a43fa888d0d72 0x20ec162836d0f62) (w 0x2fda162cb37006a 0x2f242d9436d96c6 0xadc04a837381aa 0x97c35487b10eda))) (q (q (w 0x1ae456980410e1a 0x20ec162889b166e 0x12a456242c5806a 0x1f321bcc7b11136) (w 0x162426b43878bee 0x154c312849315a6 0x1bfc53b81ed0a86 0x2afa1dfc0350eb2)) (q (w 0xefa1fcc1a50bae 0x160c29b83f9070e 0xf9c4be43878bc2 0x65c31e86cf0946) (w 0x96422784530602 0x2b4c059831f04ba 0x21a43fa888d1132 0x9861308a1a877f)))))) (q (q (q (q (q (w 0xfe61f5845509b1 0x1bec35c8387077d 0x1c42d94387942e 0x96418582950fce) (w 0x254569831f04ba 0x1fd444683870f62 0xd411982cf1076 0x9aa1c3c6050d72)) (q (w 0x1db412f83ef15c6 0x285c39486fb070e 0xefe12f8b7e870f 0x97413083f9178d) (w 0x2543c78ad30d3e 0x226c1bc83bf0eda 0x21a43fa888d070e 0x1ae429b82c50b06))) (q (q (w 0x2cdc3a487290df6 0xde603e87d084c3 0xe1e089813f1819 0x6b410584b70491) (w 0x8cc1308893058a 0xf542874233806a 0x2d7c29481c70b42 0x2045a94261936a)) (q (w 0xc3c3988620858b 0x10de105864287f3 0x118e49085df0c9d 0x1d40bf83770211) (w 0x26a40a489c7085e 0x2254040896b142a 0x188c0d0807b0466 0xa940418035061e)))) (q (q (q (w 0x28141308a25054e 0xd411988950596 0x176406582ac854b 0x15dc130830f0506) (w 0x25ac2d0859d08fe 0x1ec44781cd0a16 0x16f456a891a8197 0xe1c15681070cce)) (q (w 0x5fc17589a9015a 0xc3c50a828306ee 0x204130896b0342 0x92403a82010106) (w 0x17dc03d82a50196 0x92c01a8233112a 0x76438940ad95a6 0x1b3c52f82b28197))) (q (q (w 0x25f42a183dd0b52 0x188c31084930aa6 0x193c2fe844f0b7a 0x223414984c30196) (w 0x1bec27d88690fea 0x1bfc02086a90e76 0xc7c11082f30eb2 0x3e20e6cb370d72)) (q (w 0x71c0f1850f06ca 0x7344da40f98a52 0x2ee40f6820101f2 0x2b443b8b370d72) (w 0x10dc44988971076 0x92c01a8233112a 0x154c16040ad95a6 0x2ee417981ed0a86))))) (q (q (q (q (w 0x1d6435c86ff063e 0x2b444884df166e 0x225c4478ad30496 0x8cc44a84371126) (w 0x23cc2ce40ad806a 0x8042a18553079a 0x1ae401a8bb903da 0x22543ac86ff166e)) (q (w 0x2cdc35c86d70466 0x178c449889109be 0x225c21b80ad1132 0x2b61198895006a) (w 0x289a07cc4fb1231 0x14442cb8a9905e6 0x154c1198895006a 0x2ec2418594838f))) (q (q (w 0xa744b5839b0822 0x2a64011873d07a6 0x2a0c2a885991382 0x1d7205dc20b0a9a) (w 0x1ec4266813d058a 0xbcc18486a30fca 0xc8c35d89b30c22 0x82c2a685530496)) (q (w 0x2ec2d041cd806a 0x7343e389b5038e 0xd4101820b0a9a 0x2a7a05dc233112a) (w 0x2ee20e3c59d167a 0x71c28885fd11f6 0x8cc44a8035096e 0x24c20e6c89b0176)))) (q (q (q (w 0x9862888203966e 0x80425b82a5953e 0x3e458080bb039a 0x226c1198895006a) (w 0x80415240bb815a 0x8cc44a80350416 0x67c1b68a9e81f3 0xd407c891d0902)) (q (w 0x2b425b8233112a 0x301443b41cd8176 0x15441ed83d306f6 0x24742408ae10b42) (w 0x25a2152c233112a 0x5bc31c87d10712 0x156c158827b032e 0x150c2d6801b0366))) (q (q (w 0x27e428082930a06 0x26d4335892d0dfe 0x1043ac87570a22 0x2a7c57084df0422) (w 0x7b410582011126 0x1fd444684b7054a 0xd444b883b10d2 0x2b444d8233112a)) (q (w 0x73444c80bb1122 0x181c5f8859e839b 0x1d6437f85430aa6 0x7b4105889309be) (w 0x8cc44a8035054a 0x226c2df88991122 0x2b405d81cd096e 0x2c645b840ad912e))))))))) (q (q (q (q (q (q (q (q (w 0xa743d884110576 0x12dc54c82f30622 0x22640d0889b1602 0x225439a85090bc6) (w 0x2b4270820b0466 0x15a41fc40bb806a 0x1cd4284820b0176 0x225401a80ad09c2)) (q (w 0x127423d40ad8466 0xbc420386cf0226 0x16ac138827b0836 0x1c4438a82170b5a) (w 0x17fc2fe83610a42 0x2ee1bd8869111a 0x16f4485849309ad 0x23e438088990176))) (q (q (w 0x1b042f186ef0ea6 0xf6c19086b90d7a 0xc544b1824b0f62 0x74c294831905e6) (w 0xfe455289b514ee 0x13ec26e88971076 0x15a401a854f0e6a 0x2ee119889509c2)) (q (w 0x24449b826f174d 0x92c28888fc839b 0x734152c59f0b36 0x223c4da85d71132) (w 0x188431284350b7a 0x73611988950ad2 0x6842b485e31539 0x26b2153c4e10e6a)))) (q (q (q (w 0x9b43b682a705e6 0x26d418781cc84db 0x9b418c41cd806a 0x22540568821039a) (w 0x81c0f687350466 0x2ee27080350176 0x135c238803b0255 0x37460685ab011e)) (q (w 0x1d4c328870101be 0x1afc3608b3311ce 0x94416687d10d72 0x2b5404a876d0086) (w 0xb3c43487f5120e 0x2b44108897006a 0x2ec580883b09ba 0x226c1ed82c90f62))) (q (q (w 0x248201dc0bb1602 0x9845f6404387b6 0x225444c8b010076 0x1cd42f180bb0466) (w 0x1e3c5e28bbe8077 0x129425487b1012a 0x23e43487f5111a 0x128a05dc5d51495)) (q (w 0xc7c04a87b11522 0x2ec44c8ad70986 0x93c126808f1136 0x208443487f5111a) (w 0x8cc44a888f126e 0x1bec35c8ad30926 0xf6c490897d166e 0x76c3b6408f815a))))) (q (q (q (q (w 0x208443b808f0177 0x76c410408f815a 0x23c1fb876d015a 0x732047c233112a) (w 0x54c4b1820703ca 0x8cc44a80350c86 0x80a095c0ad0076 0x1a2c4e642619602)) (q (w 0x20ec28882611132 0x2fb405688210466 0x4ac119889503da 0x16a4159426d811e) (w 0xf2c36783ab1222 0x1b8402086a90ae2 0x10641a08ad30eb6 0xcf414985050a06))) (q (q (w 0x273429689b5036e 0x144413088990a5e 0x20ec43487f5111a 0x225c1198895111e) (w 0x2b44108759125a 0x21dc0958bed1136 0x8cc44a8a87011e 0x154c2a8837b1506)) (q (w 0x4ae01d826d0a9a 0xe1451985a70a81 0x2b24311888b0926 0xcf4101830f0bb2) (w 0x78c2938899136a 0x15dc5ac8891139a 0x167c28885530aea 0x20ec01a84b70b42)))) (q (q (q (w 0x225c1198895111e 0x1bfc4968893011e 0x208443b812b0eb2 0x273444c426d815a) (w 0x20ec288826116b2 0x24b441088970466 0x9b45f680ad0eb2 0x8cc44a812b1126)) (q (w 0x2fb444a412b811e 0x1882136c08f0466 0xa942de8b011692 0x18a403987d0854f) (w 0x188c3b68a4d0f62 0x2b242ec81db1116 0x223c2bb89b5061e 0xd415382611042))) (q (q (w 0x1444095808f015a 0x149444c85270a52 0xab6119889504da 0xcf4153857504c1) (w 0x149c2928899055a 0x225444780350a52 0x9b4288808f0466 0x224c1188b58854f)) (q (w 0x2cb432142ad912e 0x260c41d42bb82a6 0x290c0b642c59042 0x19fc03987d10d16) (w 0x15b44da8293099e 0x944126859f0eda 0x226429782c50496 0xb3c3fa888d04c2)))))) (q (q (q (q (q (w 0x4ac3358537006a 0xab4020868f0576 0x20ec0db826d0a22 0xec04782a71122) (w 0x8cc44a80ad1042 0x25ac4ae83788077 0x16f43828ac30cd6 0x226456b890709b2)) (q (w 0x104c2dd408f8f1e 0x2b0c0d082851766 0x4ae1c28658815b 0x27b41f18109011d) (w 0x12d4396809702fe 0x1db443b812b1116 0x1b400e807d0102 0x7b4104896b0042))) (q (q (w 0x224c0568b5f1532 0x188456185530ad2 0x34a00ec88f0c46 0x123a047c37102fe) (w 0x253404740978b6a 0x25c09e81470292 0xe7456b812b1116 0x11fc49b890710ee)) (q (w 0xcf429885a107b6 0x223c2a985750c2e 0x7b42e885bd1132 0x2a6410588930412) (w 0x2d7c16085d316be 0x20ec00e85d3136a 0x225401a803b111e 0x7601d85e10466)))) (q (q (q (w 0x5b40b780df0229 0x76271801c811f 0x94426b83830029 0x1c0443b876d0986) (w 0x24dc36e88f90ca2 0x1afc36083db08fe 0x1ec415286b90d7a 0xbcc18a8619063e)) (q (w 0x16f44478869111a 0x1db44ba82cc802b 0xa9424983db126e 0x168204bc88f0c4a) (w 0xc8c3b6824b126e 0xcf42988b63059a 0x5404b8575015b 0x16f42e785d11132))) (q (q (w 0xec1198895111e 0x74c00e8821006a 0xef444780ac802b 0x2b641086210c46) (w 0x92c15981e30d0d 0x25f456986a907b6 0x10ac2dd82710082 0x188c24985f7015a)) (q (w 0x279441086210ad2 0x225401d84e30b4a 0x26d400a883b0466 0x1cbc1744015803a) (w 0xc3c0e68b1d015b 0xec00a81a1050a 0xbaa00ac01d006a 0x25c44c401d815a))))) (q (q (q (q (w 0x2aec2de85d11042 0xc4c2bb8a7f1536 0xec1198895002a 0x2d8c3864015806a) (w 0x2b600a889b012f 0x2b43d880950175 0x34e5928912812b 0xbac09880ad0f61)) (q (w 0x1ec2056c4e3006a 0x1db435c870d1792 0x1f9c06a81db166e 0x34c3e880ad04e2) (w 0xd400a889b1076 0x2f540b640ad812a 0x82c2f4857e81a7 0x2b40428a9b1532))) (q (q (w 0x8cc44a80150076 0x1b8a0e6c4e3006a 0x21dc3e889130712 0x18d42a2808100fa) (w 0xc1c30486ff12d6 0x17245b287591586 0x7b407c88930b7a 0x223454c82090416)) (q (w 0xec41d88690fea 0x138c01a80151136 0x3e60e681d31132 0xadc3b683730f61) (w 0x6dc0ed80950e1a 0x1aa459b86b91076 0xd400a889b0082 0x14a444880f91042)))) (q (q (q (w 0x17840e68233112a 0x71a04ac4b70076 0x4d418d40f98cb6 0x6844ab896b05e2) (w 0x17a4033891d038a 0x9242ce856d160a 0x5404a80f90416 0x8cc44a84b70076)) (q (w 0x71e01a80ad1042 0x23fc4ef813f010d 0x255c2dc873c839b 0x8c0e381cd0822) (w 0x25407c820b0492 0x8cc44a803b002a 0xd40568821096e 0x222c48787b0838f))) (q (q (w 0x1f441d482f1026a 0x20c1e9895712d6 0x8c2d083db00f6 0x25407c820b0492) (w 0x8cc44a803b002a 0xd40568821096e 0x2f5c30a4015838e 0xee2498a1a806b)) (q (w 0x25f204ac245174d 0x17bc00a40ad8952 0x504055883c81f3 0x71e1f189208283) (w 0x25ca0e6c39f02e5 0xe7c3d4881f0282 0x50611b896700fa 0x20c41c866309b1))))))) (q (q (q (q (q (q (w 0x1bec0a087890f0e 0x1e1c0e34141966e 0x5d40bb87890ece 0x5060a080831072) (w 0x126c41e840f148d 0x1d7452441e38926 0x131c1bd83ff107a 0x78c26b86fb0dba)) (q (w 0x26ac40f80710ece 0x5f441a874d1296 0x139403e81410f52 0x20e411b85a5002a) (w 0x20ea0a0c9fd0106 0xd20f1c8490bd6 0x16fc488403585f6 0x9862b489c48467))) (q (q (w 0x1baa136c2bd05e1 0x23209cc1350272 0x43c2a342a38546 0x11bc1078a0e821f) (w 0xa961318084841f 0xa9e0cf857711c1 0x27c2156c2791289 0x212215dcb1b1342)) (q (w 0x2f544ce42bd8dc6 0x52418e8a0a8583 0xb408642c58016 0xb260bd84bc805b) (w 0x7960a981e512c5 0x41c08583750c7d 0x42e026882a820f 0x15220adc13502b5)))) (q (q (q (w 0x98c383431188ca 0xa043a382490633 0x228218ec2090503 0xe2c4e8434194e2) (w 0xdb6514897c86cb 0x2c621b8c20b0a99 0x51c506437385ca 0xdde0d28aa486eb)) (q (w 0x209a1bccae90afa 0x16821c1c3350812 0xc544cb43878a5e 0xf360a186f8873f) (w 0x5c2103c207150d 0x4b45c843f78962 0x2de00580b687ff 0xdc2209c00b13c1))) (q (q (w 0x2bd4188416982d2 0xcee19d83828623 0x2421c1c4f50c91 0x13b406540919372) (w 0xde61bc857a8197 0x29a019c3350065 0x5ec08040a78652 0x83e005820e8203)) (q (w 0x13a023c5f7008d 0xfec019404f8016 0xc4c1878b068067 0xfee12680ca8627) (w 0x222a13fc0dd04fd 0x2e1c50d44659702 0x1abc38344679242 0x167c114859a88df))))) (q (q (q (q (w 0x8a6541856b1322 0x21e003800b010d 0x279a238c3e312f9 0x1d043b142298452) (w 0x1f643f087810fba 0x221c4d388d688f3 0x39e07380be88ff 0x274c3d5830910c9)) (q (w 0x127639380ca891f 0x124218cc2670631 0x2e6225ec48d14ba 0x9e446e44e1872a) (w 0x142616e82df05f6 0xe1a287c3e110bd 0xf7c39b438784ce 0x53a292c4d509b2))) (q (q (w 0x194c31e80c50446 0x52062c3310da2 0xf2a0a7c5e50bce 0x1843d54223870a) (w 0x18659088550236 0xc5a293c2f90f5d 0x2cd441e452984a2 0x14be21088f48a5b)) (q (w 0x1402298c2530b21 0x126c405454993ea 0x153e50d892115e6 0xeb61d183ad0a81) (w 0xd8e1b183bb088d 0xeee42e84df10b5 0x24f2223cabd1089 0xd9c19e456d83ea)))) (q (q (q (w 0x13942a843679502 0x148e38b85228aeb 0x9be0a981e504dd 0x279a2bdc68103fd) (w 0x1a121d9c5690766 0x100c581803d0686 0xf3c1d68357080a 0x88c51984df13d6)) (q (w 0x1d6437f8979070a 0x25f22bec75b0de6 0x2694237459b87be 0x214297804088df) (w 0x20405d80848a5f 0x169e05987988177 0x2ea2d9c4990465 0xef40b040bb80de))) (q (q (w 0xd202fc05f046a 0xd650c897d0b12 0x8d620889050d45 0x1bec26985850465) (w 0x1b1c3df43bd966e 0x6ac401811089a7 0x147c3ab89f9147a 0x2cdc39d85fd161a)) (q (w 0x2ce44db8709042e 0x129426984530e6e 0x1e8c3da8aa30942 0x1efc2df86050f5a) (w 0x10ec14a8128842f 0x16fc2fe8b0d0a3e 0x27e42af86cf0ac2 0x1ed43ab8ad90466)))))) (q (q (q (q (q (w 0x16fc5ba87ad0f46 0x113c2298b370e76 0x322094c2170f7e 0x85c0948b37077a) (w 0x1602064c7bf0b7e 0x97c3ba412982d2 0x85e2f2801482d3 0x61c0c58b031009)) (q (w 0x10ee2f780da877b 0x150a269cb6710c5 0x4a228fc1870316 0x26ec5e641298416) (w 0x158654986e48abf 0x1b922c0c73d12dd 0x161603f8a9300f2 0x12722dac355105d))) (q (q (w 0xa5c110842706be 0x2d94569892b0c9e 0x2f3c26a84d90756 0x16d422b8873101a) (w 0x2792213c9e50f36 0xf7c368449d88ae 0x2efc50d8921092a 0x13663ad87011782)) (q (w 0x11f22dcc24f15a5 0x1bcc09087eb014a 0x138c0ad41218eb6 0x5ec06381090126) (w 0x267441288610f7a 0x1b943ad8645084e 0x244c06a806900de 0x24c537815c82b7)))) (q (q (q (w 0x5ec06381090592 0x2e7415e84ce8127 0x21cc40682f30602 0x2184262882f116e) (w 0x24c3de81171786 0x109c45c815b114a 0x23d4034806f0dca 0x44c48980d50082)) (q (w 0x24e3ad864502da 0x23744c78be114a9 0x22e424d8a85114a 0x57a084c44d09aa) (w 0x1ef40bd80c717de 0x113426a84930212 0x1b9412581130126 0x1bc03488f502da))) (q (q (w 0x1042da88d5084e 0x1a63ad87010c8a 0x22e4080845b112d 0x44c02088f50496) (w 0xf6c213864502da 0x1c0426a84931242 0x138c0af40938eb6 0x16c019898c8213)) (q (w 0xb1c04e833d004a 0xae0bd88b90056 0xcf44c685790785 0x2740268031005e) (w 0x33401586e500ae 0x24c08480c7019e 0x248426a83db0926 0x1c042da88d51172))))) (q (q (q (q (w 0x44c02088f50496 0x5ec3ad864502da 0x55c02c4033884e 0xbc19e898d00be) (w 0x274025804d0062 0x24dc01586e500ae 0x22e406380cf019a 0x1064368402b82f6)) (q (w 0xbcc1ee88030976 0x2d944be859b11ba 0x4242498a6f149a 0xcc226802b0592) (w 0x235421388b902f6 0x92c26580d50b6a 0x10443988f5049e 0x5b408988b7101a))) (q (q (w 0x19144178069110a 0xc0402a402b8eb6 0x128c2b8864d0186 0x45431c862b0da2) (w 0xf2c1ab801907ba 0x45c050824d079e 0x184c21280c4805f 0x141a018c4730612)) (q (w 0x29a2019c2410a7e 0xcc0db88490be6 0x2e9c37888cf118e 0xf1c01888dd0e5a) (w 0x286c4be859b07ba 0x123424884930856 0x2294430802f06f6 0xac3de811b1786)))) (q (q (q (w 0x92c12781130142 0x221426588f502da 0x26544d986b900d2 0x198432286e10a66) (w 0x1d6458a8b370082 0x21cc406875b0eae 0x3ec41788b9116e 0x16d446a808b084e)) (q (w 0x124c4e483ca8057 0xbe248848b06f6 0xac018c1db0ef1 0x206c12a402b905e) (w 0x76c417403384de 0x1565e88bca809b 0x109c035817900ca 0x1ef202bc02b0fbe))) (q (q (w 0x1343bc80570156 0x1942b0404d87b6 0x1f7c213817900d6 0x3b420a40598056) (w 0xbe5498173005e 0x4cc43083170f79 0x22141fe802f028e 0xac3ef84270b0a)) (q (w 0x1643bc825107b6 0xbe417804d114a 0x21844e8840d0fe5 0x1643bc82510a52) (w 0x1ef4417804d114a 0xac3ef802f02ea 0x5d4419402f884e 0xbec18488610f7a)))))))) (q (q (q (q (q (q (q (w 0xac3ef842705e6 0x1646048778809b 0x1360268b6480b7 0x157c3de89f310c1) (w 0x1040bc80570c8e 0x9440a98779119e 0xac3ef84270496 0x229402688dd005e)) (q (w 0x2744417875111aa 0x237202dc82f00b6 0x16c179804d0fae 0x164018405f8926) (w 0x7b411e4031905e 0x1a3c02d82f305da 0x302a02cc82f0082 0x1b943de86c50936))) (q (q (w 0x44c024813f0262 0xbc01587df00b2 0xc43ad86f3114a 0x1644a8886080b3) (w 0x20bc020868f119e 0x15c2af89d880b3 0xac3ef842702f2 0x2dbc111402b80b6)) (q (w 0x1b8401588a5110a 0x162018c0310eb6 0x20bc015877904a2 0xca018c8cf0062) (w 0xce4b18ac70c06 0x25f4394805f0a61 0xcc46a83ef166e 0xbcc01587790062)))) (q (q (q (w 0xbc02688dd00b6 0x13ec511402b905e 0x1f403b8054805f 0x225a018c02b02ea) (w 0x3d444b403381ee 0xaa019c0330dca 0x244a019c03300ee 0xce01987df01aa)) (q (w 0x2b2026c60d13a1 0xfd4485405587c2 0x1665d38bf480af 0x16e1b780910b3d) (w 0x2c3202fc49d0f35 0x16342a9861f0b7a 0x1d5c47c88db15f6 0x25f42498b370e52))) (q (q (w 0x1a601789a3118e 0x1cdc045c80316c9 0x21cc4be892106c2 0x1ca4295880703b2) (w 0x233c03488dd166e 0x2182034c80d116e 0x884582819705fa 0x7642c3861105e6)) (q (w 0x24e01588b7101a 0x2cdc394804d0b21 0x182c18f404d91ba 0x1d2435c804d0126) (w 0x21cc59c8069166e 0x13646e88b712fa 0x24e2c6860d16c9 0x25f459b8729009a))))) (q (q (q (q (w 0xd84049404d91ba 0x2cdc39488dd009a 0x2792026c97d1242 0xbc463409388a6) (w 0x21cc4d188db0aca 0x14dc59b8729116e 0x25f421180930c0a 0x136034804d1242)) (q (w 0x1a655586031215 0xac5fb89f110c1 0x190a049cb370d72 0x13940f38439094e) (w 0x14d40f4895b143e 0x242c02f85ef00d2 0x23745558569174e 0x113401588970126))) (q (q (w 0x23544be84931242 0x144452d405f809a 0xe945c582b280d3 0x24e2a1854509fe) (w 0x6b443082d10565 0x24c0f682491532 0x88431185bd0bfa 0x2034569831f05e6)) (q (w 0x25ec47c802b10e6 0x1bfc59b86b90eae 0x16742a984930eb2 0x1ae43ab88f900d2) (w 0x25f42118493166e 0x13446a805f119e 0x225c51089fd1242 0xaca026c9a311b6)))) (q (q (q (w 0x2e840d989f104fe 0x22dc40684730116 0x2cdc35c875712f6 0xbc46385f31092) (w 0x1cdc01886990fbe 0x114c44b879b1672 0x1ef44d188db08ae 0x21cc02688dd015a)) (q (w 0x12dc4be8921116e 0x1362f880468063 0x1de202fc2af13f9 0xf841f7888500ea) (w 0x2472049c02b00d3 0x142c1238023008e 0x23542d0802b03c2 0xc41ed88db0126))) (q (q (w 0xcfc1e38bd2815b 0x288a061c37b07b6 0x7b42a280c30a0a 0x1bfc01580ad0492) (w 0x233c2cf85530eb2 0x23542d0851102a6 0xf6c3ab85330126 0x2b6569824b0062)) (q (w 0xd7422782971251 0xc7c32785fd0442 0x2cdc35c875711f2 0x7b42a283a30187) (w 0x2b40d681d50492 0x16842a988cf0a22 0x24c46a859f02a6 0x22dc439880d11b6)))))) (q (q (q (q (q (w 0xf6c3ac86ff0056 0x268c569824b0062 0x1b3c2278a1a8127 0xfb41f481971672) (w 0x1ae4239865f04ae 0x72c02340ad966e 0x28b40b640c58392 0x2f240ea87df0566)) (q (w 0xbcc11080330d22 0x27c418f87bd10c2 0x8dc45b880d0e1a 0x19143ab897b0056) (w 0x2cdc35c84730eb6 0x1b402640338ef2 0x2b43bc80331092 0x20342c189a311b6))) (q (q (w 0xc401588b710e6 0xce04988dd15a6 0xac019806911a9 0x1640a9402b8062) (w 0x8c3d385168063 0x1f9a011c9c11582 0xce3f58b6505a6 0x902026c5970901)) (q (w 0x44202cc0410d1e 0x17ac01540698b7e 0x125424b89b68127 0x1ac556865c819b) (w 0x7c01b40cf80ca 0x7e225810d0f1a 0x1f8201bc4b713bd 0x1efc5d780ed8c52)))) (q (q (q (w 0x1c0c0a488a7026a 0x44c06940fb80f6 0x4fc088c7e10213 0x1ec0408702822b) (w 0x20c0b787e08237 0x92c5ef87e4826b 0x1ec04087030492 0x90c18a87be82af)) (q (w 0x1a944538a1b0c52 0x1e74086844d08b6 0x2f445e80d91132 0x191409a410d815e) (w 0x245c08682b90d4e 0x7743f282f104e2 0x77c0d680830fc2 0x1ec0408703022a))) (q (q (w 0x4360ab81c31096 0x2bfc11788eb1239 0x1f941788573050e 0x43608d810d022a) (w 0x45646883b9114d 0x279208dc24b0491 0x46c4e841358b4a 0x4d41798a030392)) (q (w 0x1c0a08dc2ed000e 0x15f208dc11b0fca 0x204445d88750c0e 0x9c43ab89f90b5a) (w 0x1bfc26f83850a82 0x138c08d41578eb2 0x55c39e88d08237 0x229c086888711be))))) (q (q (q (q (w 0x1efc03b80ec82af 0x1cd44538157062a 0x4d4464802b05da 0x27bc56d40ed8236) (w 0xbcc45e82050386 0x2d34221415785da 0x76451c415b89b6 0x8644e88019014a)) (q (w 0x1f84489892f15da 0x1b6c03b81ad152a 0x56c46b831d0632 0x10040ab88df0b8e) (w 0x1d2437f85b10b5a 0x2cdc3ac853313f2 0x83446884df0eae 0xbb44a582f301da))) (q (q (w 0x9c408d80390ae6 0x22f440888bb10ea 0x4d439a802b1192 0x82c475803985e2) (w 0x46e03e8bae81db 0x1ce2088c0ed0222 0x45409583db07ca 0x282c09ac8d1114e)) (q (w 0x7b444382eb017a 0x4d41ba889882af 0x7b4122815705c2 0x44404188870236) (w 0x1dec03b807d0e06 0x2f4486413580e2 0xf8c08a41579416 0x46c09a815702b7)))) (q (q (q (w 0x1c0c0888083110e 0x1c43bd807700fa 0x5245d58a0a8237 0x1c0a09ac1110016) (w 0x2a9a033c06d00ce 0x25e432284c71422 0x1d643ad84710926 0x19c3bd88870fc2)) (q (w 0x221a09ac11b026a 0x55e09a811102b6 0x286a0adc6410055 0x3344db8a330836) (w 0x5b400c81250c56 0xf744bc8645079e 0x1d643ad891307be 0x204445d8875022a))) (q (q (w 0x229c1c2811b0fc2 0x221c08888d1026a 0x55c3bd8067013e 0x1b4404787be80cf) (w 0x235c05f8515018e 0x16b42d18401083e 0x140415885110b62 0x21d419f83d50a0e)) (q (w 0x20438188111176 0x3643ce80d500f6 0xbac1798bf8822b 0xfcc205873e826b) (w 0xf6409a88d71046 0x1dec12288bd022a 0x3643ce80fb00ea 0x27e429985f31096))))))) (q (w 0x191459b86b90eae 0xe9c2a9837b0eb6 0x43c3ac86ff0a86 0x17bc464802b09be) (w 0x1ec04087031132 0x23444e7811b0fc2 0x19c08681ed0222 0x22b)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1080962878159519856),(6,594245071879327059109264850984),(7,1026919682631073939),(8,1053922586415644778),(10,1753270),(14,8633923006042299809964),(15,4381532852081048213366829793575056),(17,4888642615820090189410923829395631),(19,136354878382214),(20,1139543212648267957),(21,1982578),(22,65289410679054060817121415),(23,1892466),(24,9335137998015148032176),(25,32439284260886),(26,68727060791355),(27,96218677207186),(28,74961887160650264221007992),(29,1810520),(32,432),(33,1712216),(34,544755279439118145865691332752),(35,126456119214201),(38,72846525437937515333279914),(39,8966104026350548803723),(40,8634067138824709456076),(41,626468388938715869480406302854),(42,68727060684829),(43,626471413245788026278073835696),(44,3154460710),(45,1139543212715114672),(47,1499250),(48,8043618172539943247899),(49,139100838338653),(51,1117005969836335224),(52,4612231017211802509372),(66,1425454),(67,113260302065808),(69,1842040973782482978),(70,626472622208523650349258932396),(71,123623216890473809235402781),(72,1139540462124204220),(73,1761394),(74,9335137998013335986347),(75,1024029),(83,2028471242300489109506482273075206),(85,6107562013),(86,309521583517102053856215580689),(89,8121098328),(91,8634062628076712550547),(92,68727060521007),(93,14362992775),(97,2454429083796157685610325590999074),(98,100617059360889),(100,9150287690829002579996),(101,277330306866150144393750085666),(102,14315123812294747291714),(103,64985666478548567813398552),(105,253978),(109,1753274),(113,14462490561363849658374),(115,64987511238522682488291475),(116,193522435842136),(117,203417369329699),(118,9150643509288452178040),(120,968367938397724810),(124,1892534),(125,74961038610422872574836856),(126,824246703410593939),(127,66528037625944),(128,4462667441652123926058495919726737),(129,1810649),(130,9298086821201158496334),(131,564567458592767445992035500180),(132,1269791),(133,14631444683),(134,9150517408498885935224),(135,58830449360938),(136,1117021912754937976),(138,9150427331558535790615),(141,1116995523670433912),(143,117570471193471488694116358),(144,50032745373715),(148,9298240006267967332527),(149,486447589735653418),(156,8855279414832968810608),(160,100067303481398),(167,249),(169,1139543212648169648),(173,842266599142613106),(177,1630433368712503394),(180,1053921485226065969),(181,157232243359766),(182,19193389082),(183,19193389078),(184,9335169527061703000269),(190,483357),(193,80273610948643),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,1058466323049865370),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(213,194620672491619),(216,2089335797133173826439968242941962),(222,10846928735012546469894),(223,10847144907794660253702),(224,10847144912192706764806),(227,5906227217),(230,55012028466727876987764790),(231,467997858884264306003884032134),(232,1035927981128999046),(235,27808651491857247890653213),(237,385041),(238,101716571013289),(241,12214747190),(242,1139543212648169641),(253,10994520702001000833034),(254,1010267275345448851108805279782),(255,10994736881380184383498),(257,8121122920),(259,1085496717980688557),(262,1058470171944280203),(263,73148682898672905106964619),(264,517972787932512298),(265,1053937981860438154),(266,8633913992795529773222),(267,2039990),(275,71031291808897980798419078),(276,626470506330030860124707995828),(278,72846414644858892733243558),(280,359),(281,563016481593196636),(282,76170997447705630625464474),(285,1360149213027319846),(289,1135043460169924701),(304,9335137998013403193519),(306,1089987120515678387),(309,193521630543889),(310,842273747042099354),(318,11289668611578937106450),(320,596756014607177867081553363110),(324,1094477526070542490),(326,1089973376620331187),(327,1089971177462849682),(328,1139543212648267893),(332,15385107008019447037972),(333,102816753819818),(337,626472622208523650349258973356),(338,132503030833198),(339,9335169526511208628397),(340,134706416558269),(342,517946396431958042),(349,563013179299782678),(352,6107389983),(353,16107626630),(354,8634062628076712738963),(357,136351858475160),(358,21475221521),(363,7505387856700126030729720984199195),(364,11585037196439035723823),(365,11584825526706189361181),(389,2515266397298923014271456770277404),(392,132505983983792),(393,1139535512979595432),(395,3959816221),(396,8892357563211104788655),(408,14794739153262386675778),(413,1139531116678127770),(416,916146359274931756155043266610),(418,1468216364308684806),(421,8523382168583667310797),(422,30239925461017),(423,193521630511183),(425,8486479672687237652682),(426,925743),(433,1121528813870227632),(434,131953073455164),(435,8670996655769617293516),(436,1049465170840576134),(438,1135026963468648478),(440,1062978719843836079),(441,8080525187430506422427),(443,9335142475223409205418),(444,73148867591322213893497014),(446,57491443542417847953778846112267059206),(449,9150670557827942711496),(451,1121528812326477993),(453,131953073455153),(455,1085496716705767594),(459,6973711533054328791094),(463,1139531114798792861),(468,1094495119531794579),(470,1630361895557537869),(473,76473450479738995382894798),(477,8634112156672665083962),(478,1630431714076123171),(479,1657393389933256721),(484,1504246261309063238),(485,183623811194954),(486,842260551895662620),(487,183623744045126),(507,9335169527061702992077),(508,1139540460647653546),(509,277330306866150144393750110242),(511,824246153520504977),(515,1522266157712302098),(520,1058448728716075162),(521,76473192009125538680750227),(523,133055739748507),(528,131951059410991),(536,9335137998015148269772),(539,9335137998015013806255),(541,1892538),(542,66499000730108219589451930),(544,977399330599723210),(547,8634112154473641828406),(557,1026940026482163865),(558,1121521666105204940),(561,132502963298392),(562,12323479003411914555471),(563,1135020366265188440),(565,1117012018358452376),(567,1139531664017686696),(568,6174662673),(569,21475860533),(571,1558296054712647754),(572,74962256289177175332093982),(573,1558296054712582170),(574,1558295504352788506),(575,1117024662808625240),(576,8597218666330316988586),(580,1085496717980852429),(583,138550948626493),(593,15052993575241854238749),(598,13355924648406880313355),(603,177),(606,8929210537655118545042),(608,68727262109756),(609,193522167308361),(610,491551),(611,183623744045073),(612,12765561280205473407007),(613,5301854230),(614,129207784136843),(615,14315123789751940145186),(616,122407096840658888262115334),(617,136351925117048),(618,23623073880),(619,23623073872),(620,15052993574142812373017),(624,8412701699742826209419),(625,189),(627,76473708765672976156090523),(634,16175112400),(638,114852565094406983399596124),(644,94909975088665088936460314),(646,986406529451647123),(647,1080966170586767418),(654,13429788193594314203180),(655,199018853261347),(656,13282160193960348811304),(657,15053083657681976754216),(658,123323420671525002253295682),(659,927827290380279867),(662,8043618185727237677083),(663,16107552912),(665,3449191),(668,626472622171585122908306514120),(669,1711436585663037499),(670,7708172341677700124820318760296474),(676,7261360160768999016160686343028808),(679,981897978934591576),(686,1085485721589465289),(689,277331515939561726010775109666),(690,4103505916690493054526937070523963172245274690),(691,14315231909132372639788),(694,91277847448039477437923375),(695,21475319861),(696,14905419600110645796898),(697,102816485294234),(698,129207046324394),(701,14905446625006609326090),(703,623996742093032377854448730280),(704,8670987648569691291822),(713,62129386946608),(714,990912328639144083),(723,1080947481573523480),(729,563016481593196635),(731,136354006221005),(732,385065),(738,3416435),(742,16107880495),(749,131955220938833),(750,1117027414004367540),(781,1693422187489157224),(782,9335137990317962666160),(788,6107160605),(789,14351864145614343323654),(790,13651153631026661179442),(791,14499438098204019736582),(792,2621629),(794,14315123789751604543522),(795,9298275992726473170974),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(801,1139543212648317098),(802,3514655),(803,3547451),(805,1117024662808887388),(807,8121024600),(810,3186967),(811,896344759624742151614636867626),(815,21475172369),(821,3547423),(822,14499591230488700059682),(824,2515266397298923009767857142906908),(825,14499591248083033849922),(826,3187043),(827,720663362091032723),(828,3186983),(830,3350823),(831,3186987),(833,3350827),(836,193521630511121),(837,56628540203050),(838,2951834876849242365994),(839,3547439),(840,2271877479334687806636249575604240),(842,3186995),(845,3350835),(846,12064621012759039246370),(848,9298001285247925452954),(849,1058449279075868826),(850,120410617782426),(852,3547447),(853,1117027414004408500),(854,307042983687456028022492430370),(855,139102986346675),(857,14020088512500852293692),(858,9150404784419448447030),(859,80273610948709),(865,3547457),(866,114363102478471),(867,68727597850712),(868,14647165200672710262850),(869,3285329),(870,3318099),(871,14942313105852063088706),(872,15052993570294320398402),(873,1035908187906162790),(874,1338782651207984607975840436797446),(876,120960977551507),(879,10604183582),(880,3514703),(881,117570471175457090184601610),(883,13208413748962376736809),(885,1080944184179867760),(887,3383643),(889,3514715),(890,2515266406971510306941989988876316),(894,1589839395724034140),(895,3481963),(896,3514721),(897,1116972981198831736),(899,1026919683100868776),(902,21475860509),(908,139104060407989),(909,21475319837),(910,12765628834200219279389),(911,123616354638624696366809105),(914,626472622208528154501192302766),(915,2454431560583041301546289728946210),(917,11585073225236054728730),(921,3416427),(922,16242229475),(923,15053106169082238533698),(927,68916704763853643288092819),(930,1135020366264647741),(931,1085468127255675049),(933,7505115550093248009750285254524978),(934,6899902026121131114550),(938,139102985855064),(939,420),(940,424),(941,428),(942,71032730812578761746538634),(943,12987624833859011608668),(946,1094478076094660755),(952,1558314196654440474),(959,1116978479696125980),(962,1657386792527913033),(965,1116994972370542650),(968,106394770402113085169139856),(978,8117414157133615882380),(994,932345188222902326),(1010,103366643761299),(1011,3691397142),(1013,2080587798),(1017,3221610538),(1019,1657386792527921231),(1021,481918149437308975),(1023,9335151511563212128460),(1025,15089999657227509891106),(1031,2292159898610926742703633380810786),(1033,123616539322239865447612450),(1035,1135006073687965820),(1043,9335079442422691332250),(1044,13651113095330338922551),(1046,93700606493217123155705906),(1048,1103514961828012178),(1086,927840490828922958),(1110,1035926881885814886),(1120,76171477310752275358351477),(1136,9150670557827942449320),(1137,196819561537571),(1138,10552672637127211860092),(1139,3383583),(1140,50031738740758),(1143,1117024659184681049),(1144,8389328925),(1146,3547184),(1148,3449209),(1153,66528238862424),(1156,193519952723999),(1157,1139544862318485724),(1158,986391134678106271),(1161,253974),(1162,109412029908202684592807978),(1163,98416425255046),(1166,8486322025807343861928),(1167,9298276038911934242894),(1168,720976),(1169,3383611),(1170,1080990364070625361),(1171,9335079442422691348680),(1173,8121122904),(1174,3481959),(1175,517972787932479526),(1177,32988570443818),(1178,986406526632845459),(1179,1085492868750647441),(1180,8634121175970641477738),(1181,136355885252787),(1182,11142297321521979711530),(1183,8389353560),(1184,21475762223),(1185,1080983767806247005),(1187,1080949679992578107),(1188,76473192009122789901680778),(1189,8929066404873044705419),(1191,13208413754460270772294),(1193,2039910),(1194,3375152),(1196,72846340956976084891861126),(1199,9335169526511208620205),(1200,32989308600346),(1202,1139543212648317130),(1205,117657543196806),(1208,9297875165763708354606),(1211,1026919682631098536),(1212,3481935),(1213,3449143),(1214,753744),(1215,8929210537655454359691),(1216,968376734960574611),(1217,56628540211247),(1218,981864992377716826),(1219,1134987379708313724),(1220,837749804301860922),(1221,6862904954082770862138),(1223,1139531116141191322),(1225,3088444),(1226,3481903),(1228,1859767),(1229,7969961829225025069206),(1230,157236270161951),(1231,2170465435547780508135207559380998),(1233,2039922),(1235,7584022607),(1237,819735405792378934),(1239,134700644655253),(1240,1135026962529230864),(1241,3416445),(1242,117659825176744),(1243,14315123807345938333762),(1246,76171182131347190535807123),(1247,842260551895662682),(1249,1058470171944542378),(1255,16644989048),(1256,491568),(1258,8389001245),(1259,1035930179346415677),(1261,13651113095330943262802),(1262,927821796849270862),(1265,8633787858466026315806),(1268,517249969260297448407461202620828797698114),(1269,12765628834750780792858),(1270,132505715417264),(1271,1450044),(1272,21475860539),(1275,972895730300797011),(1276,3449203),(1277,19194404895),(1279,63779392602162),(1280,76171219020309195453202601),(1283,26391433527334),(1284,968361341596418201),(1285,8634062630277010899082),(1289,1396179110363324454),(1292,8389091376),(1293,753752),(1294,16107061360),(1295,9335169527061367455956),(1300,1135026963468754974),(1301,517946946456313882),(1303,9150639005139001606187),(1304,544757697290793403921059741836),(1305,481935743771099215),(1306,7383693401798483610300883088785451),(1307,1135039057962598461),(1309,8929066404872709161106),(1310,111838108835827811588194388),(1311,1693419988063027285),(1312,183626025787466),(1314,1085496717980950733),(1318,1139536064882999453),(1319,13651108582383788974135),(1320,29922832695026112912244742),(1321,193521630543951),(1323,13208332681418425950255),(1324,1139531115805270173),(1328,981863889644167215),(1329,8892393618398818992328),(1330,1630361895557636173),(1331,13651540937845836177511),(1333,599233709255209296722970951818),(1334,990912328974688403),(1335,1026942225773822109),(1336,13651113095330943262770),(1337,10215804678950112822160356924273177021203743819307332139276236253135757384),(1338,1139547609687875765),(1339,8929070911221921120426),(1340,63779392733266),(1341,87971601760283),(1342,130306826453197),(1345,129207784546474),(1348,10884029392041627942946),(1349,68723436568618),(1350,8412701696994047139994),(1351,163425616307353245215308726278),(1355,15089945614031377539106),(1356,846779546095444138),(1358,9335169527061367193780),(1359,9298244509318241452204),(1360,986399381686542483),(1363,157235464626202),(1364,981886983817895994),(1366,968361891486474387),(1367,846779546028318867),(1368,73146948904731627220058258),(1369,138553096110173),(1370,563012083009732650),(1372,9298240006262598221958),(1375,9335151511563211866284),(1376,1058470170803527855),(1380,626472622208528145703354466485),(1381,206716307021912),(1382,990912328639144093),(1384,1396179110094872614),(1385,48),(1387,136353804386393),(1388,563016481593065532),(1390,12282216478),(1392,9298280541963685331113),(1394,716156463526002742),(1395,1085497266528452713),(1397,120410617364573),(1398,13208386729564038815782),(1399,626466576730762747728709083290),(1400,1135020365459718225),(1401,927827294809628700),(1402,16175112368),(1403,309515236398254127625273671714),(1404,563016481593065501),(1406,9150639029324163661929),(1407,1116991675178483832),(1409,13355924648408021327914),(1411,124806650757288),(1412,8412557571359201657000),(1413,9298249016208954138736),(1414,1693419988130340967),(1415,990912328102273181),(1416,8855279415932480438384),(1417,68916852234211894783967389),(1418,416),(1419,120410617364555),(1420,8080516174183870578843),(1421,1396179110363324438),(1422,1139513522210095258),(1423,1135007167763120182),(1425,8486484121854260568154),(1427,8633913996085943459883),(1428,8043483057952845250653),(1429,9150620988537844391975),(1432,511805451490984387251145705099331652354082),(1435,413),(1436,14942425704639981224002),(1439,954879131560116373),(1440,9731891246),(1441,10847144907794660253719),(1443,1666447868389384290),(1445,2069053383298060412922936460328966),(1447,1914089222441812010),(1448,1058466873409659027),(1450,1058466322915647623),(1451,856725236208822013031818412063),(1452,108203104088588605979025455),(1453,113648177709826069249294394),(1454,9298276038914215903320),(1456,8855491099955487432747),(1457,321),(1458,60),(1459,1024059),(1461,117657408512079),(1462,1135043455740772441),(1465,856730678146176996341057290266),(1466,563013732679901276),(1467,1085495067035623600),(1469,1499256),(1470,842273747645841542),(1473,114852565094406983399596061),(1474,8670987639219748421766),(1476,1080949682140225564),(1478,9298212923639857995875),(1479,968372336846889098),(1481,842260551761551505),(1482,16107626608),(1483,1523895),(1485,103907070435370),(1486,6936818045460759527558),(1487,1139531116342124698),(1489,842257802512646278),(1490,1080983771161509969),(1491,1139543212648112304),(1492,1080984321253335152),(1494,1080977170870444062),(1496,8486322008206566809616),(1498,968376734893449369),(1499,842269349062525062),(1500,175934411235498),(1501,8855473083357954695207),(1502,2515308499047396165929477815418908),(1504,193520154042445),(1505,157234122448925),(1508,842260552030011537),(1517,481917599077490714),(1518,65289927305010855409795206),(1519,1548336),(1521,113811467395218),(1522,9150638968851158327395),(1523,132503030800430),(1524,8929070911222122463402),(1525,2039994),(1526,16175136976),(1527,1548319),(1528,1712220),(1529,16980541660),(1531,175937632559279),(1533,927805851984052285),(1534,371),(1535,63225878470678),(1536,68727262249020),(1537,335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1244453847502d9 0x45413880bd0b62 0x43c4fc864506f6 0x232426f87570eb6) (w 0x234444c80fb0bde 0x4340f6811b0fc2 0x19c03d80810e06 0x244c08889cf0056)) (q (w 0x233207dc11b0fc2 0x17b400a411195fa 0x217c4a7885a822b 0x24ac0318a1a826b) (w 0xa14015406388ae 0x72e2d285dc82af 0x17d20f0c5a5051d 0x169414641e78b4a))) (q (q (w 0x816145802a83d3 0x1aaa10cc5a50e69 0x169450f42238b4a 0x9be1d4802a84ab) (w 0x252a0b8c5a502e1 0x1694154427f8b4a 0xa2e2d28416850b 0x2ac2146c7650055)) (q (w 0x1694585428f8b4a 0xae62d288c08553 0x23215ec5a51539 0x1694273408d8b4a) (w 0xb262d28b5c858f 0x1d2a169c5a51591 0x169439242fd8b4a 0xd5e2d283f6863b)))) (q (q (q (w 0x25fa027c04f0055 0x169448f436f8b4a 0xa26144802a86eb 0x2fa21d1c5a514d5) (w 0x169453b43a98b4a 0xf1e2d288308773 0xde2107c5a5041d 0x169451d43798b4a)) (q (w 0xdde2d2837687ab 0x14221f2c5a50979 0x169413243f58b4a 0xa8e2d282a284cb) (w 0x217a015c1150055 0xf8451b4115928e 0x2acc5b2897d0e8a 0x150c1bf86ac87ef))) (q (q (w 0x137c12f825b0a8e 0x227c43c876f0612 0xdf21bfc2210f66 0x67c500437d8986) (w 0x4fc5db803687fb 0x1f45d1803780fa 0x103427187e4881b 0x1b1c3aa88d2882b)) (q (w 0x2dda20bc44d0622 0x105c225835106d2 0x19c1918169119a 0x2cdc35c85e50bde) (w 0x914038808300fa 0x1054105840d01ea 0x5a627182ea80cf 0x10340338415817a))))) (q (q (q (q (w 0x150a033c093006e 0x6fc26f8b0317f6 0x18d40a6867906fe 0x24ac36385c30616) (w 0x1bfc59b873b1596 0x7540c282210eb2 0xb2c0ba83f6837f 0x2564383808d03d6)) (q (w 0xd4419a833706d6 0x5c0df844d0896 0x9c414182b50566 0xbac55781ed048e) (w 0x2b4c1798bb90496 0xb3c11b8a0b16ca 0x1f40388981055e 0x1ae42f2811b0126))) (q (q (w 0x17bc3ab897b166e 0xdc20680f50106 0x103420a80670a6e 0xdc20a4067806e) (w 0x112c226864e806f 0x17bc2f283690236 0xdc288808300fa 0xde20680f500ce)) (q (w 0x1dc01b85f30281 0xbfc29e82dc806f 0x135a033c11d093e 0x28ac049411b87b6) (w 0x1d6426f8b4e823b 0x7ae43f8881037f 0x1bfc0958b230a85 0x24bc42d412b8eb2)))) (q (q (q (w 0xa5c4ff424790ba 0x104323827705b2 0xb2e2898aec84ef 0x217442d8b591069) (w 0xb761f5880e85b3 0xbfe42f89a710a1 0x211a19bc9a71071 0x9e45ed435197fe)) (q (w 0x73657281cc86d3 0xa2e225828b0125 0x1d6c379870106f9 0xdf65fb808486d7) (w 0xdfe3d4844d11e1 0x212c1bf87551099 0xdfe2f28103089a 0x43a1fbc17d0f51))) (q (q (w 0xccc235440d83da 0xdfe1bf8014882b 0xbaa20bc6c71095 0x2c40688419853e) (w 0x10a41bf813d02be 0x106e22684168163 0x57420d83b708b9 0xc54186884d167e)) (q (w 0x2c3c56684290162 0xec1bf813d1082 0x2b9a01dc44d002a 0x27442fd88470496) (w 0xc5442686b500d2 0x21140b0873b05e6 0xe441da83b7166e 0x12cc546884b0762)))))) (q (q (q (q (q (w 0x210422d845f08c2 0xec1bf813d089a 0x1e943e2403b802a 0x1a2441c876700ba) (w 0xe5c0b88847069e 0x24fc50d884d0926 0x116c230875b0e02 0xdfc2268841002a)) (q (w 0x29d451840b1907a 0xc5419c841500ba 0x344155862282bb 0xc543d281650866) (w 0x54420c40d186fe 0x27ec0af4151862a 0x19ac068831502a2 0x188c111837f0082))) (q (q (w 0x346249837f062a 0x124c068815d08b9 0x286c00a837f1082 0xf0451840d1889a) (w 0x116425c862514ea 0x1120a8c31508ba 0x188c11182ab034a 0x3440a884150206)) (q (w 0x541bf8841062a 0xec41e80b1163e 0x212a01dc7c9089a 0x2cdc226873b0c02) (w 0xbdc4098ad2808b 0x17042e18b650da2 0x1141af892b0163 0x1bec4848a1b0756)))) (q (q (q (w 0x1fa441f884b166e 0x20d43e4844d106e 0x1ac0e640458076 0x12644be40d180ca) (w 0x54627186248207 0x85a0aec2af0029 0x15b44644161855e 0x24c00a416590c6)) (q (w 0x16a0e6c2af034b 0x15dc25b8b6505e6 0x67c100891c8447 0xd3e4c985fc8557) (w 0xec615a8b430565 0x20f41dac2c10f91 0x1b644d543b7906a 0x20621e0c84109c2))) (q (q (w 0x2c3c41a884d0172 0x2e61c6837f0966 0xe341f986c50781 0xf061bf83330966) (w 0xfce420845d0835 0x2c9c3038b471599 0xd4c1bd82110a82 0x124c4fc873307e6)) (q (w 0x111c50d8757162a 0x21141bf844d1086 0xd4e42083c106ce 0xd9e22685e3082d) (w 0x211c1b3804306a5 0x117400a4043889a 0x2c45de43539082 0x24ac0ec822106be))))) (q (q (q (q (w 0x212c191831f0c9e 0xd4c49f84970d72 0x20f450d8b371242 0x20dc3f4883f089a) (w 0x1bd2058c37f029a 0x106c51f864f06be 0xdfc0a68837107e 0x24841d5875711f2)) (q (w 0x11b4425844d1436 0x112058c3530162 0x10541bf817b01a2 0x5c442340458162) (w 0x2484022876707de 0x2c41bf84b9089a 0x11642680150bca 0x2e419b40d18836))) (q (q (w 0x24fc41e86050162 0x111a05cc44d008a 0x2c426e8a4506ce 0x1134022893f107a) (w 0x210a0b8c0b9108e 0x17dc422836714e6 0x1d5c4fc853301a2 0x1c540b88b150e66)) (q (w 0xf7c19886e91672 0x206405c80431072 0x20fc490893f107a 0x1142268a1b0942) (w 0x34641b80b10742 0x3441c8856b0785 0x20e41f1876700ba 0xf6c05c88470086)))) (q (q (q (w 0x286c490883d0926 0x2c41bf844d127e 0xd8a021c0451032 0x1794234404584d2) (w 0x2c419c8333082a 0x2bdc056832080bb 0x212c29c865f109a 0x20e4423801508c2)) (q (w 0x1ae41f183ef07da 0x113450d8b371242 0x210441b87e9107e 0x5ec3b380b10666) (w 0x16da05cc37f00ba 0x52068c0b10bde 0x17405c80d108c2 0x211c022876680bb))) (q (q (w 0x11641c83e107c6 0x26aa01dc05d0075 0x40403681370276 0xf8c423876704d2) (w 0xf6c50d8493134e 0x20d202ec44d1242 0x11205cc03b076a 0x1f22022c3db0696)) (q (w 0x3463ad864513f6 0x20e40e3806d0ecd 0x744116406d8102 0x4061c38a4504d2) (w 0x211c4d380751071 0x10f41ec41018202 0x1d9c1f18839071a 0x864068806d0202))))))) (q (q (q (q (q (q (w 0x12cc49083db008a 0x113400a80b9107a 0xec02180b106fe 0x20e41c68440808b) (w 0x16dc021837f00ba 0x24841ed80b1082a 0x20f2022c44d008a 0x20d4022805d8582)) (q (w 0x50401dc7c90076 0xa740f440438086 0x13e42718620808b 0x12dc57a406d89ee) (w 0x2e62aa81be8163 0xdc404282531279 0x2c445a80b91162 0xbec42c83b903da))) (q (q (w 0x1045b2868f05e6 0x268c40b84f709e6 0x69c2f188ad00da 0x179c42081a90346) (w 0x68c0d489b48163 0x23e458640d1834e 0x68c03682b90eae 0x22d445e81a9034e)) (q (w 0x26d2080c3db09ea 0x22b4080813b8126 0x2c40d481a70346 0x6a42f789b48203) (w 0x4ea0b8c1a70346 0x4ee0d381a90346 0x5ee045851b0bf9 0x129447c84530da2)))) (q (q (q (w 0x25f43ab89210942 0x5c4456813b0572 0x205c43587fd09d2 0x68c05888bd00da) (w 0x402036c1a70352 0x1b6068806d0bde 0x25f2058c4930c4d 0xd5442f40d185ba)) (q (w 0x28a45ba87e28203 0x5c61aa87dc8277 0xcf20d1c1f50d15 0x1b422d41a780da) (w 0x746036873e8353 0x298a007c06d001d 0x1b4218422d80da 0xae60368a6e853b))) (q (q (w 0x1c1a198c06d1499 0x1b4493433380da 0xce60368826866f 0x25da19ec06d1611) (w 0x1b4577434b80da 0xd7e036893686a7 0x41a1b1c06d1625 0x1b4140410780da)) (q (w 0xc6603683188503 0x15a114c06d0451 0x1b4018405780da 0x1b61fe857e8063) (w 0xc21b3c5ef10d1 0xc8c18f824b05e6 0xcc4148834e86ff 0xc45d3851105e6))))) (q (q (q (q (w 0x293a148c5690b3a 0xca65fe83290656 0x21a21a7cc030791 0xe4619483878126) (w 0x82c1b8804d17d9 0x8641578391109e 0x213a026c367070e 0xd3c43343298652)) (q (w 0xc941b885990046 0xca41ed8219064e 0xd9c1578387009a 0x6dc11885068047) (w 0xcac1928023103a 0x21a2011c36710da 0x1672026c8750bca 0x14cc2808511096e))) (q (q (w 0x15042a983250eae 0x21bc19587590dfe 0xc9c1b3886d0046 0x14cc4a7804c8047) (w 0x21c419583250eae 0x8e1b3886d0046 0x21a401185f3106d 0x13617c82da8047)) (q (w 0x83411381490319 0x4940b6418d8392 0x16c419f89f6844f 0x170c06542db8a02) (w 0x135a065c6010bfe 0x102419b432587ba 0x120c3124327834e 0x126437e80e88653)))) (q (q (q (w 0x34601180d08657 0x96412e830b0936 0x94c12786ac869f 0xffc0444367844a) (w 0x18f21b8c00b000e 0x2d942dc824d052a 0x8c56984d90fce 0xe461aa8882870f)) (q (w 0x7b416882e910bd 0x2eec15982710482 0x1d5c4bd8355108e 0x2d941798759132a) (w 0x8dc039852e85a3 0x90401e816c8743 0x133c1d081710dc6 0x191441682b7052a))) (q (q (w 0x2d94569897b132a 0x2eec3ab87590eb6 0x211c40488b3046e 0x17ea0b8c0f90046) (w 0xd6628c850106b2 0x332014c3b30051 0x19141ef82270dc6 0x8c3ad89211436)) (q (w 0xa601482288767 0x1032114c2670b41 0x99e14687e509be 0x2f0a146c11516c9) (w 0x217c3ee875b0c8a 0x52414643b58f76 0x23bc4814137826e 0x1c5c29043c191ae)))))) (q (q (q (q (q (w 0xf2622684d48787 0xf24225833f079d 0x1244245837b0926 0x1bec37081371106) (w 0x245c44a8b370eb6 0xcfe05e80070016 0x154c022862105f9 0xdec2a085f30bca)) (q (w 0x137c37f85c50922 0x17bc4628759162a 0x6544668a1d04e2 0x11605e8137067e) (w 0x225219fc2fb11b1 0x99c4624045808a 0x41c0aa817e84cf 0x77403a834d0f32))) (q (q (w 0x20c3ee88470772 0xd1c0e840098012 0x1eec15c83c1112a 0x4dc3528a1d15f2) (w 0xaa42fb85950926 0x99a083c8d9143a 0x188408388d70bc6 0x2bc138800905c2)) (q (w 0xa0c248837b0b2a 0xa1c0ca8379119a 0x245c09b8a1d0d4a 0x2f402280070016) (w 0x24742f188d68013 0x8041bb822f020e 0xa1c004819f155e 0x2650e80bd008a)))) (q (q (q (w 0xa1c00481710109 0x1ae41be4009808a 0x282c59b82d1015f 0xa1c09b800b0bde) (w 0x225402280bd0012 0x5fe00382c2820f 0x2ea45cf8a8b11b1 0x9e43fd8115026e)) (q (w 0x2145b0817f108e 0x2ea40ca88cd143a 0x67e041885f026e 0x287406a8bff10bd) (w 0x8be06c82ba83bb 0x287402282a103d1 0x31c1178798808b 0x217c50e81dd017e))) (q (q (w 0xabc022819f0fba 0x4dc5d48b9f11b2 0x5fc42340bf851a 0x4dc0b440bf817e) (w 0x23120eec0bf033f 0xbb40f685e30422 0xa0c14284350396 0x65446681dd0012)) (q (w 0x12441bd8595143a 0x2609b8ba9017e 0x29b421a85e51275 0x4dc1758107112a) (w 0x41c142848a817f 0x4dc05f819f017a 0x2e5402240bf943a 0x137c4664045817e))))) (q (q (q (q (w 0x1e6406c8350820f 0xa320cac8470fba 0x2e540ca80e7018e 0x287405f885f026e) (w 0x11644a840f008a 0x5d446c84b502bd 0xa344f882f3018e 0x217c59b86b916ca)) (q (w 0x31e09b8045017e 0x71c44a85e511dd 0x24d444181770eee 0x31c38d88950f76) (w 0x217c0048b370d72 0x222022c045017e 0x5cc005800702f2 0x1eec2ed80aa817f))) (q (q (w 0x228c04180711412 0x2fa063c895008a 0x231205fc0c701ca 0x211c04285ef1306) (w 0x31c05f80730716 0x47205fcb95112a 0x2c4442f8113022a 0x225405f812d000e)) (q (w 0x284a05fc17f108e 0x1aa404285ef1776 0x17cc04188470082 0x1eea063c8950126) (w 0x39659b86b90e36 0x2252073c0830109 0x1c7c26c411d955a 0x1ddc569865f0ade)))) (q (q (q (w 0x2cdc35c811d02ee 0x2fc3cc88b31012 0x31c44180451146 0x32063c0e50046) (w 0x11541ee8301060a 0x25f42dc8b6508a2 0x2f243dd89431436 0x2c00388830112)) (q (w 0x3d402280bf0f32 0x31c42f8037010a 0x217c01b80850742 0x2c0a022c895018e) (w 0x267a05fc385146a 0x8c00140c78046 0x39601186388007 0x159208ec0230c75))) (q (q (w 0x8c37a412d8046 0x57e01186c8826f 0x26da0b9c0230d9d 0x8c368417f8046) (w 0x67e0118672832b 0x18ba0e5c0230c55 0x8c26841dd8046 0x8be0118a8e83d3)) (q (w 0x1c9a0d8c0230361 0x8c59c42678046 0xa360118736850b 0x47a150c0230dc5) (w 0x8c251411f8046 0xaee01189e88573 0xb72047c023011d 0x8c29242dd8046)))))))) (q (q (q (q (q (q (q (w 0xd4601184d8868f 0x30a1c5c0230da9 0x8c05640c38046 0xf060118af6815b) (w 0x99a011c0230199 0x1ec37540cd860e 0x1860b380608793 0x8f21efc0370029)) (q (w 0x1a3c0b6832105aa 0x1d6c02086450d86 0x2e5c2f9836e85ab 0x4644b0432180be) (w 0x234c4f8885c8233 0x124c5f883d886df 0x12442228395091a 0xc8400a4395872a))) (q (q (w 0x2e12024c049072a 0x1240c9804916a2 0x87c11743218db2 0x8be1c28b030a82) (w 0x25f2118c23115d9 0x1f44b84395874a 0xe2425643a5810a 0x30413a82988713)) (q (w 0x67c33682f50b96 0x3060de867b03ba 0x2824097807d0dd5 0x27c06b80db0f32) (w 0x18d415081cb0fba 0x22cc42f811505ea 0x72c31a40d79012 0x2d541c98320822b)))) (q (q (q (w 0x67e2a981be825f 0xf2a0dec4930ea9 0x1d6c37083dd072a 0x9f414a831e84eb) (w 0x38e0ee80e28533 0xa841d9844f02fd 0x5fe3ad8645044e 0xbd417b81d50d21)) (q (w 0x77618f8ad30566 0x3263e080c90f75 0x28aa190c285032d 0x167c2104395891e) (w 0x102c5ee43cb8496 0x134c46f40f581ea 0xfbe03a808487db 0x2121f9c5bf0a75))) (q (q (w 0xe1c4c2426984d2 0x60c35b8037010a 0x2e3c48640379302 0x33c06a8036870f) (w 0x27742f989ab176a 0x26040c7838700e6 0x1945e480f702ee 0x190c4f88986806f)) (q (w 0x94c0fa86eb0022 0x2cdc4c1868b0d72 0x2624369818f0326 0x26ac04285ef155a) (w 0x5dc0358aad00ca 0xde01b80710be6 0x5fa067c5ef1125 0x2cdc37d88e91782))))) (q (q (q (q (w 0x16fc31188d2870f 0x6aa1fec4930b7a 0xc2c51e8a1309fe 0x5cc38582b9092e) (w 0xffe0cb863d0d9a 0x13fc067c0cf1185 0xffc13982b30b5a 0xff42fe81d90782)) (q (w 0x2cdc39d88af100a 0x1043548b150b8a 0x884179844f08a6 0x14442c5893887fb) (w 0xffe1ed824b0bfa 0xacc2d48503019d 0x1d5c29980410d52 0x17bc46140cf8bf2))) (q (q (w 0x30c1f48691036e 0x170c06880cf03aa 0xff44be83ff0bf2 0xc8c4498b650442) (w 0x1ae44578805089e 0x43a061cb370e76 0x212067c03d007e 0x6f450d42018402)) (q (w 0xff65dc8084837b 0x2121ffcbf70f95 0x2cc3ee44099582 0x98c155440b8fc2) (w 0xaae1f5892084c7 0xfae0c381850481 0xec21ffc9f107fd 0x9c4159440d9512)))) (q (q (q (w 0x105604980da881f 0x218c41a84c302fd 0x1d6c3808bc110ae 0x105e13c81dc82ff) (w 0x222220cc2c110a1 0x219220dc85113e2 0x18d2212c8630d8e 0x114c1d944278542)) (q (w 0x97c4aa4387870e 0x10a605988628767 0xf221c3c38711d1 0x129426b43c98102) (w 0x10b419c43dd87ba 0xc45d381a700ae 0x12a456c405786ae 0x69e43287ab091e))) (q (q (w 0xbdc17a825d0819 0x70401e82408673 0x10c62b482548857 0x214442f83e112f9) (w 0x1efc13c804c8867 0x105a026c8631096 0x105e4268815117e 0x10d615c8301152d)) (q (w 0x10e627684ef0fed 0xd1a19cc339063d 0xf742618195089e 0xf765e18136868f) (w 0x202221ec0df02dd 0x47211dc1850476 0x110648980df01ba 0x110e42a8b5710a1)))))) (q (q (q (q (q (w 0x34a0f5c12b03d5 0x214a222cb970a5a 0x462228c8350be6 0x44c4b0411985f2) (w 0x189421682f3173e 0x1ea425a84311216 0x7b42288b970232 0x10ec10c85690c86)) (q (w 0x1c6c3d4442d888a 0x16f45f7862288ab 0x12d402884010b56 0x11445cb844707ee) (w 0xd5c216875713f2 0xdfa1fbc43b088a 0x1ed41c3442d96c6 0x5f429381870f66))) (q (q (w 0x110c026872b055a 0x1d6c37982af00c2 0x19c21c3c0410c8e 0x245437387e70436) (w 0xeec0bf8ad3063e 0x2144431885d10b6 0xabc42a88570fda 0x1d5c2998b370d72)) (q (w 0x53421d8b150e66 0x9d41ee417f870e 0x77426185c108e2 0x2274453889f0682) (w 0x1bec35c82c10ff2 0x25ec3ad8645166e 0x77613c875713f2 0x22821c3c41910f1)))) (q (q (q (w 0xb040ee889f0346 0x5fe21d817f070e 0x18f40b982b90649 0x16b20d1c301032e) (w 0x77618585c3052a 0x1b9c110844f0346 0x2b4c18f84c3037a 0x2144431885b0776)) (q (w 0x1ae430288570fda 0x27e42998b370df6 0x37408a43258eae 0xbdc0d981bb0712) (w 0xacc26f803305ea 0x1ee43d187b5063e 0x25ec59b86b90f6e 0xe1e0be82790eae))) (q (q (w 0x10042d785bd17e5 0x1463ab89f900a2 0x14425a83870f5d 0xd5c192827902fa) (w 0x10b458a873302fe 0x160c302843b07ee 0x184554847a80a3 0x914148417f90aa)) (q (w 0x1ae4377817f048b 0xc74321886306fe 0x8644b2839306f6 0x75a0bfc0510876) (w 0xe0a0ebc49b05f2 0x15a421883350216 0xcc2148c21912ca 0xe4c3218291012a))))) (q (q (q (q (w 0x75c3d4821912ca 0x190c0f6831d107a 0x8644b2839306f6 0x1ae41bf4095972e) (w 0x18603082df1246 0x112c19a83d10705 0x35424984010862 0x1bcc0b584c908fa)) (q (w 0xb7c06d86b10c8a 0xdec32181ed024e 0x25942448569053a 0x229a0b5c2790432) (w 0x9e4030816b048a 0x7b41c9817f012a 0x86418e864312ca 0x1da2030c0510876))) (q (q (w 0x20404281db00de 0x1eaa04ac863008e 0x7720b5c8550c52 0xc7c110816b029a) (w 0x25441a8ad30dce 0x1fb442b80510c0a 0x10436183bb10b6 0x1d5c4fc853310c6)) (q (w 0xc9a04ac43b00c2 0x15041bd816b8aba 0xbcc429805b0aa6 0xd5c569831f0496) (w 0x2c543618733012a 0x10ec42e83bb0082 0x229a04ac06100a2 0x298416a417f8582)))) (q (q (q (w 0x1d6c322806f133a 0x5fc0238081010a 0xedc04a80510876 0x17e416d41d782ce) (w 0xb0444f834109be 0x118c06d844d0186 0x14cc4fc824b01aa 0x9e43ab8ad30066)) (q (w 0x75c030843b02fe 0xc5c3df417f812a 0x238438c824b096a 0x154c3a3895f15fe) (w 0x43c2a081ed145e 0x5ac06d41d791a2 0x12d40a841dd86f6 0x15040eb8553009a))) (q (q (w 0x2c54323873303ba 0x232446884df0082 0x1dd20a8c3570876 0x20404281db00de) (w 0xb5a037c845008e 0x10c223844b0802 0xd4c0b780d50be6 0x1d6c32281130676)) (q (w 0x19140b6875713f2 0x77403780db0eb6 0x7e4528404386ae 0x5ac1bd85410a8a) (w 0x30c06e80db0aa6 0xcc00b81d500b6 0xbcc17a82f7037a 0x2b4c18f82b30496))))))) (q (q (q (q (q (q (w 0x25ec399804304f2 0x2cdc3ab8b150d72 0x5fc0a883570876 0x10e0288061012a) (w 0x2d6c22785c3069d 0x1cec2148ad3063e 0x217c42a8b370d72 0x14642b87ed10c6)) (q (w 0x18602186050876 0x49c08f889d0c69 0x61400b81d502da 0xacc01982f505ee) (w 0x17413c8ad3063e 0x191459b86b9172e 0x1843ab897b0eb6 0x18d408f816c80bb))) (q (q (w 0x97406f8b6505ea 0x212c569891304b2 0x204445d80db0be6 0x1d6c32288d710c6) (w 0x113c229812c80c3 0x10cc4d3806f8e52 0x21441f08857166e 0x18429b860510be)) (q (w 0x25621d885b0086 0x2cdc1d980750ed1 0x86442f80950b02 0x25621d804300ba) (w 0x6cc553812301ad 0xcc50982f701be 0xb444238085063e 0x220c46280db0be6)))) (q (q (q (w 0x1d6c3228b370d72 0x48e21d875712f6 0x97406f82f51695 0x244c18f82b304b2) (w 0x2004421827915a6 0x25ec59b86b91156 0x113c09641278eae 0xf844d38a530986)) (q (w 0xb7409641518872 0xbd4227845301a2 0x21ec569831f0166 0x49c28988e302a2) (w 0x18140918355172e 0x1ae402180610a6e 0x14cc59b87290df6 0x34621d80950eae))) (q (q (w 0x1dca091c0090791 0x12d45c4416b80ea 0x16341ed812f00ea 0x48c1d9816b0a26) (w 0x15442a981ed0232 0x3442c083930a96 0x86404a8b370e52 0x10ec021805d00c2)) (q (w 0x2561aa808480c3 0x113c12c81a3026d 0x2994569831f0dce 0x10cc41a82ff0986) (w 0x217c42d83bb10a2 0x215c3f6886310ba 0x14cc59b86fb0d72 0x110437b40d18eae))))) (q (q (q (q (w 0x5f41c48a650956 0x212c26f8a530846 0x234446b888708fe 0x2cdc37d88111192) (w 0x37c17b80d68233 0xcc5b286e70712 0x2314466884709be 0x1ccc3ab85331106)) (q (w 0x10ec1688085162a 0x97400d80c081af 0x253c1c48a6504b2 0x130c1f08a530b26) (w 0x20e441f84470596 0x1ccc59b86fb108a 0x1d5c299851311c6 0x30c26f82da8183))) (q (q (w 0x2cc06d80d5089a 0x30413c82b50167 0x46406b81270a26 0x18145cb82d101a2) (w 0x1d5c4fc853312f6 0x10c0308b150e66 0x30602e846d0876 0x100413b836715a5)) (q (w 0x150c1bd83a7090e 0x2d8426f84b5021e 0x202446288cd076a 0xd5458a87330c0a) (w 0xb0c04080850202 0xd12068c43b02ce 0x6c12c82970d3a 0x2b4c18f8b5b08a6)))) (q (q (q (w 0x10a409a82cb0dce 0x217c42d83bb106a 0x215c3f6886310ba 0x14cc59b873b0d72) (w 0xe343ff401b8eae 0x16c42de8401090e 0x137c13c84b50b5a 0x2324468884b009a)) (q (w 0x104323875713f2 0x2b4c1aa8338809b 0x22ac400884304f2 0x25ec59b86b9118a) (w 0x20404240d78eae 0x240b886eb0203 0x1d404a40098092 0x1d659b83b30ece))) (q (q (w 0x1d413c80b30065 0x13406b80090a26 0x3041e280d10036 0x1843ab89f90a66) (w 0x2602e843b0086 0x21442df817b068d 0x1fb4431886510b6 0x2cdc39d86fb10ae)) (q (w 0x226a00dc43b0012 0x47c55340338be6 0xbdc0dd81d50c6a 0x9e418f82b305ea) (w 0x232c42688bf102a 0x2e5c20d8ad313e2 0x191459b86b90036 0x243ab897b0eb6)))))) (q (q (q (q (q (w 0x114c15d401b8876 0x1264081893f089e 0xf02021cb370e92 0xc7c2fe82330a36) (w 0x152c212855308a6 0x16fc02188550726 0x215c3f6886510b6 0x1cec35c85370432)) (q (w 0x59c472404d966e 0x27c402ec75b0c8a 0x18d2030cb370d72 0x95c17a80df023e) (w 0xc7c58d83f50cbe 0x22fc40a884d082e 0x2b4c2a981ed07e6 0x2e5c11b854b0aa2))) (q (q (w 0x13403085810726 0x1d2435c821907da 0x191c3ab897b166e 0x160c004843b0082) (w 0x16fc101401b8036 0x217c432885b0a26 0x20455c404d90c6 0x1744de85810092)) (q (w 0x1bec39481511112 0x232c46f88d9166e 0x1345b385370432 0x6e00d80090876) (w 0x25f42ac80ad07e1 0xa141a38ad30466 0x1a5c34c869b0d96 0x99c1d6897c8093)))) (q (q (q (w 0x17f418383c1089e 0x9f418f86e7084a 0xd642d680a90092 0x14cc4fc873308e6) (w 0x160c36187010e76 0x29e459b8757162a 0x13402085bf0eb6 0x2174432885b0776)) (q (w 0x12642b87ed10c6 0x18f416086ed080d 0xbd417b80dd083e 0x1b9c3f385b10b5a) (w 0xcc4268279063e 0x1d5c361853313f2 0x2054469804109be 0x12446588df117e))) (q (q (w 0x13621d80090036 0x1760f8855b0a85 0x6c0248b670099 0x150a004c43b0012) (w 0x1c8a00dc1f1044a 0xd7428e844f02e6 0x1264be8a1b075a 0x99a026c49502bd)) (q (w 0x2420a40618942 0x269c037897c8013 0xeac096406f966e 0x9741914075865a) (w 0x25628788508103 0x36c059c5e50011 0x3465b388d28183 0x187a08cca8b1195))))) (q (q (q (q (w 0x16f420087ff14fa 0x205208fc5ad0b62 0x61c0c58805156a 0x16b420f84068247) (w 0x1d44be41278b62 0x114c155407587ce 0x86c072857a825b 0x37c3458983007a)) (q (w 0x1ca403a412f81ba 0xfc5204075966e 0x16fc021413582da 0x25f403885da8087) (w 0x5141cc83e482bf 0x2eb41b641458016 0x1254096854882cf 0x221c26f8513092e))) (q (q (w 0x21fc43d88791106 0x29c20b5c7570a66 0x41643f8887020a 0x2e9446c80670f75) (w 0x2acc4be8a53012a 0x191c3ad87010de6 0x19e59b87490082 0x20e10c80830b01)) (q (w 0x43a0b8cbad1241 0x27e42d88401162e 0x71c3d7417b8eae 0x1d7a0bec7610efe) (w 0x119c0be8b6d0952 0x2c6c06a82da82fb 0x10435489e304f2 0x5fe3ab89f90a66)))) (q (q (q (w 0x1f644f186371051 0x70c042418b8f96 0x70e10580848347 0x2120e3c1c90109) (w 0x1f404241c5838a 0x22611b808880fb 0x84a0e4c2490109 0x82404241d7846e)) (q (w 0x1c6038808483bb 0x25220f8c27f0109 0x257c04241f9846e 0x82654c80848407) (w 0x212105c75d0109 0x8dc18e42139632 0x8963a380848437 0x14a027c04f0109))) (q (q (w 0x8dc0e74053846e 0x8361068084839f 0x212122c4810109 0x104404242498d46) (w 0x97611b841284af 0x21200ec2370039 0x10dc04241418282 0x9de48e808484cf)) (q (w 0xb12130c2610109 0xdcc042427f846e 0xa0614080848523 0xd9214ecbe30109) (w 0xc6404242ab846e 0x1ee03d8084856b 0x212094c1290109 0x3b40424235846a))))))))) (q (q (q (q (q (q (q (q (w 0xe601c808481db 0x21207dc0fb0109 0x314042410d821a 0xaee5db8084818b) (w 0x21203bc0770109 0xf7c042426384c6 0x85610a80848583 0xdc20c6c18d0109)) (q (w 0x8a40424237846e 0xb161ff80848453 0x65a042c15f0109 0x1d40b98259052e) (w 0xc8c04085fd063e 0x1ae439d844f08a6 0x1f543e18b3701fe 0x1f6430287dd0a26))) (q (q (w 0x10b429b80090fc2 0x1d45b387e280eb 0x39a03ac0090f96 0x35c35482b3036e) (w 0x14413c82af0082 0x1d4041860500ea 0x254037885080a3 0x20e42b885b10be)) (q (w 0x97c278806f0ed5 0x63c2ed8045161a 0x92c0e4807d00e2 0xb4456980d700ee) (w 0x1cec3028537055e 0x1aa415981ad166e 0x14dc04182790082 0x146028860500ea)))) (q (q (q (w 0x2b4c12f80710ef5 0x14446b82af05a2 0x1da2028c42d00ea 0x2cdc1d9835500e2) (w 0x1440d2406f90be 0x39c03a4051855e 0xd5419f8b648107 0x14403a808300de)) (q (w 0x22240a888ca812b 0xbec37d872911b2 0x2540378b65166e 0xfb402880750a6e) (w 0x1cc3be409580a2 0xdc42940ff83b6 0x1da45b2848f02bf 0x20c07f8b6703b6))) (q (q (w 0x1da2041c05100ea 0xd1c045825b02be 0x2cdc5b286fb091e 0x215c432885115a6) (w 0x5d45b640ff8fda 0xf8c44d8aad1242 0x1ae41578417074a 0x57e02086a9166e)) (q (w 0x22245b2848f034a 0x20c07f80950b06 0x2d9c157807500a2 0x1d4028808301fe) (w 0x97e01b8014812b 0x2d9424782fb0efa 0xabc07f809503b6 0x1d6041805100ea))))) (q (q (q (q (w 0x58403a805107d9 0x13c427585ac80a3 0x20e01b876880eb 0x284c17b81b30c79) (w 0x1ae41a88b650ade 0x1d402086a9166e 0x25613c875713f2 0x1460ae85ef00a1)) (q (w 0xbd40ea81850819 0x2d945698a1305ee 0x27e403a80410d52 0x3e207fc2790eae) (w 0x1f44c5415d855e 0x19dc4c341b39412 0x1de0ba807700fa 0x5fa0bac2530b1d))) (q (q (w 0x1f7400a844d0a26 0x1f843ec87cb0816 0x2fac02882af0012 0x7563c2832082ff) (w 0x230a037c06f02fd 0x2334468888102a2 0x54659b87290df6 0x1d5c4fc8279023d)) (q (w 0x47c2498084823f 0xabc0a880d709be 0x5fc03780e70c0a 0x47e157821700a2) (w 0x29412c82f50229 0x2b4c5b281850376 0x1043548a131636 0x1d5c4fc827900ea)))) (q (q (q (w 0xe2459b86b90102 0x1d5c4fc85b102d6 0x137c58a873304f2 0x3208ac2af01ae) (w 0x1b9c2e184c30036 0x45446b8ad31106 0x2cdc37d808514ca 0x107c58a87330a66)) (q (w 0x35c26f85ad0b62 0x9e43ab89f9055e 0xdc2ed401b82a2 0x47c0b0801a810b) (w 0x5fc028860501ce 0x4cc1ca401b80de 0x2bac52940d78226 0x16c42008b370df6))) (q (q (w 0x9e43ab89f909be 0xd42e381d4822b 0x454444805d0aaa 0x1ccc39484df0b5a) (w 0x27e413c8075162a 0x2cdc35c80810eae 0x176068812301fe 0x1ae402e89f111b1)) (q (w 0x5fc06b80e7166e 0x17603780510036 0x1e7a06bc0e702fd 0x22a4033809500ee) (w 0x14406888cb1112 0xd403889b080ef 0x1ca40918077077e 0x35c068817f166e)))))) (q (q (q (q (q (w 0x1bc028801b00ba 0x19c0428102806b 0x225446c88831146 0x35c068817f006a) (w 0x1bc028801b00ba 0xd608388c48037 0x231202ec1b71425 0x1aa4037805d06aa)) (q (w 0x46200dc01b0082 0x17613c81f500ba 0x8ea00dc15d0035 0x6c0e64067830e) (w 0x6541f4897c8037 0x1eac32f863d0572 0x1c40d982730ed2 0x1e2c22784530566))) (q (q (w 0x85423181ad10a6 0x1ae4354824b0442 0x2cdc0208ad316ca 0x1fb4028801b0446) (w 0x243e5886310ae 0x18d432a80e080df 0x5c0048b6505ee 0x1f9c02086a90566)) (q (w 0x92c10a407184f2 0x1441598ad3035a 0x9e402086a90446 0x1be0e6801b00de) (w 0x284231845700e1 0x1f0c3f083691636 0xbd402086a90faa 0x93c12587cb16ca)))) (q (q (q (w 0x2400d87db15a6 0x1f62038c06f00a2 0x7d4038802f0d16 0x2403787db0f96) (w 0x6dc568402f80a2 0x1fb442b885b0616 0xab40bb8a7a80e3 0x284c06a82391762)) (q (w 0x181415780711636 0x1aa45b281db005e 0x2b4c127824d0082 0xabc07c814d00de) (w 0x31c02481be80e3 0x18f428c80190572 0xb6412380a304e6 0x215c42e83bb0f56))) (q (q (w 0x284c15b82b30fda 0x14415789d7036e 0x1aa45b2801b0b06 0x1ccc3ab85330082) (w 0x2b4c127824d162a 0x1bc30280710876 0xabc12f4071839a 0x1efa03bc2510ef6)) (q (w 0xbc0b280770e36 0x1ae403788d110c6 0x1c4020868f166e 0x1b7a017c15d00a2) (w 0xba037c5f70182 0x6cc0d3402f82c2 0x218c21288530f16 0x39c4444071805e))))) (q (q (q (q (w 0x2d9417d848f02be 0x62c00d858300e2 0xbc3ab89f90012 0x20c0d3401b80a2) (w 0xbc43182cd10a6 0xdbc0c5801b00ba 0x1aa459b86b90012 0xbc3ab89f90082)) (q (w 0x46c2cf401b80a2 0x7b40df85530c1a 0x2b4c1258ae104ee 0x2cdc37d86b9063e) (w 0x7340b0801a805f 0x200c1e1401b8876 0x6c5cb87c880a3 0x2cc3e440098012))) (q (q (w 0x6c0a080db0036 0xd54423405d972e 0x1c65cb805d0036 0x8f411f81f30361) (w 0x94417a82f7013e 0x1e43b3831f1356 0x10435c868f00e6 0x20fc41a8009166e)) (q (w 0x1fc02e801b1086 0x2fac21d8b970012 0x26037800880ef 0xbec35982850ae1) (w 0x1c0a037ca1908e6 0x296422a4083808e 0x151c48a837b107a 0x86c2238845164e)))) (q (q (q (w 0x1bfc261806f109a 0x1d6435c86fb0e92 0x20e4421884b166e 0x6c41a87e9107e) (w 0x2e5c03b821900e2 0xe8a004c00900ba 0x5cc2b8405d8be6 0x2fac21d800880df)) (q (w 0x2400d81e28013 0x6e1678009972e 0x1c60048b37015d 0x9bc20481010325) (w 0x864004807b0726 0x1de00483930812 0xe7c25a86af0119 0x1dd2042c009062a))) (q (q (w 0xfbc1bd89250422 0x25f413583db07b2 0xde41a982550926 0x2cdc37d898f0676) (w 0x63a04ac00903ce 0x7740a4809f8202 0xc0435640af8012 0xc7c182810f074e)) (q (w 0x233401a86e7037e 0x202446288d70f76 0x24b459b86b9108e 0x2bc04a80b38eb2) (w 0x7b41008605010a 0xae204ac00900e2 0x5a2057ca53011e 0x2426f817b04e2))))))) (q (q (q (q (q (q (w 0x130c21a8a528183 0x1edc43f8ad3063e 0x3ac06088c91156 0x1bec35c8a0b0802) (w 0x3063ab89f9166e 0x192c07881a90059 0x95419b84930962 0x16ac2a9837b0802)) (q (w 0x27e426f81bf021e 0x109a068c1ed0eae 0x2043f5813504b2 0x2004455887f15a6) (w 0xa4c06888430fb2 0x63c2de85d9135e 0x5241518abf011a 0x1ae4060811305ca))) (q (q (w 0x25e4020866b166e 0x7b404280b30eb2 0x54400a80090c0a 0x80403880950c0a) (w 0xff2042c00903ba 0x2404acb370d72 0x27a042c0850183 0x137c087837b0a1a)) (q (w 0x27e00481dd03da 0x34646480b911bd 0x234446981110c35 0x13f206bcb370e76) (w 0x20418f812d0782 0x27c40088ab1196 0x2cdc3a486b901a2 0x1564006409f83da)))) (q (q (q (w 0x6fc23986e7060e 0xd418f844f08a6 0xb2446288d711b2 0x79c06b809f108e) (w 0x1d644968b370d72 0x2054057400d83da 0x195c277884d0fc6 0x1bec26f81bf0172)) (q (w 0x1bfc020866b166e 0x21fa04fc12d0eb2 0x27e04f88cb00aa 0x1f7446c808f068d) (w 0x211c40488b31106 0x19ac59b86fb013e 0x34446b408f8082 0x244c158817a813f))) (q (q (w 0x1f8c46584df0596 0x2be3ac892d109a 0x1a445580810781 0x4b405780b909fa) (w 0x1a659b87490d72 0x1a401a82a914f1 0x4f4505840101d6 0x1d5c4fc808f0192)) (q (w 0x3400480d7013e 0x25400481ed03ba 0x36004808500e2 0xbc40f882651415) (w 0x32034c0090ae6 0xa0c004400d842e 0x2560ab8008810b 0x22057c30f0011))))) (q (q (q (q (w 0x70c00440b9861a 0x3860a5800881b7 0x22073c1490011 0x51c00440eb827a) (w 0x3fe0a1800881e3 0x22083c2e70011 0x4c4004411185c6 0x46609f8008822b)) (q (w 0x2208dc2e90011 0xbbc004411f85da 0x4c617580088247 0x22099c3150011) (w 0x6c0ff413585e2 0x4fe00d827c827b 0x220a0c01b03f5 0x77400441438402))) (q (q (w 0x5261028008828f 0x220a5c2870011 0xb94004414d85c2 0x5764df800882af) (w 0x220afc74d0011 0x16540044165872e 0x56e0ad800882d3 0x220b5c7e50011)) (q (w 0x7e4004417383e2 0x5ee104800882ef 0x220bfc28f0011 0x2604004418b8416) (w 0x6a614d8008834f 0x220d6c33d0011 0x2c7400441b39542 0x70e10980088377)))) (q (q (q (w 0x220e6c01b0615 0x73c004405380a6 0x7565c98008839f 0x220edcb9d0011) (w 0xff400441dd879a 0x7c6350800883c7 0x220f9cb110011 0xea400441f58512)) (q (w 0x7ee1dc800883f3 0x220ffc2490011 0x2dc004420184ae 0x8161b18008816f) (w 0x22104c25d0011 0x74004420b87f2 0x4e609c8008803b 0x22108c2670011))) (q (q (w 0x9fc004421384c2 0x86e1be8008842b 0x2211dc26d0011 0x29b4004420f841e) (w 0x9261898008848f 0x2212ac2910011 0xf5400442578502 0x81e103800884b3)) (q (w 0xe2a12ec3770011 0x4a4004425f8036 0x8d611a80088253 0x22076c0ed0011) (w 0x15cc00440398072 0x3ee07d800884c3 0x22086c10d0011 0xaec0044267921a)))))) (q (q (q (q (q (w 0x98e131800884d7 0x22136c2c10011 0x2df4004418d831a 0x8be00d822e8013) (w 0x4ba137c01b0531 0x111c2d8401b8036 0x4be06e80a3014a 0x234c3dc80551101)) (q (w 0x3600681a480ab 0xb0c13bc5f30175 0x1c0a3805c84f3 0xa8c15f427d8586) (w 0x1fac56b817084ff 0x17cc13f80d501de 0x9f4089810702ae 0x3be16181c70286))) (q (q (w 0x15444d8b8301a1 0x9f407585f30192 0x2e5459b874901de 0x1c413c805f03da) (w 0x9dc0234055801a 0x5b456e40c9821a 0x34608980410cd6 0xb0c002800700ba)) (q (w 0x3402a80c900be 0x3600685e700e2 0x123202ac4e30261 0xd2c1ce8be70c3a) (w 0x51c06d80af06ae 0x213435a85aa80e3 0x276c3ed40ef888e 0x10040b685bd0fb2)))) (q (q (q (w 0x27b4145844b0c46 0xb4c1a484b70042 0x1d5c4fc80410cd6 0x55c0a380e7031e) (w 0x340f380db0226 0x1f640df87da82e3 0x5c415e855302da 0x55c020866b03da)) (q (w 0x1f6a0b8c0db0226 0x112c3ec863714ce 0x9400a844d02da 0x19ac5a0802108ce) (w 0x5c43ab89f90082 0x51c073818f0202 0x15406d811301d6 0xc444cd4025834a))) (q (q (w 0x5a450582b5002a 0x245c05e80850366 0x41c0a3800d04d6 0x5c606d8025029a) (w 0x2d043af42798202 0x10fc2248493005a 0x5340bf846f05a6 0x282c0f0829f0342)) (q (w 0x41c0a380070746 0xb606d8b370df6 0x232a0bfcbe51191 0xb40bf85bf171a) (w 0x1d5c4ff89f90b62 0x5c413c8a0b0802 0x51c06d800d04c6 0x694012810704e2))))) (q (q (q (q (w 0xbcc4f78254804b 0x272016c11b026a 0x27618d815902aa 0x2741af84af0469) (w 0x3c0b481c903be 0x98404380bd056a 0x5f2043c1ff04b2 0x2cdc22686fb003e)) (q (w 0x8414f81e708ce 0x7840fc826917ce 0x4440e184850322 0xb404380eb01ce) (w 0x864108820d0aa2 0x1dc012800d04c6 0x21e124864280ef 0x8a203bc0770349))) (q (q (w 0x3c248824507a6 0x98409a80bd056a 0x3e131825900d2 0x3400784b70385) (w 0x52007c077004a 0x7240e28199009e 0x2540a482b50666 0x98c012800f005a)) (q (w 0x632007c217001a 0x8040fa82570432 0x71c15f402581b6 0xc6c0d4819d0042) (w 0xa940d6811b010e 0x9407080e70386 0x8606d8225040a 0x179c012c04701f5)))) (q (q (q (w 0x9dc012402d84ee 0xb6016800e804b 0x1c41ce81b30745 0x722027c357028e) (w 0x80c2f9804f0476 0xafa027c0210bce 0x2dc2bf806d0346 0x51c2f983a30296)) (q (w 0x13c2f380210286 0xe406281c88043 0x4c2010c5e70042 0xa945f381ad17be) (w 0xb402f80210496 0x3c068800f001a 0x11e41a685a6801b 0x112c0e8844d0076))) (q (q (w 0xf5c13280b503ce 0x98412c83ef04e2 0x2a0c07682010aa2 0x232007c21901b6) (w 0x1540a68021810a 0x404135800f0286 0x50c010826a801f 0x3e00780c08043)) (q (w 0x62c27180210261 0x3400781730432 0xb61e38abe8043 0x4c40a18021000e) (w 0x5cc10c818b09c6 0x47a007c00d001e 0x3e007802189c6 0xfbc4d884fd0ef9)))))))) (q (q (q (q (q (q (w 0x33201cc7490766 0x9cc2fe844f075a 0xb2401a88d90206 0x228c42382a905fa) (w 0x2cdc39d8809118a 0x1d5c4fc87590dfe 0x10436180d7063e 0x35c04f8039006b)) (q (w 0x4a40f6800d166e 0x232a01cc219001e 0xebc2aa8137122a 0x294c096812b089e) (w 0xbf403a8105134e 0x1d6437f8b370df6 0xee04f875713f2 0x15542ab80810399))) (q (q (w 0xd401d82950312 0x104361808f063e 0x35c0f584ef013e 0x4a40f680390077) (w 0x840068219001e 0x86049802a801f 0x4040c8400f801e 0x1dca015c15b026a)) (q (w 0x2afc2de8b0d07de 0xecc39d81570286 0x4e201cc0db166e 0x7b401c80b30202) (w 0x3c07d860501b6 0x34c31b813a8073 0xe406b809f006a 0x3c0f68113001a)))) (q (q (q (w 0xa7201ac1a501b6 0xd4271811b02d6 0x20f448a8838806b 0x16f405840399086) (w 0x161c2c485fd12fa 0x13e2a98b370e76 0x231445189151105 0x13e0278ad280ab)) (q (w 0x23244438915114d 0x5440f58055009e 0x36c0ab803b0c0a 0x1d6437f800f03da) (w 0x62a01dc035001a 0xb408d404f899a 0xec12e84e302d6 0x3c01a8219009e))) (q (q (w 0x5b40b3402d801a 0x34020866b005a 0x69401a800f0226 0x13c0b9818a801f) (w 0x3e10b800e805b 0x82c583810b03c9 0x36c32185690426 0x17f42528060806b)) (q (w 0xc0c4d988f90c1e 0x300435d86bd060e 0x227c45485bf0436 0x10044cd403b8ff2) (w 0x742027c37b08ee 0x98412c83d704ca 0x1e7c4fd80db0402 0x54473816f01b2))))) (q (q (q (q (w 0x36c1c7821b0d72 0x5bc06a804e80ab 0x1d2400a866b0dde 0xcac307844d0e9e) (w 0x2132027c5bf0932 0x154c01d804f00aa 0xd410c854d0aa2 0x69406d810d04c6)) (q (w 0xb1201dc00d001e 0x154c307874f0d86 0x36c10c854d0c6e 0x13e13180350fc6) (w 0x1dc41bd85750029 0x44c16286b90dde 0x28a43f1804f0056 0x1ec06d803b0fa6))) (q (q (w 0x340078263006a 0x864016402b842e 0xae006802b034a 0xbcc0f6819f00b5) (w 0x1b0c262824b03c6 0x227c450804115a6 0x18f413983b0805b 0xe0412d81950cfa)) (q (w 0x147c2a288ab0ee6 0x113c02d8553037e 0xbcc11084530186 0x6f435486ff0496) (w 0x1043ac8ad3098a 0x3ec0f6802d07de 0x5944be40358182 0x157411683db0122)))) (q (q (q (w 0x150c2a3855306f6 0x78a01dc7590dfe 0x104361803b03da 0xd4422883d088e) (w 0x58c02d403583ce 0x1bfc179824b03c6 0x1d645b28ad30d86 0x1f643ed89e30082)) (q (w 0x3c015800d006a 0x25f201ac217034a 0x2b44018359051a 0xc7c26f85bf0cbe) (w 0x2284454876f15a6 0x229c3fc889d113e 0x2cdc39d80410d86 0x73201dc759125a))) (q (q (w 0x16fc14b8629102a 0x14440e985fd09e2 0x92c1108a9f0afe 0x1b0c027cad3063e) (w 0xec59b873b0082 0xee07d826307de 0xd64227808b0329 0x3a430785590dce)) (q (w 0x28a43f1863713c6 0x1f643f087db0fa6 0x1d2449687c30faa 0x1d6401d86fb0e76) (w 0xac01a800f166e 0x197c31e403b801a 0x113c0ca86c308e6 0xfa4020855b08a6)))))) (q (q (q (q (w 0x1d9c2d9893f0206 0x2114425883d109a 0xfbc01d87e9107e 0x694006802b006a) (w 0x213202ac1610077 0x1544218845005e 0x3c01580350076 0x4c2017c03b1346)) (q (w 0x30c0de403584e2 0x16c2a981eb11a2 0x13140f182f303da 0x5ea01dc0410d86) (w 0x1c740f687a90266 0xec42288390072 0x1d6c379800f005a 0xbc00687590dfe))) (q (q (w 0x122016c4b70056 0x2fc10f8721009a 0x130c1c28bc10a82 0x1f4c3e789e3122a) (w 0x1f543ec87e10fb6 0x1d6437d86ff005a 0x3c2c1800d166e 0x694302802b005e)) (q (w 0xd1c3738802805b 0x2284454831f09be 0x229c3fc889d113e 0x104361883d10f2) (w 0x1d644968b370df6 0x1b0c131804e8077 0x12659b873b0082 0x10f41138405045d)))) (q (q (q (w 0x221c468817f1466 0x10433580490486 0x12601d87590dfe 0x130410e86830281) (w 0x1ad401c8227068e 0x21144258839109a 0x19ac01d8049107e 0x1bfc59b86fb0082)) (q (w 0x1b9c04540398eb2 0x1f8c3e789e3068e 0x1f0c3ea87d90fc2 0x1bec00780390f92) (w 0xb43ac892d166e 0x694015802f001a 0x14013400f842e 0x86406d80c90316))) (q (q (w 0x3c02f800f001a 0x96012800e8057 0x65401184031465 0x130c090811d0396) (w 0xe141de8bc1044e 0x2234449888b10ee 0x2cdc37d80410cd6 0x17cc3e887590dfe)) (w 0x3407d80470026 0x17c012802b001e 0x3600785e7001e 0xf84da)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,100617327558790),(6,15436333102),(7,15436529710),(8,1053922586415644778),(10,1753270),(13,262474420197709230964178378775),(14,1053945678844493871),(15,4381532852081048213366829793575056),(16,114),(19,136354878382214),(20,9335137998015014060238),(24,1139543212648005808),(25,16912932988),(26,12617728051),(27,118208171581585),(32,432),(33,37783396492998536334180443),(34,131952066846832),(35,126456119214201),(40,2535578530763325079249585648762914),(41,76473191860486407596326959),(43,626472622171607635956560248947),(44,3154460710),(46,579422134675064671372443730035),(49,139100838371353),(51,166042362306595),(55,247613398103517349160107237410),(58,203417369485362),(62,10671415342),(65,9150620989089345781894),(68,927820697337643055),(75,1024029),(83,2028471242300489109506482273075206),(85,6107562013),(87,16980091061),(92,12685058205),(93,14362992775),(99,264949393471234821048244518918),(101,62476170258213150600719049683936575522),(103,58830448975883),(105,253978),(113,16321753051493542756696070),(114,1823976541990764550),(117,14698127515),(119,7505115550092952816780514607906870),(120,14698143899),(122,534855084593329391959903723654),(124,1892534),(126,824246703410593939),(127,10671579275),(132,1269791),(135,58830449360938),(138,10671595675),(140,10671579283),(142,1841990940500246534),(143,12617859226),(145,103366039781530),(147,111838108831314865574789138),(151,916146359717950851494646571027),(152,12617924762),(154,11946770586),(158,1342130966025822218),(159,1378131176279400466),(162,8670956120620299018355),(167,249),(169,1139543212648169648),(171,12684976283),(174,87421577379930),(175,819742553758810166),(181,12617859219),(182,19193389082),(186,1657386792527921199),(187,9335106441476708581423),(191,9150639029324633497699),(193,80273610948643),(199,94018043199622),(200,98416089710726),(201,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(211,118208238706835),(213,194620672491619),(214,100617327837352),(216,255045873156951779398740230154),(221,139100369076378),(222,16979533912),(223,517973337956999210),(224,10847144912192706764806),(229,1751918947952836614),(230,307039355139001662269479469084),(231,57128497300358411217584175),(234,87421443268753),(235,1053936882281431087),(237,846777345595490438),(238,87421577379868),(242,1139543212648169641),(244,14942272545964605792262),(248,1135006074090520730),(249,1080951332146298992),(252,846778446986428531),(253,846776797584769139),(254,1010267275345448851108805279782),(259,132506923581613),(260,9335106444225487724591),(263,8670789457197181001843),(266,1053962723153567791),(267,2039990),(268,15436898419),(273,16980517037),(275,157236269932555),(280,517972787999858726),(281,563016481593196636),(283,7600882804521855770671),(291,120960977658003),(300,819748601005752435),(303,16322417255883433553510406),(304,12148097178),(307,120408470012063),(311,1441320109661904914),(314,647245),(315,13893034119),(336,14351814606019314769930),(339,9335169526511208628397),(341,131951059501103),(350,9335169523759611019379),(353,16107626630),(355,76473708626048742719709299),(358,21475221521),(360,131956831862831),(404,9335115471219240435867),(416,916146359274931756155043266610),(421,98967590625448),(424,1837523629656104985),(426,925743),(428,113652235457531251960594505),(437,2454456318477427859907135211257862),(442,9298276019114752237646),(447,175938840961259),(456,131955220398127),(464,131955288170543),(485,1062963870932803631),(487,183623744045126),(498,8080637785666051260531),(501,20267261987),(509,277330306866150144393750110242),(515,1522266157712302098),(519,170436315242534),(528,131951059410991),(533,6126015639875505131857889691000838),(547,8634112154473641828406),(562,12323479003411914555471),(569,21475860533),(573,1558296054712582170),(609,193522167308361),(611,183623744045073),(613,5301854230),(614,129207784136843),(615,14315123789751940145186),(619,23623073872),(625,189),(656,13282160193960348811304),(657,15053083657681976754216),(665,3449191),(679,981897978934591576),(689,277331515939561726010775109666),(691,14315231909132372639788),(696,14905419600110645796898),(742,16107880495),(790,13651153631026661179442),(792,2621629),(795,9298275992726473170974),(801,1139543212648317098),(802,3514655),(821,3547423),(826,3187043),(828,3186983),(831,3186987),(837,56628540203050),(838,2951834876849242365994),(839,3547439),(842,3186995),(852,3547447),(858,9150404784419448447030),(859,80273610948709),(865,3547457),(870,3318099),(880,3514703),(883,13208413748962376736809),(885,1080944184179867760),(889,3514715),(895,3481963),(896,3514721),(902,21475860509),(939,420),(940,424),(941,428),(959,1116978479696125980),(968,106394770402113085169139856),(1017,3221610538),(1086,927840490828922958),(1110,1035926881885814886),(1143,1117024659184681049),(1146,3547184),(1161,253974),(1174,3481959),(1175,517972787932479526),(1177,32988570443818),(1184,21475762223),(1185,1080983767806247005),(1193,2039910),(1202,1139543212648317130),(1205,117657543196806),(1213,3449143),(1214,753744),(1217,56628540211247),(1219,1134987379708313724),(1226,3481903),(1228,1859767),(1249,1058470171944542378),(1256,491568),(1258,8389001245),(1262,927821796849270862),(1265,8633787858466026315806),(1269,12765628834750780792858),(1276,3449203),(1279,63779392602162),(1283,26391433527334),(1293,753752),(1300,1135026963468754974),(1314,1085496717980950733),(1320,29922832695026112912244742),(1323,13208332681418425950255),(1340,63779392733266),(1345,129207784546474),(1369,138553096110173),(1384,1396179110094872614),(1385,48),(1388,563016481593065532),(1390,12282216478),(1398,13208386729564038815782),(1400,1135020365459718225),(1401,927827294809628700),(1428,8043483057952845250653),(1429,9150620988537844391975),(1432,511805451490984387251145705099331652354082),(1435,413),(1452,108203104088588605979025455),(1458,60),(1461,117657408512079),(1462,1135043455740772441),(1465,856730678146176996341057290266),(1469,1499256),(1485,103907070435370),(1496,8486322008206566809616),(1519,1548336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x9a011c49b13d5 0x8c3d8402580fa 0x1bcc449888b10ee 0x94006402b8eb6) (w 0x179c007400d801e 0x1c343d0400d801a 0xbcc01a400f8fc6 0xbcc0f6811e804b)) (q (w 0x17c407c800c805b 0xbe1aa800d801a 0x5b201cc2d10019 0x48a00dc9130036) (w 0x138c15e403b84e2 0x17f2024c0390ad2 0x114c38885c30a42 0xfc0de82a114a2))) (q (q (w 0x154c09785430a8a 0x8e415e891302da 0x2b4c46182f3049a 0x6dc0da81af063e) (w 0x1d6c32281851656 0x1bfc59b873b0d72 0x343ab89f90eb2 0x8c427680c6807f)) (q (w 0x6c09780df049e 0x1d6c32289131306 0x1d5c4bd8ad113f2 0x902026c68b030e) (w 0x9ec06f804f818e 0x22b415981d3056e 0x2b4402688ab1186 0x26542c18223007e)))) (q (q (q (w 0x343ab897b0eb2 0x154c31882bc807f 0x15659b86b9037e 0x16b202dc23911e9) (w 0xc2e1869704de 0x4bc00c8003818e 0x27e459b86b91226 0x21140fb87e90eae)) (q (w 0x16c281851b0a0e 0x24b42238041107e 0x211402a88430eb2 0x3401f88431096) (w 0xbcc0f6803a807f 0x2d940db80550566 0xfc3ec87c90fb6 0xe4024875712f6))) (q (q (w 0x72c2b3403b801a 0x6fc08781b9074e 0xfe3ac89950482 0x6a01dc2170075) (w 0x26543ad864507d6 0x94159401b8eb2 0x1d5c4bd81b7063e 0x960068b370d72)) (q (w 0x2cc2024c36100a1 0x22b42df831f03a6 0x200445588c91196 0x2cdc35c873b004a) (w 0xe4103803b0b06 0x1242ff40258432 0x1ae439d831f0bfa 0x212c27f85fc8093))))) (q (q (q (q (w 0x90401e813c80a3 0x1a5409f85ad00a2 0x28412684cf0cfe 0x14dc489816d11ea) (w 0x1914020883f0fd2 0x265459b873b0eb6 0xf63ab89f90eb2 0x1ad459b86b908e6)) (q (w 0x9442187c9109a 0x65a012c03b001a 0x2d6407286e709da 0x37c0fb81ef09be) (w 0xfac345801b025e 0x1d6449689951226 0x25ec0db8ad113f2 0x4740fe40518eae))) (q (q (w 0x4bc06f81d903ee 0x27e448989830d16 0x24b40db85030eae 0x20440bf88d10eb2) (w 0x122028c58300a2 0x232c2df8ad3049e 0x14440088ab1192 0x1260068b370b06)) (q (w 0x1a2c0638019056d 0x295c2d68ad104f6 0x1f6c4f181b70dce 0x1f543ec86370fc2) (w 0x25ec3ac892d0092 0x126006875713f2 0x2b6430883af014d 0x146054825f052a)))) (q (q (q (w 0x1440dc8019125d 0x1914489816d019e 0x27e42d687490eb6 0x1d6449683590eae) (w 0x2114028cb370e76 0x2134223884b0d6a 0x20fc42187c901de 0x1d5c4fc80490fd2)) (q (w 0xec01c800d004a 0x4742914025842e 0x8fc00c835b03b2 0x98201dc92f0462) (w 0x6dc503405583da 0xac40f4812680b7 0x6d4489816d01ba 0x27e43ad86450d9a))) (q (q (w 0x1d644ca82410eae 0x15c426786750356 0x94149800d15a6 0x1f6445588010a6e) (w 0x6a02ac02500aa 0x6e00680550a6e 0x3c15980b90069 0x1ae40db80250036)) (q (w 0x1543ab897b166e 0x92c02d401b801a 0x2bc321803103da 0x86400680550036) (w 0xf200dc039004a 0x1ad400687c90526 0x210c0128217109a 0x92c11e401b8036)))))) (q (q (q (q (q (w 0x2bc321803103da 0x343ac89950036 0x6e01c80250432 0x6c01c89530091) (w 0x45c0e6831e806b 0x934489816d0542 0x181456984cf049e 0x200445587d9006a)) (q (w 0x1d6c32280250526 0xd60068b370d72 0xe400d82170091 0x7b420781228073) (w 0x6dc3ab897b00b6 0x64063403d815e 0xacc15b805904f6 0x1343ea87db125e))) (q (q (w 0x6dc01c803d049e 0x25ec0128293006a 0xd6006801b0eae 0x7dc0f7812f0361) (w 0x26543f9823f1226 0xa4c3ab89f90eb2 0x21143e48843107e 0x6c400c85068073)) (q (w 0x5b409780cf01ca 0x24b43ad86451226 0x15c43ab89f90eb2 0x111c4228039049a) (w 0x1fa441f88430f92 0xa4c006801b006a 0x96084801b804a 0xdec3e98a2908f5)))) (q (q (q (w 0x6c08985511386 0x7b434540358432 0xd63ec800d006a 0x15441cd80eb001d) (w 0x133434581ed1506 0x2cdc35c82190036 0x1f643ad86f3006a 0x1f22007c025001a)) (q (w 0x6c089800f01a6 0xc412587f2801f 0x3432181ed02ae 0x55c19440318432) (w 0xa4321856912ca 0x25041bf87dc806b 0x340128b370d72 0x64072400f801e))) (q (q (w 0x15c415982b704f6 0x1aa43478ad1047e 0x24bc02c81f70082 0x1f543ed8025836e) (w 0x6c08487d90f86 0x1f22007c00f001a 0x104335800f02da 0x3e07c801b0226)) (q (w 0xd44071401b8be2 0xe60508125023a 0x3a01ec5f3001d 0xf42e640498bce) (w 0x14453c403d801a 0xfc11c803a809b 0xfac05084df019e 0x13a028c0410d1e))))) (q (q (q (q (w 0x93c26786790382 0x39433c842a809f 0xfac1278571099e 0x130c1fd85fc80ab) (w 0x2cdc39d875b0e02 0x16fc02086c308e6 0x90429f85ac80b3 0x6400b813f079e)) (q (w 0x13e267804f0d2a 0x5c02dc13d0481 0x133c02a867f0002 0x13a000c24d0142) (w 0x1d5c4fc875b0dc2 0x5e020868f07d6 0x13e05180a513fd 0xbcc0f281ad0261))) (q (q (w 0x92c346893307b6 0xd402b837b03da 0x81c00689650c86 0x170403740558052) (w 0x154019405f8b86 0x6b40dd40338432 0x2e6c15e405590fa 0x7b412580550342)) (q (w 0xd42b4802900ae 0x81c01988890c86 0x864024803d001e 0x142019c00d0036) (w 0x234446488f5049a 0x14602080d30996 0x11c02ac00500b9 0x14406981130412)))) (q (q (q (w 0xe41a0889e80af 0x9c403a88f500be 0x130c002801302ee 0x1c04157804704ea) (w 0x132c3ab89f90eb6 0x44c020868f07d6 0x160c028805701a6 0xd0c0014005801a)) (q (w 0x33c01f8239125e 0x23d426f824d049e 0x1446588bf11a6 0x34c1f580a100a2) (w 0x1b0c2c182af0996 0x1d5c4fc80410d1e 0x170c0634003801a 0x24bc13880190b5a))) (q (q (w 0xfc0f68239026a 0x284067824d049e 0x244c0b688f50226 0x27e43ad86450082) (w 0x221c44084df0eae 0xc43f887b0fe2 0xf42c1800f0066 0xe024801b001a)) (q (w 0x22ac47a84730001 0x634783eb0d86 0xcbc20e85630465 0x1a5409f862d080e) (w 0x93c2b884cf0d9a 0x1a3c1f588f5049a 0x2232002c6c308e6 0x27e415780050be6))))))) (q (q (q (q (q (q (w 0x34c05080410eae 0x19fc02d40198996 0x23d412684cf0362 0x97a019c68f07d6) (w 0x13ac03a85010686 0x64113803309da 0x2840008b7b08e6 0xabc26580d307d6)) (q (w 0x1b0c3ad86450b06 0x27e429980410d1e 0x629b800d0eae 0x5b401981250009) (w 0x1d5c4fc875b0c8a 0x13c02086c308e6 0x221c1ba80059226 0x14dc000887f10f6))) (q (q (w 0x18140068583055e 0x6c41818b648003 0x23d4067824d0076 0x22ec46888c902fe) (w 0x284020868f07d6 0x23d200cc4cb01a6 0x10445588c3002e 0x5e26580d30142)) (q (w 0xfac00284df0099 0x162df80410d1e 0x2bb406781b904bd 0x13b427588af00ea) (w 0x16fc2398017000a 0x34c1f580a10032 0x10434786c30996 0x5e3ab89f90a66)))) (q (q (q (w 0x21fc43d8005110d 0x6c0018001002e 0x3c157800d0092 0x3c56e803d0b06) (w 0x13bc0ba88b28003 0x11c44c400389da 0x12400d85f30176 0x962000c00f0002)) (q (w 0x1940294005831e 0xf840f9400f801a 0x5740ee89dd0156 0x69c035800f01fe) (w 0x7b43f9400f8002 0x6440914017823e 0x5e44774019831e 0x93446c800f0196))) (q (q (w 0x2b4c02c820f0842 0xd5446b86eb0986 0x4168839109f6 0x2cdc39d875b0e02) (w 0x53c020868f00ce 0x3e00685cd001a 0x6e00581d50111 0x3400783550089)) (q (w 0x1ac3bb400f8002 0x1041aa86c3059a 0x3e000800d001e 0x640228253002d) (w 0x345b282f300f2 0x3c03f800f0002 0x4c1b5400f8002 0x235c37588a31286))))) (q (q (q (q (w 0x1ca41aa83910006 0x1043478067166e 0x3c408a81190742 0x34007811301fe) (w 0xb0c001c14f0002 0xaac01687f2801f 0x34007806b0842 0x17c4041400f8002)) (q (w 0x228c4a1836a8033 0x220c459880911ae 0x4540788113005e 0x3fc08c80190026) (w 0x40a78003001e 0x3fc08c801904ee 0x53c0008003001e 0x96402580048007))) (q (q (w 0x3e1848af2800b 0x275430a85530795 0x25f41ed8af30612 0x4e59b87491566) (w 0x286c5b6870d0efd 0x1c043c880371566 0xb602086c30eb6 0x12fc19a842f01e9)) (q (w 0x54c0168247148a 0x75c179816a805f 0x85401682a716ca 0x2642f78219005e) (w 0x22401b81a70136 0xc00a801b0016 0x340008005042e 0x17bc1288bb0800b)))) (q (q (q (w 0x1043f9868f0482 0x9640f6800d00d6 0x1400a8001000e 0x792005c5f3000b) (w 0x6041a581f10136 0x6c13381cf0456 0x76c07e80f3046e 0x179c00680190012)) (q (w 0x1db426388768013 0xf941bd875b0dc2 0x514004800700d6 0x1400180010016) (w 0x179c2f88026800f 0x2e4cc80288013 0x222c44c80431135 0x1c2f9888d0016))) (q (q (w 0xc2f385370b06 0x1540044007800a 0x1c002800d042a 0x11945b588768037) (w 0x17cc3ad86e110ee 0x9e000800900d6 0x2bc41288ad90ef5 0x9a014c97d13a2)) (q (w 0x1600280070036 0x9441388bb10565 0xc7c17980170262 0x1e02086a90d86) (w 0x200bcbdf002d 0x1c3b3401b80e6 0x342f7801704a2 0x2400a80050036)))))) (q (q (q (q (w 0x16000800500fe 0x1bcc01a89eb0021 0x2ca404b875b130e 0x5740ee89dd0326) (w 0x46408a80ff0226 0x3c578400781e2 0x2acc26b806b0052 0x1d6c38085ef0062)) (q (w 0x3c408a800d0bca 0x40018005000e 0x1e0c0124009802a 0x3e3c987970f2a) (w 0x1ea441e80231089 0x2cac15940179072 0xbcc00e806304e2 0x104354800f16ca))) (q (q (w 0x68414f801e801f 0x740fd81f9058e 0xc7c2a782f3089a 0x1b0c08a800f00d6) (w 0x75c07b80f10082 0x1c2f2822301fe 0x4543ad86f3002e 0x4a007c11301e2)) (q (w 0x2acc5b9801380d6 0x1d6c3798007001e 0x5408980f1022a 0xc006800901f2) (w 0x226a003c001000a 0x179c00c85f30026 0x3fc001800d0016 0x140788119022a)))) (q (q (w 0x1a004c0070002 0x44c004802b0be6 0x400280f1022a 0x261c0188010800f) (w 0x17bc4568097004a 0x6640ce819b0306 0x340af81dd0d6e 0x1408c80ff0006)) (q (w 0x1c000807f0002 0x2ec4b540038be6 0x3fc08c80070006 0x108001000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h16 h28 h31 h32 h43 h48 h55 h59 h61 h71 h95 h96 h97 h112 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4005,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1051,Z2064,(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨⟨(R u71 Z345 71),Z4109,(R u71 Z345 71),(R u71 Z345 71)⟩,Z1262,Z2309,Z3524⟩,⟨Z606,(R u32 Z1512 32),(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨(R (R Z829 u96 96) u112 112),Z1860,Z2805,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4023 u43 43),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u18 Z1087 18),(R u34 Z2126 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),(R u48 Z2341 48),Z3574⟩,⟨Z631,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2670,Z3813⟩,⟨(R u82 Z907 82),Z1905,(R (R Z2910 u119 119) u128 128),Z3940⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4043,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R u123 Z2204 123),Z3333⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,Z1423,(R u63 (R u48 Z2385 48) 63),Z3618⟩,⟨Z657,Z1752,(R (R Z2721 u55 55) u61 61),Z3861⟩,⟨Z941,(R u98 Z1950 98),Z2968,Z3960⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4062,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1205,Z2259,Z3456⟩,⟨(R Z534 u43 43),Z1478,Z2511,Z3686⟩,⟨Z721,(R u34 Z1813 34),Z2768,Z3896⟩,⟨(R u82 Z1000 82),(R u48 Z2019 48),(R u127 (R u123 Z3045 123) 127),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1063,Z2091,Z3195⟩,⟨⟨(R u71 Z349 71),Z4113,(R u71 Z349 71),(R u71 Z349 71)⟩,Z1274,(R Z2324 u111 111),Z3539⟩,⟨Z613,(R u32 Z1516 32),Z2624,Z3773⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,Z2875,Z3923⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4028,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1103 82),(R u98 Z2145 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),(R u48 Z2345 48),Z3579⟩,⟨Z638,(R u34 (R u1 Z1668 1) 34),Z2680,Z3826⟩,⟨(R u82 Z914 82),(R u34 Z1912 34),Z2921,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4047,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1177 u95 95) u119 119),(R u123 Z2212 123),Z3341⟩,⟨⟨Z492,Z4156,Z492,Z492⟩,(R Z1442 u96 96),(R u63 Z2398 63),Z3633⟩,⟨Z663,Z1781,Z2736,Z3873⟩,⟨Z960,(R Z1979 u55 55),Z2978,Z3964⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4081 u43 43),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1218,(R Z2271 u112 112),Z3465⟩,⟨Z543,(R (R Z1495 u95 95) u125 125),Z2541,Z3703⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z1828 98),Z2781,Z3902⟩,⟨(R u82 Z1012 82),(R u48 Z2026 48),(R u127 (R u123 Z3055 123) 127),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4013,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1070,Z2109,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R Z4118 u43 43),(R (R Z378 u7 7) u16 16),(R (R Z378 u7 7) u16 16)⟩,Z1287,(R (R Z2328 u111 111) u125 125),Z3546⟩,⟨Z617,Z1534,Z2647,Z3793⟩,⟨(R u82 (R u65 Z864 65) 82),Z1886,(R (R Z2883 u55 55) u64 64),Z3930⟩⟩,⟨⟨⟨Z185,Z4032,Z185,Z185⟩,(R u82 Z1115 82),(R u98 Z2157 98),Z3320⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1355,Z2363,Z3595⟩,⟨Z647,(R u34 (R Z1729 u2 2) 34),Z2692,Z3833⟩,⟨Z924,(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),(R Z3950 u43 43)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4053,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1190 32),(R u48 Z2236 48),Z3395⟩,⟨⟨(R Z509 u66 66),Z4160,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1452,(R u48 Z2446 48),Z3641⟩,⟨Z702,(R Z1795 u97 97),(R (R Z2752 u119 119) u125 125),Z3880⟩,⟨Z967,Z1985,Z2997,(R Z3970 u43 43)⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4095,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1235,Z2283,Z3491⟩,⟨Z547,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3735⟩,⟨(R u71 Z752 71),(R u98 Z1838 98),Z2788,Z3911⟩,⟨Z1032,Z2034,(R u127 (R u123 Z3062 123) 127),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2117,Z3221⟩,⟨⟨(R u71 Z387 71),(R Z4122 u43 43),(R u71 Z387 71),(R u71 Z387 71)⟩,(R Z1311 u28 28),(R u48 Z2332 48),Z3560⟩,⟨Z621,Z1546,Z2655,Z3801⟩,⟨(R u82 Z901 82),Z1898,Z2901,Z3936⟩⟩,⟨⟨⟨Z194,Z4038,Z194,Z194⟩,Z1130,(R u98 Z2163 98),Z3325⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1367 u31 31) u59 59),Z2375,Z3614⟩,⟨Z652,(R u98 Z1739 98),Z2706,Z3854⟩,⟨Z936,(R u98 Z1942 98),(R u123 Z2953 123),Z3956⟩⟩,⟨⟨⟨Z283,Z4058,Z283,Z283⟩,(R u32 Z1197 32),Z2252,Z3427⟩,⟨⟨Z518,Z4164,Z518,Z518⟩,(R (R Z1469 u31 31) u61 61),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3651⟩,⟨Z717,(R u34 Z1801 34),Z2761,Z3884⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),Z3010,Z3975⟩⟩,⟨⟨⟨(R u71 Z341 71),Z4104,(R u71 Z341 71),(R u71 Z341 71)⟩,Z1248,(R Z2299 u61 61),Z3498⟩,⟨Z564,(R u32 Z1503 32),(R u98 (R u82 Z2587 82) 98),Z3756⟩,⟨Z808,Z1850,Z2795,Z3915⟩,⟨Z1043,Z2053,Z3085,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4006,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1053,Z2070,(R u123 Z3099 123)⟩,⟨⟨(R u71 Z346 71),Z4110,(R u71 Z346 71),(R u71 Z346 71)⟩,Z1267,Z2311,Z3525⟩,⟨Z607,(R u32 Z1513 32),(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨Z830,Z1862,Z2859,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4024,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u18 Z1088 18),(R u34 Z2128 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4129,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1325 82),(R u48 Z2342 48),Z3575⟩,⟨Z632,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2673,Z3816⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),(R Z2911 u128 128),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4044,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1156,Z2205,Z3335⟩,⟨⟨Z478,Z4153,Z478,Z478⟩,Z1428,(R u63 (R u48 Z2390 48) 63),Z3619⟩,⟨Z658,Z1765,(R (R Z2722 u55 55) u61 61),Z3864⟩,⟨Z948,Z1955,Z2969,Z3961⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4063,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1212,Z2265,Z3460⟩,⟨(R Z536 u43 43),Z1479,(R Z2537 u97 97),Z3690⟩,⟨Z722,(R u34 Z1814 34),Z2776,Z3897⟩,⟨(R u82 Z1007 82),(R u48 Z2020 48),(R u127 (R u123 Z3049 123) 127),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4010,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,Z2094,Z3196⟩,⟨⟨Z353,(R Z4114 u43 43),Z353,Z353⟩,Z1280,(R (R Z2325 u111 111) u125 125),Z3540⟩,⟨Z614,Z1525,(R u123 Z2629 123),Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,Z2878,Z3924⟩⟩,⟨⟨⟨Z172,Z4029,Z172,Z172⟩,(R u82 Z1107 82),(R u98 Z2148 98),Z3317⟩,⟨⟨(R u65 Z434 65),Z4141,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1334 82),Z2354,Z3589⟩,⟨Z643,(R u34 (R u1 Z1669 1) 34),Z2683,Z3828⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4048,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1182,(R Z2218 u111 111),Z3359⟩,⟨⟨Z495,Z4157,Z495,Z495⟩,(R Z1443 u96 96),(R u63 Z2402 63),Z3635⟩,⟨Z664,Z1789,(R (R Z2747 u119 119) u125 125),Z3874⟩,⟨Z961,(R (R Z1982 u7 7) u55 55),Z2981,Z3965⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4088,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1224,(R Z2275 u112 112),Z3467⟩,⟨Z544,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3704⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1829 98),Z2782,Z3906⟩,⟨Z1021,(R u48 Z2028 48),(R u127 (R u123 Z3056 123) 127),Z3984⟩⟩⟩,⟨⟨⟨⟨Z88,Z4014,Z88,Z88⟩,Z1072,(R Z2112 u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u71 Z380 71),(R Z4119 u43 43),(R u71 Z380 71),(R u71 Z380 71)⟩,Z1288,Z2329,Z3547⟩,⟨Z618,Z1535,Z2652,Z3794⟩,⟨(R u82 (R u65 Z866 65) 82),Z1892,(R (R Z2884 u55 55) u64 64),Z3932⟩⟩,⟨⟨⟨Z186,Z4033,Z186,Z186⟩,(R u82 Z1120 82),(R u98 Z2158 98),Z3321⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2364,Z3596⟩,⟨Z648,(R u98 Z1735 98),Z2695,Z3835⟩,⟨Z926,(R u98 Z1936 98),(R u123 Z2942 123),Z3951⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4054 u43 43),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1191 32),(R u48 Z2240 48),Z3417⟩,⟨⟨(R Z510 u66 66),Z4161,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1453,(R (R u48 Z2456 48) u64 64),Z3642⟩,⟨Z710,(R Z1796 u97 97),Z2753,Z3881⟩,⟨Z970,(R u71 Z1988 71),Z2998,Z3971⟩⟩,⟨⟨⟨(R u71 Z335 71),Z4097,(R u71 Z335 71),(R u71 Z335 71)⟩,Z1239,Z2285,Z3493⟩,⟨Z550,Z1500,(R u98 (R u82 Z2577 82) 98),Z3739⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1839 98),Z2789,Z3912⟩,⟨Z1037,Z2040,(R u127 (R u123 Z3063 123) 127),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),(R u34 Z2119 34),Z3222⟩,⟨⟨(R u71 Z388 71),(R Z4123 u43 43),(R u71 Z388 71),(R u71 Z388 71)⟩,(R u82 Z1316 82),(R u48 Z2333 48),Z3561⟩,⟨Z622,(R Z1552 u96 96),Z2656,Z3803⟩,⟨(R u82 Z902 82),(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128),Z3937⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4039 u43 43),(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1151 u31 31) u55 55),Z2166,Z3327⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u123 Z1371 123),(R Z2376 u112 112),Z3615⟩,⟨Z653,(R u98 Z1742 98),Z2707,Z3858⟩,⟨Z937,(R u98 Z1943 98),(R Z2963 u125 125),Z3957⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,(R u32 Z1199 32),Z2253,Z3428⟩,⟨⟨Z520,Z4165,Z520,Z520⟩,(R (R Z1470 u31 31) u61 61),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3661⟩,⟨Z718,(R u34 Z1802 34),Z2762,Z3885⟩,⟨(R u18 Z986 18),Z2011,Z3013,Z3976⟩⟩,⟨⟨⟨(R u71 Z342 71),Z4106,(R u71 Z342 71),(R u71 Z342 71)⟩,Z1251,(R Z2300 u61 61),Z3500⟩,⟨Z565,(R u32 Z1504 32),Z2594,Z3758⟩,⟨Z814,Z1852,Z2800,Z3916⟩,⟨Z1044,Z2056,(R (R Z3092 u59 59) u64 64),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4007,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1057,Z2083,Z3177⟩,⟨⟨(R u71 Z347 71),Z4111,(R u71 Z347 71),(R u71 Z347 71)⟩,Z1268,Z2320,Z3536⟩,⟨Z610,(R u32 Z1514 32),(R (R Z2619 u55 55) u59 59),Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z2871,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4026,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u18 Z1089 18),(R u34 Z2131 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4130,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1328 82),(R u48 Z2343 48),Z3577⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),Z2678,Z3817⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z2912,Z3942⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4045,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u71 Z1158 71),(R u123 Z2210 123),Z3337⟩,⟨⟨(R Z483 u2 2),Z4154,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1436,(R u63 (R u48 Z2392 48) 63),Z3620⟩,⟨Z659,(R Z1768 u43 43),(R (R Z2724 u55 55) u61 61),Z3866⟩,⟨Z949,Z1958,Z2971,Z3962⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4064,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1214,Z2269,Z3462⟩,⟨Z539,Z1481,(R Z2538 u97 97),Z3692⟩,⟨Z723,(R u98 Z1826 98),Z2778,Z3900⟩,⟨(R u82 Z1009 82),Z2021,(R u127 (R u123 Z3050 123) 127),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4011,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,Z2102,Z3197⟩,⟨⟨(R Z376 u7 7),(R Z4116 u43 43),(R Z376 u7 7),(R Z376 u7 7)⟩,Z1283,(R (R Z2326 u111 111) u125 125),Z3542⟩,⟨Z615,Z1532,(R u123 Z2634 123),Z3787⟩,⟨(R u82 (R u65 Z859 65) 82),Z1880,(R (R Z2880 u55 55) u64 64),Z3928⟩⟩,⟨⟨⟨Z176,Z4030,Z176,Z176⟩,(R u82 Z1109 82),(R u98 Z2151 98),Z3318⟩,⟨⟨(R u65 Z437 65),Z4142,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1337,Z2361,Z3591⟩,⟨Z645,(R u34 Z1719 34),Z2690,Z3829⟩,⟨Z917,(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4049,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u32 Z1184 32),Z2223,Z3372⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,(R Z1445 u96 96),(R u48 Z2436 48),Z3637⟩,⟨Z671,Z1790,(R (R Z2748 u119 119) u125 125),Z3875⟩,⟨Z962,(R (R Z1983 u7 7) u55 55),Z2990,Z3967⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4091,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1227,Z2276,Z3488⟩,⟨Z545,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3706⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u98 Z1836 98),Z2783,(R Z3907 u43 43)⟩,⟨Z1023,(R u48 Z2029 48),(R u127 (R u123 Z3057 123) 127),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4015,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1074,(R Z2114 u97 97),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u71 Z382 71),(R Z4120 u43 43),(R u71 Z382 71),(R u71 Z382 71)⟩,(R u18 Z1293 18),(R u48 Z2330 48),Z3553⟩,⟨Z619,Z1536,Z2653,Z3799⟩,⟨(R u18 Z890 18),Z1893,(R Z2885 u64 64),Z3934⟩⟩,⟨⟨⟨Z187,Z4034,Z187,Z187⟩,Z1126,(R u98 Z2160 98),Z3323⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2365,Z3602⟩,⟨Z650,(R u98 Z1736 98),Z2697,Z3837⟩,⟨Z934,(R u98 Z1937 98),Z2948,Z3953⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4055,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1192,(R u48 Z2241 48),Z3422⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,Z1455,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3644⟩,⟨Z713,Z1799,Z2755,Z3882⟩,⟨(R u18 Z971 18),(R u71 Z1991 71),Z3003,Z3973⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4099,(R u71 Z336 71),(R u71 Z336 71)⟩,Z1241,Z2294,Z3495⟩,⟨Z551,(R u32 Z1501 32),(R u98 (R u82 Z2583 82) 98),Z3745⟩,⟨Z804,(R u98 Z1840 98),Z2793,Z3913⟩,⟨Z1038,Z2043,(R u123 Z3068 123),(R Z3995 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4020,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u18 Z1081 18),(R u34 Z2122 34),Z3223⟩,⟨⟨Z405,Z4125,Z405,Z405⟩,(R u82 Z1319 82),Z2338,Z3564⟩,⟨Z628,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2664,Z3806⟩,⟨(R u82 Z903 82),(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4040,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),Z2198,Z3328⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u123 Z1382 123),(R Z2377 u112 112),Z3616⟩,⟨Z654,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2710,Z3859⟩,⟨Z938,(R u98 Z1948 98),Z2965,Z3958⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,(R u32 Z1200 32),Z2257,Z3432⟩,⟨⟨Z524,Z4166,Z524,Z524⟩,(R (R Z1471 u31 31) u61 61),Z2488,Z3680⟩,⟨Z719,(R u34 Z1810 34),Z2763,Z3886⟩,⟨(R u82 Z998 82),(R u48 Z2013 48),Z3015,Z3977⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4107,(R u71 Z343 71),(R u71 Z343 71)⟩,Z1256,(R Z2302 u61 61),Z3506⟩,⟨(R (R Z590 u16 16) u28 28),Z1507,Z2597,Z3759⟩,⟨(R (R Z826 u96 96) u112 112),Z1854,Z2802,Z3917⟩,⟨Z1046,(R Z2059 u112 112),(R (R (R Z3093 u28 28) u59 59) u64 64),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,(R Z2086 u43 43),Z3194⟩,⟨⟨(R u71 Z348 71),Z4112,(R u71 Z348 71),(R u71 Z348 71)⟩,Z1273,(R (R Z2323 u111 111) u125 125),Z3538⟩,⟨Z612,(R u32 Z1515 32),(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z2872,Z3922⟩⟩,⟨⟨⟨Z141,Z4027,Z141,Z141⟩,(R u18 Z1094 18),(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨⟨(R u1 Z424 1),Z4131,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),(R u48 Z2344 48),Z3578⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),Z2679,Z3823⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),Z2920,Z3943⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4046,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u71 Z1167 71),Z2211,Z3339⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,Z1440,(R u63 Z2396 63),Z3632⟩,⟨Z660,Z1777,(R (R Z2726 u55 55) u61 61),Z3868⟩,⟨Z950,Z1959,Z2972,Z3963⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4079,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1215,(R Z2270 u112 112),Z3463⟩,⟨Z542,Z1490,(R Z2539 u97 97),Z3697⟩,⟨Z724,(R u98 Z1827 98),Z2779,Z3901⟩,⟨(R u82 Z1011 82),(R u48 Z2025 48),(R u127 (R u123 Z3051 123) 127),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1069,Z2103,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R Z4117 u43 43),(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,Z1285,(R Z2327 u125 125),Z3543⟩,⟨Z616,Z1533,(R Z2643 u119 119),Z3789⟩,⟨(R u82 (R u65 Z862 65) 82),Z1881,(R (R Z2881 u55 55) u64 64),(R Z3929 u43 43)⟩⟩,⟨⟨⟨Z184,Z4031,Z184,Z184⟩,(R u82 Z1113 82),(R u98 Z2154 98),Z3319⟩,⟨⟨(R u65 Z440 65),Z4143,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,Z2362,Z3593⟩,⟨Z646,(R u34 Z1723 34),Z2691,Z3830⟩,⟨Z922,(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4051,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1187 32),(R u48 Z2235 48),Z3392⟩,⟨⟨Z498,Z4159,Z498,Z498⟩,Z1447,(R u48 Z2437 48),Z3639⟩,⟨(R Z697 u16 16),(R Z1794 u97 97),(R (R Z2750 u119 119) u125 125),Z3879⟩,⟨Z966,(R (R Z1984 u7 7) u55 55),Z2992,Z3969⟩⟩,⟨⟨⟨(R u71 Z333 71),Z4093,(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1229 u96 96),Z2281,Z3489⟩,⟨Z546,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),Z3733⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R u98 Z1837 98),Z2787,Z3908⟩,⟨Z1027,(R u48 Z2031 48),(R u127 (R u123 Z3061 123) 127),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4016,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1075,(R Z2115 u97 97),Z3220⟩,⟨⟨(R u71 Z383 71),(R Z4121 u43 43),(R u71 Z383 71),(R u71 Z383 71)⟩,(R u18 Z1306 18),(R u48 Z2331 48),Z3559⟩,⟨Z620,Z1545,Z2654,Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),Z1894,Z2898,Z3935⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4036,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1129,(R u98 Z2161 98),Z3324⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2374,Z3613⟩,⟨Z651,(R u98 Z1737 98),Z2700,Z3849⟩,⟨Z935,(R u98 Z1938 98),(R u123 Z2952 123),Z3955⟩⟩,⟨⟨⟨Z275,Z4057,Z275,Z275⟩,(R u32 Z1196 32),(R u48 Z2242 48),Z3424⟩,⟨⟨Z515,Z4163,Z515,Z515⟩,Z1464,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3647⟩,⟨Z716,(R u34 Z1800 34),Z2757,Z3883⟩,⟨(R u18 Z974 18),(R u71 Z1997 71),Z3004,Z3974⟩⟩,⟨⟨⟨(R u71 Z340 71),(R Z4103 u43 43),(R u71 Z340 71),(R u71 Z340 71)⟩,Z1242,(R Z2297 u61 61),Z3496⟩,⟨Z556,(R u32 Z1502 32),(R u98 (R u82 Z2586 82) 98),Z3749⟩,⟨Z805,(R u98 Z1841 98),Z2794,Z3914⟩,⟨Z1039,Z2047,Z3071,(R Z3996 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4022,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,(R u82 Z1322 82),Z2339,Z3572⟩,⟨Z630,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2665,Z3810⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),(R (R Z2909 u119 119) u128 128),Z3939⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4042,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),(R u123 Z2199 123),Z3331⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,(R Z1388 u95 95),(R Z2381 u112 112),Z3617⟩,⟨Z656,Z1746,Z2719,Z3860⟩,⟨Z940,(R u98 Z1949 98),Z2966,Z3959⟩⟩,⟨⟨⟨Z293,Z4061,Z293,Z293⟩,(R u32 Z1202 32),Z2258,Z3445⟩,⟨⟨Z529,Z4167,Z529,Z529⟩,(R (R Z1473 u31 31) u61 61),Z2499,Z3684⟩,⟨Z720,(R u34 Z1811 34),Z2767,Z3895⟩,⟨(R u82 Z999 82),(R u48 Z2016 48),Z3016,Z3978⟩⟩,⟨⟨⟨(R u71 Z344 71),Z4108,(R u71 Z344 71),(R u71 Z344 71)⟩,Z1260,Z2307,Z3517⟩,⟨(R (R Z591 u16 16) u28 28),Z1510,Z2598,Z3760⟩,⟨(R (R Z827 u96 96) u112 112),Z1855,Z2804,Z3918⟩,⟨Z1048,(R Z2061 u112 112),(R (R (R Z3094 u28 28) u59 59) u64 64),Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
