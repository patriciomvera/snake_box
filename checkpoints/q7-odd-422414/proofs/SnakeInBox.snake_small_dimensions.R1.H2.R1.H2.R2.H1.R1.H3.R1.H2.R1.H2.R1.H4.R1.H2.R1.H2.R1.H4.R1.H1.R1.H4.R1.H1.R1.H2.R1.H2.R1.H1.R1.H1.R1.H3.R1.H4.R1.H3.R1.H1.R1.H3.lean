import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2564823 : Store4 := (node (node (node (node (node (lf 155659) (lf 133053390684339) (lf 6376054863) (lf 9664225296)) (node (lf 47832447000599) (lf 12685107373) (lf 202317388120144) (lf 119858445107246)) (node (lf 4362330141) (lf 1679437) (lf 3547567) (lf 133056611369066)) (node (lf 102816082665643) (lf 16443416787) (lf 3539287) (lf 102816082665643))) (node (node (lf 92919001391241) (lf 31339772796967) (lf 893029) (lf 113259898847256)) (node (lf 3825410071) (lf 1876169) (lf 134706483716275) (lf 12482797626)) (node (lf 319523) (lf 44535523139599) (lf 3211559) (lf 319523)) (node (lf 11611234445) (lf 118761685827734) (lf 3342691) (lf 11611234445))) (node (node (lf 43433863667727) (lf 4362543159) (lf 1908841) (lf 119857237147676)) (node (lf 50031738707987) (lf 127008023060679) (lf 25233883192) (lf 15704342592)) (node (lf 56628540203047) (lf 5436465225) (lf 3473719) (lf 56628540203047)) (node (lf 792729753094504590) (lf 104576584825608357357961242) (lf 3539313) (lf 792729753094504590))) (node (node (lf 97316510998665) (lf 11585104749883086422042) (lf 130307900137643) (lf 128653464518686)) (node (lf 990878240020267148) (lf 15638012041) (lf 16443482301) (lf 14362124374)) (node (lf 11879653543) (lf 63227757748243) (lf 3293509) (lf 11879653543)) (node (lf 97318457376912) (lf 12839352759550854397980) (lf 3219847) (lf 97318457376912)))) (node (node (node (lf 1237129) (lf 7852171315) (lf 1859683) (lf 15369109520)) (node (lf 10671562903) (lf 35738222010417) (lf 1990771) (lf 128654538260526)) (node (lf 4362330129) (lf 7315529805) (lf 3473695) (lf 4362330129)) (node (lf 102266259734699) (lf 14564368533) (lf 3244381) (lf 102266259734699))) (node (node (lf 5033287691) (lf 1396146674501828630) (lf 1941733) (lf 15369175064)) (node (lf 972878684850667668) (lf 125358554317000) (lf 134156727894194) (lf 12483076154)) (node (lf 10773348927599370633250) (lf 12322848423588720590862) (lf 3359023) (lf 10773348927599370633250)) (node (lf 15906250925) (lf 119311374647496) (lf 3506535) (lf 15906250925))) (node (node (lf 13892722831) (lf 4362543129) (lf 7047274537) (lf 10603487262)) (node (lf 120409073885339) (lf 14430101703) (lf 8255332443) (lf 14630469699)) (node (lf 11745435815) (lf 663629) (lf 3506491) (lf 11745435815)) (node (lf 96218677297294) (lf 121510733439131) (lf 3178869) (lf 96218677297294))) (node (node (lf 7674638247921714299016) (lf 103366643826842) (lf 129758144315562) (lf 524323)) (node (lf 990895282651824268) (lf 58829174317131) (lf 3162371) (lf 133055269191766)) (node (lf 11879653513) (lf 133605361361107) (lf 3293515) (lf 11879653513)) (node (lf 63225610018867) (lf 121510733389981) (lf 3408255) (lf 63225610018867)))) (node (node (node (lf 1368207) (lf 12685058227) (lf 106994141370980030466244642) (lf 85772107743256)) (node (lf 14429659287) (lf 1441187618913452080) (lf 64329148555347) (lf 12214362166)) (node (lf 237593) (lf 15906480331) (lf 3244321) (lf 237593)) (node (lf 3288703019) (lf 47834326425623) (lf 3440993) (lf 3288703019))) (node (node (lf 112710479126669) (lf 828762948696850582) (lf 1612345848116297766) (lf 86871887822876)) (node (lf 1269787) (lf 56630687899719) (lf 7852679253) (lf 133053390143546)) (node (lf 1482925) (lf 114363102478534) (lf 3506479) (lf 1482925)) (node (lf 25841409253391) (lf 67626206978131) (lf 3178861) (lf 25841409253391))) (node (node (lf 11745353871) (lf 101717040857256) (lf 128108407095464) (lf 10603724830)) (node (lf 119859250970779) (lf 5436416071) (lf 8255135803) (lf 15704342595)) (node (lf 15503532199) (lf 114912858284177) (lf 3375425) (lf 15503532199)) (node (lf 35737416622097) (lf 120960977617050) (lf 3252619) (lf 35737416622097))) (node (node (lf 1812127763) (lf 1548349) (lf 7315742765) (lf 15435874339)) (node (lf 10551960965571011592206) (lf 99740291233316286277107722) (lf 3227907) (lf 128657491050586)) (node (lf 1400875) (lf 133055538430163) (lf 3457359) (lf 1400875)) (node (lf 92487031301390908245950482) (lf 995415378645057692) (lf 3539327) (lf 92487031301390908245950482)))) (node (node (node (lf 1630375) (lf 12416622741) (lf 133056612303075) (lf 100065759117336)) (node (lf 118209782210711) (lf 811075) (lf 13651140117479000129586) (lf 15369420854)) (node (lf 204817) (lf 14027432077) (lf 3260709) (lf 204817)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 3539297) (lf 7315267629))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 127558852821190) (lf 10469507100)) (node (lf 50029859659795) (lf 12027736550504451858498) (lf 16443662517) (lf 14630469696)) (node (lf 1368103) (lf 113813011087502) (lf 3309875) (lf 1368103)) (node (lf 1360112928808026126) (lf 67626072694859) (lf 3441009) (lf 1360112928808026126))) (node (node (lf 927837191354318991) (lf 67624059232307) (lf 13355992207901063921706) (lf 119857371365406)) (node (lf 6241624093) (lf 14564270279) (lf 1941725) (lf 126457662455886)) (node (lf 15503646887) (lf 50033618231379) (lf 3178821) (lf 15503646887)) (node (lf 97318524526737) (lf 6241869909) (lf 3473785) (lf 97318524526737))) (node (node (lf 5570256915) (lf 11658617006051033448476) (lf 130307900154029) (lf 11677466670)) (node (lf 10671571094) (lf 129207314800843) (lf 3350935) (lf 15705350250)) (node (lf 58827831894059) (lf 7852433491) (lf 3359063) (lf 58827831894059)) (node (lf 133603213615283) (lf 778271) (lf 95667175669776) (lf 133603213615283))))) (node (node (node (node (lf 548875) (lf 1482805) (lf 6376054815) (lf 113259361976336)) (node (lf 47830836371475) (lf 12685107357) (lf 202317388120112) (lf 11677769774)) (node (lf 253981) (lf 6241755211) (lf 3383707) (lf 253981)) (node (lf 129204361732267) (lf 14295916693) (lf 3391835) (lf 129204361732267))) (node (node (lf 110511187435657) (lf 31339772796951) (lf 958565) (lf 117657945423896)) (node (lf 119309428007061) (lf 1745101) (lf 134706483585203) (lf 113262180548666)) (node (lf 352291) (lf 43435743043599) (lf 3309863) (lf 352291)) (node (lf 15906218155) (lf 118211594469526) (lf 3359079) (lf 15906218155))) (node (node (lf 9961593097067841052682) (lf 3825655849) (lf 860263) (lf 15369207836)) (node (lf 50031738707979) (lf 14430052551) (lf 25233784888) (lf 16241279040)) (node (lf 10847144907794660253730) (lf 5436465225) (lf 3506487) (lf 10847144907794660253730)) (node (lf 96768768688294) (lf 104576584825608357357895706) (lf 3391859) (lf 96768768688294))) (node (node (lf 114910844559501) (lf 103916399583387) (lf 129207851638955) (lf 133051511095326)) (node (lf 990895282651873428) (lf 8560262142083443769480) (lf 134156258083004) (lf 15369683030)) (node (lf 12416524455) (lf 102158438020455122562727954) (lf 3162439) (lf 12416524455)) (node (lf 97318323159184) (lf 14832853205) (lf 3416479) (lf 97318323159184)))) (node (node (node (lf 1368201) (lf 7852204085) (lf 63229100089443) (lf 126453501706256)) (node (lf 100615985504407) (lf 4362575929) (lf 67627817787491) (lf 133052584837166)) (node (lf 253969) (lf 7315628109) (lf 3490079) (lf 253969)) (node (lf 128654538801323) (lf 16443482325) (lf 3342685) (lf 128654538801323))) (node (node (lf 2885902347) (lf 1396146674501730326) (lf 2007269) (lf 126454038577176)) (node (lf 7969822186296669536392) (lf 1630279) (lf 134156727763122) (lf 15369453626)) (node (lf 1417385) (lf 12322848423038629232654) (lf 3408175) (lf 1417385)) (node (lf 15906218125) (lf 119311240331416) (lf 3539303) (lf 15906218125))) (node (node (lf 96217938927759) (lf 3825541145) (lf 860233) (lf 95668115193886)) (node (lf 120409073901723) (lf 15503843527) (lf 8255332411) (lf 827459)) (node (lf 127005338443943) (lf 663625) (lf 3522875) (lf 127005338443943)) (node (lf 1450033) (lf 121510733373595) (lf 3277173) (lf 1450033))) (node (node (lf 936845489248256140) (lf 103366643761306) (lf 129207784521898) (lf 548899)) (node (lf 1302559) (lf 58829979639883) (lf 3187075) (lf 14630559834)) (node (lf 15637815465) (lf 133605361377491) (lf 3359055) (lf 15637815465)) (node (lf 32439284424723) (lf 14832853149) (lf 3441023) (lf 32439284424723)))) (node (node (node (lf 1630351) (lf 12148170901) (lf 133606435250403) (lf 86871619387416)) (node (lf 118209782161559) (lf 581699) (lf 64329148555315) (lf 113261912113206)) (node (lf 4362313745) (lf 13758980237) (lf 3178789) (lf 4362313745)) (node (lf 4094009387) (lf 1540282755446358086) (lf 3473761) (lf 4094009387))) (node (node (lf 112161730035853) (lf 101167352135846) (lf 1612345848116068390) (lf 95667980976156)) (node (lf 50029859676187) (lf 56630687948871) (lf 7852679221) (lf 548928)) (node (lf 1876141) (lf 936862535504150670) (lf 3522863) (lf 1876141)) (node (lf 1360113478899417126) (lf 51133398278171) (lf 3244397) (lf 1360113478899417126))) (node (node (lf 13892837519) (lf 101716906541208) (lf 1925227) (lf 10603749406)) (node (lf 1286173) (lf 7047028807) (lf 2007277) (lf 117661569302606)) (node (lf 12282355879) (lf 114912791199944) (lf 3440961) (lf 12282355879)) (node (lf 4362477615) (lf 120960977551514) (lf 3375481) (lf 4362477615))) (node (node (lf 3422740499) (lf 35738222026805) (lf 13429720636300764741676) (lf 15704342563)) (node (lf 87421577519247) (lf 120410416455883) (lf 3285391) (lf 133055537627226)) (node (lf 32438747504683) (lf 133055538446547) (lf 3490127) (lf 32438747504683)) (node (lf 92487031319405306755432466) (lf 778331) (lf 83572547584016) (lf 92487031319405306755432466)))) (node (node (node (lf 891803995751956616) (lf 16443187381) (lf 1876069) (lf 102264782405656)) (node (lf 14429905047) (lf 11953940565911115726914) (lf 13651140117478999998514) (lf 126456051843126)) (node (lf 532505) (lf 15906611405) (lf 3309861) (lf 532505)) (node (lf 7315365933) (lf 119311441748167) (lf 3162467) (lf 7315365933))) (node (node (lf 25840603750411) (lf 1515577) (lf 127558852821158) (lf 10469531676)) (node (lf 32437673615371) (lf 118211393167559) (lf 1103514964915290292) (lf 827456)) (node (lf 30239724216359) (lf 1712209) (lf 3359031) (lf 30239724216359)) (node (lf 97318524510375) (lf 67626072694811) (lf 3457393) (lf 97318524510375))) (node (node (lf 1187857) (lf 11585104750433446281258) (lf 13355992207901063725098) (lf 10604027934)) (node (lf 103914386186389) (lf 14564335817) (lf 1941693) (lf 128656685744206)) (node (lf 3288670247) (lf 63227757764691) (lf 3195205) (lf 3288670247)) (node (lf 97318524493969) (lf 6241869901) (lf 3506553) (lf 97318524493969))) (node (node (lf 99516339658901) (lf 103916399665309) (lf 1067481769849749676) (lf 11677491246)) (node (lf 10671571086) (lf 119860593524939) (lf 3449251) (lf 16241279077)) (node (lf 58827026554891) (lf 7852499029) (lf 3424599) (lf 58827026554891)) (node (lf 133603213631667) (lf 6376087639) (lf 100065222246416) (lf 133603213631667))))) (node (node (node (node (lf 1161964990027153418) (lf 3825639475) (lf 761937) (lf 117657408552976)) (node (lf 47832446984211) (lf 12685058205) (lf 202317387923504) (lf 15369355310)) (node (lf 4362330137) (lf 7315497035) (lf 3211535) (lf 4362330137)) (node (lf 129205167038635) (lf 14832836821) (lf 3473755) (lf 129205167038635))) (node (node (lf 1812062219) (lf 30239992635415) (lf 1876195) (lf 119856968712216)) (node (lf 828746454143238280) (lf 1876173) (lf 133605898215603) (lf 117660227125306)) (node (lf 417827) (lf 12322848423588720623686) (lf 3162411) (lf 417827)) (node (lf 12685025453) (lf 119311441764505) (lf 3424615) (lf 12685025453))) (node (node (lf 10671497359) (lf 3825655833) (lf 7047274569) (lf 126454307012636)) (node (lf 102815008792731) (lf 15503794375) (lf 206715971502136) (lf 13825065027)) (node (lf 10847144912192706764834) (lf 663631) (lf 3522871) (lf 10847144912192706764834)) (node (lf 96768768688270) (lf 104576584825607806998102042) (lf 3424627) (lf 96768768688270))) (node (node (lf 792713258540826760) (lf 102816351084699) (lf 129758144512202) (lf 11677319203)) (node (lf 990895282651873420) (lf 1663051) (lf 1007711) (lf 126458199326806)) (node (lf 15637749927) (lf 120410953392339) (lf 3211591) (lf 15637749927)) (node (lf 1466419) (lf 121510733455517) (lf 3359103) (lf 1466419)))) (node (node (node (lf 1630345) (lf 7852236853) (lf 106993846205060452603936802) (lf 128652524994576)) (node (lf 118208171548823) (lf 4362575921) (lf 67627817787475) (lf 102266795671606)) (node (lf 532511) (lf 14027432139) (lf 3522847) (lf 532511)) (node (lf 128655344107691) (lf 9003002018649834406036) (lf 3318163) (lf 128655344107691))) (node (node (lf 5033385995) (lf 1396146124410372118) (lf 1892455) (lf 128653061865496)) (node (lf 972878684850667656) (lf 47834058006599) (lf 133605831098546) (lf 126456320278586)) (node (lf 1482921) (lf 114912858300615) (lf 3440943) (lf 1482921)) (node (lf 1433647) (lf 1794139) (lf 3391851) (lf 1433647))) (node (node (lf 113810124972175) (lf 101717107974297) (lf 860201) (lf 100066161770526)) (node (lf 102265185861787) (lf 15503909063) (lf 8255266907) (lf 1876035)) (node (lf 12282306727) (lf 663569) (lf 3277117) (lf 12282306727)) (node (lf 3288719405) (lf 120410684874907) (lf 3309941) (lf 3288719405))) (node (node (lf 936845489248256136) (lf 846779546229620890) (lf 1941613) (lf 14362001443)) (node (lf 2080595991) (lf 50033081278475) (lf 3195139) (lf 15369715802)) (node (lf 15637881001) (lf 119861130461395) (lf 3408207) (lf 15637881001)) (node (lf 63225878470707) (lf 14832803997) (lf 3473791) (lf 63225878470707)))) (node (node (node (lf 1368215) (lf 16443154611) (lf 128658297356515) (lf 10200834072)) (node (lf 12282224791) (lf 614467) (lf 64329148424243) (lf 117659958689846)) (node (lf 237585) (lf 14832771277) (lf 3195173) (lf 237585)) (node (lf 7315234859) (lf 1540282755446358038) (lf 3490145) (lf 7315234859))) (node (node (lf 1171471) (lf 101167352135830) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 50031738724379) (lf 12027664488512367419458) (lf 13724904574675183108148) (lf 13825065024)) (node (lf 1876149) (lf 114363102478478) (lf 3162419) (lf 1876149)) (node (lf 1360113478899417102) (lf 67626206978123) (lf 3285391) (lf 1360113478899417102))) (node (node (lf 13892968591) (lf 1531963) (lf 59930564976683) (lf 113260301500446)) (node (lf 4093878299) (lf 7047094345) (lf 2007261) (lf 119860592590926)) (node (lf 127005875364007) (lf 114912656949392) (lf 3522881) (lf 127005875364007)) (node (lf 3288719377) (lf 120410617757850) (lf 3424633) (lf 3288719377))) (node (node (lf 5570224147) (lf 35738222026797) (lf 15906726093) (lf 100067235512366)) (node (lf 87421510402190) (lf 129206509478091) (lf 3293443) (lf 15436914790)) (node (lf 58827026571307) (lf 1744981) (lf 3539279) (lf 58827026571307)) (node (lf 102816619602099) (lf 778327) (lf 85771570872336) (lf 102816619602099)))) (node (node (node (lf 10268844169) (lf 9002857885867424759956) (lf 827491) (lf 10201071640)) (node (lf 963870386419859607) (lf 1679561) (lf 13651140116928103333938) (lf 128655075131446)) (node (lf 532497) (lf 8707854109071898132620) (lf 3326245) (lf 532497)) (node (lf 11879686315) (lf 118761685926086) (lf 3195235) (lf 11879686315))) (node (node (lf 43432789794827) (lf 35737953558581) (lf 127558852591782) (lf 113260167282716)) (node (lf 50029859659787) (lf 127007486189767) (lf 25233883240) (lf 1876032)) (node (lf 56628003282983) (lf 5436465229) (lf 3408183) (lf 56628003282983)) (node (lf 97318524510351) (lf 67626072629275) (lf 3482023) (lf 97318524510351))) (node (node (lf 5435957263) (lf 11585104750433446281242) (lf 13355992207350703931434) (lf 15369224222)) (node (lf 121506572230797) (lf 15638077641) (lf 1810621) (lf 133054732320846)) (node (lf 3825541159) (lf 63228026216531) (lf 3227973) (lf 3825541159)) (node (lf 97318457409704) (lf 6241869853) (lf 3539321) (lf 97318457409704))) (node (node (lf 117108525703317) (lf 12685107381) (lf 7315726417) (lf 113261375242286)) (node (lf 10671538318) (lf 128656686547147) (lf 3482023) (lf 16242221170)) (node (lf 90067113590792198824411146) (lf 14564368595) (lf 3473751) (lf 90067113590792198824411146)) (node (lf 102266796671155) (lf 6376087631) (lf 102264245534736) (lf 102266796671155))))) (node (node (node (node (lf 1171593) (lf 4094074931) (lf 193520355475536) (lf 119856431841296)) (node (lf 47832447049751) (lf 12684992669) (lf 202317119488048) (lf 126455514972206)) (node (lf 253977) (lf 6241787981) (lf 3440927) (lf 253977)) (node (lf 129205167055019) (lf 16443449557) (lf 3490139) (lf 129205167055019))) (node (node (lf 2885804043) (lf 1396146674501828646) (lf 1908965) (lf 10201374744)) (node (lf 972861642219094152) (lf 1876181) (lf 134156727894226) (lf 119859250413626)) (node (lf 811043) (lf 12322848423588720623630) (lf 3309867) (lf 811043)) (node (lf 11879686285) (lf 119311441666201) (lf 3457383) (lf 11879686285))) (node (node (lf 11745239183) (lf 4362543157) (lf 7047274537) (lf 128653330300956)) (node (lf 120407194837147) (lf 127008023109831) (lf 8255332459) (lf 14362001475)) (node (lf 100617059377319) (lf 5436465169) (lf 3391803) (lf 100617059377319)) (node (lf 96768768655502) (lf 121510733439179) (lf 3473779) (lf 96768768655502))) (node (node (lf 936828446616682632) (lf 103366643826858) (lf 129758144512170) (lf 12482723875)) (node (lf 8117414155484147122316) (lf 50033081294923) (lf 25636585566) (lf 128657222615126)) (node (lf 12416589993) (lf 133605092925651) (lf 3244363) (lf 12416589993)) (node (lf 32439284441139) (lf 14832853197) (lf 3383707) (lf 32439284441139)))) (node (node (node (lf 1237135) (lf 12416622771) (lf 106994141352965631956762658) (lf 133050571571216)) (node (lf 12282175639) (lf 4362543153) (lf 67627817787443) (lf 12214337590)) (node (lf 4362313753) (lf 14832738507) (lf 3178785) (lf 4362313753)) (node (lf 1417261) (lf 1761367) (lf 3375457) (lf 1417261))) (node (node (lf 95118293082253) (lf 101717107859607) (lf 1612345848116297798) (lf 133051108442136)) (node (lf 972878684850651272) (lf 56630151028807) (lf 2007157) (lf 128655343566906)) (node (lf 1876137) (lf 113813078204559) (lf 3457327) (lf 1876137)) (node (lf 26941189316623) (lf 51133398278219) (lf 3457387) (lf 26941189316623))) (node (node (lf 113811198713999) (lf 101717107875993) (lf 128108608430249) (lf 102265185058846)) (node (lf 119857371906203) (lf 1646665) (lf 8255266875) (lf 15435874371)) (node (lf 127005875314855) (lf 114912858316945) (lf 3350935) (lf 127005875314855)) (node (lf 3288719401) (lf 120960977617098) (lf 3342709) (lf 3288719401))) (node (node (lf 936845489248239752) (lf 102816283967642) (lf 7315742797) (lf 1876003)) (node (lf 2080563215) (lf 58829979607051) (lf 3219847) (lf 126458467762266)) (node (lf 15637749897) (lf 133055269994707) (lf 3440975) (lf 15637749897)) (node (lf 63225610002451) (lf 14832738461) (lf 3506559) (lf 63225610002451)))) (node (node (node (lf 1630359) (lf 12685090997) (lf 133056343867619) (lf 95667712540696)) (node (lf 14429708439) (lf 680003) (lf 13651140117479000129618) (lf 119858981978166)) (node (lf 532509) (lf 15906513101) (lf 3227941) (lf 532509)) (node (lf 4094042157) (lf 1540282755446259734) (lf 3514795) (lf 4094042157))) (node (node (lf 43432789811215) (lf 101167352037526) (lf 127008828350631) (lf 102265050841116)) (node (lf 32437673615379) (lf 12027736546106405347394) (lf 16443662549) (lf 14362001472)) (node (lf 125356406571176) (lf 114363102445710) (lf 3277107) (lf 125356406571176)) (node (lf 1360113478899384334) (lf 51133398212635) (lf 3375473) (lf 1360113478899384334))) (node (node (lf 113811198828687) (lf 33539064487963) (lf 13355992207901063921738) (lf 117658348077086)) (node (lf 6241361947) (lf 14027399367) (lf 2007229) (lf 15369617486)) (node (lf 15503581351) (lf 1728595) (lf 3547567) (lf 15503581351)) (node (lf 4362477585) (lf 1810525) (lf 3449251) (lf 4362477585))) (node (node (lf 3422773267) (lf 35738222026781) (lf 15906726061) (lf 102266258800686)) (node (lf 87421510402190) (lf 129207314784459) (lf 3326211) (lf 15704342629)) (node (lf 32438747488267) (lf 6241820755) (lf 3342675) (lf 32438747488267)) (node (lf 133602945179827) (lf 778319) (lf 86871082516496) (lf 133602945179827)))) (node (node (node (lf 11342651529) (lf 1499191) (lf 860261) (lf 10201096216)) (node (lf 1253401) (lf 1745097) (lf 134706483716307) (lf 12482773050)) (node (lf 10625612833327407104016) (lf 1695823) (lf 3162407) (lf 10625612833327407104016)) (node (lf 12684992683) (lf 118761685926038) (lf 3309923) (lf 12684992683))) (node (node (lf 43433863536651) (lf 3825655861) (lf 127008761233574) (lf 117658213859356)) (node (lf 50031738740763) (lf 13893181639) (lf 206715971502136) (lf 15435874368)) (node (lf 56628540153895) (lf 5436465229) (lf 3424567) (lf 56628540153895)) (node (lf 97318524477583) (lf 104576584825608357357961290) (lf 3506545) (lf 97318524477583))) (node (node (lf 114910844559503) (lf 11585104750433446215706) (lf 130307900334283) (lf 126454441230366)) (node (lf 121506572181645) (lf 15638143177) (lf 16443613405) (lf 119861129461846)) (node (lf 3825606697) (lf 50033618214931) (lf 3260741) (lf 3825606697)) (node (lf 97318457409680) (lf 6241755165) (lf 3187075) (lf 97318457409680))) (node (node (lf 1237015) (lf 103916399599773) (lf 7315726385) (lf 117659421818926)) (node (lf 87421510402190) (lf 128657491853515) (lf 3514795) (lf 128658296356966)) (node (lf 90068884532266470469812234) (lf 14832804051) (lf 3490135) (lf 90068884532266470469812234)) (node (lf 133053122248883) (lf 6376087583) (lf 9664200720) (lf 133053122248883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19e2381c36b0739 0x17fa382c1d503ae 0x1c1e38285f903a6 0x1204243819908e5) (w 0x1c2e1fb83248e13 0x1084384470d868a 0xb6c15447098902 0xce419b82f50e1f)) (q (w 0xce416b83348e23 0x1c5604883a08e27 0x1c5e17a82a90576 0x168a38cc707090d) (w 0x175c296471b8bce 0xcd238fc5a50e3b 0x14042aa4721869e 0x1c8e2eb85d48aab))) (q (q (w 0x1c962ea85d70b71 0xb6c1d54727890e 0x1194198849f073a 0x10e2394c4b709a6) (w 0x3c1d0472b8826 0xb7416f83370e5b 0x1cc604883a28e5f 0x1c5c399c3a70551)) (q (w 0x1cc424f846505ea 0x1c5e25b84d30856 0x174c294c5e70a51 0x185c22184bd036a) (w 0x124383811b0c56 0x10ac388803500aa 0x175c2c84735895e 0x75c24347378baa)))) (q (q (q (w 0x43432f85f70886 0x92426247398b72 0x131632f86130886 0x131239dc4430979) (w 0x1ce427d85d5021a 0x25c171833b06a2 0x12bc39a83a10012 0xbd4154872f0872)) (q (w 0x1c5c394842b096e 0x1316269846702e2 0xe741d1800f0e21 0x13c0e9864a8e23) (w 0x16e439c810d090e 0x110c39d85d509f6 0x1ca626884e68e2f 0x1cbe28185e509cd))) (q (q (w 0x1c4239ac5e70ba5 0x12dc21584c5093e 0x1c46391873a898b 0x179c2c747398e72) (w 0x1cfe38d85d28e7b 0x1d06221873b085e 0x13043a1c72f0ba5 0x1d1e27e85a68e8b)) (q (w 0x19fa262c2c90989 0x1a540fe8141030e 0x1d2e39486a48e93 0x10cc3a4c74903f6) (w 0x140c2f285a30886 0x10c23a6c73b0ba6 0x13bc2ce84110e92 0x17943a682b50aca))))) (q (q (q (q (w 0x1cec2e985030b46 0x1b1c33684890886 0x4419b42b58dc2 0xaf421f843905ba) (w 0x12bc15a86e509df 0xfcc23384b9063e 0xb3c26282f90dbe 0x134c23282f50552)) (q (w 0x1cea15ac42b096e 0xdb425642cf8e86 0x119417c84b7056a 0xdb215ac4d3098a) (w 0x1cd429d459d896e 0x1d2600783388cdb 0x99c3a5474d88c6 0xaac09c82390e9a))) (q (q (w 0x168c2f2842f0862 0x102439d85d30a06 0xbe41e7474b8886 0x1a940c382668e9b) (w 0x139c0a084d10cfe 0x140c2d185e50862 0x1d3e12084bf0ba6 0xfcc3a7874b0d29)) (q (w 0x1b94221874d0dbe 0x1024209849f0942 0x135425784c5056a 0x43433042b589ae) (w 0xce234ac099098b 0x4e421982ab0022 0x18b2372c4430472 0x1a54372474b8236)))) (q (q (q (w 0x8ec11a46e58b46 0x140c2e98695097e 0x114234ac4430dca 0x10e4198814f05ba) (w 0x1a5437f82c7087e 0x114234ac4af0856 0xcc416e86e582ca 0x1d3e163843f0872)) (q (w 0x12402a833b0e31 0x16e416483390662 0x90425f85d509f6 0x110c25786950d3a) (w 0x10ac373874f0dfe 0xcec38b4695856a 0xcc416d83ab011a 0x1a761ce83a30672))) (q (q (w 0xcd4306804d0989 0x16c4384833b069a 0x10bc208859b09d6 0x140c27d85a30b72) (w 0xc0439d85d30baa 0x1a7415582bb0552 0x122425786950946 0x1bdc3688673096e)) (q (w 0x1b9c3a786ff0886 0xf3a262c2b50856 0xc34387467386d6 0x3c34ec3370d2b) (w 0xb2437bc39d0746 0xad437384b70856 0x1ce437f4709898a 0x44306843f069a)))))) (q (q (q (q (q (w 0xc3419b804900a6 0x1c662f385b68e2f 0x110c27384870bca 0xb2438b82fe8e73) (w 0x12bc262870906d6 0x1832262c2b50dce 0xaa41a78709823a 0x1bdc19882db0e2f)) (q (w 0x105424f82c7073a 0x10ac15a86e7098a 0xd4415442b5896e 0x183437bc34f098b) (w 0x1d3e2158331023a 0x1c5e21582d70e2d 0x1d3c38b80130669 0xafc1544717896e))) (q (q (w 0x198400b80fc8e9f 0xcbe38b832f021a 0x1c223a8c0490e11 0xcdc18682a906a2) (w 0x1c5c197842b0ea2 0x474305432f896e 0x10241a787410e2f 0xaa417a8465066a)) (q (w 0xaac16582bf0026 0x134c25b84af0856 0x1436280850c8ea3 0xce419b82f50989) (w 0x17442d944c58092 0x16ce14d84730aba 0x6ca3a9c1870391 0x1c9c39d47558282)))) (q (q (q (w 0xf3c24f84648e4f 0x1d5e26a84d305f2 0xcdc029810d0bed 0x1d6638384870676) (w 0x61c23384a104cd 0x139c26885fd0eb2 0x1d5c30384d709a6 0x1d6e0fd82668eb3)) (q (w 0x13ec2f285b90eb1 0x12f42e985d50a06 0x47430583f50886 0xad43a884c5095e) (w 0xad621584b7065e 0x10fc0b284ef08a1 0x1d4415a84130872 0x139a15ac32f0856))) (q (q (w 0x61c327432f8bde 0xd4419b460b8c96 0x1d6604480fc8ea3 0x1c14328861d00aa) (w 0xd34243810b0232 0x16e415f84c50bfe 0x110c39d85d509f6 0xbd415484af0d7e)) (q (w 0x12dc36084d308ca 0xaa427782b50856 0x1b04269846505ea 0x131621584b7056a) (w 0x118c13387290d3d 0x13bc37b833089df 0x194402b81c689df 0x121c08581cb0e0a))))) (q (q (q (q (w 0x4e427785ff069a 0x168c2f285b90862 0x1754155850309f6 0x10ac39d87410ba6) (w 0x110c20483f3095e 0x131420984a10d7e 0xad436087570d72 0x1a9a15ac4b709ae)) (q (w 0x1b7a250c4cd099e 0xce2262c3f307ea 0x5b411944ef8d3a 0x196234ec14f087a) (w 0x6d2382c3f307f2 0x55c21e472982f2 0x144c2ef85348eaf 0x3fa29ac12903e2))) (q (q (w 0x904113475d8132 0xb5c16d83a08ebf 0x120438c85a28ec3 0x1d9610781fc8ec7) (w 0x10ea3b3c37d0d29 0xa0c34f476982aa 0x1db614182688ed7 0x16523b7c24f0149)) (q (w 0x16f42b847718b2e 0x15ce2cb85728ae3 0x13ec29f47738a62 0x152627f85488eeb) (w 0x161a3bbc5e30a8d 0x17ac27345498a92 0xf9c17983d28ef3 0x1cce1d287328ef7)))) (q (q (q (w 0x8aa3bec4fd0a5d 0xfd435b477f8476 0x1e0e27f85428f03 0x141c2bdc5d70af5) (w 0x1e1e2f385788f0b 0x14042e047898ba6 0x16f42f645c1890e 0x14be273852f0f17)) (q (w 0x1404299478d836e 0x1e462bd856e8f1f 0xaa23c9c1550471 0x1e1c2c7479587ce) (w 0x13fe27f850a8f2f 0x14da285c0570389 0x13ce28c81f309e6 0xa6a29bc6e3026d))) (q (q (w 0x13e428e47998ab2 0x10ac25444f98252 0x70a3cdc4250a3b 0x61c234479d830e) (w 0x1e8602b80fe8f3f 0x119a29ec7770a79 0x179c2b547a38826 0x160e2f185828f4b)) (q (w 0x13ee27d85a50865 0x14fa3d3c7470af9 0x1344378453f8e3a 0x15ba250c4a10d5e) (w 0x1e44194471d8bae 0x1eae0aa843c8f53 0x1b0a3d6c1550391 0x10ca3d7c6b906ba))))))) (q (q (q (q (q (q (w 0x1ea41cb47b18886 0x195a3d4c6b70d6a 0x19823d9c3f507f2 0x19723dac6630816) (w 0x10ac25347b787f2 0x165c2f747b9884a 0x1eee27e85ba8bdf 0x1ef624087250985)) (q (w 0x17123dfc2cb066d 0xb2419b45c58bae 0x1f0e04680f88f83 0x1f16095813104a1) (w 0xf441ea830f05f9 0x1a5c0a086ee8f8f 0x1f2e0f282668f93 0x5b417147cd82e2))) (q (q (w 0x83c10b826885c7 0x14fe29f81b88f9f 0x144c3e8c5df09d1 0x5ec3e9c129000a) (w 0x12c4260417b82ea 0x193c02685fc8fab 0x178c2e147d78d46 0x1f660bc81b88b87)) (q (w 0x13a627584e90009 0x794281853b0451 0x5c19b44eb8ba6 0x14ee33684c28a07) (w 0x6740c6466d8456 0x151c2f1852a8fb7 0x19d412086788a57 0x1f761fb86dc8a8f)))) (q (q (q (w 0xf42349c3f70d25 0xfdc36a47df8196 0x7b413047e187e6 0x14042a547e389ca) (w 0x152e12284c08a03 0x105a3f2c1410869 0x14c07e4417884a 0x13f627e85408fcf)) (q (w 0x1b4a3f4c2f90671 0x131417c87eb87ea 0x75424347ed87ee 0x1c642b547ef869a) (w 0xfe432a4719890e 0x1c1417c87f187ee 0x1fd61a684868fe7 0x19423fbc3f90c25))) (q (q (w 0xfe432647f98482 0x1ff60f6849c8ff7 0xf3c3cac3e30f29 0x1fae1fb87ea8fff) (w 0x1982400c3f90c95 0x16f42d7480387f2 0x67c0d281c48b5f 0x201e0b081c4900b)) (q (w 0x97227ec4fd0b4d 0x5e422d480983da 0x16b62f185ac9017 0x1f822f1c50104b5) (w 0x110426147e180a6 0x203e3c385b6901b 0x1692408c01501fd 0xb1c19c48138bae))))) (q (q (q (q (w 0x5400c83a2902b 0xe7c1c282a8902f 0x1ad240cc3150ec2 0x1cd42b5481b80a6) (w 0x207609881e28e6b 0xe8a3b3c7670741 0x4ac129481f8592 0x194440d80fc9043)) (q (w 0x77a411c3f707f2 0x19420efc1e10256 0x78641183f9012e 0x208e35f840b0d81) (w 0x116a29ec53d0451 0x7843c048258b5e 0x1e0602b833883c3 0x14f2299c5c10a65))) (q (q (w 0x121a29ec7e303da 0x1f442ac45c18b72 0x1f4a2acc29b000a 0x12a20f3c1e703d6) (w 0x7ec11c47d18812 0x14ae29587e2904f 0x10523f1c1fb04dd 0xfdc36d4415884a)) (q (w 0x20ae2cb85be9053 0x20b61f382f707a5 0x129a38ac7330e29 0x20be1b483d10716) (w 0x4a2418c2f90661 0x7ec25644f389e6 0x20d62c185e89067 0x156241bc4e7077e)))) (q (q (q (w 0x10f241cc2e705da 0xf3a41dc2dd05ae 0x128c25d483d85fa 0x12bc25e483f842a) (w 0x210621c84a70882 0x210e1af83590ab1 0x722422c2c70745 0x11d42324807900e)) (q (w 0x21260268336908f 0x3f23a1c7430985 0x20ac2ca484b809a 0x19e408e85f89057) (w 0x212e044884a909b 0x3ea427c1fb0951 0x1e0c2bf4851818e 0x214e1a284808f07))) (q (q (w 0x129a42ac443085d 0x21662098857896e 0x216e2cf8411085d 0x15fa22fc45f10ad) (w 0xe5c2f7c4e70bde 0x17a62f484e690bb 0x217e1ee82830c65 0x21860a6824f046d)) (q (w 0x2a605080a90c2d 0x10bc273878b0b4d 0x1cfc26145a78886 0x1e2e3438443085e) (w 0x110c3b1c763085d 0x110c1a287bc90c7 0x179439e84068f7b 0x110c1a287628e7b)))))) (q (q (q (q (q (w 0x15fe2cb857e8ec7 0x219623682b30ec5 0x17c242ec08710b9 0x139c13088678a02) (w 0x1cec392848090d3 0x1512435c6870886 0x8a42f885458aae 0x204122855789ce)) (q (w 0xe7400b839e90db 0xcd4009833090df 0x207c164874890e3 0x19d404d83a28e93) (w 0x1ef43b182450556 0x1d241d2867d0c2e 0xaac431476390de 0xcec1aa80490672))) (q (q (w 0x1a1c151846d10e2 0xd54432867c86ab 0x10243b1867f0d0e 0x11b434384b7094e) (w 0xd14435435588be 0x1204415840688bf 0x1ef613281888ec7 0xd52415c5450459)) (q (w 0xd14242435590b2 0x219600a823490c7 0x2fc434486b8466 0x21d623a82a890e7) (w 0xe4a1aac68506aa 0xd141598481101e 0x8ec03f80a8901f 0x17642be84c3072a)))) (q (q (q (w 0x2a624085bb0b7a 0x203c33e88710676 0xd9c1c1837d0cfe 0x1a1422184750552) (w 0x1a1c1aa835708da 0x82c25a487787e6 0xaac20887410f16 0x163419b859f0b9a)) (q (w 0xa6c2fc85610092 0xcec1a5834d0692 0x1a1c34186650cf6 0x110c407867d0152) (w 0xd5c23684530912 0xdf41c1837507e6 0xc4415483670cfe 0x21dc34383550d0a))) (q (q (w 0x1a041b488748153 0x2a634283550152 0x8da3a0c0cb0c95 0x53c21d478b82ce) (w 0x11ac3de83d290ef 0xaa4188831b08f2 0xa6a23cc41306d2 0x1a1443a455d8aba)) (q (w 0x21e600c843a8f7b 0xb2c21c487b8872 0x21f243fc45110fb 0xb2c21f487d8826) (w 0x21fc43e81651103 0x21fe220887a90fb 0xe4a43ec41310f9 0x16ec15585bd0afa))))) (q (q (q (q (w 0x11440b28481087e 0x19f41a2887b0882 0x1ef41b3867f10fa 0xd541ab846d0d0a) (w 0x16ee1f980a90826 0x16f621c86e5087d 0x12bc372c87f0979 0x174c20984790952)) (q (w 0xfd41c985790bce 0x16ec340836b0cfe 0x16f4155835506ae 0x2a634280a90826) (w 0x9821aac2f70ffd 0x163442d4479817e 0x1442184f5088a 0x1c341c982ed06be))) (q (q (w 0x179c2d4856b0af2 0x101c2ca858f0b2e 0x11161a282b307ea 0x15e61cb8797080d) (w 0x129a2b0c5610535 0x10bc2cac4af0812 0x175c2e985a50e76 0x110c2f285eb0bce)) (q (w 0xaa417a87488b77 0xed438645e58d0a 0x163c2b785eb880e 0x168c2d285e70bae) (w 0x17022d1c34507e6 0x175423985d70332 0x177c25e845f0b62 0x1044253859b095e)))) (q (q (q (w 0x1a0c332867b0812 0x1a1c22184530912 0x168c273445f868a 0x1a1c22185bb085e) (w 0xaac398447387e6 0x21bc1d5845f08e6 0xaa418085e50cfa 0xd3c42645b18d0a)) (q (w 0x11ca2ddc2f510e2 0x16ec33e82b308be 0x19fc34083010d0e 0x1a042d8868506aa) (w 0xd5634282a906aa 0x139a22fc1990b65 0x11407e45b18e7a 0x17e42e0c0970b77))) (q (q (w 0x1756086811d0c96 0x139a2c3c5970b0d 0x21c114459790ce 0x169e2d386868baf) (w 0x1cea2f2c2cf0d0d 0x11ca398c70d0e6a 0x19e2239c6870566 0x46c30b4735821a)) (q (w 0x1cd4325884b0e7b 0x19f442687358cf2 0x19fc253840908e6 0x1d2617d846488e7) (w 0x11ce1aa84b708e5 0x1a1a2cbc59704b9 0x21bc239479790aa 0x1ef4399873c8f7b)))))))) (q (q (q (q (q (q (q (w 0xa8c34284730cf2 0x45c319447386aa 0x138c33c80db0f7b 0x2a41f1838d07a2) (w 0x12dc1aa84730d02 0x1c742d2438d86aa 0x1e5c38ec70d0b4b 0xb9433e82b31097)) (q (w 0x129c1e7874d0812 0x19fc1c68387070a 0x11cc34083550d0e 0x25c083864a871b) (w 0xb9442582ab0746 0xe1439983cf0c2e 0xa8c342867d10de 0xd542398681071a))) (q (q (w 0x1d3242dc4a70812 0x1a041aa885b07c6 0xe1c43743e388e6 0xd561aa838d07c6) (w 0xe3627388350781 0xe721f1c2b30e19 0x21641aa4473858e 0x179c2e986e4906b)) (q (w 0x16f4155870d0ad6 0x129c257867d0d0a 0x1a1441a82a905ea 0xd54209846505ca) (w 0x1e241c943558152 0x12ee21584ba8ad7 0x114223dc42908f5 0x1f843824451884e)))) (q (q (q (w 0x1b96215883e8bcf 0xae225ac4230969 0xa5417842b98526 0x5fe091817e85e3) (w 0x7c20f9c12503e5 0xa5c1b141f1824a 0x5f6091817c86c7 0x50a0a2c1210289)) (q (w 0xa4c15b41438242 0x103e093840e856f 0x1042206c1270819 0x23c4304411824e) (w 0x14d609285348f13 0x20e20bdc12302f5 0xa5c42147e1852a 0x15e61fa8578906b))) (q (q (w 0x123d4c1e10f51 0x13dc00244f589ea 0x13b6276800489ef 0x4a2002c4f10009) (w 0x145409444f18a26 0x145628b81288a27 0x4a228bc5190251 0x156c14d41298a36)) (q (w 0xa6e2af829a8a33 0x139a28dc5f109cd 0x177c2cd44e78bda 0x157e2ef85628ab7) (w 0x149228fc5df0a3d 0x178427645258bbe 0x144e2f0851289db 0x1228cc5e10a31))))) (q (q (q (q (w 0x174428a40058ba2 0x15762e8855c8a2b 0xa6a28bc5b50a2d 0x16342b4429b8b6a) (w 0x13d62c684f48ac7 0x13da2b0c58d0ac1 0xa6420744f78a9e 0x103614c840c881f)) (q (w 0x103a208c2990821 0x1074206440f883a 0x104620e8410881b 0x1b9220cc4250831) (w 0x100c42e454f8702 0x1636200880e8ad3 0x62a2b5c56b0e75 0x166e1378269033e))) (q (q (w 0x8a22dac4f50a71 0xe0425645d18a8a 0x3040be45df8952 0x15843cc852709d2) (w 0x9c15681950616 0x115c22e83bf078a 0x16bc2c38327064a 0x1a0c273832f0ae2)) (q (w 0xbac26686650cf6 0x1786062826882fb 0x15622f6c2ab0b79 0x160c2f445f1855a) (w 0x203e0b684508dcb 0x10f241cc4f70b41 0x7943e8483f8272 0x210e16683a28fa3)))) (q (q (q (w 0x1a1a42cc5870b51 0xab43f0485b8b7a 0x103641c840c90bb 0x20e632580cb07a5) (w 0x1a1415582b310b5 0x218604a80fc90b7 0x219e17280b107a5 0x20d243ec0130745)) (q (w 0x5f422e8327004e 0xd14332868305d6 0xcbc2b985e90b5a 0x220e17583be82fb) (w 0xacc343841310b5 0x22161aa83570726 0x16c241bc2eb106d 0x2341cf45b1868a))) (q (q (w 0xfb41f782a8910f 0x222e204849c9113 0x16ea446c4c9065d 0x19fc1ae839500fe) (w 0x47432585f90baa 0x22342bf8679021a 0x17562ea86788bf3 0x10fa447c08d0741)) (q (w 0x1cac344489182b2 0x225620984649127 0xb9414e85ed0e19 0xc7c20984650e92) (w 0x130c10584b48bdb 0x12dc1b384a68417 0x82e10584bc86cf 0x225e1c983af0e19)))))) (q (q (q (q (q (w 0x1a1c207817d1125 0x1a0c2b0859f0d16 0x82c22082b30cf6 0xaac156829b0b96) (w 0x15ec3918573112e 0x19ec3418779065e 0x175433f83d907b6 0x12a20bec5f90b62)) (q (w 0xc0c192429b8972 0xa427b45f9860e 0xd84449c329064a 0x162c2ae82ad0726) (w 0x82a2c5c3e10b12 0x156c21c85c90882 0x225e2048687081e 0x3bc32580c701ed))) (q (q (w 0xd8c44985769133 0x1d61c9839700ea 0x1d21b1c31105f9 0x22622bbc341055a) (w 0xd52449c07f006a 0x226634282a906d2 0x19e244dc1170cf1 0x162c1858485051e)) (q (w 0x199433d86831136 0x226c2c5489d868a 0x162e332867b0d06 0x19d444fc1590879) (w 0x224c1ca84950452 0x17e431983270556 0x11042c583df0606 0x1a0444e87450986)))) (q (q (q (w 0x1c8c2bd851b0a8a 0x139c3dd85730ef2 0x185a450c345065e 0x1fc050823b015a) (w 0xb8416f83950986 0x210421c83570882 0x1d420982ab110a 0x199433d88a10d16)) (q (w 0x15cc3bc87230af6 0x5f433f8345065e 0x224c24883948143 0xc0c319832708ae) (w 0x1d142c583df0616 0x1de42bd8681113a 0x1eec2b985e90b5a 0xf7e1a2832f09ce))) (q (q (w 0xf862ae858907c1 0xc2c181889708ad 0x19ec341889b07c2 0xf7c2bb80750556) (w 0x19ec34380a10d12 0x1de4391857b0cca 0xcbc2b985e90b5a 0x2860be867f068a)) (q (w 0x169c1c9849100e9 0x28421682b30e76 0x19fc0be86650cf6 0x1de4391857b068a) (w 0x151a050c32f0ae6 0x8ec2a3823702b2 0xe542f2874500fe 0x15ec050837706f6))))) (q (q (q (q (w 0xbc2050c67f0ef2 0x5f619483250052 0x282178c31300cd 0x26c42140a18baa) (w 0x1246155871487bf 0x117a2aec2cd0741 0x110c24084870616 0x15de1b5886e88bf)) (q (w 0xf1c44a82c50151 0x28605085b08153 0x192a2c4c2c10739 0x32c319858b8206) (w 0x17961e885a78192 0x110444f484387ae 0x118c4484885897a 0x8e21e5c3cb04d6))) (q (q (w 0x11a4132889182b2 0x136426e83cb07aa 0xf4406487bc8797 0x123403f83948f7b) (w 0x132c33b88850796 0x1d7a1e5c4c70d12 0x130c2478441107e 0x123e33a85470982)) (q (w 0x151433c87bd0796 0x1c8c2c787870b32 0x19dc42184070b22 0x1e521e5c3450996) (w 0x1c3417283cf058a 0x163c3d283cb0556 0x19dc3428843080e 0x3e21e5c3450996)))) (q (q (q (w 0x43403f864b0196 0x174c3c38599872a 0x1e24228843c8f2b 0x1ef61b7829f02b2) (w 0x19e22ccc57f0b31 0x123e34587bd091e 0x43417283d71071 0x15c42c8870d080e)) (q (w 0xaac1c9857d0af6 0x1e542cc8543091e 0x19fc1a283cb06ae 0x1a2c26586770cf2) (w 0xf2e33c873d0142 0x1c8c1c9848d0e75 0x12362c785910f0e 0x15f424587470f2d))) (q (q (w 0x210c1ab83930ad6 0xacc1a2848d080e 0x19dc33f83cb0d0e 0xf2e050868b0996) (w 0xc9a246c2150975 0x3fc1e9803505ca 0x1fc043864b0196 0xe541ab85e4891f)) (q (w 0x163c3d28787091e 0x150e162843e891f 0x150a2ccc4410e55 0x166239ec41302b2) (w 0x1eec1c984810556 0x164e2c785930f0e 0x10fc2ee81391055 0x19d416280871082))))))) (q (q (q (q (q (q (w 0xd54256883303ca 0x1cf40fe45998826 0xd5425684a7042a 0xb14407473d8826) (w 0x25421f843b046e 0x43432547bd82b2 0x1ef620987bd1057 0xb1421f80111021)) (q (w 0x104c17b83cd1132 0x11ac23b81889023 0x1cf42098811112a 0x1d0239ec6791056) (w 0x130a2ccc3d10b32 0x1ef43ca854710fe 0x19e439e859906ae 0x16661e584130cfe))) (q (q (w 0x1cf620984d5094d 0x11b422083450ec5 0xf1c05488950e56 0xf2c2cc83d70e7a) (w 0x133c2f286768153 0xf1e05080a90d12 0x5c11d880d0879 0x7ec0ac88270466)) (q (w 0xf4c18082fc8b33 0x45c1bd80cb07c2 0x434203844b0c96 0x151c24784c30982) (w 0xd143ca85990cea 0xc7c33d86830cf2 0x133c33b83ad0cfe 0xd5c05080a90d12)))) (q (q (q (w 0x162a1e3c3cb078e 0xbf41ea448f8196 0x133c33b831f091e 0xf1c1f5863307ce) (w 0xbf605080a90d12 0x123e25584e104d1 0x13760fd84dd04d1 0x1fc04380f90c95)) (q (w 0x101c2c78787072a 0xf2426e8675068a 0xf1c1eb82fd06ae 0x2a434484cf0cee) (w 0x2a61e5867f0142 0xb9442585950e61 0x1a1c1598687079e 0xbf633f83cb0152))) (q (q (w 0x1d41c983790e75 0x16443d287870e46 0xacc1a284070b1e 0x13760648268878f) (w 0xbf4270c3d7078d 0x12241d686650cf6 0x19fc05486870796 0xf4c17283e285fb)) (q (w 0x167c2b1817c8a8f 0xd141e384110bf2 0xeb4332867b0f2e 0x15f43a385710912) (w 0x1a1c15983570726 0x15f42b88546878f 0xf1c26786770b4e 0x1a1c15983570726))))) (q (q (q (q (w 0x2a405082fd0796 0x2a434384e10cfe 0x19ec1d683cb0912 0x1d22054c67f0cca) (w 0xa7420984a709a6 0x1cdc10542fd86aa 0x13241d88359080e 0x138c42f840686ab)) (q (w 0x15ec257846d0b22 0xd541c9856b0b1a 0x10bc208855b0b92 0x1a1c15984430b46) (w 0x19dc18f834505fa 0x1a24264868b09a2 0x17aa17ec681099a 0x15f42bd85710b22))) (q (q (w 0xa7c1b643558726 0x1324345841310b6 0xd141aa84cd0d12 0x2a434082fd06ae) (w 0x1a1a1e3c0a10cfe 0xd141aa83c70566 0x19fc05082fd06ae 0x129a17ec0a90d02)) (q (w 0xf1e20985ed09be 0x1a1c22282e707c5 0x101c2c787a5078e 0x19ec3418685068a) (w 0x1324345867f0cca 0x2a434084cd0d12 0xf1e17e83d70142 0x104c44a830f0e91)))) (q (q (q (w 0xf2c23685928797 0x101c1aa82b30d0e 0xc7c1e38357068a 0x1a24264868b0cfe) (w 0x2840548681099a 0x2862ea82fd07ae 0x9bc135821103fd 0xbf616183a08153)) (q (w 0xd5625c81f90951 0x1cba1e3c2b30725 0x7ec11944458996 0xfa41f282a889bf) (w 0x138604b855c87cb 0x8022a3c0970741 0x157611c8237041e 0x1c3a2b1c09502b2))) (q (q (w 0xf3a2b5c385062a 0xbdc423458b86de 0x16460ff82668b1b 0x164e3bc85c5092d) (w 0xf1a2ccc0210159 0xf1e26485ef06ba 0x9a218ac3150551 0x32c135459f83f6)) (q (w 0x169e01780648b47 0x21aa2e4c36d094d 0x13407d45d583f6 0x17ae16384388bcb) (w 0x162a2f6c37d0e99 0x68c0c445ef85e6 0x17be15185ee8bf3 0xe4a319c3e507a5)))))) (q (q (q (q (q (w 0xe142f642b7856e 0x19962a784e28bdb 0xf3a33ac2f910e1 0xb7c2de4677865a) (w 0x1a0614f83f08cff 0x1126224813f0861 0x1efa24ac4950451 0xbd439046838092)) (q (w 0xa7415183a88d0b 0x1a2610881fc8d0f 0x10f2345c5610b99 0xdc2387c1590596) (w 0x1243e0472186fa 0x19fe33f84388e63 0xe5239bc0150741 0x1ccc447473d86ba))) (q (q (w 0x1d8e1ae83928e83 0x19f23cac443090d 0x28642680a10e6a 0xaee1b582bb0739) (w 0x3f239ac50104bd 0x110c39347978116 0xb7c0b584508e4f 0x2d605a83c08f7b)) (q (w 0x10523e0c4130b79 0x20460c381c702ae 0x1d62415c2c90741 0x193430c8839808a) (w 0x474086811b0bf6 0x540e345fb8d1e 0xce41a782fe907f 0xe841be84ee9083)))) (q (q (q (w 0x13d2421c81f0592 0x9ba423c0b9017a 0x9aa108c26b0422 0xdf4253484b8192) (w 0x11c0e3484d870e 0x217e0c3826a90b7 0xdb2435c4131099 0x1f6c0e4488586fa)) (q (w 0x52c21d47db838e 0x224e18682fe911f 0x11ac233831105f5 0x1a2e345820a912f) (w 0x19a44cc699026d 0x1cfc219489b801a 0x2276221873f8986 0xaa20a5c14b0385))) (q (q (w 0xc14240489f857a 0x16a42b9833f064a 0x2002182c71b0b6e 0x14f40b881790392) (w 0x205c40f807f001e 0x1fdc12283cd0162 0x1c143f882f30e66 0x1fcc40187b70f66)) (q (w 0x200608886308a7b 0x1fdc29e864f0192 0x1c143f882f30e66 0x14f61fc87b70f66) (w 0x207c2ee807f0ba1 0x129c0f284af0a96 0x105429e8663095a 0x9141e687f3085a))))) (q (q (q (q (w 0x1fc417987330fee 0xfe43db87b30e0a 0x130c27584aa8a7b 0x13bc20c8441070e) (w 0x205c007843f087a 0x197c42282c700fe 0x1ccc3fb82450a7a 0x1edc3f982f3079a)) (q (w 0xfe438287f10f66 0xe8c40c8676870f 0xaa41b287fe89d7 0x14f63db87b30e0a) (w 0xf441c3809b0ff5 0x14f4196839d0ad6 0xaa41b287f109d6 0xd4438287b30f6e))) (q (q (w 0xcca1c3c7f1069e 0x1eca275c2c90092 0xe1e3f883870e62 0x78229ec8130861) (w 0xfe41c385f7023a 0xfe629981b6870f 0xe82299c0550671 0xdfc18a454b8e42)) (q (w 0xb5c18ac3d507a6 0x1e043f687da8ba3 0xe1c04b8017002a 0x129c10a81fc8cef) (w 0x224c19b4705895a 0x1d9e3b383368e63 0x1ece164881f0f02 0xe1c3dbc09701f9)))) (q (q (q (w 0x1fae1c380510fd6 0x12b23f6c36b0959 0x8561b584a7042a 0x12b23f8c1930fa5) (w 0x8561b5821503fa 0x3fa3f9c155046d 0x15c07d40ff812a 0x3f23fbc7eb070e)) (q (w 0x15c3fb80cb0cee 0x1eca33bc3870fd6 0x1b7c3d9c057012e 0xfcc3f586770dda) (w 0x3f233bc38707ea 0x13141c380970bce 0x179e08d8624898b 0xb2440f837d0741))) (q (q (w 0x1fde02988608fd7 0x7940f682390d25 0x14ae29581b48d27 0x17e623585f908c9) (w 0x171c22087bb0fdd 0x102420b849d087a 0x5c40bc882908d6 0xfdc33b867d09ca)) (q (w 0x7440f044e58fba 0x15742fd84e50a56 0xf341b587dd0d26 0x4c30183a306ae) (w 0x3cc35180450022 0x13141c380b10196 0x19f41fa86d3006a 0xe1a079c3f70cee))))))))) (q (q (q (q (q (q (q (q (w 0x3ce00780f301f2 0x3ca0f0c2c7087d 0xe1a079c38700a6 0x18fa272c0f301fa) (w 0x224311811110a2 0xfd407984c5070e 0xce42e8833481e7 0x25c07984e487eb)) (q (w 0x126a079c38709ca 0x170c24d438783da 0x13163c781b28937 0x1bd2272c1ed044d) (w 0x14ae21284270bd6 0xb1c40a87671089 0xa6420e87d28b87 0x44009843e8b8f))) (q (q (w 0x31c1f583d28ba3 0x19de04a82368c7f 0x11aa33ec37f06dd 0xe52349c4670622) (w 0x42c2ff4767810e 0x4343fdc6510fbb 0xd14193480380de 0x13ee27d856e902b)) (q (w 0x146a40cc2b307c6 0x10432845e38bc6 0x1bf409b48298d6a 0x224e355813690c3) (w 0x224450c05101f9 0x71400881c29147 0x229e32e8136914b 0x4da454c181026d)))) (q (q (q (w 0xb2c00d48ab8d7a 0x22be209843e915b 0x22c635f82b30d6d 0x99a459c4130875) (w 0x58c0e148b5842e 0x12ec27148b782ce 0x164614085909173 0xdb245dc16304a1)) (q (w 0x11dc23348bd86fe 0x604402826a917f 0x22d610788b4900b 0x3f2460c1530391) (w 0x22c13282390022 0x10ce3a384329187 0x8e2462c2eb0649 0xb9c41a48c782a6))) (q (q (w 0x61c44b48c985da 0x232e00a80fc912f 0x21ea466c18708d5 0xf2445e48cf884e) (w 0x23460ab81c68793 0x52442d48d38ba2 0x235e0c088a711ab 0x235e46b80470389)) (q (w 0x120a41fc00f107d 0x1e4419248d98886 0xa0c42543258726 0x157e2af84f08f23) (w 0x1cba05ac4d10169 0xbac1e1484b898e 0x237606483d091b7 0x237e0b682df08a1))))) (q (q (q (q (w 0x1caa470c17908b1 0x8da16fc2df05b2 0x12e40fe845102da 0x6417d82a30b92) (w 0xb14166887b002e 0x215a2e4c4130596 0x238e154885786d2 0x197416285c905ee)) (q (w 0x20bc15445c98826 0x2396209865d05ee 0x1a42fb811d0ca1 0x239417d830d0626) (w 0x34453887b02d6 0x9940c282c50ba2 0xb2c20985c903f2 0xaa417b836c8627))) (q (q (w 0x12b42ef82cd058a 0xc4e209865d0626 0x238a2e4c773036d 0x19741898693058a) (w 0xc4c34982fb0826 0xd9a189c2cb0826 0x225432e88750826 0xcfc34546938626)) (q (w 0x1eec2e984810686 0xd5c1c9857d0f0e 0x21d41ba84b7094e 0x1a4c32b887b0882) (w 0x194c32e865907fa 0xaac20984890cb6 0x225423682cb0caa 0x215c43a433f8626)))) (q (q (q (w 0x104c18988950cba 0x622162c2c5067e 0xc4e25481f902ae 0xc4a19fc29d08a1) (w 0x104c21f81310972 0x16dc3fa4313858a 0x17dc0ea81b30a52 0xb7417085d100d2)) (q (w 0x6840c1864b08a2 0x5c418988a7033a 0x10fc0b281390882 0x1a6162872b0826) (w 0x184c122853b044d 0x10fc09c80150156 0x7dc10782130c9a 0xb8425c84a903ca))) (q (q (w 0x11dc228867f114e 0x10fc0b284410cba 0x1a423382c50e56 0xbe419a40698826) (w 0xc4e16e8450858b 0x198a294c2010465 0x5940e3453b80d2 0xbfc389464b82d6)) (q (w 0x3c07c4693853a 0x4742fb47f581f6 0x1ec0574857821a 0x1fee42b87fa90eb) (w 0x1cf2201c4030ecd 0x26c463473d87f6 0x171e09385c68ecf 0xf1a42bc4cf11c1)))))) (q (q (q (q (q (w 0x3ac40143c787fa 0x20de26688369007 0x1d8a192c4010649 0xfdc40a476387f6) (w 0xfde1fb85b0902b 0x11ea2d8c3fd106d 0x3c43e48378346 0x231e0a9855c90fb)) (q (w 0x21e6395841310f1 0xfd2470c40b0861 0x168420843f585f2 0x2396214874891c7) (w 0x1142088c1110c71 0x1eaa473c43b0a86 0x3e2474c4410556 0x62423348eb8116))) (q (q (w 0x23be158883491db 0xf12478c1530ced 0xbac22e48f385d6 0x23de0c388a491eb) (w 0x125a47cc0930469 0x109409b449786ba 0x23f60fa813691f7 0x12fa2a6c5170a99)) (q (w 0xdac25348ff8886 0x240e06483d29203 0x8da482c0470391 0x219426f4907802e) (w 0x44007823690cb 0x8ce0aa82329213 0x198203ac2b300e9 0x204336406980d2)))) (q (q (q (w 0x7b41144081848a 0x22d445b88fa9217 0x243613e8268916f 0x4da487c6f9026d) (w 0x1c7c21849118dae 0x244e267825e8e3f 0x245626584c70d5d 0xc9a48bc6f5026d)) (q (w 0x146a48cc1b50ee6 0xb6c381491b898a 0x21c115470385ae 0x6cc01387f0923b) (w 0x122c21847f1836e 0x12bc3e8448b897e 0x204c25f875f0862 0x22fa3e8c7230eea))) (q (q (w 0x6143ad48bf830a 0x13f627e8430923f 0xe1a490c1eb0459 0xbac37f438786ba) (w 0x248e19483270566 0x772492c16703b9 0x1ae035806702d2 0xca20b4c1fb0955)) (q (w 0x4c441049278566 0x1cbe079872e9043 0x47432b88390c09 0x1fd2302c623021a) (w 0x46c3024929818a 0x24ae39184c28c0b 0x1ada496c0f30e85 0x55c44046058c0a))))) (q (q (q (q (w 0x24be41f87f29103 0x24ba498c1450365 0x554473816b02da 0x192c473492f8ed2) (w 0x8fc27c464b8876 0x3142f244f98486 0x213c2ce88329267 0x13c428f89308b3b)) (q (w 0x24c602580fa8a3f 0x216a2d9c30b0b65 0x16bc22c485b82ae 0x24de1728814926b) (w 0x146a49cc0bb09d1 0x177c1b647358e6a 0x2dc49c493b895a 0x24f61ee80b49273))) (q (q (w 0x146a49fc0f30bd1 0x1fc07a494181e6 0x202626588089287 0x1ba24a2c0f30b2d) (w 0x4ec11346e98996 0x5e42f149478486 0x250e01a89428bc7 0x13d24a4c47110ad)) (q (w 0x6a4234494b8076 0x102c24e494d833a 0x21de0b68876929f 0x202a199c2e50665) (w 0x7ca405c4d105d6 0x1540e341f38b6a 0xa4c14b83988b6b 0x6bc0e380a092a3)))) (q (q (q (w 0x6be0e580350272 0x1de092807703e5 0x9e20f9c05511a1 0x8405542798a9a) (w 0x15360c389048043 0x180a468c0550391 0x712482c34d068a 0x25560c0895383b2)) (q (w 0x92612082490c31 0x186612082450c39 0x255e0ed8147038d 0x256626484cd0e01) (w 0x146a3c6c1410f19 0x1ee437e451b8992 0x25760c5826692b7 0x218a1b1c46106c5))) (q (q (w 0xe42ff446183a6 0x1e4274495f8d6a 0xfc19083c3077e 0x5042e489268643) (w 0x14a60a785288b93 0x2586211841f0979 0x1a5e36f80870d2d 0x256437884c70de5)) (q (w 0x1240ac88ac8de3 0x392456c01d011e 0x74c2624959805e 0x25661438958898b) (w 0x38a4b1c07b0149 0x247a4b2c07b050a 0x93c2cc491f8502 0x14be29781b88b33))))))) (q (q (q (q (q (q (w 0x259e12681f711f1 0x165a29fc53f0459 0x1fc2ab459783da 0x131c331496983ca) (w 0x45c08e85f492d7 0x25be0ac841492db 0x1d23e6c7cd0ebd 0x130a4b8c7a50f0e)) (q (w 0xacc21a49738482 0x22402280f4886b 0x9fc13d88a692eb 0x9fe120889884f7) (w 0x226614382851125 0x12724bbc1170c79 0x13d24bcc1ed06ba 0x944056497b8186))) (q (q (w 0x25ee060897a92fb 0x15624bfc76b0c71 0x5e4439498186b6 0x13340f281fb0d3e) (w 0xe54477839690e7 0x260e081863891df 0x18e223cc17908f1 0x3b41e043dd87ba)) (q (w 0x1a7a4c2c35d0e7a 0x67409b49878996 0x262e0a088e09313 0x263644984cf121d) (w 0x245435884cf0e01 0x1a8c26786da8e03 0x1984267864e931f 0x165e26585969323)))) (q (q (q (w 0x19624c9c4cb0cc5 0x1ac24cac64f09a2 0x1872358c4c909a2 0x1bca4cbc10d020e) (w 0x1ac635886a70996 0x1bce086811b0c25 0x266631284d10c35 0x266e08381030c21)) (q (w 0x20064cd88010c25 0x236a4b5c96b0cc1 0x1bb409b48db899a 0x267630481369337) (w 0x42e08581190c25 0x42c2fb81070be5 0x184e00788268217 0x267e35684cf0dfd))) (q (q (w 0xe8221bc4370745 0x2686163852b0cfe 0x239a189c313066d 0x10b44d049a3802a) (w 0x14a609685289343 0xe824d2c4270871 0x110c3a149a7858e 0x26a616384ee8e87)) (q (w 0x1a923f7c4430fdd 0x5ac21d46a58dd2 0x81c29a46e9829e 0x16ee04a85ba8a6b) (w 0x22624d5c1ad0e0d 0x100449348998506 0x23161fe88c4924f 0xe1a1f9c3f31279))))) (q (q (q (q (w 0x133c2f143878992 0x16ce21085b28bc7 0x11e249ec4c912f1 0xfec4914479899a) (w 0x79e09281e69247 0xc824bcc3fb1309 0xfec477432187fa 0x1a2e4b0868a87f7)) (q (w 0x129a477c40112e1 0xff446d49718826 0x236e264897887fb 0x1d21ffc3ff10e5) (w 0x4c2a540758802 0x6740c5440190fa 0x21ce15587e88a97 0x25e631784cb0c35))) (q (q (w 0x261631684cf0c35 0x26b62fe84d10c0d 0x1b1a4d7c2b30ddd 0x51c3ce495192a2) (w 0x26840b289a28f3b 0xaa20b2c5eb03c2 0x14840a245898b12 0x215a092c1250a26)) (q (w 0x56c092841d0842 0x244c0dc8197040e 0x11e60bc872908f2 0x1bba2f5c8d90ddd) (w 0x193a377c6ad09a2 0x132c43049139326 0xe439448619126 0x264e1a289269127)))) (q (q (q (w 0x26864cb86f30ca1 0x186a08cc1190bfd 0x1ae230dc69f0236 0x93c01049a3899a) (w 0x26c623684e28043 0x18724d9c83709c5 0xbe42fc41198232 0x260e4c18650936b)) (q (w 0x26de36084c70d85 0x26e634f84d10d71 0x18c21eec3dd0d71 0x260e4c18117021a) (w 0x26ee35a810d0ca9 0x197a4dec3eb07a1 0x1ad24dfc6bf021a 0x23ce36086b911e6))) (q (q (w 0x253a073c21301cd 0x22c435a494f86ba 0x47408d85f29383 0x18e408a85fe8be7) (w 0x43435e411592da 0xd844c049c38cba 0x7240b388a89303 0x32c3ae49c5838e)) (q (w 0x272600c83a0938f 0x272e3f58371103d 0x14a233fc9a50cfd 0x32c3fa452990ee) (w 0x269604487e690ef 0x1a3a206c2990819 0x4c39646198c32 0x42408085f48e5b)))))) (q (q (q (q (q (w 0x19542d886608213 0x2fc1e045f58cb2 0x43436043c181e6 0x273e08686b8939b) (w 0x180e35a811d0c05 0x2746303811d0d71 0x19824e9c9cf0cb1 0x179c35c49d5939a)) (q (w 0x1d2e3a586c08bcf 0x186c08e88390bf9 0x109447249d78d3e 0x27661ab85b091cb) (w 0x14ba4edc72d01f9 0x1622297c0f30282 0x27761ab85898f72 0x8aa4efc3c10be9))) (q (q (w 0x276a09fc243027e 0x220c33049db8132 0x278602587b69107 0x3cc2d880b50c8d) (w 0xe7c04c8704816b 0x17a42c180b493c7 0xb0c38a40b581e6 0x233e21288ce93cb)) (q (w 0x1d2a4f3c11b0c41 0x27a61eb85e70b62 0x16c437c82c31111 0x25dc35a49eb87ae) (w 0xe74155870c92ef 0xcbc05a857306ae 0x1d2a1cec0f305d6 0x2d41ce8357110e)))) (q (q (q (w 0xe7608b8640816b 0x25dc05a89ed8d72 0x18f205ac2550942 0x2d231ec6d507e6) (w 0x1d044f340b587ae 0x1b5c35a88890582 0x1d043a549ef87de 0x16c437c88890582)) (q (w 0x16241ab83ef07ae 0x27be4f783ef07da 0x222416087410bcd 0x2d41f789ef0dda) (w 0x1d0616187408583 0x1ad4444811b0c42 0xe824f7c3ef0dae 0x27bc4f4808d13d6))) (q (q (w 0x10544f18357016a 0x2222160c2550582 0xb0437685e70e82 0x260c05ac0b507de) (w 0x95425089de8583 0xe7c04987048e83 0xf04441409386ae 0x16241ab86e501e6)) (q (w 0x3cc1f683ef07ae 0x1d0404989a0873f 0x95425085e90b06 0x26ec1cf841501e6) (w 0x2d412a84a107ae 0x24e05a89d30582 0xfc205ac4d90795 0xf2c209831b06ce))))) (q (q (q (q (w 0xd9e14e86808583 0x109421581fd0951 0xe7e4ed8889026a 0x37c3e2892500dd) (w 0xd1435a40df815a 0x16261a286548783 0xcbc2c383f70c79 0xd5c4f680f309a2)) (q (w 0x270a31ec3d710de 0xa421cfc889073e 0x25c17e468183a6 0xbf631e8255073e) (w 0x204c204849110a9 0x26fc26c87790e92 0xfbc26882fd1342 0x9541cf80b50542))) (q (q (w 0x24e07980930c7a 0x276c3b080df014d 0x274c046802313c2 0xe7c04985e713a2) (w 0x462046c2550c7a 0x1d9443a40938be6 0x279c35a40b583fa 0x1ee44ec86f881bf)) (q (w 0xfdc4bb41198dae 0x27b426883d705fb 0x37e1fb80de873f 0x1ccc248c3f70dad) (w 0x2341eb84d101be 0x179a06fc39f07de 0xfbc06f86ed0e66 0x209a046c08d073e)))) (q (q (q (w 0x7e445440df9392 0x62a1cfc26b04d2 0x26c413463d805e 0x275c32746e582b2) (w 0x1f0a3a0c69f021a 0xb343ab4761818a 0xc6c187879e8ecb 0x1ee612087d08637)) (q (w 0x1f0e1bf838510dd 0x5a238fc4090e3d 0x1a7a0b4c37f0716 0x434327437f822e) (w 0xfbc39988870717 0x186c1ab837f0c6e 0x1abc35583d70b62 0x234353869f0d46))) (q (q (w 0x1f1608b863686ff 0x1bb2046c08d0e81 0x25a407c41198232 0x160c1fe80b1091e) (w 0x16c426683570bd2 0x191a1fec0f307ae 0x9041fe848f822e 0x13341fb439d873a)) (q (w 0xf5c1ce86b90d82 0xe764c1808d12ee 0xe7431a81170d1d 0x191c08b86c0873b) (w 0x18c408985f687fb 0x25b441c86108b63 0x17a64c1811b022e 0x10c42d48771080d)))))))) (q (q (q (q (q (q (q (w 0x1a3c0a08443068a 0x10242f486b50d7e 0xc3c18d84650142 0xf5c26c87c307e2) (w 0x3cc1ce82c1011a 0x17d41d389dc8583 0x22241eb810d1342 0xfbc1eb83cb0232)) (q (w 0x23449484d907da 0x4342fa41198582 0xf5c20a84a706ae 0xc6e4f289a0861f) (w 0x46418788e51112 0x2341f784d51252 0xbec3cf41198582 0xc6a17dc3ef09b2))) (q (q (w 0x46435e88891252 0x466160808d07de 0x1052160c0f30719 0xdfc26a884f0dca) (w 0x1f1434f430f8232 0xeac04d80de8637 0x23e4127813681bf 0xfc415280df12ce)) (q (w 0x247c0b481fb06ce 0x37e08c808d061e 0x440b4c0650ff5 0x175441389250016) (w 0x167c06280dd0136 0x247c06f828305f6 0x23608c830f011a 0xe4a06ec1090b61)))) (q (q (q (w 0x3cc07840df81e6 0x42607983c281e3 0x101a08cc0f3077d 0x3cc1cb42fb81e6) (w 0xd9e0798398861f 0xf121bfc0f30729 0x3cc193438d81e6 0xca60798328864f)) (q (w 0x155a195c0f30655 0x3cc436439381e6 0xe5e0798744872b 0xcba1ccc0f30ef1) (w 0x3cc273432f81e6 0x5f6079817c873b 0x22321d5c0f310d1 0x3cc22243bf81e6))) (q (q (w 0x28607980a08787 0xc1215bc0f3056d 0x3cc2c9430581e6 0xf2e079884a878b) (w 0x2462167c0f3059d 0x3cc2f143ed81e6 0x101e079891a87df 0x1e32222c0f30a35)) (q (w 0x3cc2e444a781e6 0x6be07981ae89ab 0x165a26cc0f30e69 0x3cc3a144e781e6) (w 0x155e07989508a37 0x1ce22c9c0f311e5 0x3c46040f381e6 0x16c6058838c8b2f))))) (q (q (q (q (w 0x2822e4c587065d 0x15fc18741c5838a 0x17a600c89068bc7 0x28229fc1410a7d) (w 0x1e141b345f5838e 0xbac49186e68bef 0x100600784008c63 0x18d6175817907d9)) (q (w 0x138a372c30d06a5 0x222407446e787ae 0xddc03c85588e6b 0x5760ae81b280f3) (w 0x4a411e82730521 0x4ec0b9817709ea 0x15543c781b7036a 0x47441c860e847b))) (q (q (w 0x434331811b0c5e 0xcbc3b882fa8ab3 0x15662ac86c28c1f 0x1da031c06301d1) (w 0x14344a04077817a 0x1234271462f81e2 0x4c423b88b8891b 0x5e41d54739850e)) (q (w 0x1d0e13889b08e83 0xb6616d82d91061 0xce23a2c73d0d71 0xd7416047318e62) (w 0x93411a47798992 0x17de2fb80f08f0b 0x25fa3c6c57f0ec5 0xe32059c0bf0166)))) (q (q (q (w 0x92430c479f86ba 0x18664e087a88493 0x1d26232830d0e91 0xe723d4c5c50731) (w 0xac421747c38f76 0x75e0eb8484885f 0x10ea3e2c18312a5 0xcaa3e8c1390812)) (q (w 0x20c62b980f10722 0x24fa318c631064d 0x104078449b8936 0x3c419183669097) (w 0xaac21e4869871a 0x2096412839c90db 0x7e00f808f0edd 0x1dbe096813103b9))) (q (q (w 0xb1243ac5af0739 0xbcc44f4883809a 0x221e37b8335066e 0xcba444c15711a1) (w 0x7400d488d8ae6 0xe7c1e484aa913f 0x2092454c12d03f2 0x164a412c4cd05d6)) (q (w 0xe323d7c6f10f5e 0x1984331835d05d6 0x1ae2331c6550cb2 0xcba45cc6c30992) (w 0x1cd22f1c2b30bc6 0x37a011c02300c2 0x17443d64061906a 0x117643a845c8e6b)))))) (q (q (q (q (q (w 0x1d8c18786970cb1 0x21d6120869e8d2f 0x6ca460c1ed0755 0xc3417848e583a6) (w 0x23ce1f5890285e3 0x244c47cc10d0d3d 0x38a481c6b1018e 0x240e48189bd0706)) (q (w 0x241e063810d1225 0x4b420b84510ec9 0x11a425d81890b1a 0x11d417b84e30b16) (w 0x1aac1f587390552 0x1ac41f587011206 0x1daa39cc5590996 0x121a3b2c6b1120e))) (q (q (w 0x284481c7bb03a6 0x5ac4b981c30bb2 0x10f4231868d0882 0x1ab40a885bd0d3a) (w 0xd1419282ab0566 0xbe435282010d46 0xf4c1ab836505ca 0xfac3808765137a)) (q (w 0x1dac14286ab0d62 0x156426587391132 0x5b404880a4850b 0xb3421e897902de) (w 0x5242c68417020a 0x162c23489130312 0x20b417b80c701b6 0x226414282a908ea)))) (q (q (q (w 0x1c0439c82870ed6 0x132c35586b107d6 0x27941b741498ab2 0xa1614f829d0d56) (w 0x23e217bc2f90e25 0x25e21b2c5590996 0x524142869f0236 0xd9448980c7137a)) (q (w 0x5262ac84cb0d62 0x2374246838109c5 0xfb2142c28307d6 0x13244e9436582e2) (w 0x31432043818ab2 0x11430380f90226 0x22e42ac84c90112 0x1782089c6b10702))) (q (q (w 0x44c2f343818506 0x44e3ac85590992 0x44c2ac84c90bcd 0x44e2ac84c913a6) (w 0x17d21f6c1870141 0x122a246c1cb03a6 0xe62245c5ab0bba 0xbac22e44c98a7a)) (q (w 0x1b644a786d28a7b 0x44c36a86dd0db6 0x179e3a286b68bc3 0x260a16ec2dd0dc9) (w 0x61c23345f58506 0x19061a383288c0f 0x1a960b187cf026d 0x8e207fc05301fd))))) (q (q (q (q (w 0xc3419b46b184ca 0x15ec1cc430d8672 0x1b563fb87fa8da7 0x1b6e00c8017104d) (w 0x1a7421e883b08a1 0xf3426b859e8d3b 0xbfc20a88330952 0xa0c06746dd83f6)) (q (w 0x24ec231875b04de 0xce434e86dd0fd2 0x2540078337061a 0x1b6c0fd80150136) (w 0x22d448f88fa819f 0x8e40a685d508c6 0xad4254426f83f6 0xce436e845304de))) (q (q (w 0x8e40088159061a 0x33e36d81fb019e 0x1952137c0110c25 0x23c04a8621020a) (w 0x239215ac6b5104e 0x86c0b8884f0e3e 0x247c4884613916a 0x1ad436c84430c26)) (q (w 0x2840a681390baa 0x33c15a815902a6 0x5c426285dc8c27 0x135c3ad8443097e) (w 0x184c20a84a9095e 0x54c0ac80a10db2 0x33c35a82b50272 0xad60fd85d50476)))) (q (q (q (w 0x1a94262c8fb0a39 0x58c0fd87e3033e 0x135c254451d842e 0x8e428e859e8c27) (w 0x1ae228ec1fb046a 0x1afc35b86c3129e 0x17ba34ec1130d82 0x4c42c843e787ce)) (q (w 0x26da2c8c83708f6 0x1c041418647022e 0x27322f7c559098e 0x138a352c559098e) (w 0x9a42a7818b0346 0x25ac06585a30fbe 0x17bc38086f10d4a 0x138c188847a8347))) (q (q (w 0xf441e981810a9e 0x260a188c26b04d2 0x68c18880c90196 0x68e2f787010de2) (w 0x1bc40d183eb091d 0x68e2ac84c7136e 0x41604a81050cc1 0x18b442784150f26)) (q (w 0x2194126821b0d82 0x9f409881a312ba 0x93c087862c8623 0x53c20a8612821f) (w 0x243c323810f09be 0x68c14082830d82 0x414316410f8622 0x51c12786c1104e))))))) (q (q (q (q (q (q (w 0xc440c08865121e 0x4160d1810f0eb6 0x273433088c304a5 0x2574095859f0622) (w 0x68c087875b020a 0x68a082c1a30baa 0xa0c400410f8baa 0x68c3ad808f012a)) (q (w 0x138c19f847a8257 0x62c20a88a90f56 0x4c409a84b90536 0x4c60d186db025a) (w 0x71c0b384c51389 0x43c117818b0623 0x98c09881a304de 0x43c410812b0136))) (q (q (w 0x67c1884131811e 0x4c42cf87cf0b36 0x43c11781a304de 0xd54129412b8256) (w 0x152c0d081688263 0x2c09b82810eb6 0xd54215826f02a6 0x209c0b1896f0952)) (q (w 0x2e08781a30256 0x1d6c45a82811335 0x25bc461813082d3 0x58c00580cb02d2) (w 0x43c09588270a3a 0x2e0d18105099a 0x41634f84cf0d81 0x8d404589850236)))) (q (q (q (w 0x25bc14d410f8016 0x43c0d1816304a6 0x25411c412b813e 0x10dc20a412b8256) (w 0x12b2098c7ed06d6 0x12a20b4c1a312de 0x174c26084af12de 0x8e4087823b0f0e)) (q (w 0x2c09589850116 0x22c448410f8346 0xacc3f3898e8317 0x43c06f818b133e) (w 0x4c4302816906ae 0x4ac4c2808b0472 0x43e00581a30942 0x4ae25b83690955))) (q (q (w 0x260a098c3eb1305 0x4340824169937a 0x17f4267860c8317 0x686433832a833f) (w 0x2c087818b1321 0x261441c819e8017 0x62c08d811d1322 0xa0c26e410f820a)) (q (w 0x62c43b89828317 0x13341fe419f821e 0x13344ea422f93da 0x43c117838113a6) (w 0x27c4cb410f833e 0x67e26688f4813f 0x253a129c29d13c9 0xa5c03c4311899a))))) (q (q (q (q (w 0xcfe1c7869680f3 0x94a1c0c2971301 0x2fc23c42538542 0x10de4d186c087fb) (w 0x3e223cc16d0879 0x31c3fa447b818e 0x12e6159889c891f 0x1a82262c50b0141)) (q (w 0xdfa26ec6d1099e 0x9f447d450b80fe 0x154189451d8502 0xb2c3ab81f302d6) (w 0xc4e3fc864c83e7 0x152e33084cd0cb1 0x138627082cd0cfd 0x174416389a90e6d))) (q (q (w 0x12bc1cb41e183c2 0xca44d786de8b37 0x7ec250459f8c62 0x13ec493400b8016) (w 0x5ac0a544fb8566 0x60c45245d5911e 0x17be0b0878a8307 0x1a32306c0e51305)) (q (w 0xc4399461390ea 0x1e740b384de8c63 0x14f40344147828e 0x38a034c6550cb2) (w 0xacc06f453d81a2 0x1bb426686f88c8f 0x434494854a8d2f 0x8be21b84a1045e)))) (q (q (q (w 0xf4e1e9867d07a9 0xf5619485a50f61 0x5c2d2c7e90fb5 0x3ec07e80cb002a) (w 0x1524130467d80ae 0x15261ae81ed071a 0x1b0c1d581e51275 0x118c34f89b90a92)) (q (w 0x7243a986b702e2 0x1e041728015012e 0x3ec058867d0d72 0x15c07e80950d1e) (w 0x118e02b80fd002e 0x1526116878306cd 0x19f634d80870cbd 0x4d4097813310c1))) (q (q (w 0x1a7c26586c28d37 0x1bb426886aa8d4b 0x22400380fc8db3 0x26e408d89988dbb) (w 0x90c04287d28dbf 0x7640ed88a68de3 0x1c7e09688d70e03 0x11643da88810cbd)) (q (w 0x24fc41285ad0caa 0xe5a39bc6610832 0x294257808f0626 0x1ed4224421d843a) (w 0x239c238865f04f2 0x196c32484190e6e 0x7cc03444498cc2 0x11241aa8409082a)))))) (q (q (q (q (q (w 0x1cbc3a385510522 0x8ec126864d073a 0x99c0b881bb043a 0x72c101865104aa) (w 0xe4a034c54b0cb2 0x193418980a500fe 0x7940fa820f0377 0x34c064854b00d2)) (q (w 0x6ea034c27b00f6 0x1f3c0d181e503ea 0x1974034839f121a 0x1532034c07b04f6) (w 0x182c45a80a5002a 0x8c0348255035a 0x8e03d827b0cba 0x110c11d81a31259))) (q (q (w 0x204432f80a506aa 0x11c00e885b107e 0x8c47b807b114a 0x11c00e85a68047) (w 0x8c38088a700d3 0x8e4d0871f1306 0x6ee2218719124d 0x7d601c81d509a9)) (q (w 0xcaa10ec7950d7d 0xc9a13dc39d0ae2 0x102c42a444985d6 0x864053460b8566) (w 0x17243d74219815a 0x13fc41846618226 0x13660bc84d88e3f 0x1cde4dc851b0d7d)))) (q (q (q (w 0x53e0a7847909bd 0x11e615587c11381 0xe741b383bb01e1 0x15bc2b8850d0af6) (w 0xd1c0eb43678aea 0x15d60e9848483af 0x69e0d3806703bd 0x18720efc0851241)) (q (w 0x1ab2308c611022e 0x1cc239cc6af0816 0x5e43aa47458032 0x17b416c82a88eaf) (w 0x100624484008bdb 0x14c3acc0490ff5 0x1e061b5887c8ecb 0x6ea3c1c8b104f5))) (q (q (w 0x1afc2ff89ab068e 0x4c022843f0f17 0xd402880a10022 0x1e2a3cac81b0d6e) (w 0x206c01a87950826 0x1adc02280510142 0x110c1fc478b8f02 0x1a3c4d58141068e)) (q (w 0x1afc01a89b904de 0x28440d8011115e 0x1e2c02285ff00a2 0x26ac25347958026) (w 0x4445786bf006a 0x4c02280510142 0x8ec39b47958f2a 0x1a3c41386770f3b))))) (q (q (q (q (w 0x4c457800f0f2a 0x5fa33bc78b0022 0x2f442380bf0a4e 0x14bc253862f0322) (w 0x15243b289c0817b 0xeec059826d03ca 0x9bc34780870162 0x40bf426d8d6e)) (q (w 0x64427884f30a4a 0x8ac0db820502be 0x14243ba877d045a 0x5c413680f10a0e) (w 0x1aec2298489006a 0x194404384d10cd2 0x1a3c0a086b70cee 0x4c45786bf04de))) (q (q (w 0x81403b40018022 0x1dd427f822b01e2 0x6e429f852d0a62 0x1a3c04380010282) (w 0xd44dc84d104de 0x19dc32886b30912 0x22bc35f86b70d72 0x1a7a000c0110026)) (q (w 0x3c434780bf104e 0x143433486b3017a 0x65c29a40779282 0x6e40da8261027a) (w 0xd0403040bd84be 0x27043c1892705ce 0x5dc3fd80490d6a 0x209c34f80bf017a)))) (q (q (q (w 0x1dc04380830d1e 0x1e3c28085730afe 0x2840008941065e 0x1aec2298489006a) (w 0x19dc328800f0cd2 0x22bc35f86b70d72 0x1f72000c0110026 0x194400080bd808e)) (q (w 0x2f432840018cee 0x18c430640bd8cee 0x200a0c8c6bd1342 0x110c3a483f90396) (w 0x11d427183c1093e 0x1ccc01886bf0506 0x1a3c0a089831342 0x1c35e803504de))) (q (q (w 0x3c1d086510d7e 0x4400988af10fa 0x2f433b80590142 0x1f82102c001011a) (w 0xf641c68329055e 0x1cc2c18573080a 0x24fc19780770582 0x260c0c88271128a)) (q (w 0x2fc35f86690d76 0x1a7c4dc80d10ca2 0x1ad402c808d040a 0x1ae433b8453006a) (w 0x21f41ab800f0742 0x4400988af0002 0x19dc3ac80bd0142 0x15c40d080f08003)))))))))) (q (q (q (w 0xc3c2c0857d0a1a 0x1de1e0892680b3 0x1ad435b857d0ae2 0x1cec2ca8854817b) (w 0xb9438f85db0b52 0x2f43238357079e 0x1afc35b805901da 0x1fec02489c10d6a)) (q (w 0x22bc00087810ca2 0x19dc01a80110026 0x2f612688aa80b3 0x44c183eb00b1) (w 0x13e449640598cee 0x1d1c21884110b42 0xb7c1544191873a 0x22b44d041a190d6))) (q (w 0x3ac04789a0840b 0x10c423f821c84bf 0x6c205813908ae 0x1874456801d0d7e) (w 0x16dc3a385af013e 0xb9426383cb073a 0x130c04904be 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1094503916698198080),(2,1787965338231652362),(5,1094503366942711931),(15,100616656593044),(16,65288746528713412862705809),(17,842269348190101534),(44,133606434529344),(48,6936831699963000833059737747865610),(49,66498631664601462463430801),(52,6494042138998845153425),(53,7674629255566067875980),(58,465561775529117575924014466722377843097634),(59,100952906460298500100325390),(60,247616118444883924500303011850),(64,468422193693638681),(70,1094496220117393614),(73,1245328),(79,253977),(80,1425454),(84,1089973926376063130),(89,851230361647308827),(90,65288857267738944396796040),(94,6826119560573618430016),(103,133604555841719),(110,86871888756801),(111,188022327492678),(115,66497856869826268782346380),(120,1288046537603203086),(121,67077122162736),(127,113811735699610),(130,128655343706176),(132,12765696388745191309338),(133,10604445840),(135,15704932475),(136,10469507097),(137,16242131067),(138,1278096),(140,12765696388745191374922),(146,252569993152190516990543462439),(148,14905419600110310195234),(149,133605361361074),(152,14832853150),(159,1396172513025007638),(161,1324114368627277863),(162,1324114369164148775),(163,8966176068551893704873),(164,133053390495867),(165,1040428282691272873),(167,8966158060200966676649),(174,11142090152090762821673),(178,127008761372879),(180,120410617397402),(189,264949393987766175309473579026),(190,827043686533867342118183862342),(191,10994736881380184383498),(193,129204428857517),(197,120409074057373),(200,20273039392889507552501655679506104354),(207,13355924648408021327914),(208,8966176092744169758924),(209,16242262139),(211,7674642767466340663432),(215,3288653839),(221,3800421136337515970574),(226,96768432914478),(235,1657384041802375185),(239,11437373171306787553299),(240,8523422707028097401039),(243,247607957310063223078939590666),(248,11289920813158069854226),(249,15503843503),(250,31133049948876931300974609),(258,1040445325658275985),(261,1693557976705335380),(264,102816485294234),(266,8966135553749580988598),(268,972877035583225992),(270,1657451112078770224),(279,15705260155),(281,1040432681274720431),(286,589385676195812714046778662438842814054414),(292,12215058489),(297,14430052505),(303,12282159135),(304,34397892210363808763813781283719872543),(311,133603213631631),(316,247606446115881701997610811420),(317,549482590215127054),(319,6715425585332478287929),(322,8929287101596556484765),(333,133605830860978),(346,133603213631566),(347,103375185313601849316196424),(348,1468229559387750471),(349,8966104026902922125513),(354,1058466322915647630),(359,8188231783),(364,1058466323519627465),(366,128107132076235),(369,65289669010057027776749704),(376,923349533773119624),(379,1058466322848489614),(381,23623073872),(382,113260167643228),(386,1616849446132883526),(390,113813212414094),(391,188022327394326),(392,111829881547431942942285874),(393,100066161795102),(394,8412701700842472407194),(397,12483526714),(400,529536854514479726879297405104746829987855),(402,3210102807980673679430),(403,1504246261309063182),(404,1504246261309030414),(405,1504245711217672206),(407,3506298),(409,936862535235256395),(415,103371201177208933120139334),(426,133605830910133),(433,130305953980587),(434,51684530623402246461054990),(435,101250895091998261088796686),(447,188022327492630),(448,284756435391235138336973930506),(451,111829918476942290041921591),(453,102265185116218),(454,12765696388194831515674),(457,549469944556175382),(458,549486986986405913),(459,8188231736),(460,3440762),(462,3473530),(463,73450656103665879947215002),(469,549471593488007194),(479,28723535963),(480,13825089600),(481,27716902971),(482,549502933931933778),(483,517970588104056911),(484,121510397894811),(489,1089991520709853338),(490,3800389610589764501518),(494,119857237172288),(495,127008023134391),(496,247616118703174372530829410332),(497,1504258906229694538),(498,1026942225773822109),(499,1089991520709894349),(502,129205167022126),(503,481918149437308975),(505,1558295504352665629),(506,8670996655768945770638),(507,8188035151),(508,3837283081693209870350),(509,6936839130323467262968684970426378),(510,492781045625906103345155418735741751255054),(511,601694174053358496465939718175),(512,119861197004915),(513,1540278906819895327),(515,549465545972727846),(518,3911169165216524156938),(519,194621209362531),(520,194621209395299),(522,15705358563),(523,16242229475),(524,16242262243),(535,13208337187768711700553),(537,1914087023149891622),(538,13208332681419566997542),(539,128657491189824),(546,28991971419),(548,12322906976431257542670),(552,15638003880),(558,549497984988561450),(559,7464189208565672839403260449718338),(560,1657384041802375215),(561,1058459723630895168),(569,1040450275608510671),(572,601709891897276354259921199168),(573,120407194837142),(581,130568526935393222082887718),(582,91268995096625),(583,14698143901),(584,125907906805852),(586,93696068076206599713513494),(587,111830139842387969061904471),(589,549502933931802674),(592,128657491705979),(595,4501469454986541129742),(602,1675403390463148084),(604,463918595677028390),(605,134706416484532),(610,932341891298746414),(612,549496336056860710),(618,255041945181199821217651351566),(620,4501487472134567878682),(622,128655343706179),(623,1094477526137757862),(624,127008761372831),(626,11437499272096421175334),(627,517946946456313882),(628,1751936541212688394),(629,968388282987135121),(630,1769950939722170378),(631,8412692695292820635790),(632,14315123789751604543522),(633,2312442300355490579888528234397714),(634,1823994135250616330),(635,1842008533760098314),(636,15089887043596923011106),(637,31435871731116696058249230),(638,1400676665629884454),(639,3514655),(640,3547451),(641,114363102060686),(645,188026622500946),(646,3547423),(649,14499591230488700059682),(650,14647165183078376472610),(651,14794739135668052885538),(652,14499591248083033849922),(653,8188125240),(654,124807254859944),(655,411078048925814595148352666896638757109794),(658,3186987),(660,8929264587446643253417),(661,125908511481958),(663,4501469454986473979918),(665,113813011087535),(667,963869287847886934),(669,1058472916629209118),(670,66498963705999737104867476),(673,127008761258150),(674,3547447),(675,118761685827743),(677,1053962170176331806),(678,1058448728514674833),(679,16443400371),(682,3547457),(683,188030850195478),(684,1982578),(685,3187043),(686,1089973376687325334),(687,12064621012759039246370),(688,14942313105852063088706),(689,1089998115900416159),(692,549486987993079839),(693,125359158403281),(696,3481935),(697,3514703),(698,1657384041869484079),(699,133605361385687),(700,414378999843176470),(701,3449175),(703,3514711),(705,3416411),(707,3514715),(708,113260301525022),(709,8929215044004330766538),(710,129207784661197),(712,8929291613443661979830),(713,856725237389638830773229846554),(715,100617059385495),(716,7969817691493336531089),(717,16442671160),(718,8966135553199758074039),(719,827014676889565655717609332750),(721,986391685037899935),(722,66196326467762455615684750),(723,6494033123002691993736),(726,3416427),(727,3481963),(728,12765845024025569017930),(729,32947139713123221101887532),(730,113811266068646),(733,12282224785),(734,1040456873416392902),(736,14429708433),(737,8523422700980246069390),(738,3449203),(739,3652689537967054798858),(740,2842746),(744,15503999119),(746,1040455770481967273),(747,11437373169657520209951),(751,133605831123122),(752,7505090787060779112545627602010162),(753,549495785227149334),(754,113810125045905),(755,12618554848791562289174),(756,13356171447),(757,13577839586018541125680),(758,8670996655769617293516),(759,100617193595030),(760,16617114724944771795730637837180223498),(761,10201727041),(762,12685107358),(763,26297162157915291007500302),(764,1058470170803519662),(765,1490998),(769,13825605710),(770,1753174),(771,1062978719843836079),(773,13208386729563971575887),(774,990895282718982284),(775,8188035152),(776,10470227992),(777,102266795671609),(780,69521130762090233232277518),(781,12483493946),(791,549456198714441742),(793,8412701696994047139994),(794,264946674421302480245042307086),(798,8633859946850014077069),(799,120410080534685),(800,1504245710948802574),(803,1540287703248683087),(805,1040455770481934478),(816,73148646144809535443304474),(817,57494019740243527650829410720255557658),(818,1062970472500002995),(822,468405151263408150),(825,1094495670428688586),(826,129207314809039),(830,8486322015906839584791),(831,127008761389254),(832,1441187618913452079),(833,127007553347729),(834,1058459725644046478),(835,14564376781),(836,103916332564659),(837,113643233369844494035910722),(841,1053962173465305230),(842,1026940026280878283),(843,128658230165627),(845,133056276414587),(846,916148777717380262761916268594),(850,133053390217280),(856,6899906536318566621334),(873,2809978),(874,13893034128),(876,125908712636539),(877,133604018970807),(878,10671562889),(879,119859250921595),(882,114912791191752),(883,134156257820765),(884,1040455771018895529),(887,1035947773545898086),(888,16617114680372280514600235897001795594),(889,10604445761),(891,1026937277300465809),(896,6641625099887354978334),(897,1094495120404390089),(898,1094498968359354550),(899,11678122033),(900,128652524994625),(901,1504246261309063238),(902,183623744045126),(903,127558852665527),(904,28253782119),(905,113813011112078),(906,1026938926232289433),(907,126453501706305),(908,184175177629744),(909,3383655),(910,197367639392326),(912,133055538471123),(913,3449209),(914,3088753),(915,63778587279408),(916,11142315338119512449038),(917,1094503917638443206),(918,14497276047),(919,3383418),(920,1053962173465280654),(921,1026940026482163865),(922,1040455771018879146),(923,1035947773545414712),(924,8634112156672665083962),(925,25233883239),(926,1540294300586926102),(927,468430990793441318),(928,4501487471584208085018),(929,134155183431741),(930,1053962173465026702),(931,3481959),(933,15704719466),(934,1058466873409683663),(935,1026937277166223559),(936,932355637073027214),(937,1058448728514674830),(938,11142297321521979711530),(939,91277847448039477437923375),(941,1094478076094898346),(942,968374535870169230),(943,1396151622304153638),(944,968376734893449369),(945,1540294300586926150),(947,118209782366383),(948,1044962122311065775),(949,103914385440826),(950,102816283861146),(951,12148154542),(952,3514721),(953,2744623),(954,3449143),(955,3416379),(956,517964540790104090),(957,120410416455834),(958,3481903),(959,1396217593001721878),(960,133605361377423),(962,824258249557745814),(963,3383639),(964,12282306713),(966,1932107468168159302),(967,3547439),(968,120409073991837),(969,1040432131183337622),(971,100615985504398),(972,14315123807345938333762),(973,16309330098),(974,1035947773546405952),(975,104576584920183399508426778),(976,932341340804694166),(977,1094504467595583658),(978,3383631),(979,2941271),(980,3039354),(981,1044962120432017583),(982,1040432130981970062),(984,196819494158374),(985,1026938926433427615),(987,14429708430),(988,127248408100490533937799206),(989,3481969),(990,15638143153),(991,127007553347726),(993,3022970),(994,1058442131310518414),(995,1053962723422486682),(996,8486484158686758821927),(997,103366643761203),(998,93698687838114343968661542),(999,102816753819802),(1000,127558851780647),(1002,206715904237624),(1003,6862832853051513225232),(1004,11142315338119445266446),(1005,1053944579131490446),(1010,13208332681418425950255),(1012,1058466322848465038),(1013,118211795869846),(1015,202317052108817),(1016,411077715929231053555777641852316439298066),(1017,1040432681274695830),(1018,1302682),(1019,13893034143),(1021,1294480),(1022,111830139837875022511693879),(1023,1026941125658230984),(1026,842269349196808334),(1027,96218677321870),(1028,11585073225236054728730),(1029,109411771653779054783848495),(1030,25234841656),(1031,15638003897),(1033,3449191),(1034,183623744045070),(1035,14430126247),(1036,3837386685927263911974),(1038,99517681959056),(1039,118211594543254),(1041,1053968764360220736),(1043,1094477526070509718),(1044,927828388952268815),(1045,118761685901462),(1047,1094498968963555482),(1050,247615514129579597174357114890),(1051,130307833036971),(1052,10671562897),(1053,127007620407462),(1054,8634067138824709456076),(1055,11812593815),(1056,70730204169238078947467406),(1057,1026938926433222798),(1058,1040449725517127830),(1060,936862535235395729),(1061,10551893420373029634070),(1062,133605831155925),(1063,1099011914909311159),(1064,120407194837134),(1065,202317388120143),(1066,196819494387782),(1067,13355929156955920621615),(1068,2941275),(1069,127005405601937),(1070,2028466291749552967052931537059858),(1071,1058449279075868826),(1073,202317387915312),(1076,471007626116469870107112967513624864309270),(1078,127558852329543),(1079,14497276114),(1080,13960339658),(1081,1058466322848006215),(1083,14698373279),(1084,133606435258599),(1085,15571149026),(1086,14430126223),(1087,15503999081),(1088,127008761307311),(1089,8670956117324985524369),(1090,119861331804371),(1091,69823878784447326914224270),(1092,127007485976746),(1093,13651612998738408783922),(1094,2744442),(1097,91277847339953085911261201),(1098,1094504467595583690),(1099,8670987648019868377263),(1101,936858133631975564),(1103,7305658334849832984718),(1104,11745353878),(1105,11745353881),(1106,11812593834),(1109,98967590600768),(1110,1040445325658235025),(1111,1094503917571063974),(1113,1094503917638443174),(1115,8375664084311025746090),(1117,101717040857255),(1118,121510666354899),(1119,129207784399021),(1120,4501523500381562552346),(1122,12322906976431257542726),(1123,1089973376687399062),(1124,247615514129579598823826194466),(1125,11208482958),(1126,1058470170803527855),(1127,1892581),(1128,113811198918822),(1129,127008761053359),(1130,96768768680081),(1132,202317388111920),(1133,104584701487576381735493663),(1134,990912328639144093),(1135,15638143161),(1136,13208386729564038815782),(1137,224308023345251),(1138,1360122824748253222),(1139,127008760987814),(1140,1040432130981437511),(1141,100615985512601),(1142,8707921672960638042284),(1143,68623707732133950362928850439198228514),(1144,101167352111263),(1145,120410080764061),(1150,8412557571359201657000),(1151,206715971493944),(1152,1099011914909573335),(1153,1914087021606346799),(1154,13825605713),(1156,12349530255),(1157,11437499272096421175318),(1160,927840490828922958),(1161,1089973375009251358),(1162,128655343706227),(1163,1035926881885814886),(1166,11437373169657520111647),(1170,101716705263788),(1171,12322888959833724805134),(1172,12550660253),(1173,28253683768),(1174,8188133432),(1175,127008761110703),(1176,96217939001489),(1177,932347937874485393),(1178,15680281961188467425322),(1179,183632065585166),(1180,14351864159359312584731),(1181,1094498968896454834),(1182,111829881506892948957519927),(1183,3407994),(1184,3539066),(1185,87421509361679),(1186,549472143847866394),(1187,1396146124410445865),(1188,13355924648405873582125),(1189,122406174417886809864421391),(1190,129206173704365),(1194,842269349196734606),(1195,824254950418817166),(1196,990887036314665105),(1197,15369650290),(1198,8633923006042299809964),(1199,927820692370874383),(1200,3080293),(1201,6789217056979600720008),(1202,990891434361176217),(1207,128658095661223),(1208,1099011915513651410),(1209,206715165876279),(1210,87421510426769),(1213,14942272563558670942235),(1214,65288709684773107883229320),(1217,1294492),(1219,102262836715584),(1220,1026919682966642856),(1221,108203104088588605979025455),(1222,8633913994994351669371),(1224,1053944577990287390),(1225,1504258906229694478),(1226,981886983952359454),(1229,981883686357368922),(1230,810742502202146832),(1232,1294488),(1234,13892837529),(1235,1040450275608486038),(1237,9664077871),(1238,981886983012835344),(1241,9003065071243036688555),(1242,8670987648569691291822),(1244,119859250683968),(1245,13825720398),(1246,120410617389210),(1247,15436333158),(1248,1035945575864393792),(1249,1876126),(1251,8080642281021287686286),(1253,1089990971021189270),(1255,14630469663),(1257,14631026778),(1258,15704768618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564823,get4 s2564823 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564823 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c4ac88fd04d1 0x2cc1eb83dd029a 0x46400d80b1017e 0x18742c3801d071a) (w 0x44c1ae8107065e 0x98436082f90d72 0x1b0c12f82e50d7a 0xce419b833b0092)) (q (w 0x1e3419740b38092 0xb1408cc6b90226 0x2f212fc6c30092 0xe0c23b80ab0042) (w 0xaa42f687ff08ca 0x41c30e81190d7a 0x1adc342825f065a 0x5c02484170d86))) (q (q (w 0xaac16582bf001a 0xe743a38854801b 0x1b040d1840b0043 0xaac16586bf001a) (w 0x3636186b70166 0x3600687f70ca1 0x1942055c7f71341 0x213405340b38b76)) (q (w 0x23c00e898300fa 0x81404f84150c3a 0x1bdc22987f70ca2 0x17b43ce409f8d7a) (w 0x7403e80a7014a 0x26844c188ad011e 0xc7c15a87f70d7a 0x41e1f2874c817b)))) (q (q (q (w 0x1bdc04f80bd0d81 0x1cda04fc6bd069e 0xc7c3df82b50cea 0x5c00c82370476) (w 0x34024809f066e 0x2840588740817b 0x105417f87db105e 0xa8c05e86c1020a)) (q (w 0x1efc18f82b50d3e 0x6411c81e510e2 0x3404f8337002e 0xffc05940bd8092) (w 0x1b043ed86b90142 0x2f415482f505e6 0xafc00c80170472 0xad404f8871066e))) (q (q (w 0x12435e831f001a 0xda408380cc801b 0xe3204fc29f07ea 0x203c48440b3817e) (w 0x3363e18486817b 0x372006c00d0da9 0x1fea06ec0c90196 0x37600680dd01fe)) (q (w 0x1fa207fc0cb01fd 0xb2c387883b017a 0x2f617c887102b2 0x6400b86b108d5) (w 0x2f43f483d3082e 0x12418f82b505f2 0x41e1be80a6817b 0xa1207fc0ff1305))))) (q (q (q (q (w 0x3fc0c58791106e 0xc7c15a83e7017a 0x125c37040bd81ba 0x108c20e86eb0df6) (w 0x2c08940dd8226 0x8e40b688fc8017 0x1d3a07fc427046e 0x166400d86870712)) (q (w 0x7740978161003e 0x74047806d034e 0xa9401941198092 0x46436a40338266) (w 0x3cc4df41198156 0x46419d80f383a6 0x33c08980ab1072 0x28436a80bd001a))) (q (q (w 0x33c45680aa819f 0x93411840cf8daa 0x1bb208cc98911fa 0x46437186fd0ec6) (w 0x74413801b0556 0xcbc2bf80ab011e 0x255c0e389550016 0x33c0a988d10a9a)) (q (w 0x2f636a8049017a 0x13aa067c00f0a05 0xb2438a86f705e2 0x16ec4e1801d0092) (w 0x258a08cc08f0fd6 0xe1403141a7849a 0x19c37b807d014e 0x18e2d3802f034a)))) (q (q (q (w 0x6c03e82bf0751 0x4dc0a6801f0b32 0x260c4e181a700c6 0x12400e81190fee) (w 0x41a00fc08f0daa 0x6ac27140638706 0x2632083c28701d2 0x28208cc12f0266)) (q (w 0x7c055414d900e 0x2ae04d881e803f 0x6ae0e581d30389 0x192a096c12d1039) (w 0x239a0e2c5d102ae 0x11420eec43b02da 0x231a0b7c2e102de 0x1a240734205811e))) (q (q (w 0xa0c3ad40e783fa 0x9360d189408463 0x1d4a12fc2b3061d 0x1c2a130c015001e) (w 0x20c434426d875e 0x83c3c9408386be 0xbe41648532850b 0x5ac0b0843c853f)) (q (w 0x99c0d288b6855f 0xafe0aa81c30466 0x10f419384410e31 0xb942ff8013068e) (w 0x59c47e894d03b2 0x72c3a980350d7a 0x55446886b50386 0x5543a98909030e)))))) (q (q (q (q (q (w 0xb042cb87928583 0x110449642c1830e 0x5c457843d0d4a 0x5543c982330476) (w 0x66c27842df8582 0x140449c848304b6 0xf0c4a083ab0b6e 0x5c4220892d0496)) (q (w 0x5c2cb81cb087a 0x8042ae8203107e 0x55435d86b30cd2 0x156416f81e50d3e) (w 0x1902100c2c10d4a 0x158c3284203911a 0x1872100c2c10402 0x19e41608201040a))) (q (q (w 0x22ac0d487a28403 0x7dc469816b1312 0x55435e88b30826 0x6a633c820105be) (w 0x10640aa852911cd 0x20fa100c6790352 0x60447e80ff0dd2 0x1da40aa86bd0402)) (q (w 0x3fe33c81a90832 0x106407f81dd0465 0x3fe33c81550352 0x3fc0d484190e69) (w 0x23a418740ff8cf2 0x80e15582028403 0x92e33c80510ff5 0x41410186d50d69)))) (q (q (q (w 0x5ac0b387ab09be 0x17fc07f81a903c6 0x92c0e387ad033a 0x1ad20f1c67902aa) (w 0x19440068037806e 0xd43ed8827012a 0x78c2ff80ff0352 0xda101c67902aa)) (q (w 0x2643d58651058e 0xd40e385ef02d6 0x7dc3b3403782aa 0x80c01b88ab0497) (w 0xd43d681c7033a 0x19e40aa85ff03c6 0x92c07f403781fe 0x19e40ec81db1156))) (q (q (w 0x15fc100419d806e 0x67435b832f125a 0x8cc087807f0476 0x76c45581f70f26) (w 0x3fc0d4867903b2 0x19e401b885b006e 0x1d0406a83ee806f 0x238423f840681ab)) (q (w 0x15620cec39d0e8e 0xf6c3cc41a9915e 0x9b417d41e387b2 0xc84464832a8403) (w 0xd0419e84050f32 0xcbc2c387710402 0x178a100c2b306b2 0x12c101c0fd00fe))))) (q (q (q (q (w 0x802119c5f30de6 0x8cc30b832f0ae6 0x806313861f0c2a 0x1bcc10085c10c45) (w 0x170437942018be6 0xcf417d42338be6 0xfc40a424b87b6 0x5445787da84db)) (q (w 0x24c402580c501fa 0x92c41a826d0c2e 0x185415582ad1192 0xd742ac86f30c4e) (w 0x1014012810884db 0xb06176870b0656 0x1c2c1a0833d00c1 0x2254269897080c3))) (q (q (w 0x18417282eb0c5a 0x15fc2c3826d0582 0x1cbc197858f0ae6 0x17cc30886270c2a) (w 0x1564100862b06ae 0x186119862306ba 0x184437989290dbd 0x3f428586228403)) (q (w 0x1bcc197857f0b82 0x80403086f3008a 0x226a030c5f3075a 0x8ce1a7830d0062) (w 0xc3c31582b108bd 0x4242298559115e 0xb9417f83750f3e 0x33c19c833b0dee)))) (q (q (q (w 0x18a4313861f0466 0x5400b807f075a 0x170407e80b10c46 0x16dc2bf85870bca) (w 0x1884026872f065e 0x18441d6820100c2 0x1bca030c5f30de6 0x1843128611091e)) (q (w 0x14b42bd83fa8403 0x24440cf899a8467 0xb06256855884db 0x119423382e506c9) (w 0x7d61a381f485bf 0xb8623684af09c5 0x5bc228816d015d 0x121c147892c82db))) (q (q (w 0x1cbc2db844b0686 0xb9e100861c851f 0xc9a041c0b90105 0x1e8c2ac42f390ba) (w 0xc361b5855885eb 0x15620fbc1f70ab1 0x12a42ac41f983f2 0xcb625585588643)) (q (w 0x12ea19ec4130ab1 0x122420c43418912 0xd3e25285588687 0x7fa1b2c49f0ab1) (w 0x12241b841ff8912 0xdc625b855886d7 0xdba1b4c3690ab1 0x12241b9436f8912))))))) (q (q (q (q (q (q (w 0xdd6251855886e7 0x105a0fdc1fb0ab1 0x209c2ac437d8912 0xe263958558870b) (w 0x158a1d4c5df0ab1 0x12242c543ab8912 0xeee4268558875f 0x156215dc2bb0ab1)) (q (w 0x12242ae4215842a 0xf4e43c85588797 0x15621eec5770ab1 0x213c2ac43e79202) (w 0x104e3ad855887ff 0x156220bc4df0ab1 0x1c142ac429b8536 0x117e38185588833))) (q (q (w 0x15621aac3550ab1 0x12244e544759276 0x125e244891288ef 0x1562046c08d0ab1) (w 0xe7c2ac449f8ce6 0x128e3dc8558873f 0x198a252c8b30ab1 0x12242c844a98912)) (q (w 0xad615a85588957 0x1782256c4890d39 0x122405444b78912 0x12ee24487208153) (w 0x68a089c4890225 0x4ac2ac41a38912 0x9be13785588257 0x1562263c79b0ab1)))) (q (q (q (w 0x53c2ac44d38db6 0x137e2448660829f 0x1a6a0a4c4890291 0x11e42ac44eb8912) (w 0x51e0a3855888f3 0x1562118c2310ab1 0x1642ac41a18342 0x6000855880b3)) (q (w 0x81206ec48901b9 0x16742ac42058912 0x27e04f85588a07 0x3fa283c7810ab1) (w 0x122412640ff8912 0x122602887b6849b 0x24d2284c40b033d 0x2382285c39d0816))) (q (q (w 0x262c34645298886 0x182298c6af0d5a 0x14ce45580618236 0x1afc360898b0d1d) (w 0x14fe0f687408a6b 0x1cf22a4c59b0659 0x117c372454d8da6 0x794196445f893e)) (q (w 0x26e408e89ac8ab3 0x18dc081864e8abb 0x2474272864e8ac7 0x162e1a482fa8aef) (w 0x446173811b0221 0x164635f81170c89 0x16560d688390e0d 0x10de0898001086d))))) (q (q (q (q (w 0xd1447783790c8d 0x12bc2ac45978f0e 0x16661bb86468ab3 0xf122cdc68909c5) (w 0x10ba1adc35b06f6 0xd7415b42d585aa 0x10be06188c086bb 0x9a4071821303fd)) (q (w 0x1440ab81c88427 0xd0c0e2459d830e 0xa422cec0a10b3a 0x15322d3c9410aaa) (w 0xbe4232454d8226 0x12e22efc429084a 0x1a6448b827f0282 0xf9c1ff853707a6))) (q (q (w 0x4bc45584270856 0x181c0508133026a 0x177c36b8429084a 0x1ac49480328973) (w 0x267401a80410cba 0x233c48b81f509aa 0x109430380a103a6 0xa941a988ab0852)) (q (w 0x177c36b83450542 0x4bc09a81330a6e 0x32c04a80f88067 0xce01986991386) (w 0xd402089c70cb9 0x181c05081d305be 0x4bc4558429084a 0x1b5c1a28133026a)))) (q (q (q (w 0x1e3c245406b8bbe 0x9fc0b884430eaa 0x233c48b814108ce 0x12e4019806b0d32) (w 0x109430380a103a6 0x4d409788ab0852 0x18fc32140338266 0xc9408b89c305ca)) (q (w 0xf4c1a289170566 0xd5c0fe801f0dae 0xf9c263895b0a6e 0x10ac212803309d6) (w 0x4d409788ab084e 0x1fd44e140338266 0x1b64263846704ca 0x10a421280330226))) (q (q (w 0x28406587a08067 0x1fc0a0865d0dae 0x8a411385d70c8e 0x17742e985450f0e) (w 0x22ac13f84430986 0x4bc09a81330a6e 0x43c0f289170d32 0x4bc099869707ce)) (q (w 0x68c1ff895b06ae 0xcc08c84250856 0x131a019c8cf026a 0x18a2035c13503fa) (w 0x46c4e1869911d6 0xfbc26c81ed0162 0x4cc09a812f1156 0x101a04ac0a10066)))))) (q (q (q (q (q (w 0x109c212843b0272 0x4bc45581d30066 0x1bb208cc133026a 0x138c1f5812912f6) (w 0x9cc13a8643027a 0x45c3a0840704e2 0x5e408c891707de 0x10ac21288ed0df2)) (q (w 0x1b3433784290836 0x131c0f286ab0066 0x4bc45580a103a6 0x270a08cc133026a) (w 0x245c28d823b11e2 0x4d403581190ed2 0x109c099812f084a 0x31c498406b8066))) (q (q (w 0x4744e18643133a 0x4d409788ab022e 0x228c29941198266 0x4cc09a812f1386) (w 0x1de208cc1190dda 0x245c376831104ae 0x138c21d83d707d6 0x190c13885c50272)) (q (w 0x45c04a8399080e 0x10a4213842b084a 0x4bc45581d30066 0x2840bc8133026a) (w 0x1a6404d8476827b 0x101c2d6814104da 0x74c019840b127e 0x4cc09a812f1156)))) (q (q (q (w 0x7d637180a102f2 0xd1447287731189 0x10e436b81390556 0x7d437a852b0876) (w 0x22ac21384250dda 0x5e40998135025e 0x4f609e86e30142 0x190c13883eb09c5)) (q (w 0x1be409e8117012a 0x10ac212811911da 0x4d409788ab0852 0x1ae03586ab0266) (w 0x138c14181170c85 0x1ac45584290856 0x25609781350266 0x123c321411987ae))) (q (q (w 0x4bc45581171386 0x124209ec133026a 0x252019c1190066 0x4f415382a507e2) (w 0x24cc08e8608812b 0x1ac01980951386 0x4cc09781351156 0x1ae369837e8067)) (q (w 0x1ac30240958cae 0x1aa08cc35700fe 0x1fec37b83690346 0x1fa4302835700fe) (w 0xcc0078017019e 0x2844818650825f 0x26541bf82610afa 0x1fc32f80950886))))) (q (q (q (q (w 0x25600b80150352 0x16042a2877f015d 0x434347814106fe 0x43435f40af8c0a) (w 0x1fc13080a1015e 0x14f2004c009013a 0x242b1810d0ed6 0xdb41c1835709a2)) (q (w 0x7c00b80150352 0x4bc44288bd06e6 0xbfc04a807f00d6 0x5c19c836d0546) (w 0x1814067833b001e 0x273c097837306ae 0xdb415182ff012a 0xcec00780170672))) (q (q (w 0x18140978373019e 0x2444d0400986ae 0xd439840098012 0x2560f2832080d7) (w 0x27600480970231 0x24c08889330dbd 0x2760048089013a 0xce404e83cd01f5)) (q (w 0x260048053002e 0xa8c1f4836b0119 0x27601982a8811b 0x1cca057c0330d29) (w 0xcc38a40cf8066 0x4be01985bc8233 0x4da099c03309dd 0xcc2b541358066)))) (q (q (q (w 0x4f601983e4826f 0x1eca0fac0331085 0xcc2e142298066 0x9b6019831484af) (w 0x23f213fc0330ffd 0xcc31942a18066 0xa96019839e8547 0x1bda153c0331311)) (q (w 0xcc0f042a98066 0xb7e019888683c3 0x11e217fc03307e9 0xcc0d043118066) (w 0xce019809e8343 0x155a04fc2f30651 0x1172179c6c7010e 0xa6414a80a102f2))) (q (q (w 0xc56350845309ba 0xdae2398009134d 0xa5c14c84cb0ff9 0xa5c14a80b286db) (w 0x43432940b389a2 0x1acc1cfc87706e7 0x1f921e9c4cd0d92 0x1d7a1f2c2990526)) (q (w 0x16c436443e78f96 0xa5c14a85a30fea 0x9042d3827106e6 0xcbc22e858702e2) (w 0x1acc0e98299052a 0x269436243d387a6 0x434386861f0ca6 0x15c414a82930236)))))))) (q (q (q (q (q (q (q (w 0xe7c08943e9873a 0x1f321cfc6b307d2 0x1514340875504e2 0x21542d585550f1e) (w 0x74c14c82930282 0x1c9425f43e98482 0x13c4220820d0906 0x1b2c09c813b094a)) (q (w 0x21fc24143f18cd6 0x74c1f385410f76 0x1b3c17a846d067a 0x14941f8867b07d2) (w 0x64c17a817f08da 0x74c12a800302e2 0x1b441f486cf0482 0x12fa001c2710cf6))) (q (q (w 0x79419084af10fe 0x1dd4391833d044e 0x4e440684a485eb 0x14b417ac72305ea) (w 0x174036860087cf 0x24ac2dc84870676 0x239c220816f02d6 0x6d409c8035094a)) (q (w 0x74c00183e70366 0xfa4367833d0482 0x154a001c6d10cf6 0x74c001829105ea) (w 0x19ec1f486cf0482 0x19ec1e986b30da2 0x5440d44003873e 0xa4638e83e480bb)))) (q (q (q (w 0xe7417ac5710e19 0xa54149870c873f 0x1b24268839e87a7 0x1b3a1cfc2950526) (w 0xe7c10a833d0522 0x19ec10f82950526 0xc18a86d10d42 0xdb426587a88523)) (q (w 0xc350829106db 0xdb61b686a08523 0xa4c06f439f8006 0xfa636383e7852e) (w 0xfa41f8c2f50af9 0xa4614a82930522 0x1b3c364833d1369 0xcbc1f286d109a2))) (q (q (w 0x1a8433d8315073e 0x15fc14886c50006 0x13821fac57d0e8e 0xbdc13f43ff867a) (w 0x13418682f90817 0x1fbc26886010d92 0x1c6c3a385b7073a 0x1b1c1ff86cf07ca)) (q (w 0xe7c1fa86d107ce 0xc350867b062a 0x7821f3c2910d8a 0x78619e836b0776) (w 0xbe413f82d90575 0x161c05986c9061a 0x78436783e50b52 0xe7c1fa86d105e6))))) (q (q (q (q (w 0x1b141f38653062a 0x19ec00186a10522 0xbe415d827e8007 0x172405941e1861a) (w 0x784364829189a2 0x98441541e18d42 0x1cc20f0c00303c2 0x78439682c907ba)) (q (w 0x154164813283c3 0x78400184150776 0x98402a81f48267 0xa7c36441e18006) (w 0x4cc0f086a10522 0x8a432941338006 0xfa2099c0030266 0xa6414988550f4e))) (q (q (w 0x2332099c1330d9e 0x840d1811305f2 0xdb400182990526 0x86367813306fa) (w 0xa4c099c71d10a9 0x1b143678299052a 0xfc417940218042 0xa54149859d0ca6)) (q (w 0x7860018021035a 0x194c114c10d0d65 0x132c35081e10912 0x222436241e18006) (w 0x1a840c381e104c3 0x8400184cb0346 0x22fc2ea813483c3 0xa4619e818706aa)))) (q (q (q (w 0x15c41e988810d89 0x1b2410a83e90afa 0xcf414886a109a2 0x1fea10ac003043e) (w 0x32c13281c9008e 0x55c0e2834f0f8e 0x1334364800303e6 0x85436884dd021e)) (q (w 0x982065c02103c2 0x32c19741e18e1a 0x61e0c38888842b 0x1b4422e81711111) (w 0x8414c8295030e 0x61e1b680030196 0x61c130c70d0d89 0x8542b982950526))) (q (q (w 0xcf44408002830f 0xa4c1308021030e 0x61e10a8573052a 0x1b4422e817103c1) (w 0x32c10a8573030e 0xa6414a82930042 0xd1419240038006 0xa5c14a82930043)) (q (w 0x1a420c3c6c70197 0x1b140f0c003003e 0x1b3a065c6c70196 0x15bc409885507be) (w 0xa6414a82930e1a 0x32c18680030d22 0x85405586c4842b 0xc34880cb061a)))))) (q (q (q (q (q (w 0x1b2403086b28157 0x26c34840618156 0x1a420c3c1870006 0x61e0c38003056a) (w 0x1a440c381590709 0x4cc36741878006 0xa6414a8293030e 0x4ce0018691056a)) (q (w 0x1b1411480530ca5 0xe3442c8854830f 0x1d7412b80b10d9e 0xa6414a82930132) (w 0x13440018691052e 0x2ac36481330d42 0x8560c380cb0d8a 0x2154367809b04ad))) (q (q (w 0x194c05985850e8e 0x1b140658187042a 0xc34882990526 0x4cc35080ab0d92) (w 0x2cc17a85848197 0x2ac36482950526 0x2ce06581330d42 0x2c4030808b01e9)) (q (w 0x1c342b68583071a 0x134414b82950526 0x2ac36481330d42 0x1a4405986530196) (w 0x134444640618006 0x2ac36481330d42 0x32c03080350656 0xe82030c2950526)))) (q (q (q (w 0xf2c40b80190976 0x26403080c7018a 0x26407c80030d22 0x1b12001c0030d22) (w 0xc36381e10042 0xe14b82950526 0x1acc00181170c75 0x1ada001c6b306e6)) (q (w 0x15a4302402189be 0x17da030c2ab058e 0xd9c19583b9077a 0xfc27440418082) (w 0xcec19940998006 0xeb42a640ab8212 0x32e140826a8167 0x48409384350ce1))) (q (q (w 0x42600185f081eb 0x49e1978573013d 0x5ea099c3571115 0xc002417b8006) (w 0x61e00184f4800b 0xf820f0c00309ed 0xc2b042158006 0x95e00187988453)) (q (w 0x13a2130c0030a31 0xc27642818006 0xa4e001868a8523 0x1d214ac0030fe1) (w 0xc4a540758006 0x79e00181e6852f 0x8f214cc0030b65 0xc378423d8006))))) (q (q (q (q (w 0x78e00181e2853f 0xe4a001c0030b2d 0x1a3a15dc3970ab2 0xbc2163c69f09ce) (w 0xe40da42d9803a 0x125426041d183a2 0x26c0fa42f18482 0x96c015825c83eb)) (q (w 0x97614084f08057 0x1a7a179c33d0831 0xa1c07442f58716 0xa2c12d4315805e) (w 0x25043ba85011216 0x142a12dc1ed0732 0x3bc39e419d833a 0x9ee159827a8657))) (q (q (w 0x1a7a142c2850fe5 0x86205fc6b9017e 0x272199c091003a 0x83c196434f80fa) (w 0x7cc050420f8436 0x4d41ba810683e7 0x42c941078146 0x64c2af82b88003)) (q (w 0xe5c2d382d3041a 0x904090813b125a 0x44b081b7036a 0x161c2e9878f0652) (w 0xcbc39789410ae6 0x8da000c035094e 0x1e240d38239020e 0x26ac48280010bf6)))) (q (q (q (w 0x4543018011000e 0x1d842ae840106ae 0x21f408a808d08f6 0x3e405885470232) (w 0x228c0508097071e 0x60298013008a 0x192022c7170d7d 0x3f2029c06d0632)) (q (w 0x24a000c0970002 0x282000c0010b82 0xb6406740658fb6 0x424f89a10ff6) (w 0x268204bc50707ba 0xf7404b813d074e 0x4f204bc0011306 0x44d0898304a6))) (q (q (w 0xc742368862820f 0x1cbc2db887d079a 0x25c0a480491376 0x41c03381cb0192) (w 0x260c067803100de 0x43fd89a1003a 0xae600085f48233 0xcbc2b989370545)) (q (w 0x46407282b90292 0x19c01a80491376 0x25c1d380cf0062 0x1fec00e8983020e) (w 0x4d204bc0011342 0x1bc0728167034a 0x4d416182e281cb 0xbe018802f013a))))))) (q (q (q (q (q (q (w 0xbc083c72d00cd 0xccc05380ad00fa 0x1fec048801d012e 0x25e00089a11306) (w 0x43fd801d020d 0x2682083c0011342 0x1f401741198002 0x7419980ad014e)) (q (w 0x41c08c80910ff6 0xbe00089830002 0x6dc29684430945 0x26fc2538141086e) (w 0x11c05081cb006a 0x41e20080010ff6 0x9bc11b80d101c9 0x1ef421e81070bf6))) (q (q (w 0x100400980110122 0x21f4046876f012e 0x19c023806f0092 0x260c0678031003a) (w 0x2684000802f0ff6 0x43fd40118002 0xbc00e89a0805f 0x59c153402f8002)) (q (w 0x942018c1c70392 0x138c1a083750472 0xc40b38925034a 0x23400c831700a6) (w 0x21bc39683a1013a 0x29c03e82a904a6 0xbc0088333015a 0x268404887fb1306)))) (q (q (q (w 0x3cc16340198002 0x235421e81490142 0x93c0b3816308be 0x85c141813501a2) (w 0x38407480b104e2 0xcec05188df062a 0xc6415481371306 0x443fd83a5019e)) (q (w 0x19e00089a10032 0xcbc2b9844913a5 0xd423489d50942 0x1fec46a80530312) (w 0x58400d406f9376 0x9b409a806f00be 0xcec06d8283050e 0x1ec3fd83170552))) (q (q (w 0x17e4d08983014a 0x11944df822f059d 0xd041b2830d0cfe 0x1ec02f84e3095e) (w 0xbc1cd8067014a 0xb6c09b80911306 0xe940678317015e 0x44d080190022)) (q (w 0x138c257872680bf 0x72c09b83170676 0x33c017887d00a6 0x17c1d182cd137e) (w 0x1fec4d080190122 0x20a2033c0110002 0x52405084a701e6 0x39c09a832d03b6))))) (q (q (q (q (w 0x2942fd807b01b6 0x1fec4c189a10bd2 0x4d2037c9bf0396 0xa1c037821702ce) (w 0xb3403384d70506 0x17c43e83a300a6 0x2444c1802f0676 0x1fec1d282a9026e)) (q (w 0x268400c80cf0632 0xcd2000c0110002 0x40432740118552 0x70405040198c6e) (w 0x17e02780a0805f 0x5242658019130d 0x1a0c16588408033 0x1d2c41c870880cf))) (q (q (w 0x3f2037c6c113aa 0xa6203dc0570012 0x8241c9407d82e6 0x23611485cd096a) (w 0x572048c1ed0459 0x604050409782be 0x29640280a08147 0x29e05f87790d71)) (q (w 0xb52057c1c50141 0x33e46481e111c6 0x1dd42bd82f106fd 0x61c29140d18e46) (w 0xf405d862e81b7 0x90c0a185210522 0x15140f6890b045a 0x3442f340e19282)))) (q (q (q (w 0x21c04840e58af6 0x39e04380b28123 0x60a074c0310fe5 0xa14074410183b2) (w 0xa5c29c40e982aa 0xa2c1c9410783e2 0x27a08cc1ed09ce 0x18141a2832b07b2)) (q (w 0x1434041809f8002 0x430285871282 0x29c19785730afe 0x1aec33481130d6a) (w 0x7c35c80010c0a 0x39c2fd40a7821a 0x1ae40008605014e 0x3a405040a7821a))) (q (q (w 0x4de0aa87da81d3 0x12942a1834f02d9 0xc3a0aec1a1067a 0x49c077803d0212) (w 0xd1412582fb07b2 0x161c041872f0b1e 0x2504286832f0afe 0x19a435a80010c0a)) (q (w 0x4344dc86b90d76 0xd43a8812e807b 0x21c084c62f00c2 0xcf43fd801f0bf6) (w 0x26e405f80a701d6 0xf40008605021a 0xdfc1af8106824f 0x1d0426c80ef040e)))))) (q (q (q (q (q (w 0x10b410f803707fa 0x14043c780010c0a 0x41e197857f1282 0x21c317806100d5) (w 0x1ae433481070bf6 0x181449f85ad0d82 0x1a7c01e81270002 0x29c08680bf1372)) (q (w 0x29e0c38526807b 0xdfa083c36905e5 0x212c05883d106ae 0x49e197857f09fe) (w 0x57e15e83510661 0x240b0c01d00c5 0x57c09e874d075e 0x16340ae400985f2))) (q (q (w 0x25f20b3c33d02b2 0x2d400a81510536 0xcf42c681a102ba 0x268401e801d02ce) (w 0x2d607587fb1306 0xb941d78161079d 0x20a4093832700fe 0x15cc07587fb1342)) (q (w 0x430286b5065e 0x100c1b080e0824f 0x49c07f85fb010e 0xfac1e0832f0afe) (w 0x19a401e842d0d6a 0x430289830d3e 0x3860758019021a 0x260c000803d0012)))) (q (q (q (w 0x2d407587fb1342 0x2d606d81448013 0x36e20f842110a5 0x3fe1a181650019) (w 0x1840488139087d 0x9342a280ff0d1e 0x43434f81650c0a 0x241a181a301c2)) (q (w 0xc3404d884480c3 0x38609b80a08137 0x2d207fc12111c9 0x2d642580bb016e) (w 0x1d040cb82070249 0x56c05a80ed09b2 0x13fc3c781b50372 0x1ad4414832f1282))) (q (q (w 0x1aec334842d01d6 0xdc0bc821f020a 0x2408686c10d3e 0xdc04d800c806f) (w 0x36086803d00c2 0xddc41e83010429 0xd5c15683f707ae 0x181408184030ad2)) (q (w 0x1ad4197857f0002 0x41435d803d075a 0x434006868f0012 0x26e204845c806f) (w 0x4ac1b8846d0b35 0xd420482df08ae 0xf3c317810905ca 0xf40b483eb0162))))) (q (q (q (q (w 0x24fc2d680870d82 0xcbc2bf840306ae 0x1fec34780010c0a 0x41400680371306) (w 0x3ac0048061021a 0xde155806a801b 0x1e1201ec57107c5 0x255c09a406183ee)) (q (w 0x11c050406b8f8a 0x2d602a81f4808f 0x178a05bc0590065 0x4302827b01de) (w 0x1202076c2eb0177 0x249a081c46f060e 0x178c17680ef019e 0xcbc2b980f501da))) (q (q (w 0x18141af83991026 0xf1c32380bb0002 0xcbc2bf80010c0a 0x2ae055860e8177) (w 0x2ac1ed84430525 0xd415582b106b2 0x39431785690806 0x26ec00f868f010e)) (q (w 0x174c2bf85870176 0x26e4397832f0732 0x1afc35d86b9017e 0x181408680eb001a) (w 0x3bc03b40ab8002 0x1afc19785e30ae6 0x1de00086b50c0a 0x16dc2dc80030e21)))) (q (q (q (w 0x15f40d784328007 0x1ad435f825f0c32 0x4e41ea40bb9382 0x2ec03f80ef0036) (w 0x1b4029835305ae 0x110c001821d0396 0x41402c801d0782 0x1ad44e080770032)) (q (w 0x268400686bf0cd2 0x181408680eb0ff6 0x6e05583ad0002 0x504050804f0b49) (w 0x1afc34f80910272 0x430280eb0ff6 0x434006801f0d1e 0x40c360404f8556))) (q (q (w 0xfac149874d0b16 0x13c22182cf06f2 0x1dd4158840306ae 0x163c2db85d30afe) (w 0x1cbc19783990ad2 0x181407586bf1306 0x7c34780ab0002 0x13e086800d0036)) (q (w 0x16405b82a90589 0x6c0278019020a 0x43407587fb0156 0x13e34381a08037) (w 0x1b2029c72900dd 0xa8c00e816b05ba 0x150c2e8843b11ce 0x100c181807880db))))))))) (q (q (q (q (q (q (q (q (w 0x15fc2b483f7055a 0x15cc40a802d065e 0xb6043832f0c5e 0x1de0e781cd03cd) (w 0xce17b80330139 0x7bc0f4817b0339 0x504298822d088e 0x1abc34686ad0d52)) (q (w 0x1e61cc88130eea 0x10e02182910a09 0x10a048c40d1279 0xea2055c02500e2) (w 0x10c16f80290136 0xc7c11287d9006a 0x5e402d89410f1e 0x102a04dc1eb03ca))) (q (q (w 0x1ee17c807b00ae 0x15e02b88cb0fb5 0xedc24d82e108b5 0x24fc2d683d70766) (w 0x2ee0a980a0816f 0x28202ac0550141 0x14405040bf82ae 0x33e0e180a080a3)) (q (w 0x282072c1c90141 0x12c05040ed82aa 0x3be0df80a08097 0x28207ac1bd0141) (w 0x764050410383b6 0x4260d685f8820b 0x282092c14b0141 0x229405041279146)))) (q (q (q (w 0x4de44b80a08257 0x2820a2c7670141 0x2344050414b925e 0x5560d689b482a7) (w 0x18f20abc2a50141 0x217c050415b835a 0x5860d6895c82bb 0x2820b2c6070141)) (q (w 0x118c05040238046 0x1a603480a082cf 0x2820b4c8d50141 0x51c050416b8e02) (w 0x5b610280a0828f 0x2820c0c5b50141 0x22040504183857e 0xc601880a08313))) (q (q (w 0x2820cbc8a10141 0x1ac050407b80f6 0x15e02b80a080d7 0x282080c1010141) (w 0x430240a1816a 0x249c01a8202816b 0x4cc3a6419d816a 0x35c4a2413382aa)) (q (w 0x57c09e40d781b2 0x10a06cc13305f2 0x125c28d41338052 0x1243428032827b) (w 0x265428d40338ff6 0x87c189813d0066 0x1d2019c01b0cbe 0x1dc417d80b50b32))))) (q (q (q (q (w 0x174c2ed87a50f0e 0x146c26884430986 0x4f401986550b12 0xc4c32f86490c9e) (w 0x1ea019c21f0036 0x1ec2024c37d02aa 0x131442481410556 0xcec1a681cb0bfe)) (q (w 0x119c23684810906 0x10c29740758886 0x30c06081670fde 0x204c03a81711182) (w 0x1ae41e183990b6e 0x6c34f86690d7e 0x44c18f837d0066 0x1ee28d86ac80eb))) (q (q (w 0x11b4172879f0bd5 0x5c4146846708d6 0x3e405888c11012 0x16dc2c3850100fe) (w 0xf0c19789410726 0x2d4120811306fa 0x90403d813d83da 0xcc024811300ea)) (q (w 0x1d601380428093 0x97c4c98029053d 0x2d411f819907c6 0x16dc2b9857f10a6) (w 0xcbc22180cd0a36 0x261c1e086b50786 0x1a7c33486bb0d7e 0x146c0a4831a82ab)))) (q (q (q (w 0x57e0aa82410d5a 0x65c0a0847b0b21 0x1d7c120839300fe 0x7b426589410a8a) (w 0xcc0aa815f027a 0x184c03d40498092 0x49c30d407b843e 0x121a0aac033027b)) (q (w 0xaac3dd83370676 0x1f5c0afc73f0bb2 0x5040e9811d12e6 0x1a7c309844302aa) (w 0xc7c00d821f0d5a 0x5cc0e681b282ab 0x110c4a081910f1e 0x18c00841738282))) (q (q (w 0x45436e827f002e 0x16431f87130672 0x18740b989b905f2 0x59c0a080b50102) (w 0x19a435d86bf0886 0x554019804908a6 0x49c08d82008023 0x18e0088033002f)) (q (w 0x159425a8379056d 0x20628b85130b96 0x19c40b3c27504e6 0x146c225844d0d02) (w 0x15fc2a88191883e 0xcbc397892d072e 0x1cfa0cbc0b5063e 0x110c0a0804d10e6)))))) (q (q (q (q (q (w 0xbe431f8591022a 0x1340af84c28333 0x1f24377855d0886 0x90410f81d30332) (w 0x18c120819709a2 0x440aa80490066 0xcbc2b9819c8023 0x3f4044811080c7)) (q (w 0x26e402c815590a2 0x1afc1e086b500c6 0x57e093820080c7 0x44024801700c5) (w 0x142b340178066 0x15142b9817d03be 0xa42d585a9060a 0x206427d87b109a2))) (q (q (w 0x2704221814102e6 0x1aec35f83c10d6a 0xa62002c69f0cd2 0x9d423083f706f6) (w 0x16dc22586810322 0x24b41cb857f0aa2 0x90403d832f0e5e 0x1a0412c875e8053)) (q (w 0xacc2aa85450d46 0x5044b9873f0bba 0x25d2031c2410886 0x1142c886ef018e) (w 0x46c100802900c6 0x405a80050066 0x114c0248011002e 0x89c2578094800b)))) (q (q (q (w 0x174c47f84e50023 0x10244a085450e5e 0x204c22181410862 0x107424c40178732) (w 0x1cc05340298846 0x9c091819302fe 0x1d5427282270456 0x74c3408141094e)) (q (w 0x12603f80f88067 0xaa031c177085d 0x1484148851304ea 0x113425985770286) (w 0xe5c3bb8545010a 0x24fc4a08393125a 0x2d4216802b83da 0x1944327821f0626))) (q (q (w 0x2424b865b0c92 0x49c30e4073800a 0x29e05a8095872a 0x7b405a839502bd) (w 0x132c05381438996 0x1ce039813d03da 0x6c40c380251181 0x13944a3823d0252)) (q (w 0x1514042827504e6 0x25041c980b50b4e 0x196c24b81d303da 0xc4c32786510c92) (w 0x250c40a40a7843e 0xbe41ab86b506fe 0x18fc1f583d105ca 0x18c048415f818e))))) (q (q (q (q (w 0x435c85e7010a 0x220a031c669016a 0x35c30782fd0676 0x18c0af8639022a) (w 0x15cc0f680b508a6 0xe642e2832f0afe 0x29c216869f130e 0x18e002800900e6)) (q (w 0x2ac06c87790d4d 0x15d40da86a3080a 0x66c0c9822508c2 0x11340428279052a) (w 0x1e3c2e280d1041a 0x17f41cb892d0b6e 0x1cbc4a083990b4e 0x74c08e81170292))) (q (q (w 0x2433386a90636 0x90405a8073000a 0x6c411e409180c6 0x2c44a288c1051a) (w 0x1394014812101f2 0x15142e2807f010a 0x2d44a083990726 0x29c04884cb03da)) (q (w 0x904002800900e6 0xcf4057406380c6 0x42039c063000a 0x464a083970a8a) (w 0x42400a83cd01ed 0x2742a1833d0832 0x14ec083858d00b2 0x1419e80730012)))) (q (q (q (w 0x129200ac063043e 0x4449681390882 0x5bc43d4073867a 0x2240564091867a) (w 0x1cc11d8249013b 0x2429d80151372 0x14000804f0122 0x4d200ac063043e)) (q (w 0x86445d407382c6 0x22610f8089015a 0xb9c04481dd0139 0x14ec048833d0236) (w 0x14000804f0012 0xbd2002c01500c6 0x4e44364009827a 0x13e189851a802b))) (q (q (w 0x245410f89bf0036 0x20e40884063800a 0x24602881548113 0x3ec03f80b10231) (w 0x24142cf409d81fa 0x12dc04e80350096 0x17141978573095a 0x2440f680010732)) (q (w 0x2454031800900ae 0x11fc42b404b800a 0x1b0441185350eae 0x1392031c21f0d7e) (w 0xfbc0a087570512 0x18c34f409183da 0xe6440989410f1e 0x1448a893f0b5a))))))) (q (q (q (q (q (q (w 0x8241e240638096 0x23941c8817b093a 0x5043f28447010a 0x1ce429886af00f2) (w 0x1e3c10f86a90d5a 0xe642e288131282 0x18c0258005122a 0x1bfc120803280f3)) (q (w 0x15143c7872f0aa2 0x12c00289151282 0x12433e409d80c6 0x14fc048825b0162) (w 0x2d403c809d02f2 0x25042a2878f043e 0x18c0258005122a 0x3404a86508093))) (q (q (w 0x1a7c0f68005122a 0xaa025c049016a 0x87c00683130c92 0x2d40258049085a) (w 0x171400481ed0052 0x50c00289150732 0x3fa006c04b0012 0xe0c1b7402b8246)) (q (w 0x1261f589bd01c6 0xa0425882d104ad 0xe1c3b1860f0b16 0x1ae406180b70182) (w 0x15fc397858f0092 0x19a41cc85c5065e 0x18e405881ed0d76 0x14fc1f780d504e2)))) (q (q (q (w 0x1a7c36081ed02f2 0x40028915001a 0x1184099404b816a 0x5ec23881b508b6) (w 0x1134259808504f2 0x25cc34084c101a2 0x15441cc821f0c26 0x1e3c39785d30b6e)) (q (w 0x245449f85ad1282 0x74c00286af0d52 0xbd40758117023a 0x1e3c025802b016a) (w 0x3400289151282 0x21409d825c80c7 0x96c472827304ea 0x5e429f83ef004a))) (q (q (w 0xa43c7806f00a6 0x25040f683990b8a 0x74c05a8005122a 0x1e3c025802b00c6) (w 0x1448a800d1282 0x31c4b281fc801b 0x87c117810f07d6 0xc6c03d8029800a)) (q (w 0x1162025c2f50c36 0x5d423888e50fa2 0x1134106806384f2 0x25cc2d383970882) (w 0x1aa4333821f0c26 0x1a7c08b800903a6 0x25043c7872f0ba6 0xc6c014893f0b5a))))) (q (q (q (q (w 0x1435782f50c36 0x115419340098096 0x7440eb8039068e 0x1ad403f825e8053) (w 0x1944028805701fa 0x2d400d80050d7e 0x12e027865e8073 0x2144257873b0b21)) (q (w 0xe4c0f284750642 0x174c20a800d0482 0x15fc01c80010e5e 0x3f403f8005065e) (w 0x87c00d804b00a2 0x88c1bc837e8073 0x942e78741096a 0x8fc0e685c709f2))) (q (q (w 0x14bc0ef84c90486 0x5c221873b0eae 0x19a435d86bf0282 0x15143c7872f0ba6) (w 0x5e4197857f1282 0xfdc23686e6802f 0x12bc0c8827108c2 0x25cc12083970d02)) (q (w 0x16dc2a8800d002e 0xcbc2bf872f0ba6 0x1bc0048039016a 0x133c0374017800a) (w 0x240028017004b 0x11642048010802f 0x6ac24681710272 0x4649f85ad08fe)))) (q (q (q (w 0x17c00881670b4d 0xcbc2bf842d063e 0xe61cb844d0896 0x442d387430909) (w 0x16241fb83d7008e 0xe5c25780391376 0xc4c324865b12e6 0x2d410f86510ff6)) (q (w 0x1bc39785d30b6e 0x14405f80648023 0x3400b80090022 0x183a008c01b000a) (w 0x12d442b837b08fa 0x145c2ad85cb081e 0xe5c139827509e2 0x196c4b98681089a))) (q (q (w 0x87c32883130c92 0x16b439785d30aa2 0x31c0334039927e 0x24a026c5e5009a) (w 0x2522026c04d134a 0x14442ad8515081e 0x754449404f8a1e 0x116c174821480af)) (q (w 0x262032c1791016 0x23412b8729010a 0xdec032846f08fe 0x1e3c49683970896) (w 0x19649f85ad1282 0x91411f804f023d 0xfdc02b8065012e 0x1e3c069804d0d6a)))))) (q (q (q (q (q (w 0x5e449f85ad1282 0x19a4216806f0072 0x1ae201cc0b50d76 0x15fc1f9837f0136) (w 0x136334832f0b0e 0x101c42b847f0979 0xcb41108409095e 0x1cbc2e985490582)) (q (w 0x7940bc893f0b5a 0x101c01f8076809f 0x13411286b50fb2 0x354027835706fe) (w 0x1aec01c81150c72 0x15fc4a0878f016a 0xe60378179065e 0x25841cb844b0101))) (q (q (w 0x15fc39785d312e6 0x239409d8241065e 0x9cc4a0878f02f2 0x1544120868104ea) (w 0x1941fb404d8e5e 0x13439785b701b6 0xac120868104ee 0x154405a842d0072)) (q (w 0x1bc4a0878f0e5e 0x5c00d80090022 0x140128005001a 0xd0c0c440058012) (w 0x360f085ce8013 0x6c002801f0c99 0x443fb85fa8023 0x541944011800a)))) (q (q (q (w 0x1440744015836e 0x26ac4af8634802f 0x4435a869f0b76 0x1aba012c0050d1e) (w 0x4435185fd0052 0x1b041a380248053 0x4435a85ff0d72 0x1ac0c6802e804b)) (q (w 0x11c0b580bb00d2 0x17ec047801d034e 0x1344001401d800a 0x74c07984870032) (w 0x260c3fd8589003a 0x192432780b51342 0x110c00886550ca2 0x17ea001c01b0cbe))) (q (q (w 0x14ec4d0800502da 0x101c1ad807c803b 0x10f421c81390812 0xfc1c080df0556) (w 0x3341858441002a 0x15fc00e81d308c2 0x183c2db877d0ae2 0xf0c1ce832f051e)) (q (w 0x193c229853b0032 0x1954328865b0c92 0x6605a80110b12 0x142fd804701c1) (w 0x91c13985a6803b 0x334238844d0a3e 0x740e9846102f2 0x26441ce87bb0efa))))) (q (q (q (q (w 0x142c4801913aa 0x194432d86490c9e 0x10b4008801b0caa 0x16ec001c7fb0006) (w 0x6ea00cc0050bf6 0x1e5c01a80510b2a 0x180c0498045120a 0x142fd80b50022)) (q (w 0xa2008c0030032 0x1df42b8802500a6 0x26ac1ce81a90f76 0x15741d581590026) (w 0x1e5c0638017006a 0x45404988eb0116 0x4400180050bf6 0x1612a80038032))) (q (q (w 0xfb4008c7911305 0x12ac27140178006 0xfac4de877b0a9e 0xc06482830316) (w 0x26f41b186648033 0xa0c479818b07d6 0x6400dc0030192 0xc00880171306)) (q (w 0x660fc80028023 0xa00ec27d0005 0xfb40014025830a 0xae06480028053) (w 0xa017c2650005 0x99c0014035818a 0xfe13580028073 0xa022c2690005)))) (q (q (q (w 0x7ec001404d8506 0x1460518002809f 0xa029c2630005 0x4dc0014057870a) (w 0x19e052800280cb 0xa034c8dd0005 0x1f3c001406b8f22 0x1e6150800280ef)) (q (w 0xa03dc4130005 0xd54001407d882e 0x206002827880ff 0xa045c1570005) (w 0x584001408d82ba 0x24e0b280028123 0xa04ac2b50005 0x147400140978316))) (q (q (w 0x27645f80028137 0x13ca051c0a90005 0x9bc00140a5800a 0x2a62698002814f) (w 0xa011c0230005 0x51c00140ab829e 0x2ee2818002816f 0xa05ec0bd0005)) (q (w 0x84400140c18306 0x31649480028187 0xa063c2130005 0x23cc00140c98462) (w 0x32e065800281a3 0x18a001c76d0005 0x53409a4005800a 0x19e061806700c7)))))))) (q (q (q (q (q (q (w 0x26f441b837509c5 0x13404b83eb0ef6 0x40c0b440c38056 0x260c061806a81ab) (w 0x260a008c011002e 0x260a008c0110036 0x2f2008c01100d6 0x13c087401b8142)) (q (w 0x25c4c140a18346 0x182c00d89ba812f 0x1d1c0378097009e 0x2844df80b5073a) (w 0x24a008c0170022 0x5e1be808d09b6 0x5c02a87450301 0xcfc30240558022))) (q (q (w 0x44c197857f0592 0x15407a87310556 0x260a00bc011002e 0x5c01f8055809a) (w 0x26fc28489d2802f 0x16bc0b8806f1376 0x5c0328113073a 0x5e051801106fa)) (q (w 0x1fec02680d50115 0x3c200bc0171306 0xa40438569006e 0x143405a85fb0096) (w 0xa4017810f1282 0x5e00b80b10022 0x4ac0a980ef0e89 0xfe00c8062806f)))) (q (q (q (w 0x2d44e980e70095 0xe2031c1130bf6 0x13402f8101007e 0xda01cc9830ff6) (w 0x5c03180390022 0xed401e40178022 0x21c12f85790afa 0xd1415980230ad2)) (q (w 0x26fc4e989bb0ff6 0x4400b85fb016a 0x19400dc01b002f 0x192011c01106fa) (w 0x2dc03d831f0136 0x440148023012a 0x182c4dd4023802e 0x1d1c05a806f137e))) (q (q (w 0x5c008800b073a 0x2ea005c01b0046 0x1054005804f028a 0x2e00b80110046) (w 0x4606281270221 0x13f4116400b8016 0x14406a8134802f 0x40c08280788037)) (q (w 0x26004800a8047 0x260a01bc1f30015 0xa400440038006 0xd0c057800a8013) (w 0x6c3fd40398052 0x6e00180390032 0x6c06540398146 0x49400982ae807b))))) (q (q (q (q (w 0x6401e813500ce 0x6c00580390006 0x6601589828007 0x64254810d0041) (w 0x161c05a80010162 0xbc0878009065e 0x11d2004c0290006 0x274c4dd819f0812)) (q (w 0xe742d7800100de 0xbc0878171006e 0xa400480030032 0x9443de80ac8007) (w 0x42c09682af087a 0x11c0078013000e 0x2c09580bf01ca 0x8c3fd40038006))) (q (q (w 0xd0c01480cf0182 0x2c001814b01da 0x1dc0538030800f 0x26ca004c0ed00fa) (w 0x86c22883c9053a 0xc4055843d041e 0x2402980a70152 0x13c03e80c1028a)) (q (w 0x3b40a58007067a 0xe008800b0006 0x1e02a81ff0089 0x8b426484930e75) (w 0x1afc04381410886 0x1dd439785d30ca2 0xca004c0030732 0x24086865f0626)))) (q (q (q (w 0xe642a8877d0eea 0x2d4001872f073a 0x13402440098bf6 0x101a005c0011306) (w 0x114c004400f8282 0x4c406389828023 0x1c00e80110226 0x5042948008800f)) (q (w 0x68c1ce8747137e 0x1e00185fb000e 0x2609180ff0cd1 0x236a005c0190015) (w 0x20c35a80b5013e 0x15cc27f86b50d72 0x2419785870afe 0x171406e89410f1e))) (q (q (w 0x2d400181130732 0x2608680010016 0x17ec04380b313a5 0x24005801f016a) (w 0x4bc2e886928013 0xc8c038879e8023 0x78c3b180150132 0x15fc2c3878f0882)) (q (w 0x334147860f0ae6 0x44c1df84450166 0x192405a800b0cb2 0xc32881d30cb6) (w 0x4e00485890caa 0x98200ac00b0225 0x66c2b284850692 0x2c4e9808106ba)))))) (q (q (q (q (w 0x1f54226844b041a 0xc4c4b986810982 0x45c32d86490bf6 0xcbc2bf865103a6) (w 0x174c2db89410aaa 0xc7c00a80030e5e 0x4c00f8009016a 0x1624079400b885a)) (q (w 0xc00480150ca2 0x21439e40138016 0xac01386590086 0x17ec00384a7001e) (w 0x74c08e89830c92 0xc197857f0ca2 0x2c32f8015016a 0x7c009831f0012))) (q (q (w 0x263fa80078026 0x2401a80890229 0x3140884007800e 0x4d4165805c8013) (w 0x1c19e807f013a 0x2600489a08017 0x24015815100d9 0x1c19e89830ff6)) (q (w 0x113c1c4400f8016 0xb402082ab0622 0x20a4455800f13a6 0x2c04e807f1376) (w 0x1c0008003067a 0x1aec33480b5010e 0xf044e083248017 0xbfc1ab82e51376)))) (q (q (w 0xac1f5806901a2 0x260c05a800100b2 0x2e4078400f800e 0x5c2d580a50a1a) (w 0x13e42d084110862 0x100a009c23f0486 0x15ec39d829306f2 0xd2c1a4852d0e46)) (q (w 0x4c0e683f9036e 0x504221866d000e 0x100a009c0870006 0x10441af84310f4e) (w 0x13e409485a1052e 0x19b411f8243000e 0x5604380030282 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,215),(1,46),(2,270908147900064375473609488899780700501784798966333468),(3,115),(4,152),(5,8671010133023125856287),(6,205061200429066),(7,1058472370967396416),(8,8634116682269438107846),(9,2150190463861673042905588794908686),(10,144297005627758917105070090188210303131663),(18,15772000427),(21,14698127515),(22,302087595941212436239629934606),(37,1035927980457541662),(38,1548445),(39,12282388594),(43,100616455241842),(48,824258247879999602),(53,14698234013),(57,101716906573991),(58,23575640055614489141313551),(72,1053945678844493871),(82,282280554021248159845097685010),(83,12282093682),(84,13356163186),(90,86),(98,1302685),(100,100616723734642),(138,1278096),(159,1396172513025007638),(173,8633846428353745231919),(189,32342455257719094366240786),(261,1693557976705335380),(281,6145825155781052116434742170271754),(349,7748182012788472209430),(393,100066161795102),(459,8188231736),(460,3440762),(462,3473530),(509,6936839130323467262968684970426378),(513,1540278906819895327),(515,549465545972727846),(558,549497984988561450),(570,1017933376915914866),(669,1058472916629209118),(677,1053962170176331806),(692,549486987993079839),(701,3449175),(709,23623073869),(726,3416427),(765,1490998),(774,990895282718982284),(822,468405151263408150),(832,1441187618913452079),(919,3383418),(927,468430990793441318),(938,11142297321521979711530),(952,3514721),(954,3449143),(958,3481903),(963,3383639),(967,3547439),(1021,1294480),(1044,927828388952268815),(1052,10671562897),(1103,7305658334849832984718),(1132,202317388111920),(1166,11437373169657520111647),(1174,8188133432),(1183,3407994),(1207,128658095661223),(1209,206715165876279),(1217,1294492),(1245,13825720398),(1247,15436333158),(1257,14631026778),(1258,15704768618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564823 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x100c1fd83b10b15 0x16dc2df87870ee2 0x5e2db872f010e 0x65418482330ea9) (w 0x73400b88d9090e 0x110c009803b002a 0x3c4e98003010e 0x19a435d800b137e)) (q (w 0x17ec08680b508a6 0x6dc03a87548017 0x177404282b30f1e 0x110c4b9866d0e7e) (w 0x197c18981d30282 0x2c32486510a76 0x1fec02d80070006 0xb2005c0b50bf6))) (q (q (w 0x19a405a89bb1052 0x23c004400f8d76 0x8d403080728027 0x324012801300ae) (w 0x2c0048007009e 0x56c035400b9306 0xac00ac3eb0c1a 0xc266804d13a6)) (q (w 0x1fec00589d51306 0xc0268014802f 0x260c01587fb0016 0x82c177800c802b) (w 0x10f40bd844108ba 0x1cbc2e980030272 0x5d4203400d800e 0x3411680a5039a)))) (q (q (q (w 0x275400780110812 0xaac35d86690eea 0x274c1ac835f0ad2 0xaec11f8243002a) (w 0xe642bd840306ae 0x2c0018007002e 0x362fd80b5010e 0x794052818f0121)) (q (w 0x4fc48e822d047e 0xd7c00689bf0282 0x21c33486bb0806 0x5c1cc857b0eea) (w 0x2d42fd800b0006 0x260c026801513a6 0x12006c10d000e 0x2754340844d041a))) (q (q (w 0x196c324898301a6 0x154449f85ad0ca2 0xe5c1ce877d0e5e 0x542a5892d0882) (w 0x3400580030626 0x2c00a854b0096 0x2a444f4003801a 0x11d44b78013014e)) (q (w 0x40058009002a 0x1c001804f0ff6 0x31441c81148003 0x10012) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h16 h31 h44 h48 h55 h56 h59 h60 h67 h95 h97 h112 h125 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564823 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1286 u73 73) u81 81),(R u63 Z2399 63),Z3904⟩,⟨Z522,(R u126 Z1535 126),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4024⟩,⟨(R u16 Z780 16),Z1905,Z3339,Z4159⟩,⟨Z1051,(R u98 Z2151 98),Z3724,Z1051⟩⟩,⟨⟨Z184,Z1343,(R u34 (R u18 Z2560 18) 34),Z3928⟩,⟨(R u16 Z571 16),(R u98 Z1737 98),Z2947,Z4051⟩,⟨(R u18 (R u1 Z833 1) 18),Z1962,Z3500,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1108 82),(R (R Z2221 u111 111) u123 123),Z3774,(R u82 Z1108 82)⟩⟩,⟨⟨Z320,(R u60 Z1401 60),Z2647,Z3951⟩,⟨Z637,Z1780,(R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64),(R Z4074 u96 96)⟩,⟨Z935,(R u48 Z2016 48),Z3577,Z935⟩,⟨(R Z1176 u95 95),Z2299,Z3832,(R Z1176 u95 95)⟩⟩,⟨⟨Z391,(R Z1473 u31 31),Z2736,Z3976⟩,⟨(R Z719 u80 80),(R u98 Z1841 98),(R u126 Z3222 126),Z4116⟩,⟨(R u82 Z997 82),Z2080,Z3639,(R u82 Z997 82)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z2354 u62 62),Z3868,(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u18 Z1297 18),Z2488,Z3911⟩,⟨(R u67 Z543 67),Z1617,Z2912,Z4029⟩,⟨(R u16 Z785 16),(R u34 Z1917 34),Z3464,(R u16 Z785 16)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2158 98),Z3745,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨(R Z614 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2960 u123 123) u125 125),Z4057⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1983 u55 55),Z3536,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1115 82),(R (R Z2270 u112 112) u124 124),Z3791,(R u82 Z1115 82)⟩⟩,⟨⟨(R u67 Z333 67),(R u60 Z1413 60),(R u60 Z2656 60),Z3961⟩,⟨Z654,(R u67 Z1790 67),(R u63 Z3136 63),Z4083⟩,⟨(R u67 Z949 67),(R u56 (R u48 Z2025 48) 56),Z3595,(R u67 Z949 67)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2309,Z3842,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z402,(R (R Z1496 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R Z3987 u96 96)⟩,⟨(R Z723 u80 80),Z1855,Z3317,Z4121⟩,⟨(R u82 Z1008 82),Z2096,Z3668,(R u82 Z1008 82)⟩,⟨Z1239,Z2364,Z3882,Z1239⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u82 Z1319 82),Z2513,Z3918⟩,⟨(R u67 Z547 67),(R (R Z1628 u31 31) u64 64),Z2920,Z4036⟩,⟨(R u48 (R u16 Z790 16) 48),(R u98 Z1937 98),Z3471,(R u48 (R u16 Z790 16) 48)⟩,⟨(R u18 Z1077 18),Z2185,Z3760,(R u18 Z1077 18)⟩⟩,⟨⟨Z288,(R Z1388 u95 95),(R (R Z2616 u55 55) u59 59),Z3940⟩,⟨Z618,Z1754,(R u60 Z2968 60),Z4062⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),Z3542,(R u82 Z910 82)⟩,⟨Z1141,Z2282,Z3810,Z1141⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1442 u96 96) u124 124),(R (R Z2699 u120 120) u124 124),(R Z3966 u96 96)⟩,⟨(R (R Z670 u69 69) u73 73),(R u34 Z1800 34),(R u63 Z3140 63),Z4093⟩,⟨(R u67 Z953 67),Z2044,Z3614,(R u67 Z953 67)⟩,⟨Z1190,(R (R Z2325 u111 111) u125 125),Z3854,Z1190⟩⟩,⟨⟨(R u1 Z417 1),Z1500,(R u56 Z2757 56),Z4005⟩,⟨(R Z750 u31 31),Z1877,Z3321,Z4128⟩,⟨Z1023,(R (R Z2115 u73 73) u97 97),Z3684,Z1023⟩,⟨Z1259,(R Z2377 u112 112),Z3886,Z1259⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u82 Z1328 82),(R (R Z2539 u81 81) u97 97),Z3923⟩,⟨Z557,(R u34 (R u1 Z1669 1) 34),(R Z2934 u59 59),Z4043⟩,⟨(R u48 (R u16 Z795 16) 48),(R u98 Z1944 98),Z3493,(R u48 (R u16 Z795 16) 48)⟩,⟨(R u18 Z1089 18),(R Z2196 u59 59),Z3764,(R u18 Z1089 18)⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z3946 u96 96)⟩,⟨Z631,(R Z1770 u3 3),(R u126 Z2998 126),(R Z4069 u96 96)⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),Z3560,Z917⟩,⟨(R (R Z1155 u31 31) u55 55),Z2293,Z3828,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z350 u69 69),Z1454,(R Z2722 u55 55),Z3971⟩,⟨(R u16 Z687 16),(R u98 Z1827 98),(R u128 (R u126 Z3217 126) 128),Z4108⟩,⟨(R u67 Z963 67),Z2065,Z3632,(R u67 Z963 67)⟩,⟨Z1211,(R u48 Z2330 48),Z3862,Z1211⟩⟩,⟨⟨(R u1 Z424 1),(R Z1525 u62 62),Z2789,(R Z4019 u96 96)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1892,Z3328,Z4144⟩,⟨Z1038,(R u34 Z2125 34),Z3716,Z1038⟩,⟨Z1268,(R u63 (R u48 Z2392 48) 63),Z3900,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1288,(R u63 Z2401 63),Z3906⟩,⟨Z525,(R u126 Z1536 126),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4026⟩,⟨(R u48 (R u16 Z781 16) 48),(R u34 Z1910 34),Z3341,(R u48 (R u16 Z781 16) 48)⟩,⟨Z1053,(R u98 Z2152 98),Z3735,Z1053⟩⟩,⟨⟨Z185,Z1344,(R u34 (R u18 Z2561 18) 34),Z3929⟩,⟨Z607,(R u98 Z1739 98),Z2948,Z4053⟩,⟨(R u18 (R u1 Z836 1) 18),Z1971,Z3505,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3784,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z322 u3 3),(R u60 Z1403 60),(R u60 (R u56 Z2652 56) 60),Z3954⟩,⟨Z638,(R u67 Z1781 67),(R (R u60 (R (R Z3096 u44 44) u59 59) 60) u64 64),(R Z4076 u96 96)⟩,⟨(R Z940 u3 3),(R u56 Z2017 56),Z3578,(R Z940 u3 3)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2300,Z3835,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z395,Z1481,Z2745,Z3978⟩,⟨(R Z720 u80 80),Z1850,(R u126 (R Z3228 u125 125) 126),Z4117⟩,⟨(R u82 Z998 82),Z2089,Z3642,(R u82 Z998 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u126 Z2361 126),Z3875,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u18 Z1303 18),Z2499,Z3912⟩,⟨Z544,(R u16 Z1618 16),Z2917,Z4031⟩,⟨(R u48 (R u16 Z786 16) 48),(R u34 Z1922 34),Z3465,(R u48 (R u16 Z786 16) 48)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2160 98),Z3749,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨Z615,Z1746,(R (R Z2961 u123 123) u125 125),Z4058⟩,⟨(R u82 Z906 82),(R Z1984 u55 55),Z3538,(R u82 Z906 82)⟩,⟨(R u82 Z1121 82),(R (R Z2275 u112 112) u124 124),Z3792,(R u82 Z1121 82)⟩⟩,⟨⟨Z334,(R u60 Z1414 60),(R u60 (R u56 Z2664 56) 60),Z3963⟩,⟨Z660,(R u67 Z1791 67),(R u63 Z3137 63),Z4087⟩,⟨Z950,(R u56 (R u48 Z2028 48) 56),Z3596,Z950⟩,⟨Z1182,Z2311,Z3847,Z1182⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z1497 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z3989⟩,⟨Z724,Z1866,Z3318,Z4125⟩,⟨(R u82 Z1009 82),Z2102,Z3680,(R u82 Z1009 82)⟩,⟨Z1247,(R u126 Z2365 126),Z3883,Z1247⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u82 Z1322 82),Z2525,Z3919⟩,⟨Z548,(R u34 (R u1 Z1663 1) 34),Z2921,Z4038⟩,⟨(R u16 Z791 16),(R u98 Z1938 98),Z3488,(R u16 Z791 16)⟩,⟨(R u18 Z1081 18),(R (R Z2191 u44 44) u59 59),Z3761,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1389 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3943⟩,⟨Z622,Z1763,(R u60 Z2969 60),(R Z4065 u96 96)⟩,⟨(R u82 Z912 82),(R Z2006 u111 111),Z3543,(R u82 Z912 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2283,Z3813,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1446 u96 96) u124 124),Z2700,Z3967⟩,⟨Z671,(R u34 Z1802 34),(R u128 (R u126 Z3214 126) 128),Z4103⟩,⟨(R u67 Z960 67),(R (R Z2058 u112 112) u120 120),Z3616,(R u67 Z960 67)⟩,⟨(R u56 Z1191 56),(R (R Z2326 u111 111) u125 125),Z3858,(R u56 Z1191 56)⟩⟩,⟨⟨(R u1 Z420 1),Z1501,(R Z2778 u62 62),Z4007⟩,⟨Z761,Z1880,Z3324,Z4130⟩,⟨Z1025,(R (R Z2116 u73 73) u97 97),Z3686,Z1025⟩,⟨Z1260,(R u63 (R u48 Z2385 48) 63),Z3895,Z1260⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u82 Z1329 82),Z2541,Z3924⟩,⟨(R u67 Z558 67),(R u34 (R Z1729 u2 2) 34),(R Z2935 u59 59),Z4044⟩,⟨(R u48 (R u16 Z796 16) 48),(R u98 Z1948 98),Z3495,(R u48 (R u16 Z796 16) 48)⟩,⟨(R u18 Z1094 18),Z2198,Z3765,(R u18 Z1094 18)⟩⟩,⟨⟨Z314,Z1394,(R (R Z2642 u119 119) u123 123),Z3947⟩,⟨Z632,Z1777,(R Z3015 u124 124),(R Z4071 u96 96)⟩,⟨Z922,Z2011,Z3572,Z922⟩,⟨Z1156,Z2295,Z3829,Z1156⟩⟩,⟨⟨Z353,(R Z1469 u31 31),(R Z2724 u55 55),Z3973⟩,⟨Z703,(R u98 Z1836 98),(R u128 (R u126 Z3218 126) 128),Z4109⟩,⟨(R u18 Z971 18),Z2067,Z3633,(R u18 Z971 18)⟩,⟨Z1214,(R u48 Z2331 48),Z3863,Z1214⟩⟩,⟨⟨Z497,Z1532,(R Z2802 u120 120),Z4020⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z1900 u69 69) u97 97),Z3333,Z4147⟩,⟨Z1039,(R u34 Z2134 34),Z3719,Z1039⟩,⟨Z1274,(R u63 Z2394 63),Z3901,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u18 Z1290 18),(R u48 (R u16 Z2450 16) 48),Z3907⟩,⟨Z528,(R u126 Z1545 126),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4027⟩,⟨(R u16 Z783 16),(R u34 Z1911 34),Z3384,(R u16 Z783 16)⟩,⟨Z1058,(R u98 Z2154 98),Z3738,Z1058⟩⟩,⟨⟨(R u1 Z205 1),Z1355,(R u98 (R u82 Z2577 82) 98),Z3930⟩,⟨(R Z612 u80 80),(R u98 Z1740 98),Z2958,Z4054⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1979 u55 55),Z3517,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1113 82),Z2253,Z3787,(R u82 Z1113 82)⟩⟩,⟨⟨(R u67 Z331 67),(R u60 Z1404 60),(R u56 Z2653 56),Z3955⟩,⟨Z647,(R u67 Z1782 67),(R (R u60 (R Z3097 u44 44) 60) u64 64),Z4079⟩,⟨(R Z941 u3 3),(R u56 (R u48 Z2019 48) 56),Z3579,(R Z941 u3 3)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2302,Z3837,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z400 u80 80),Z1490,(R (R Z2747 u119 119) u125 125),Z3981⟩,⟨(R Z721 u80 80),Z1852,(R u63 Z3239 63),Z4118⟩,⟨(R u82 Z1000 82),Z2091,Z3644,(R u82 Z1000 82)⟩,⟨Z1235,Z2362,Z3880,Z1235⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u18 Z1306 18),Z2511,Z3913⟩,⟨Z545,(R u16 Z1620 16),Z2918,Z4034⟩,⟨(R u48 (R u16 Z787 16) 48),(R u98 Z1932 98),Z3467,(R u48 (R u16 Z787 16) 48)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2166,Z3756,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1367 u31 31) u59 59),Z2594,Z3935⟩,⟨(R Z616 u80 80),Z1751,(R (R Z2964 u123 123) u125 125),Z4059⟩,⟨(R u82 Z907 82),Z1985,Z3539,(R u82 Z907 82)⟩,⟨Z1129,Z2276,Z3803,Z1129⟩⟩,⟨⟨Z335,Z1423,(R u60 (R u56 Z2665 56) 60),Z3964⟩,⟨(R (R Z665 u69 69) u73 73),(R u67 Z1792 67),(R u63 Z3138 63),Z4088⟩,⟨(R u67 Z951 67),(R u56 (R u48 Z2031 48) 56),Z3602,(R u67 Z951 67)⟩,⟨(R u56 Z1186 56),Z2320,Z3848,(R u56 Z1186 56)⟩⟩,⟨⟨(R Z404 u80 80),(R Z1498 u125 125),Z2753,Z3995⟩,⟨(R u16 Z725 16),Z1867,Z3319,Z4126⟩,⟨(R u82 Z1011 82),(R (R Z2112 u73 73) u97 97),Z3682,(R u82 Z1011 82)⟩,⟨Z1248,(R u126 Z2374 126),Z3884,Z1248⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u82 Z1323 82),(R (R Z2537 u81 81) u97 97),Z3920⟩,⟨(R u67 Z555 67),(R u34 (R u1 Z1666 1) 34),Z2922,Z4039⟩,⟨(R u48 (R u16 Z792 16) 48),(R u98 Z1942 98),Z3489,(R u48 (R u16 Z792 16) 48)⟩,⟨(R u18 Z1083 18),(R (R Z2193 u44 44) u59 59),Z3762,(R u18 Z1083 18)⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨Z628,(R Z1768 u3 3),(R Z2990 u62 62),(R Z4067 u96 96)⟩,⟨(R u82 Z914 82),(R (R Z2008 u111 111) u119 119),Z3553,(R u82 Z914 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2284,Z3823,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u67 Z345 67),Z1447,Z2710,Z3969⟩,⟨(R u16 Z674 16),(R u34 Z1811 34),(R u128 (R u126 Z3215 126) 128),Z4104⟩,⟨Z961,(R (R Z2063 u112 112) u120 120),Z3619,Z961⟩,⟨(R u56 Z1192 56),(R (R Z2328 u111 111) u125 125),Z3860,(R u56 Z1192 56)⟩⟩,⟨⟨(R u1 Z421 1),Z1502,(R u126 Z2787 126),Z4017⟩,⟨(R (R Z771 u80 80) u95 95),Z1881,Z3325,Z4142⟩,⟨Z1027,Z2117,Z3688,Z1027⟩,⟨Z1262,(R u63 (R u48 Z2388 48) 63),Z3896,Z1262⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1337,(R u34 (R u18 Z2551 18) 34),(R Z3925 u96 96)⟩,⟨(R Z561 u73 73),(R u98 Z1735 98),(R Z2938 u59 59),Z4045⟩,⟨(R u48 (R u16 Z797 16) 48),Z1955,Z3496,(R u48 (R u16 Z797 16) 48)⟩,⟨(R u82 Z1103 82),(R (R Z2217 u111 111) u123 123),Z3767,(R u82 Z1103 82)⟩⟩,⟨⟨Z315,Z1395,(R (R Z2645 u119 119) u123 123),Z3949⟩,⟨Z633,Z1778,(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),(R Z4072 u96 96)⟩,⟨Z924,(R u48 Z2013 48),Z3574,Z924⟩,⟨Z1158,Z2296,Z3830,Z1158⟩⟩,⟨⟨(R u16 Z362 16),(R Z1470 u31 31),(R Z2726 u55 55),Z3974⟩,⟨Z706,(R u98 Z1837 98),(R u128 (R u126 Z3219 126) 128),Z4111⟩,⟨(R u18 Z972 18),Z2076,Z3635,(R u18 Z972 18)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u48 Z2333 48),Z3864,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z498,(R u126 Z1533 126),(R u56 Z2871 56),Z4022⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z1901 u69 69) u97 97),Z3335,Z4148⟩,⟨Z1044,(R u98 Z2145 98),Z3721,Z1044⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 Z2396 63),Z3902,(R (R Z1282 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u18 Z1293 18),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3908⟩,⟨Z531,(R u126 Z1546 126),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4028⟩,⟨(R u48 (R u16 Z784 16) 48),(R u34 Z1916 34),Z3463,(R u48 (R u16 Z784 16) 48)⟩,⟨Z1064,(R u98 Z2157 98),Z3739,Z1064⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3932⟩,⟨(R Z613 u80 80),(R u98 Z1742 98),(R (R Z2959 u123 123) u125 125),Z4055⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1982 u55 55),Z3524,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1114 82),Z2258,Z3789,(R u82 Z1114 82)⟩⟩,⟨⟨(R u67 Z332 67),(R u60 Z1407 60),(R u56 Z2654 56),Z3956⟩,⟨Z648,Z1789,(R u63 Z3135 63),Z4081⟩,⟨Z948,(R u56 Z2021 56),Z3591,Z948⟩,⟨(R (R Z1180 u95 95) u119 119),Z2307,Z3839,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z1495 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3985⟩,⟨Z722,Z1854,(R (R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63) u64 64),Z4119⟩,⟨(R u82 Z1007 82),Z2093,Z3665,(R u82 Z1007 82)⟩,⟨Z1236,(R u126 Z2363 126),Z3881,Z1236⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u82 Z1316 82),Z2512,Z3915⟩,⟨(R u67 Z546 67),(R u16 Z1623 16),Z2919,(R Z4035 u96 96)⟩,⟨(R u16 Z789 16),(R u98 Z1936 98),Z3469,(R u16 Z789 16)⟩,⟨Z1076,Z2170,Z3758,Z1076⟩⟩,⟨⟨Z287,Z1375,(R (R Z2615 u55 55) u59 59),Z3937⟩,⟨(R Z617 u80 80),Z1752,Z2965,Z4060⟩,⟨(R u82 Z909 82),Z1997,Z3540,(R u82 Z909 82)⟩,⟨Z1135,Z2281,Z3806,Z1135⟩⟩,⟨⟨Z336,Z1428,Z2683,Z3965⟩,⟨(R (R Z666 u69 69) u73 73),Z1799,(R u63 Z3139 63),Z4091⟩,⟨Z952,Z2041,Z3613,Z952⟩,⟨(R u56 Z1189 56),(R (R Z2323 u111 111) u125 125),Z3849,(R u56 Z1189 56)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1499 u95 95) u125 125),(R u56 Z2756 56),Z4002⟩,⟨(R u16 Z729 16),Z1872,Z3320,Z4127⟩,⟨(R u82 Z1012 82),(R (R Z2114 u73 73) u97 97),Z3683,(R u82 Z1012 82)⟩,⟨Z1251,(R u126 Z2375 126),Z3885,Z1251⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u82 Z1325 82),(R (R Z2538 u81 81) u97 97),Z3922⟩,⟨(R u67 Z556 67),(R u34 (R u1 Z1668 1) 34),(R Z2933 u59 59),Z4040⟩,⟨(R u48 (R u16 Z793 16) 48),(R u98 Z1943 98),Z3491,(R u48 (R u16 Z793 16) 48)⟩,⟨(R u18 Z1087 18),(R (R Z2195 u44 44) u59 59),Z3763,(R u18 Z1087 18)⟩⟩,⟨⟨Z309,(R (R Z1392 u95 95) u123 123),Z2636,Z3945⟩,⟨Z630,(R Z1769 u3 3),(R u126 Z2997 126),(R Z4068 u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2009 u111 111) u119 119),Z3559,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2285,Z3826,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z346,Z1453,(R Z2721 u55 55),Z3970⟩,⟨(R u16 Z675 16),(R u98 Z1826 98),(R u128 (R u126 Z3216 126) 128),Z4107⟩,⟨(R u67 Z962 67),Z2064,Z3620,(R u67 Z962 67)⟩,⟨(R u56 Z1202 56),Z2329,Z3861,(R u56 Z1202 56)⟩⟩,⟨⟨(R u1 Z423 1),Z1503,(R u126 Z2788 126),Z4018⟩,⟨(R (R Z772 u80 80) u111 111),Z1886,Z3327,Z4143⟩,⟨Z1037,(R u34 Z2122 34),Z3706,Z1037⟩,⟨Z1265,(R u63 (R u48 Z2390 48) 63),Z3897,Z1265⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1341,(R u34 (R u18 Z2557 18) 34),Z3926⟩,⟨Z565,(R u98 Z1736 98),Z2946,(R Z4050 u96 96)⟩,⟨(R u16 Z798 16),Z1958,Z3498,(R u16 Z798 16)⟩,⟨(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3773,(R u82 Z1107 82)⟩⟩,⟨⟨Z316,(R u60 Z1398 60),(R (R Z2646 u119 119) u123 123),Z3950⟩,⟨Z634,(R u67 Z1779 67),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R Z4073 u96 96)⟩,⟨Z926,(R u56 Z2014 56),Z3575,Z926⟩,⟨Z1161,Z2297,Z3831,Z1161⟩⟩,⟨⟨Z389,(R Z1471 u31 31),Z2732,Z3975⟩,⟨Z715,(R u98 Z1839 98),(R u126 Z3220 126),Z4114⟩,⟨(R u18 Z981 18),Z2077,Z3637,(R u18 Z981 18)⟩,⟨(R (R Z1232 u96 96) u120 120),(R u48 Z2344 48),Z3866,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z512,Z1534,(R u56 Z2872 56),Z4023⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1903 u69 69) u97 97),Z3337,Z4153⟩,⟨Z1048,(R u98 Z2148 98),Z3722,Z1048⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 Z2398 63),(R Z3903 u96 96),(R (R Z1285 u73 73) u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
