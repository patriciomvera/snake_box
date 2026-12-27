import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2261234 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7852171315) (lf 1859683) (lf 3473789)) (node (lf 113810124955783) (lf 56630687948871) (lf 1135037413930401964) (lf 2031736)) (node (lf 87421711769739) (lf 114363102478534) (lf 1925339) (lf 87421711769739)) (node (lf 96218878664843) (lf 119311441748119) (lf 3293509) (lf 96218878664843))) (node (node (lf 2751602697) (lf 11437260579666835947542) (lf 128108608413863) (lf 126453501706256)) (node (lf 1812127763) (lf 14564270279) (lf 64329148555347) (lf 138552827412566)) (node (lf 17044242358287) (lf 14027448465) (lf 1139544861982818492) (lf 17044242358287)) (node (lf 12684992653) (lf 136903762043093) (lf 3490135) (lf 12684992653))) (node (node (lf 15944059559947) (lf 136901614297269) (lf 136904835915977) (lf 100066161770526)) (node (lf 2080563219) (lf 129206509478091) (lf 66528306159669) (lf 138554572243056)) (node (lf 1482921) (lf 63228026183699) (lf 3482023) (lf 1482921)) (node (lf 96768768655502) (lf 14698569883) (lf 3342697) (lf 96768768655502))) (node (node (lf 25840603750407) (lf 4228309039) (lf 15772442795) (lf 113261912113206)) (node (lf 963857191810515078) (lf 15906513101) (lf 13872528070710125199416) (lf 963857191810515078)) (node (lf 1035923583082487942) (lf 16443416787) (lf 3309861) (lf 1035923583082487942)) (node (lf 16174686377) (lf 16980353229) (lf 3539315) (lf 16174686377)))) (node (node (node (lf 9799024774) (lf 12685058227) (lf 133606435250403) (lf 3408255)) (node (lf 7600842271574514024582) (lf 127007486189767) (lf 13577380161132188991536) (lf 126457662455886)) (node (lf 981870491076804746) (lf 113813011087502) (lf 14020102025498824900700) (lf 981870491076804746)) (node (lf 95669055742090) (lf 972895731106496662) (lf 3457357) (lf 95669055742090))) (node (node (lf 1812062219) (lf 101717107957911) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 10403111059) (lf 15638077641) (lf 1666395641519685682) (lf 133055537627226)) (node (lf 86441664369572614550765582) (lf 16174948553) (lf 210015311609918) (lf 86441664369572614550765582)) (node (lf 26941189349415) (lf 16711885013) (lf 3473755) (lf 26941189349415))) (node (node (lf 112709673787531) (lf 16711622825) (lf 1117024664621465768) (lf 119857371365406)) (node (lf 5838659591) (lf 981897982156300426) (lf 139104933028083) (lf 5838659591)) (node (lf 30239724216359) (lf 118211795902611) (lf 3375377) (lf 30239724216359)) (node (lf 62125695688745) (lf 68725718605909) (lf 3309933) (lf 62125695688745))) (node (node (lf 87420906365067) (lf 12617973936) (lf 68727060930667) (lf 128655075131446)) (node (lf 10330573028833030750228) (lf 1695823) (lf 136905641238713) (lf 10330573028833030750228)) (node (lf 7046897705) (lf 14564368533) (lf 3506479) (lf 7046897705)) (node (lf 63225610018867) (lf 6376087639) (lf 3375481) (lf 63225610018867)))) (node (node (node (lf 13355786375) (lf 16443187381) (lf 1892455) (lf 3539327)) (node (lf 82209907429036952849072136) (lf 118211393151111) (lf 132507057856689) (lf 136353267253326)) (node (lf 85837127663781805736280084) (lf 62127843434513) (lf 16980549853) (lf 85837127663781805736280084)) (node (lf 4094009387) (lf 1777753) (lf 3457359) (lf 4094009387))) (node (node (lf 10403029131) (lf 101167352037526) (lf 1908841) (lf 1277980)) (node (lf 14161240211) (lf 15638012041) (lf 134706483716275) (lf 131956831289446)) (node (lf 10671538318) (lf 8855378520966094717072) (lf 3162371) (lf 10671538318)) (node (lf 11142112670088899641358) (lf 12765570287955625001034) (lf 3514795) (lf 11142112670088899641358))) (node (node (lf 1171471) (lf 68723570745373) (lf 1925227) (lf 133051511095326)) (node (lf 100615985488019) (lf 6241755211) (lf 139104933028021) (lf 100615985488019)) (node (lf 96218610196615) (lf 981902380739747986) (lf 3244315) (lf 96218610196615)) (node (lf 132503030849709) (lf 68725718491165) (lf 3441009) (lf 132503030849709))) (node (node (lf 113809185431687) (lf 1507504) (lf 13429734148749316948012) (lf 138550679928886)) (node (lf 17044376608779) (lf 12322848423588720623686) (lf 136905574121656) (lf 17044376608779)) (node (lf 12416589993) (lf 52232775721043) (lf 3424567) (lf 12416589993)) (node (lf 133602945179827) (lf 6376054815) (lf 3473785) (lf 133602945179827)))) (node (node (node (lf 11208417415) (lf 1499191) (lf 1612345848116068390) (lf 1179664)) (node (lf 936845489248256140) (lf 1035941177416278150) (lf 132506990543024) (lf 128657222615126)) (node (lf 990895282651873428) (lf 132505178595533) (lf 139104664527069) (lf 990895282651873428)) (node (lf 15906218155) (lf 8120901719) (lf 3359063) (lf 15906218155))) (node (node (lf 13624270987) (lf 8120639543) (lf 13282196222757367775272) (lf 133051376877596)) (node (lf 99516339626131) (lf 58829979639883) (lf 133605898215603) (lf 133056611369066)) (node (lf 2214846481) (lf 63228026200147) (lf 3293443) (lf 2214846481)) (node (lf 97318524477583) (lf 121510733439179) (lf 3359079) (lf 97318524477583))) (node (node (lf 43432789811215) (lf 12684992669) (lf 1630362445917274154) (lf 113261375242286)) (node (lf 118208171532423) (lf 14027432139) (lf 1135043461982617780) (lf 118208171532423)) (node (lf 127005875364007) (lf 7852433491) (lf 3473695) (lf 127005875364007)) (node (lf 16174686383) (lf 16980353243) (lf 3359091) (lf 16174686383))) (node (node (lf 96217938911371) (lf 1745101) (lf 139104396091597) (lf 1884262)) (node (lf 50029859659795) (lf 114912858300615) (lf 2072811) (lf 50029859659795)) (node (lf 15637749897) (lf 12617996333166656897046) (lf 3547567) (lf 15637749897)) (node (lf 133053122240658) (lf 1802456) (lf 3375485) (lf 133053122240658))))) (node (node (node (node (lf 1138823) (lf 4094107701) (lf 63229100089443) (lf 3539325)) (node (lf 113811198697607) (lf 47834057990151) (lf 1135039063399170220) (lf 2064508)) (node (lf 120407060603019) (lf 936862535504150670) (lf 138554707362010) (lf 120407060603019)) (node (lf 129204361732267) (lf 119311441649815) (lf 3342661) (lf 129204361732267))) (node (node (lf 4899086345) (lf 11437260579666835849238) (lf 127008828350631) (lf 128652524994576)) (node (lf 3422773267) (lf 15638012103) (lf 64329148424243) (lf 126458467762266)) (node (lf 86441664234464075638292494) (lf 16174948557) (lf 1056863) (lf 86441664234464075638292494)) (node (lf 15906349229) (lf 14564384969) (lf 3539287) (lf 15906349229))) (node (node (lf 24740957921293) (lf 12416639145) (lf 136904835915945) (lf 1294366)) (node (lf 2080563207) (lf 129207314800843) (lf 68727597867093) (lf 136355683172466)) (node (lf 1482925) (lf 12470404365078758055954) (lf 3514795) (lf 1482925)) (node (lf 96218677297294) (lf 14698504347) (lf 3359083) (lf 96218677297294))) (node (node (lf 43432789794823) (lf 4228309023) (lf 15772246187) (lf 117659958689846)) (node (lf 963870385950048390) (lf 14027432077) (lf 13872528070710125068344) (lf 963870385950048390)) (node (lf 1035927981128999046) (lf 14295916693) (lf 3326245) (lf 1035927981128999046)) (node (lf 16174686353) (lf 14832738461) (lf 3277173) (lf 16174686353)))) (node (node (node (lf 2617368583) (lf 16443154611) (lf 15705358563) (lf 3441023)) (node (lf 1187857) (lf 127008023060679) (lf 13577380161132188794928) (lf 128656685744206)) (node (lf 981871590588432522) (lf 1712209) (lf 14020102025498824900668) (lf 981871590588432522)) (node (lf 128654538801323) (lf 118761685926038) (lf 3359055) (lf 128654538801323))) (node (node (lf 5033385995) (lf 101717107859607) (lf 1044962122311188646) (lf 138548129792016)) (node (lf 12013723795) (lf 14027399305) (lf 1666395090623021106) (lf 136354072559706)) (node (lf 86441664369572064459407374) (lf 14027399313) (lf 8658067577) (lf 86441664369572064459407374)) (node (lf 34637770743847) (lf 16711885001) (lf 3490139) (lf 34637770743847))) (node (node (lf 112711552868493) (lf 1116994424628740264) (lf 1080992019110232232) (lf 126454441230366)) (node (lf 5838921751) (lf 1053955576194228362) (lf 136905641320661) (lf 5838921751)) (node (lf 30239724199943) (lf 133605361377491) (lf 3490065) (lf 30239724199943)) (node (lf 62125695688721) (lf 68725718605901) (lf 3285391) (lf 62125695688721))) (node (node (lf 113809185431691) (lf 12617973936) (lf 62129722712109) (lf 131953610063926)) (node (lf 10330573028833030750216) (lf 44535523106831) (lf 136905641107641) (lf 10330573028833030750216)) (node (lf 11879653543) (lf 16443482325) (lf 3522863) (lf 11879653543)) (node (lf 63225610002451) (lf 6376087631) (lf 3408249) (lf 63225610002451)))) (node (node (node (lf 10134610055) (lf 12685058197) (lf 57731273482311) (lf 85771570872336)) (node (lf 114910844559503) (lf 127007486173319) (lf 132507057660081) (lf 138552290541646)) (node (lf 121508719730843) (lf 62127843418129) (lf 16980549821) (lf 121508719730843)) (node (lf 7315365933) (lf 66526426882133) (lf 3490127) (lf 7315365933))) (node (node (lf 11476770955) (lf 100617260679318) (lf 66528037642343) (lf 113260167282716)) (node (lf 14161436819) (lf 1663051) (lf 16309313747) (lf 133056342933606)) (node (lf 87421510402190) (lf 1728595) (lf 3187075) (lf 87421510402190)) (node (lf 11142112669538808283150) (lf 12765570287955625000986) (lf 3260771) (lf 11142112669538808283150))) (node (node (lf 17043571204103) (lf 1423171020843745308) (lf 58830516477995) (lf 136350046027806)) (node (lf 118208171532435) (lf 7315529805) (lf 136905641074869) (lf 118208171532435)) (node (lf 127005338443943) (lf 1089988771796639890) (lf 3522845) (lf 127005338443943)) (node (lf 11879702697) (lf 12839352759550854397980) (lf 3457393) (lf 11879702697))) (node (node (lf 96217938927759) (lf 178126521466952) (lf 139104396091627) (lf 1687630)) (node (lf 50029859676187) (lf 12322848423588720623630) (lf 136905573990584) (lf 50029859676187)) (node (lf 15637815465) (lf 52232775721031) (lf 3522871) (lf 15637815465)) (node (lf 133602945163411) (lf 6375989279) (lf 3539321) (lf 133602945163411)))) (node (node (node (lf 13355901063) (lf 31339772796951) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 936845489248256136) (lf 1035945575462789254) (lf 132506722107568) (lf 131955757547606)) (node (lf 990895282651873420) (lf 14027448521) (lf 139104664527037) (lf 990895282651873420)) (node (lf 12685025453) (lf 8120901717) (lf 3408215) (lf 12685025453))) (node (node (lf 11476885643) (lf 8120639541) (lf 136905372803303) (lf 136349911810076)) (node (lf 116558702747794) (lf 50033081278475) (lf 1099011914909499570) (lf 138554169589866)) (node (lf 2214830097) (lf 63228026216531) (lf 3326211) (lf 2214830097)) (node (lf 792729753094504590) (lf 14832853203) (lf 3408231) (lf 792729753094504590))) (node (node (lf 43433863553039) (lf 16980091053) (lf 15906726059) (lf 117659421818926)) (node (lf 118209782210711) (lf 14832738507) (lf 2039929) (lf 118209782210711)) (node (lf 127005338427527) (lf 7852466261) (lf 3490079) (lf 127005338427527)) (node (lf 11879686289) (lf 14832853149) (lf 3391859) (lf 11879686289))) (node (node (lf 113810124955787) (lf 14228750536) (lf 132507057627309) (lf 1917034)) (node (lf 50029859659787) (lf 114912858300559) (lf 2072795) (lf 50029859659787)) (node (lf 1400875) (lf 12617996333166656798742) (lf 3178821) (lf 1400875)) (node (lf 1482805) (lf 1802448) (lf 3391869) (lf 1482805))))) (node (node (node (node (lf 1204359) (lf 7852236853) (lf 194620672491619) (lf 3359103)) (node (lf 113811198828687) (lf 12027736550504451858438) (lf 1974385) (lf 117661569302606)) (node (lf 120407194820755) (lf 114363102478478) (lf 2072701) (lf 120407194820755)) (node (lf 129204227498123) (lf 118211661586583) (lf 3211591) (lf 129204227498123))) (node (node (lf 109962438189190) (lf 11437260579116744491030) (lf 127558852821190) (lf 131951059927056)) (node (lf 10134659219) (lf 13490512009) (lf 1666395641519816786) (lf 128657491050586)) (node (lf 86441664369572614550798358) (lf 14027432081) (lf 1056831) (lf 86441664369572614550798358)) (node (lf 15906218125) (lf 16711885015) (lf 3359067) (lf 15906218125))) (node (node (lf 42334217707533) (lf 16711622839) (lf 136905372803273) (lf 113260301500446)) (node (lf 3691241495) (lf 120410416439435) (lf 68727597867061) (lf 138554706460786)) (node (lf 12081004712) (lf 120410953392339) (lf 3547567) (lf 12081004712)) (node (lf 1450033) (lf 990912328639266970) (lf 3391851) (lf 1450033))) (node (node (lf 43433863536647) (lf 4228243487) (lf 1062978719843958954) (lf 119858981978166)) (node (lf 3825393673) (lf 15906611405) (lf 13872528070709319761976) (lf 3825393673)) (node (lf 3288670247) (lf 14832836821) (lf 3162411) (lf 3288670247)) (node (lf 8855234388183685070992) (lf 16980353181) (lf 3309941) (lf 8855234388183685070992)))) (node (node (node (lf 4764852231) (lf 12685090997) (lf 16242229475) (lf 3473791)) (node (lf 82208726765350394861289480) (lf 118210990497927) (lf 13577380161131920359472) (lf 131955220676686)) (node (lf 1286173) (lf 62127843434573) (lf 14020102025498824769596) (lf 1286173)) (node (lf 128654404575370) (lf 118761685827734) (lf 3408207) (lf 128654404575370))) (node (node (lf 5033517067) (lf 101167352135846) (lf 127558852591782) (lf 86871887822876)) (node (lf 14161207443) (lf 15638143177) (lf 16443662547) (lf 138553095848026)) (node (lf 10671571094) (lf 132505178546321) (lf 8658067569) (lf 10671571094)) (node (lf 34637770711055) (lf 1117012018962530504) (lf 3244381) (lf 34637770711055))) (node (node (lf 918828891648401546) (lf 1548349) (lf 1117020816129196200) (lf 128653464518686)) (node (lf 47830836371475) (lf 1053962173263995018) (lf 136905641320629) (lf 47830836371475)) (node (lf 56628540203047) (lf 120410953375891) (lf 3522833) (lf 56628540203047)) (node (lf 62125695672337) (lf 68725718605853) (lf 3375473) (lf 62125695672337))) (node (node (lf 87420906365063) (lf 1540280) (lf 68727060930637) (lf 133053121708086)) (node (lf 1269787) (lf 52232104534087) (lf 136904835801273) (lf 1269787)) (node (lf 12416524455) (lf 14832803989) (lf 3309875) (lf 12416524455)) (node (lf 1378131176279400466) (lf 6376087583) (lf 3424633) (lf 1378131176279400466)))) (node (node (node (lf 11208351879) (lf 16443220149) (lf 1612345848116297798) (lf 86871082516496)) (node (lf 792713258540826760) (lf 127008023044231) (lf 132506990739664) (lf 119861129461846)) (node (lf 846763051944411276) (lf 62127843385361) (lf 16980484317) (lf 846763051944411276)) (node (lf 11879686315) (lf 5973401685) (lf 3539279) (lf 11879686315))) (node (node (lf 10403045515) (lf 1515577) (lf 66528037642313) (lf 117658213859356)) (node (lf 1946329107) (lf 50033081294923) (lf 16309313715) (lf 138553901154406)) (node (lf 2214846493) (lf 50033618231379) (lf 3195139) (lf 2214846493)) (node (lf 97318524510375) (lf 12765570287955624935450) (lf 3309923) (lf 97318524510375))) (node (node (lf 43431850270727) (lf 12685058205) (lf 1630362445917470794) (lf 138549069316126)) (node (lf 118209782145171) (lf 7315628109) (lf 1117027414004367540) (lf 118209782145171)) (node (lf 127005875314855) (lf 1089990970819895442) (lf 3408159) (lf 127005875314855)) (node (lf 132503030849705) (lf 14832853205) (lf 3482023) (lf 132503030849705))) (node (node (lf 113810124972175) (lf 1679561) (lf 132507057873101) (lf 1753174)) (node (lf 50029725442067) (lf 12322848423588720590862) (lf 136904768684216) (lf 50029725442067)) (node (lf 12416524425) (lf 52232641470535) (lf 3326269) (lf 12416524425)) (node (lf 100067639189650) (lf 14832836817) (lf 3187075) (lf 100067639189650)))) (node (node (node (lf 13356032135) (lf 31339772698647) (lf 128108608643271) (lf 117657408552976)) (node (lf 936845489248239752) (lf 1646665) (lf 1085497268139327664) (lf 133055269191766)) (node (lf 990895282651824268) (lf 132505178595529) (lf 139104664395965) (lf 990895282651824268)) (node (lf 11879686285) (lf 8120901705) (lf 3424599) (lf 11879686285))) (node (node (lf 13624369291) (lf 8120639529) (lf 132506789404873) (lf 138548935098396)) (node (lf 116560313360530) (lf 58829174300683) (lf 2007157) (lf 133057014022256)) (node (lf 160532187676712) (lf 50033618214931) (lf 3350935) (lf 160532187676712)) (node (lf 96768768688294) (lf 121510733439131) (lf 3424615) (lf 96768768688294))) (node (node (lf 25840603750411) (lf 16980091037) (lf 130307900137643) (lf 119858445107246)) (node (lf 118209782145159) (lf 15906480331) (lf 66528306077753) (lf 118209782145159)) (node (lf 127005875298439) (lf 14564368595) (lf 3522847) (lf 127005875298439)) (node (lf 16174686381) (lf 16980353237) (lf 3424627) (lf 16174686381))) (node (node (lf 113811198697611) (lf 1630279) (lf 1135039063399415980) (lf 1966192)) (node (lf 10404368996933625331722) (lf 114912858267791) (lf 1990891) (lf 10404368996933625331722)) (node (lf 58827026571307) (lf 12617996332616565440534) (lf 3195205) (lf 58827026571307)) (node (lf 3825639475) (lf 1769680) (lf 3416479) (lf 3825639475))))) (node (node (node (node (lf 1204363) (lf 12416622771) (lf 194621209362531) (lf 3383707)) (node (lf 7600842263877932630150) (lf 118211393167559) (lf 13577380161132188991568) (lf 119860592590926)) (node (lf 120407194820747) (lf 114363102445710) (lf 68727329366077) (lf 120407194820747)) (node (lf 129204361715851) (lf 118761685926086) (lf 3293511) (lf 129204361715851))) (node (node (lf 1138699) (lf 101717107957927) (lf 127558852821158) (lf 133050571571216)) (node (lf 10403094675) (lf 14564335817) (lf 1666395641519816754) (lf 131956025983066)) (node (lf 86441664369572614550798350) (lf 132505178579089) (lf 778303) (lf 86441664369572614550798350)) (node (lf 1433647) (lf 136903762043081) (lf 3391835) (lf 1433647))) (node (node (lf 95117487743115) (lf 16711622837) (lf 136905372803241) (lf 117658348077086)) (node (lf 5838725143) (lf 129206509461643) (lf 13724918087124272185396) (lf 138555109113976)) (node (lf 1368103) (lf 133605092925651) (lf 3383707) (lf 1368103)) (node (lf 26941189365777) (lf 1810525) (lf 3457387) (lf 26941189365777))) (node (node (lf 43433863667727) (lf 12685090993) (lf 1941613) (lf 126456051843126)) (node (lf 5972877321) (lf 14832738445) (lf 136905641238745) (lf 5972877321)) (node (lf 3825541159) (lf 16443449557) (lf 3457327) (lf 3825541159)) (node (lf 1466419) (lf 9298154428528259072156) (lf 3252619) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 12416622741) (lf 16242262243) (lf 3506559)) (node (lf 82209907429036952849072140) (lf 127008023109831) (lf 132507057856721) (lf 133054732320846)) (node (lf 51131384569883) (lf 62127843434569) (lf 14020102025498287898684) (lf 51131384569883)) (node (lf 1417261) (lf 118211594469526) (lf 3440975) (lf 1417261))) (node (node (lf 9597722763) (lf 101167352135830) (lf 127008761233574) (lf 100066027552796)) (node (lf 12013756563) (lf 14564270217) (lf 16443662515) (lf 128658296356966)) (node (lf 10671571086) (lf 16174948497) (lf 8658034801) (lf 10671571086)) (node (lf 11142112670088899674126) (lf 1794139) (lf 3318163) (lf 11142112670088899674126))) (node (node (lf 918828892453707914) (lf 68723570810909) (lf 1117024664621220008) (lf 131951999451166)) (node (lf 47832447049751) (lf 1679437) (lf 139104933028053) (lf 47832447049751)) (node (lf 100617059377319) (lf 133605092909203) (lf 3522841) (lf 100617059377319)) (node (lf 11879702701) (lf 68725718556701) (lf 3408241) (lf 11879702701))) (node (node (lf 96216999387271) (lf 1540272) (lf 68727060930605) (lf 136351656640566)) (node (lf 17044376608787) (lf 43435743043599) (lf 136905574121688) (lf 17044376608787)) (node (lf 15637749927) (lf 1761367) (lf 3359031) (lf 15637749927)) (node (lf 1378164161628233746) (lf 6376054863) (lf 3449251) (lf 1378164161628233746)))) (node (node (node (lf 13355835527) (lf 9002857885867424759956) (lf 1612345848116297766) (lf 100065222246416)) (node (lf 936828446616682632) (lf 963883583378350214) (lf 132506990739632) (lf 126458199326806)) (node (lf 990878240020267148) (lf 14027448525) (lf 16980484285) (lf 990878240020267148)) (node (lf 12684992683) (lf 66526426882121) (lf 3342675) (lf 12684992683))) (node (node (lf 11476787339) (lf 3825655849) (lf 66528037642281) (lf 131951865233436)) (node (lf 5704491029) (lf 58829979623499) (lf 16309182643) (lf 131957099724906)) (node (lf 18144022470673) (lf 63227757764691) (lf 3227907) (lf 18144022470673)) (node (lf 97318524510351) (lf 12765570287405265141786) (lf 3342691) (lf 97318524510351))) (node (node (lf 25840603766799) (lf 16980091061) (lf 1630362445917470762) (lf 1425454)) (node (lf 100615985488007) (lf 100344827939109294114947084) (lf 1135041812513849524) (lf 100615985488007)) (node (lf 100617059360903) (lf 1744981) (lf 3440927) (lf 100617059360903)) (node (lf 11879702673) (lf 14832853197) (lf 3539313) (lf 11879702673))) (node (node (lf 113811198713999) (lf 1745097) (lf 132507057873069) (lf 1785946)) (node (lf 50029725442059) (lf 12322848423038629232654) (lf 2072819) (lf 50029725442059)) (node (lf 15637881001) (lf 12617996333166656897094) (lf 3350935) (lf 15637881001)) (node (lf 133052988022930) (lf 14765719760) (lf 3219847) (lf 133052988022930)))) (node (node (node (lf 1140924423) (lf 34638307680295) (lf 128108608643239) (lf 119856431841296)) (node (lf 1204243) (lf 14027399367) (lf 1990771) (lf 136353804124246)) (node (lf 1302559) (lf 16174948559) (lf 139104127525053) (lf 1302559)) (node (lf 15906250925) (lf 14564384981) (lf 3473751) (lf 15906250925))) (node (node (lf 13624500363) (lf 12416639157) (lf 132506789404841) (lf 95668115193886)) (node (lf 1237015) (lf 120410416455883) (lf 68727597867123) (lf 136355548954736)) (node (lf 1417385) (lf 63227757748243) (lf 3449251) (lf 1417385)) (node (lf 96768768688270) (lf 14832853195) (lf 3457383) (lf 96768768688270))) (node (node (lf 43432789794827) (lf 1135011022027194524) (lf 15772442827) (lf 1490998)) (node (lf 819742003734659206) (lf 14832771277) (lf 13872528070710125199448) (lf 819742003734659206)) (node (lf 819750800968704134) (lf 14832804051) (lf 3178789) (lf 819750800968704134)) (node (lf 11879653521) (lf 14832803997) (lf 3473779) (lf 11879653521))) (node (node (lf 96217938911367) (lf 47834058006599) (lf 1080994218401956012) (lf 1982578)) (node (lf 87421711769747) (lf 113813078204559) (lf 1990875) (lf 87421711769747)) (node (lf 1342097980676988938) (lf 119311441748167) (lf 3227973) (lf 1342097980676988938)) (node (lf 4094074931) (lf 14765719760) (lf 3441021) (lf 4094074931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ea364c34b070d 0xa7c18246cb854e 0x15c0d746cd8612 0x1b3e30385b8835f) (w 0x1742368c5ef0bd9 0x137a369c5ed0bde 0x181429446d58866 0x181c2f446d78a8e)) (q (w 0x1b6e30386048db3 0x105436ec6cf0bd1 0x16fa36fc4330daa 0x1b8620d85bf8a82) (w 0x1b6c2f446e38be2 0x15ba372c5290db7 0x5bc227456f8db2 0x1ba600983068dcf))) (q (q (w 0xc1c375c2d90d95 0x1bbe30385cc8ddb 0x15142ae46058c0a 0x152e2d8854a8abb) (w 0x150c378c60f0a51 0x17542ac46f38ab6 0x1bb418446f58ace 0x1bde19083068ddb)) (q (w 0x113237cc0db0265 0x136237dc2a30842 0x10dc24446fd8422 0xa9c1c646ff8392) (w 0x1bbc2dc4701853e 0x1b4c24445b9890e 0x11a4219870389ca 0x81c0fa47058a56)))) (q (q (q (w 0x1c2623984948e0f 0x1baa385c43b092d 0x179c2bf470d86ba 0xf4e1e982730b5a) (w 0xff22bfc159084d 0x21409745ad863e 0x1c462a385f88e1f 0x9c2389c5d50b21)) (q (w 0xca41fe471583c2 0x164e2d885928e2f 0x14fc2b845698ad2 0x1c661f486488ae3) (w 0x17e42d2c6070b49 0x1c7608080088e37 0x9c438fc19b04bd 0x14f42c1472184da))) (q (q (w 0x9ea391c56304e6 0xf841ee87258636 0xc02393c3f907fa 0xf5c3924729851e) (w 0x182e30585288e4b 0x1cae1f083dd04f5 0x1a52396c19f04dd 0x159a397c3eb07de)) (q (w 0xc5c13d47318a82 0x19141f886848e67 0xfcc1f786468e6b 0x17bc2ce47358e6a) (w 0x166630385988b3b 0x138c1bd87378bd2 0x159c2ea860c8e73 0x1cee0d885678a52))))) (q (q (q (q (w 0x163a2a2c5450ad5 0x6040df456b8b3a 0x1cf60e7826e8303 0x17f42fd473f84b6) (w 0x150e2a1855a8e83 0x5122adc07b025d 0x14f42b14743839e 0x1e4097453d827a)) (q (w 0x1d1626484f28ac7 0x4ca3a1c1d30e85 0x764135474780f2 0x1d2e082812c8e93) (w 0x181c2c5474d81a2 0x1d46194872a8e9f 0x166c3a9c5fd0b4d 0x1d5614783068b37))) (q (q (w 0x13ba3abc33b0765 0x1c4c2ac47598992 0x1d6e0ee826e8ab3 0xb6c13d475d84b6) (w 0x8b23afc3fb0602 0xc5c3af47618412 0x1d9613286428ec7 0x1d843a147678cae)) (q (w 0xfcc31f476182b2 0x1c6432347698cb2 0xfc41f686948e33 0x6640de47198e32) (w 0x1dae18f81d10932 0x1db632983ed0d55 0x1dbe32983f30d21 0x1dc632983f10d3d)))) (q (q (q (w 0x1dce32884030c99 0x9940d886f50251 0x1dd61a4838a8deb 0x126424b82a90899) (w 0x183e2d8860e8eef 0x126a3bcc6f30251 0x174a3bdc2a7055a 0x174e24685418a82)) (q (w 0x170a241c2e10905 0x1dfe2f4877d8c0e 0x1e0624386d309c9 0x92a3c1c293060d) (w 0x17723c2c13f0286 0xb6416645dd8bde 0x1e2618383090f0f 0xce01980370129))) (q (q (w 0x12022e1c6ef0b85 0x1e2e24d849705be 0x1202303c6070bb1 0x1e3624d849705c2) (w 0x17623c7c6070b99 0x83412f47118e22 0x1e4e2f484e48f23 0x170e24585c308b1)) (q (w 0x17b4286853f0bfd 0x11a421987808a7f 0x1d042f545ed8a46 0x1e562fa85308f03) (w 0x1e5e09e80010abe 0x19cc32180750c31 0x1e6e25f86528f33 0x17a23cec5fd0bb5)))))) (q (q (q (q (q (w 0x16ea3cfc4a70c0e 0x19522ddc5db0bfa 0xacc22a45db8f36 0x14cc29880008f37) (w 0x14ce14f829a8a63 0xc1a3d0c7410b9d 0x15bc27247a38036 0x14cc182456f8446)) (q (w 0x1e9616285338612 0x9aa3d3c1950319 0x4fc0a081e104be 0x1eae0a682228f53) (w 0x14323d6c31d04f5 0x53420d47af897e 0x1ec604081308837 0x162a3d9c4330f25))) (q (q (w 0xdc09746ef8dde 0xd9c26a47b58076 0x171e2ea85c689ab 0x1ede0cb819b037d) (w 0x17123dcc16b037d 0x124c23f45c58bfa 0x10a60a384288f77 0x1c923dec4bf0d25)) (q (w 0xfe41fe872587aa 0x1f0618f83f68f7f 0x2723e1c1050011 0x11a428747c5855e) (w 0x20400c81328f8f 0xa1c1cf827a8f93 0xa623e5c38f0716 0xe3c1c587cd8542)))) (q (q (q (w 0xe8c143838c8f9f 0xfdc17c838c8fa3 0x1f2c13d835d06be 0x11a424547d38fa2) (w 0x16f62f785bc8fab 0x17be0b0816d045d 0x9ea3ebc28f0611 0xec09747d987ae)) (q (w 0x6400e838e8fb7 0x1f7e1b2827a8fbb 0x162a3f0c0850609 0xe7c1c4458b8db2) (w 0x1c341c646d98692 0x12640b9844c8e1b 0xe8c13d47e3892a 0xa441c747e5873e))) (q (q (w 0x1fa61d5827a8fcf 0x12923f5c7e50719 0x151e20185470bb2 0x135a2ecc35f04f5) (w 0x1fb627784f50422 0x138a3f7c3d50fb1 0x1fce25f87f18732 0x13bc27981770895)) (q (w 0x1fde0b984f48feb 0x11623fcc1870385 0xc6c39944598b8e 0xc8403a83028e67) (w 0x120c0d1872c8ff7 0x1ff604283088e5b 0x8ca3ffc31f0601 0x4b405785ef8bde))))) (q (q (q (q (w 0x714138480181a2 0x9c4106826e9007 0x5040a181e5100b 0x77c0128096900f) (w 0x15ea404c0690132 0x15ee13980010f2a 0x2dc05a8023003e 0x8e09d80e901d6)) (q (w 0x1c1c0fa820904d9 0x147410a84d8816f 0x7d61af83f881d3 0x5c412544d98716) (w 0x1e56194827a8a3b 0x1982405c069025d 0xfe2332c66507d6 0xeb4406c3fd05be))) (q (q (w 0x1a12407c27504f2 0x1a16397868707d2 0x4bc397c0a90261 0x204e121826c9023) (w 0x9b2391c7230279 0xfe240ac2710336 0xf6440bc3fb054e 0x1a2c1f786989033)) (q (w 0x18741f7861a9037 0x19641f7865a903b 0x1a6c1f7868c8cb3 0x207e1f486768cb7) (w 0x2b407148218cea 0x209615082969047 0x492413c07b0261 0x1032414c3f1018e)))) (q (q (q (w 0x17f42aa482b8846 0x20be19283fa905b 0x1b6e29486db09c5 0x1d4c3044831897e) (w 0x20d629483b11067 0x86010823d01d5 0x3ae15a82bb0af5 0x120215ac3a50715)) (q (w 0x78424b483785ca 0x20ee23484549073 0x5d400882a50049 0xa9621d849a8023) (w 0x1fa22d3c82d0b4d 0xc8c3ca47e98752 0xae407983b48f2b 0x12540cf8836905b))) (q (q (w 0x3c012483d8936 0xe3a007c09d0132 0x1ee40e1483f851e 0xf401a83048f73) (w 0x210e37981249083 0x1682422c16b02c1 0x183e1bd85290c1e 0x1822423c6090a51)) (q (w 0x17ee29485fb0bfa 0x160c13945fd8a12 0x182603d81328b07 0x13ba2dcc5b90829) (w 0x16c42d04849891e 0x33c131860e8b43 0x15ce2bc85728c1f 0x212e29482210c22))))))) (q (q (q (q (q (q (w 0xe2a426c0cb0472 0xc02427c3870036 0x14a2428c305002e 0x214e2ea860d8c1a) (w 0x21564278299070d 0xa6a42bc391070d 0x1fd242cc30110a2 0xe941fb485b874a)) (q (w 0x8bc00c816090bb 0x21241fb485f845a 0x181630285289093 0x8b2430c4330829) (w 0x55421348638486 0x1422433c44310cb 0xa5a434c4870f42 0x21ae2128427003a))) (q (q (w 0x10ba436c293085d 0x13ba373c4250dce 0xb0442c486f8876 0x21ce0b7844a90e3) (w 0x21522c0c58104e5 0x16c42d54875874a 0x16c61cf88548b57 0xeca2c8c8530b21)) (q (w 0xff2419c5291066 0xe1a429c3fb06ca 0x10ec24a4877851e 0x21ee0a3841690f3) (w 0x4b443ec0350261 0x220602c877890ff 0x3a2441c24509e5 0x14bc36a40e986d6)))) (q (q (q (w 0x1fe603c87f88dab 0x1b7a37fc52f0dfd 0x99c3b046df8a5e 0x1d8e13a87628ec3) (w 0x229cc5390001 0x14d4000453b8a76 0x629b80008a6b 0x4f229bc55f0279)) (q (w 0x15f4139413d8ac2 0xb5e2c482d684e7 0xb5a294c6110a51 0x15e42a642d78baa) (w 0x153e2bc854e8a9b 0x15922a9c5790aa5 0x17dc29a455f8bea 0x9ce2fb82728a6b))) (q (q (w 0x16ca000c5e70001 0x16bc2c345618b96 0x14e62d785388acb 0x15d22bcc5af0b01) (w 0x15dc29d45758aee 0x15de0b786fa8a77 0x183a2bec2e10f75 0xe4c2bc458187e2)) (q (w 0x1d4c2c64393872e 0x4fc226849a8b0f 0x1c1a2c4c481033e 0xf1c1fd42298452) (w 0x16be3a988468b1b 0x17ba2d9c2b91069 0x122a2e5c005015a 0x14e42b645d58c0a))))) (q (q (q (q (w 0x138c39b83788bcf 0x17de15f88588beb 0x49a307c4790fc5 0x3b409746118ab2) (w 0xb32383c0510df7 0xc1c18087bb8072 0x126c0cf8480906b 0x132c4374885892a)) (q (w 0xa0c13f857a910f 0x4bc01781169113 0x964137488b8202 0x223e1a38876911b) (w 0x20b2448c605090d 0x2b41a84893879a 0x29410980bc912b 0x84e09681170236))) (q (q (w 0x142a44bc3e3105d 0x226e24588998f42 0x10c444ec1470859 0xbca450c27d113f) (w 0x1408446118c22 0x16418886109147 0x229607988288c23 0x1752453c43b1079)) (q (w 0x5ac11645d588d2 0x22ae1a7838e9153 0x221a456c295071d 0x93413748af8752) (w 0xd0407548b1838a 0x22ce38d83b28683 0x166e1d9859b06f1 0x9b22fac0cb0be9)))) (q (q (q (w 0x9240a248b5846a 0x5400448b7848e 0x17d611c85f49173 0x3aa29fc53f09c5) (w 0x15e42e448bb84fe 0x4c20c9c19308e2 0x1dfc41d447180da 0x172625f84030daa)) (q (w 0xfea3bfc34510a9 0x35c09848bd8616 0x230612a8144917f 0x230e237846d0e45) (w 0x137413881c50919 0x66c0f248c5846a 0x1392463c27104da 0x137c2e685e9118a))) (q (q (w 0xe7c1fc48c58bd2 0x232e06387789193 0x13d2466c3a907f1 0xf341d948cf848a) (w 0x2cc2e548d181e6 0x46c05380bc8167 0x172e2a78022814f 0xa12469c017071d)) (q (w 0xbc42c2800d801a 0x142246ac27305e6 0x2b41aa48d788d2 0x9ba46cc38d070e) (w 0x103c21248db83c6 0xbcc00682f091bb 0x237e0f1849a801b 0x22b2165c2dd0595)))))) (q (q (q (q (q (w 0xb4422a48ad81ba 0x12fc46b42d185aa 0x10bc151842691c3 0x239614a838c91c7) (w 0x1c22473c28d04f5 0x8ba384c2a7055a 0x1e541fd48e9815e 0x23b6156888491d7)) (q (w 0x2362464c8c911d5 0x2362477c277053e 0x2212478c2770516 0xbca479c275087a) (w 0x3641c645598ab2 0x23de15187ec91eb 0x9aa47cc6ef0915 0x740af48fb848a))) (q (q (w 0x7da47ec427084a 0x81e1198231040e 0x13ca47fc0d702ba 0x9ea480c2350722) (w 0x1092481c3a70742 0x37447249058882 0x1094150886a920f 0x242e1b587ec9213)) (q (w 0x1b2a486c43b10de 0x1fb2365c36505be 0x1252487c277088a 0x39c094491188ea) (w 0x90427849138122 0xaa43f6491589a2 0x157c0bf491784ee 0x1774252417f8a6e)))) (q (q (q (w 0x10c420c455f8c16 0x246e10a84d69233 0x2476225814109ad 0xfe248fc77d1075) (w 0xce41a049218e56 0x24463ca89108683 0x492491c2a711e5 0x5cc2254925818a)) (q (w 0x24a623a827a924f 0x2162495c28f0849 0x13ca42cc3010542 0x1ba41c6492d89a6) (w 0x10ec0b046e98522 0x33c094492f888e 0x24ce122826c9263 0x17962bc85e5098d))) (q (q (w 0x17923efc2db0fbd 0xc12102c20506b6 0x3541c5435b858e 0x8142844935869e) (w 0xb7424a42058a1e 0x24e61608300926f 0xe2a3d6c3190f59 0x9d4438493b869e)) (q (w 0x1ca43dd830690e3 0xf409747bb851e 0x20d249fc309127b 0xb742c44941850e) (w 0x250e0d1826e8b13 0x22124a2c1dd0932 0x16243f14937926e 0x251e15983088b13))))) (q (q (q (q (w 0x13922ecc2db0bb1 0x10c444246e58dca 0xe3c17f83c49293 0x25361ae83549297) (w 0xa3c1c680ad10ed 0x2c4054883e929f 0x109415686e692a3 0x2416144890492a7)) (q (w 0xdda4aac33b06f1 0x1ccc1fd49578676 0x256e068812c92b3 0x257625f833b0be9) (w 0xc023d9c6d70f65 0x2586150895f877e 0x20d24afc28912bd 0x1c2441a49638542))) (q (q (w 0x13ca384c2750542 0xeac395496589a2 0x12524b3c3fd07f6 0x1fa24b4c27b05ca) (w 0x92427a496b862e 0x25be1b384d692db 0x854278497189e2 0x226e292889a92e7)) (q (w 0x14fa128c2510e45 0x113a4bac525097e 0x230a4bbc2ad02e6 0x13924bcc4c50986) (w 0x25ee2928437047a 0x2b600c80ad0011 0x25f621a84371185 0x25fe1f183df04f5)))) (q (q (q (w 0xc22037c06f0381 0xd741a8498180fa 0x1ee40b181c29307 0x1f661b287d88f73) (w 0x26160e087a70385 0x1fa24c3c18d0379 0x2252488c3a91222 0x16643c9489586ba)) (q (w 0x262640b83ac8f27 0x22324c5c32107f5 0x954136488d83b6 0x263e12c88c0931b) (w 0x1b7627286dd0831 0x6f24c8c16f02c5 0x1c071499382a6 0x265e17287e2932b))) (q (q (w 0x45c08c81a10099 0x3cc1f681269333 0x26760a381b09337 0xc2436580350789) (w 0x13ba4cfc2c50602 0x24743fa490b9216 0x16ec25247f58fda 0x24762a2899c8b77)) (q (w 0x26762178501081d 0x10bc21881470add 0x7443bb456f884a 0x25341c641d1827e) (w 0x26860558008929b 0x1e1e3fe8787060d 0x268e0e1803b1309 0x1d2a386c70d060d)))))))) (q (q (q (q (q (q (q (w 0x73409e474b81a6 0x269e0ac8230934b 0x2249fc07b127d 0x26ae06c89a981a6) (w 0x1094217816f02bd 0x26be06c8130935b 0xa443f3835d0719 0x22fe04088be9363)) (q (w 0x10ba4d9c0d30259 0x41c09749b5851e 0x26e614789ac936f 0x8ba3e1c1070f85) (w 0x5840a0816d03ee 0x100c25249bb840e 0x26fe0e58618937b 0x1fd24e0c2b30605))) (q (q (w 0x103423249c3850e 0x1e7425449c589fa 0x1f5c386883e938f 0xdfc376470d851e) (w 0x53433c49c986ba 0xab4151838c9397 0xe2c00b87cc939b 0x5410347cd871e)) (q (w 0x5c21749cf9376 0xd941c549d1802a 0x1c044a049d38692 0x344004494184ea) (w 0x26524ebc0d713ab 0x275c09949958006 0x8b406b89a093b3 0x1e0428549db8462)))) (q (q (q (w 0x2776207842e8f03 0x1cca4efc43b084d 0xfea4f0c3fd07be 0x13e420749e38fbe) (w 0x279e00c813093cb 0x259a4f4c0090102 0x1c624f5c72712d6 0xa2439549ed93ae)) (q (w 0x24a63bd89288513 0xfe44f7c96b07f5 0x27ce151829a93e3 0xa6a4fac4690a15) (w 0x404097429b8542 0x104021879693ef 0x3d405a81108083 0x2d622284948087))) (q (q (w 0x44602d80670c29 0x44432280570c35 0x27e61d287348223 0x12324fdc28105e9) (w 0x159c0d949fd8622 0x159e03387788367 0xde239dc14d0e75 0x6b436b49ff819e)) (q (w 0x1d3c36782f50832 0x65c0c641ad8502 0x1fc0984a01837a 0x281613086569407) (w 0x22e2503c58705e5 0x22e60df81bd006a 0x190c504c2630cbd 0xef41af83549417))))) (q (q (q (q (w 0x1f5437782f2877b 0x1382506c3110572 0x1e04270479f8f3e 0x14945064a0f8a4a) (w 0x10cc5074a118a4e 0x1fc0044a1388d2 0x58250bc079142b 0xa5a50cc015010a)) (q (w 0x5b40de4a1b91c6 0xd7c1a84a1d82e2 0x287e057823286a3 0x28860b8816d0375) (w 0x422511c8ad0f99 0x36c0984a258696 0x1f340ac8086944f 0x286641f8a188f9b))) (q (q (w 0x76c192804b0139 0xe2c11f81450fca 0x5b450c87cd0022 0xe3c0578233144e) (w 0x21f406d80090162 0x36c096404b81b6 0x2734226404b8096 0x1f363ca849a813b)) (q (w 0x288a43ec2590289 0x81c3d88131096e 0x36c02580050466 0x273400a8130939b) (w 0x4c2025c04b01b6 0x273600480d9142e 0x73c50cc19704dd 0x9240a281cf037a)))) (q (q (q (w 0x2c415a4a23848e 0x28a650b80d3025a 0x51400481cf0301 0x28a409880d30032) (w 0x60612382491446 0x604511ca050cbd 0x7c02041818096 0x11ce23984969453)) (q (w 0x1fc515c16d02c5 0x285a516c1bf037a 0x3b41c5812f01a6 0xadc1d883b50666) (w 0x13fc27e86770cf6 0xf1c32f8a050a4e 0x28be16787e507f2 0xca433c84330cf9))) (q (q (w 0xfe41fe872b11e2 0x10d415c88d49463 0xc5c33e86730866 0x2356293830b0646) (w 0x10d43ea85791349 0x23224d2c52512f6 0x1f1a3c5c1d90f16 0x1f940c883f9078e)) (q (w 0x1d0420388d508ae 0x16d409e874f0efa 0x26942bc85cd0b9e 0x10cc4bd836f0a4a) (w 0x101a0c8c30b086a 0x20ec29ec53d0b6e 0x16a416b85c7008a 0x64451783cb056e)))))) (q (q (q (q (q (w 0x19ec27f86770616 0x10cc4bd867f09fa 0xae447c800c808b 0x19cc2c281c50622) (w 0x1e443f0827304de 0x1f941f182db059e 0x25e402283fd07f6 0x19f44bd8433086a)) (q (w 0x13f433b867b0f16 0x12fc261867f09fe 0xdbc2938505098a 0x12c32f8a050f0a) (w 0x8d4272843109c6 0x11629281810d02 0x92c170820d0a41 0x109c395816d07f6))) (q (q (w 0x28c420783a30fca 0x1a0427d84f709f2 0xf743e641918862 0x19f4139c1d91192) (w 0x1a0c0c886790866 0x138c21884bd008a 0x1a0411a852509ca 0x12c32f8a050302)) (q (w 0x13dc26a8a30808b 0x19e40c884fb0422 0x10c4139867d0866 0xae417841918d02) (w 0x9f4339831105af 0x19ec20784251256 0x13ec27b84f90cee 0x1f6c0e145a98a4e)))) (q (q (q (w 0x34c06c8a170012 0x87c2558333071e 0x105420b827d028e 0x281427c867b0806) (w 0x19fc30386cf0cbe 0x9cc33e85a90cf2 0x87e3a7865f140a 0x1124227897711e1)) (q (w 0x83413784fb03b2 0x13dc10f81770496 0x197c50281810322 0x1404478421f8096) (w 0x19e427e835704f6 0x122c219867b12fa 0x9bc0e2848d0faa 0x9ce29281fb041a))) (q (q (w 0x97c50b81131365 0x74c0b6826f0382 0xff418582730496 0x1a043c283f9101a) (w 0x12c32f8a050302 0x3fc4d941138d06 0x70412f8a1704e7 0x92c0e9816d04de)) (q (w 0x197c50281810f0a 0x7c3cb45a98096 0x24415d843708de 0xbcc33b848d0916) (w 0x19cc04f874b0622 0x14940288085142e 0xaee32f8a050a4e 0x9c08080230c61))))) (q (q (q (q (w 0x2fc06980d90012 0xb3c15d8131025e 0x1a0411a81130fca 0x17cc2a7854d0302) (w 0x1a0c2f885410e9e 0x83413781c503f6 0x1142f4821f0b52 0x76433e40238096)) (q (w 0x16a4106826f0046 0x281402285e9043e 0xcc2011c04b0cbe 0x58c13b835f10ee) (w 0x41c08081c307ce 0x34c06c80090076 0x19da013c131025e 0x1d2c00f82f301d6))) (q (q (w 0x285c0488673013e 0x1d3c0138051010a 0x44c2eb85cd0a9a 0x9bc0e281d90cfa) (w 0x149c2d48141041a 0xe6c045865f140a 0xfe40c08681073a 0xe441fe830b101a)) (q (w 0x1caa022c04b0046 0x11427b83d911de 0x8c1c883f907fa 0xfe41c884e48047) (w 0x64410f83e50bd2 0x60434082350a4a 0x4ec318865f140a 0x472022c04b0046)))) (q (q (q (w 0x27e1f183fb05c6 0x285c02680ff0229 0xfe41fe802700f2 0x9bc0ec809f0fca) (w 0x16a40a0820f041a 0x8c09d8631008a 0x197c50281810f0a 0x632011c08b0096)) (q (w 0x9e0978a210076 0x364004803b037d 0x1cc098812f01a6 0x8c30c804583ae) (w 0x8e025865f140a 0x9ea025c1570465 0x1b4004408b8692 0x1ef4347406d80d2))) (q (q (w 0x18ac25f862681d7 0xfe440683e68227 0x149c292895c8303 0x149c2cd41918732) (w 0x87e02d8a10841f 0x25404d82e3009d 0x26e1b283e6809f 0x45408c82e70099)) (q (w 0x4661c883fc809b 0x149415c83110b85 0x9d413b83e68577 0x9c22cdc8170693) (w 0xe441fc45a98492 0xc2c08c45b7878e 0xe2c42780de8233 0x1be0a8806e8b87))))))) (q (q (q (q (q (q (w 0x9ea0a8c5c51075 0x7022f9c3250656 0x21ca3c5c0130032 0x1ef627884f3055a) (w 0xd9c13b887309e9 0x63226bc7bd09ae 0x28743e6c1c1006e 0x5b60b8816d027e)) (q (w 0x23ca3edc4330911 0xfda439c2770f2a 0x212429048d58f2a 0xae41da48498e56) (w 0x1f404189a091e7 0x23e60e0822d0462 0x25761fc836b0301 0xa6220ac5bb0829))) (q (q (w 0x16ee1aa88d9000a 0x224629684691121 0x13b40bb82ad089d 0x2696221842692f7) (w 0x17d22b4c5690361 0x91411645f58732 0x100c370860c9367 0x28761cc86808dc3)) (q (w 0x28be04280730661 0x1dda518c2a9089d 0xeec1c34a338346 0x28de1218270946b) (w 0x287c4ad4a3983a6 0x15044fe4a1f81a2 0x9dc13c83309477 0x28f648587ed07ee)))) (q (q (q (w 0x8b251fc1070011 0xa8c42a4a418416 0x96c1354a43870e 0xdc0de4a45839e) (w 0x8b405581f6948f 0x5643bb4a498462 0x4fc0cb81a3037a 0x291e52381c09497)) (q (w 0x442526c1dd0289 0x512527c31f065e 0xd9c4944a51848e 0x24a627a878d09e2) (w 0x294e0b9816f0381 0x249252ac4470f19 0xa8c27a4925826a 0xe7c39942a3870e))) (q (q (w 0xff252cc3fb14af 0x17cc0f24a5b8fca 0x31c3314a5d8f2a 0x29861d187d894bf) (w 0xba41f786650cc6 0x15f60cf857c8cc7 0xef2332c3811129 0x14b43ea43bd8162)) (q (w 0x2d618e80b48fab 0x1f1a18ec52b0f5d 0xfc44ff47af8a5a 0x22561f489548f8f) (w 0x12a4aaca171415 0xfac416404b81ba 0x23461f688d0905b 0x23ba449c3eb1125))))) (q (q (q (q (w 0x4d445248ef854e 0x1c261538708914b 0xa8a498c3f11261 0x9e43b142a3874e) (w 0x23fe00288fe8ec7 0x295229fc5250a7d 0xc40449ff827e 0x20c629588309013)) (q (w 0x17da434c52d10d1 0xfcc30845f784ea 0x231629788c48c23 0x24c21f4c3e912ad) (w 0x14bc470493184c6 0x16ce1f585b291c3 0x6b23c3c0850f0d 0x66423f41ad87de))) (q (q (w 0x7b401585e688ff 0xec405080c90402 0x225425584a50766 0x28629384030676) (w 0x81a064c01311a5 0x31432f44ab82ae 0x2e407f804c91a7 0x9b2026c00704aa)) (q (w 0x105a05cc24712e6 0xc45149578806 0x285e3c2826a9147 0x70c01f84630f4d) (w 0x8fc12b826a88c7 0x291c0cc818c8f4f 0x27cc1804a55837a 0x299611f814494c7)))) (q (q (q (w 0x1fa44414a678486 0x29ae13a848094d3 0x8ba536c2810831 0x140b04a6f8412) (w 0x8240fbca4903ee 0x29ce28b849694e3 0x8c253ac2990719 0x29ac2264a778026)) (q (w 0x29e607f895a94d7 0x8c453dc1590f79 0x22e601d88b894fb 0x113a53fc461081d) (w 0xdea471c42711c6 0x149414084330f26 0xf1c45e47938a4e 0x1ad421986c6917b))) (q (q (w 0x344474895a9503 0x27de03c89f69507 0x292202ac0550121 0x5ac5244a8589ee) (w 0x2a260188808950f 0x9b2545c0830f45 0x10cc3614a8d931e 0x74c0a246c38d66)) (q (w 0x2a4611f8742951f 0x23a250dca1b085d 0x12fc35048e981a2 0x8c1174a938d3a) (w 0x2a5e1268748952b 0x48e09182b90ab1 0x282453382451495 0x15660ec827104de)))))) (q (q (q (q (q (w 0x190a158c2b10049 0x8fc13645598ab2 0x15662ac876694cf 0x123254cc3e30fc9) (w 0xc544614a9b917a 0x2a7e0ac88e2953b 0x2a8636084bf0d79 0x10cc253878f0911)) (q (w 0x19ba3c7c5250806 0x9aa336c66d097e 0x2252337c24903a6 0x100c4304aa38196) (w 0x2a9e21984e0954b 0x14ea554c34b109d 0x1f52077c0f101de 0x3823d0c7af0f42))) (q (q (w 0xd40044aab874a 0x1e7e292879e955b 0x29da557c3991129 0x22cc18e4a77802a) (w 0x2ab2459c527079a 0xc443d04ab18026 0x2ad60e586149567 0x8ba535ca6b0f19)) (q (w 0x16645574ab781aa 0xdc01f83049573 0x14ac2fd831c9577 0x2af618f849a8bf7) (w 0x13d2467c971119d 0x92422184f112de 0x25f41cb84de92df 0x9ea1cbc52b1186)))) (q (q (q (w 0x96c0a2495f92be 0x2afe136825712e3 0x111c278851b1071 0x13c228dcabf04da) (w 0x100c35144c98992 0x2b06130865e957f 0x125c22284ed1241 0x2122561c51b04ce)) (q (w 0x13a6274844509da 0x13bc29083f50929 0x13ac28883f89093 0x146c56184e91092) (w 0x133c28c88d489d3 0x13a423c87e909de 0x13ae39583fe899f 0x1fa42678445091e))) (q (q (w 0x51223cc4e908f2 0x125c29081dd0422 0x15f41fd42119072 0x540c681be891f) (w 0xfb432244cf8006 0x3cc31844e987d6 0x190c06386748a33 0x21260628a5e8a37)) (q (w 0x13e4108848f04dd 0x123e1338a728423 0x84428a87510929 0x29cc1354211891e) (w 0x95c136448f8422 0x9b412b81448a2b 0x84424781e103ba 0x123e538885e8423))))) (q (q (q (q (w 0x1b2614f82a70d91 0x1bf23a8c0cf0445 0x19c37a4a5f86ce 0x29c62d388d08deb) (w 0x14461fc851112b9 0x9ba4aec1d704dd 0xc442ea4a7383b6 0x15c0934ac38a5a)) (q (w 0x2b1e02b8646958b 0x14f625f84c50a79 0x238a436c15b10d9 0x191a529c42714a6) (w 0x13742854ac99092 0x141c24444dd8912 0x1c43c1450789c2 0x1e0e039812e80e3))) (q (q (w 0x2612565c5c708ad 0x40440540838106 0x2b616280ac959b 0x2692567c2c50609) (w 0x6643c649a582a6 0xb0c38c4ad18e16 0xc841fe4ad38e6a 0xfe41ef85f295ab)) (q (w 0x38a56cc3fd15af 0x22bc3ca4adb8152 0x54c3e68992915f 0x264e18b85f68f9b) (w 0x13ca0ddc1470375 0x263256ec4cd048e 0x17cc1fe4adf848e 0x2b8e27f871895c3)))) (q (q (q (w 0x26422d3c5a71059 0x2334475482d802a 0x4761b4811c919b 0x15f2572c4fb0e31) (w 0x14861fd852109f2 0x11ce0bb847302d9 0x12643bd82e504f5 0x25e60e489788afb)) (q (w 0x1c5a573c7850f21 0x1fa41fe4ae98fd2 0xff41f187e895d7 0x13042534aed87f6) (w 0x13062da813d080a 0x176030805d0a71 0x15f2030c32f07f5 0x1e2c4d0457d86ca))) (q (q (w 0x5644d3822d148e 0x11ce0ea84729343 0x249a4c3ca47130d 0x1d163a284c9055a) (w 0x134422582ad09e5 0x5dc4324915922a 0x10f4196849a90cb 0x824106822c865b)) (q (w 0x2bbe1ed83fa924f 0xfe2578c14f1491 0xfec1928af38fd2 0x2bd4195872a95eb) (w 0x1e545764af792ce 0x24a424b4af987be 0x10ec0ec885e9253 0x179c0f74afb848a))))))))) (q (q (q (q (q (q (q (q (w 0x42a880fc83df 0x3f605181ee8003 0x20f7c2810835 0x1c2a000c05f00c6) (w 0x4a202fc1a30336 0x3bc2c1406380ce 0xfc22e82ca8837 0x11762d3899a8597)) (q (w 0x27ea2a8c91d0461 0x15422b4c14d0ad2 0x15463bc8529017e 0x64a2d3c1551491) (w 0x64e284850d05a6 0x42e00180050215 0xeca169c97d0919 0x29b21a0c3b50682))) (q (q (w 0x11a434645e7829a 0x68c3c6470b8d16 0x1334278491d892e 0xcde19b857a94db) (w 0x255a2bdc1a3092d 0x3cc3084957829a 0x2a9c34046118572 0x193a57ec6790cfa)) (q (w 0x266c33b4ab5956a 0x5040a181e495ff 0x19cc03386429603 0x2c163ea86549607) (w 0x186a4dfc9bf0cf9 0x18c2583c68d0396 0x162c1794aff95fe 0x2c260ee826a8b17)))) (q (q (q (w 0x1874585c0570ef1 0x2c3e2b3868c961b 0x244e2ae854d1225 0x1862588c25b14e5) (w 0x15c0944b1380ae 0x2b143234b15818e 0x229431e4ac58c3a 0x90c38a4b178d42)) (q (w 0x2c664938a488e2b 0x1a8434f8a930a19 0x46c1b680bc9637 0x57407040bd822a) (w 0x38642f822d045e 0x19ca08ac1db04d1 0xe2a08dc7650ace 0x19c339426986ce))) (q (q (w 0xd9c42a436d8252 0x3544cf800886cf 0x22b441f828f10ee 0x45612c8114933f) (w 0x2c760ee857b04d5 0x2c7e1158385085d 0x4a2590c9bf0361 0x23041364b239626)) (q (w 0xe3208ac115164b 0x12cc3734b2792a6 0x13f441f828f1282 0x44157838c9283) (w 0x3740044011804a 0x1ac3eb42af81aa 0x1bce3798b229653 0x11921b6c76506d9))))) (q (q (q (q (w 0x125c20f80950072 0x514023818508ee 0x1b6413d418583c6 0x126424b83270aee) (w 0x614004814508ee 0x8fc0ae832d0022 0x20c435e401183c6 0xa3c59341858d82)) (q (w 0x23c40568728864f 0x254c3738a3110ee 0x2b6471828f1256 0x125e103815d0011) (w 0x2cc103801d1375 0x26ee1c586d9871a 0x238a2d3c1410b4d 0x61435f4b238456))) (q (q (w 0x2c9e12185a6830b 0xa3c43b836111b1 0x2cae147838c86c3 0x1bb2584c25b1611) (w 0x10cc3444b2d851e 0x78421f878c965f 0xd2c4cf443f827e 0x6c1c18824933f)) (q (w 0x2cc60cf81e4904b 0x2cce31880f30ced 0x27f2169c2d30915 0x2922302c1cb0c0a) (w 0x82442f44d789ae 0x7de0fb885e966b 0x188c31284690fb5 0x12fc4fa4b378c56)))) (q (q (q (w 0x1ac435a86b30d5e 0x1ad623485fc8d5f 0x109a4fac0570aa1 0x2259cc15502e6) (w 0x12d459c4b3b858e 0x5541388863096b 0x1ebc3534b39918e 0x6263da8188967b)) (q (w 0x2cfe1388a87118d 0x276a5a0c069136d 0x24f24edc00902ba 0x35c238493d80d2) (w 0x1b60368a269687 0x4bc017887d0179 0x12e42154a278202 0x12e625b82328857))) (q (q (w 0x15ee0ee857b04dd 0x225a2c431028a 0x254601a808712a2 0x2d1e0028161143d) (w 0x925a4c0350211 0x9604a80990556 0x1d6a04ac1db0289 0x2544098409984b2)) (q (w 0x22155c0db025a 0x4c23adca79144e 0x36c5a38951939e 0x5e60bc82b0944f) (w 0x27ea158c0db1529 0xfac16b49fb87de 0x2496131892485af 0x25ba026c1430099)))))) (q (q (q (q (q (w 0xfcc37a496f8282 0x2a562238afa8deb 0x29ba3edc52f0fb5 0x98439d4a6f841a) (w 0x184609b86108e77 0x233a2b3c3f30acd 0x4fc01348cf848a 0x244e09c8912804f)) (q (w 0x2ac2169c52b05a5 0x98c3a84ab18152 0x23ce1f588f28ea3 0x1752153c2a7122d) (w 0x9942b345d58a5a 0x15a613085688acf 0x12721a0c3eb0681 0x2248bc2e505be))) (q (q (w 0x5c4a64afb80f6 0x6640a2494d8192 0x2d3612181449697 0x145251bc1df146d) (w 0x90c5414515847e 0x36c0988a27139e 0x2a0c53b8008944f 0x4b40988b4f806a)) (q (w 0x8f454e4b5181b6 0x122424684c50986 0x27ea54ec4df09ca 0x17409446ef8dde) (w 0x8bc0f680bf0ada 0x129c19f81e703fa 0x14a42ae82190abe 0x17611a860b0bba)))) (q (q (q (w 0x232a0f6c24f03d9 0x176c08988cb80ae 0x2c543274b538eca 0x94258ac7650c4a) (w 0x8ec28583d1079e 0x1954316846911c2 0x232c30942518c9a 0x2384087850a879f)) (q (w 0x232c311410f88d2 0x2d54087868296ab 0x10d41288829079e 0x1b6c26f8169162a) (w 0x17a42fc855d16a6 0x9463b286d70a52 0x19da58ac8cb0c41 0xf3c0798b578a02))) (q (q (w 0x14a42ae86431052 0x189a128c2510eca 0x9445acc6511196 0x10404642518eca) (w 0x30c060823b047a 0x2c34418854901ca 0x1a6c02b81cb0dae 0x18d4323869d0c3a)) (q (w 0x9463b282510d42 0x194c31488cb0d3d 0x94612885498eca 0x30c189841b1589) (w 0x14a458689130aba 0xe6c1ce80570396 0x18d4323861d0d36 0x1d942a482510732))))) (q (q (q (q (w 0x71409081b084a3 0x51c13e878d06f6 0x2c542138425163a 0x1cc42078b550806) (w 0x20a4305859d0c1a 0x1745ab85290aba 0xf3c41480f3046a 0x1b6c26f84310c86)) (q (w 0x14a45a985e90aba 0x2d6412887650dae 0x1e5a02ec3990eca 0x23456281c701e2) (w 0x3942a585430082 0x8ec11e80c30182 0x1d9441887790de2 0x106323861d00ae))) (q (q (w 0xf4425481ed1635 0x165c2c1856d0686 0x266c07880ef0a72 0x17741cd839d158a) (w 0x30c06085430bf2 0x1bc436b860b0082 0x1a7430e80570ef2 0x1a8454986350c8e)) (q (w 0x1063b2821900ba 0x27f202ec3990c51 0x146c379408d8dde 0x6ac20b40c18eca) (w 0x1df436b840308ae 0x11a43ed85cd0d9e 0x39654189da8187 0x30a077c5a7118d)))) (q (q (q (w 0x214c1d640c38866 0x6ae198812187fa 0x2ae433b41c7901e 0x220f6c31d0bf2) (w 0x205c1d683691116 0x7b4341423b87f2 0x231c5808a868687 0x19ea1e7c1a704e2)) (q (w 0x16dc418441b8faa 0x152e084812e8a37 0x119416382fb168e 0x15b60f2819505f7) (w 0x9bc3c8819705f5 0x484198872d0ada 0xbee121880f0b36 0x119416488bf0011))) (q (q (w 0x6740ca80bd0202 0x21f413781e51662 0x203c28182fb14f2 0x8fc12181a7081a) (w 0x30c33d4195879e 0x1a044df86830cf2 0x287433a40c38cfa 0x15b62fd897505f7)) (q (w 0x19fc0ca85010185 0x90c591812c8187 0x69c07788ff147e 0x65620785030e9a) (w 0x275c2cd807b0355 0x203c097812d017a 0x2f6137819d047e 0x1a0c25f8a1d0e71))))))) (q (q (q (q (q (q (w 0x8ac216827d0d02 0x166c098844f017e 0x90c11a8101006a 0x19d447f80090a02) (w 0x7940ca8501017a 0x30c077824304de 0xf343ab40bd834e 0x17a431886770b4a)) (q (w 0x1a0450e84bf09c6 0x7961e685fa8357 0x3b434181ab0ce9 0x8d405e895b14f2) (w 0x65428081a701de 0x9642cd40bd8186 0x275403d8145038e 0x8fc121812f025a))) (q (q (w 0x3b40d586828b2f 0x165c33a875b0357 0x90c11a88ff017a 0x14040d380ef047e) (w 0x2f633f80c3032a 0x30e0b0892703ed 0x30a0cac5410fb5 0x9b451b8b43034e)) (q (w 0x2b3407240c3817a 0xf34318459784be 0x1a041a186358cee 0x19fc12686750d06) (w 0x2634104822f017e 0x66c05e80c30b2e 0x22061c26d04e2 0x30c1a1cb410e9a)))) (q (q (q (w 0x512061c0bd1686 0x6ac4ad459794e6 0x68401280690012 0x99c5a18145111a) (w 0x8d411f85970cea 0x30e05e8a370186 0x19fa0d5cb430685 0x2f605e81ab0186)) (q (w 0x9b4137823f1499 0x2f40d5c7150187 0x165e01a80868687 0x9c40cd87150289) (w 0x2fc31a81ec8ddf 0x1a041268a6f0d06 0x35c53b813083db 0x26340f686748de7))) (q (q (w 0x19fc05e83430dde 0x1bbe31a856c83db 0x51404c86810d06 0x8d411f867f049a) (w 0x7b41a180bd0e2a 0xab4280883c83db 0xd0e1fe83fb0242 0xfe401c835d0789)) (q (w 0x1e5408383d5025e 0xe41e247398012 0x1d5e0048107025e 0x1d6e1fc83ad06ba) (w 0xca43ad83d50f29 0xd0e3a686f30686 0xff424e82ad0241 0x146e28d856c8eb7))))) (q (q (q (q (w 0x15b606b88ff12a1 0x68c2b687390eb5 0x8fc0a281dd04de 0x1c540f6874d0686) (w 0x2a0205ec1a7017a 0x15220f6c6e51062 0xd0e31486530272 0x152632a8b170d59)) (q (w 0x4761ef811d07f1 0x15b632481390c3d 0x1a7432888a50c71 0x21f609c86128e73) (w 0x1ce42fd83cd0c5a 0x15241a182510ada 0x9463b286f10a86 0x18e402b81371335))) (q (q (w 0x1d9432886270d52 0x15b650e8830826f 0x19d433f87650d06 0x8fc0a281db0686) (w 0x9b413782350486 0x69c59f4639817a 0x94412a8259169a 0x94631c824d017a)) (q (w 0x150c2a486350bf5 0x1a044c7824d0de2 0x263c39c45498eca 0x94451b85490d52) (w 0x1d9437885430c72 0x4d431e4251817a 0x8fc04a45498caa 0x18e651b826d04de)))) (q (q (q (w 0x1fc22b6c56d0ce9 0x1a84315813916a6 0x9b411a856d0caa 0xd0c3b286d70bd2) (w 0x19542a480c08adb 0x8fc5a6851b04b2 0x15b412683cf046a 0x30605e87650686)) (q (w 0xe5e32383970c9d 0x31c1b6813507a5 0xf3e16a843506db 0x19c17a827f06d9) (w 0xb5616a83cf0d1a 0xe5c16a82d30d35 0xd5c0b4814503f6 0xc2c1c883ad09be))) (q (q (w 0xfec1fc88171316 0x146c2fd850b078e 0x17e42f485cd097e 0x150c30687130dae) (w 0x71412687650de2 0x1a0a16ac6830336 0xb5413882350a36 0x9441d78639049a)) (q (w 0x30451b80bd0eca 0x102060c67f0d02 0x18544c7862d0276 0x9460608715017a) (w 0x10416ac13510f9 0x9444608041817a 0x3040f1819b0e2a 0x31c09c8b0a86db)))))) (q (q (q (q (q (w 0xdb434f86530c52 0x1d9406081ab03c6 0x104128436d817a 0x68c3ad832f0686) (w 0x20141388b4d0132 0x30405e81ab06da 0x5040b988ce8083 0x30608a825e817b)) (q (w 0x29a42f980491011 0x91427983a90012 0x249c220815d1506 0x82442f821509e2) (w 0x24cc0cd88c70182 0x69c1228271017a 0x22404b40498082 0x17cc41782e70ec6))) (q (q (w 0x5e4070800714d2 0x91427983a909e2 0x13c40ae84210092 0x82410a892710be) (w 0x66c0d388c70182 0x91413880bd1266 0x2a5427840498082 0x2261228209042a)) (q (w 0x224467843b03ed 0x24cc13880bd0092 0x1060d38041048a 0x10cc18881ad1189) (w 0x4c42cb812c8093 0x14545438270812f 0x9b412d81450082 0x1482070c0410a2a)))) (q (q (q (w 0x181c26a80a1078e 0x17a439385990b4a 0x10cc02484e50ce6 0x126340867f04de) (w 0x13544a982890a41 0x23fc11580970e4e 0x1864024867911c6 0x19f450e867b0cee)) (q (w 0x8d410c87670cea 0x9bc20785150486 0x109433c4049834e 0xfa4218843304fa) (w 0x19f450e867709ca 0x1482050c6750d02 0x2820bcc3f909aa 0x1b5c2f4860b0b3a))) (q (q (w 0x13e420781db0092 0x9bc0bc83d9028a 0x8d402085150486 0x90c4b8867f01c2) (w 0x126020851501c2 0x1c54050c75d0289 0x12602080490a2a 0x96c524816b0289)) (q (w 0x124122893304e2 0x15e2020c0410a2a 0x14f409e883b056e 0x1d043d78509049e) (w 0x173c31a86310efa 0x1f541ab811d0b9a 0x19dc234830b0e66 0xff44b181208093))))) (q (q (q (q (w 0x87c339804901c3 0x19ec340880f0cee 0x1c0c21b843509fe 0x1a0433d84690e0a) (w 0x186433a8a1d0cfa 0x1c8a024c68309fa 0x130c21b84350626 0x1fc454e85d5098a)) (q (w 0x19f450e86190cf6 0x173433a86810d06 0x27ea0d5c6d70bd2 0x13f40d541ad8622) (w 0x63c0ed819d0092 0x9b411a81c514ca 0x126020881304de 0x122070c80f01c1))) (q (q (w 0x8ea024c8130186 0x1d9c3d786f3078e 0x17342e786d70e82 0x1a0c33d84690fb6) (w 0x97c0e28679049a 0x1a040f9819b0282 0x104133816b10c6 0x218c25a8049034e)) (q (w 0x30e33e804102d6 0x166c3d0830b0241 0x6ae27f86830c6a 0x9340a2867b04aa) (w 0x104024819b038a 0x232061c67d0186 0x19cc219805b0622 0x1a0433e86190cf2)))) (q (q (q (w 0x13f4061408d8cea 0x9340d540c38082 0x96433d867d0357 0x9c44028243028a) (w 0x87e02080490186 0x13fc3a086350f5d 0x1a0c11a84e50bd6 0x14f415c891e8477)) (q (w 0x1ebc29f87990bf2 0x2d0c33b8635004a 0x69c132876709fe 0x9463418243046a) (w 0x1ebc09e82d10af1 0x171426284c30a7a 0x1b5c42386db0bf2 0x8ec219843504a2))) (q (q (w 0x87c4df81cb0392 0x28740c782590342 0x1a0c33e81450cf6 0x201412686750d02) (w 0x30c1388243046a 0x3a061c0410092 0x30a0e4c3fd0f8a 0x28a2061c04109fa)) (q (w 0x24404780210086 0x16542a6854f0aa6 0x19cc02d82b905e6 0x48409d830b063e) (w 0x18d43408675143a 0x13fc05f88730cee 0x954117885f0c62 0x51430c81fb03e2)))))))) (q (q (q (q (q (q (q (w 0x9c40e2819b03c6 0x19ec3418049049a 0x104061871509fa 0x162c2724021834e) (w 0x15ec33b84310572 0x1864339805b09fe 0x1d6c185832f063e 0x99c0a28a1d0346)) (q (w 0x19ec0108235047e 0x13f402486750d02 0x8602080c30e2a 0x82021c3d907f5) (w 0x1b52010c04109ee 0x1b52020c7db0da6 0x7b436140498f02 0x12fc024408f8dca))) (q (q (w 0x19f433c8469143a 0x19ec33a86830cfe 0x30e1ce88c28093 0x299a0f6ca6b0eed) (w 0x73c0e981450ec2 0x150454d831c843f 0x1b542f585f10e82 0x19e450e84bf0866)) (q (w 0x19d4341867f0cfa 0x2a4413681c5049a 0x1a040108657043e 0x12428086ee8477) (w 0x612024c6830cfe 0x934024408f811e 0x20145a682590d02 0x8ec138823504de)))) (q (q (q (w 0x56453f81bc8093 0x9c41218049153e 0x12601086570476 0x76411dc8050289) (w 0x195a128c7150cae 0x9440ee826f1496 0x6aa024c0210092 0x19ec138826d038a)) (q (w 0x22f424341ab89fa 0x1d042a0824d0f5e 0x7142f585f104de 0x10cc234870509ca) (w 0x6ac0e98a8c83bb 0x1a040ee823504e2 0x19ec17d867d0d06 0x12432b867909fa))) (q (q (w 0x65c0a241ab8042 0x201413781bd0486 0x87c15bc1591342 0x6ae01086570356) (w 0x2802168c2590e79 0xd0e0ac826f148e 0x28cc0f64357843e 0xdb60ec87490f52)) (q (w 0x90c0a289430eed 0xe5e0ec836d047e 0x7b41d6c16f130d 0x2641cb43cf8f1a) (w 0x8432b81d9079e 0xe5e02481ab09fa 0xe5c32b81d90685 0x1240d584fd0042))))) (q (q (q (q (w 0xdb412c83ce8093 0x13f432b81d90e92 0x154402b86228357 0x18844fa864a8687) (w 0x21ec116436d8eca 0xe5e2e681e70d9e 0x18821e9c3c707f1 0x18021f4c6b10396)) (q (w 0x3cc0914195832a 0x29240b581f68247 0x12d40a08b34896b 0x1f6a26ac27104da) (w 0x10cc234878f072e 0x19ec33c84bf0806 0xe5e341867f0cfa 0x1c2c1858acf0011))) (q (q (w 0x10cc3ed89fd091a 0x1b1420186ba8a37 0x19f4219851b082e 0x51c0dc8b370a06) (w 0x249c357804b156e 0x16f4136824d0412 0x1b5c30585cd0bf2 0x75c0e28743072e)) (q (w 0x9c4340804909aa 0xe5e01187668097 0x1a0c26ac4bf0cfd 0x19e433e843309c2) (w 0x1241cb86d70bd2 0x5fa28dc04b046a 0x115c3ed8165005a 0x1df42a0841708aa)))) (q (q (q (w 0x17a42f881ff0d9e 0x284c0c78afd0f3e 0x12fc21984690806 0x19f433d8679028a) (w 0x1382016c6830cfe 0x1a0c36b85e909aa 0x146c0d3802d0866 0x12c11a823f0486)) (q (w 0xb634086790cfa 0x18d2025cb510ecd 0x9c20b2c50f09fe 0x5fe024804b0e86) (w 0x224c1da89470ce5 0x19dc318863501e6 0x1b3c20c827d131a 0x6e43ed85cd0b4a))) (q (q (w 0x51c2348433038a 0xccc2d288d08833 0x18c40b284bb0bf2 0x9ac1268255042a) (w 0xac433b86430832 0x5fc0f884ff045a 0x19ec234802d0816 0x5fe024804b0d06)) (q (w 0x19ec23488030fb5 0x5fc36b85cd0d06 0x12320bfc67d0cf2 0x173421987b30232) (w 0x1d0c1cb86790dae 0x71411f82350092 0x9640b2422d82fe 0x8b4016826f049a)))))) (q (q (q (q (q (w 0x90c11f814508d2 0x464272402d82fe 0x17fc2a086d1090e 0x5fc11a802d0c02) (w 0x1a0c33d84690866 0xb6340867d0cf2 0x5964e281b70609 0x1f4c37480d51675)) (q (w 0x19cc0b282c10fca 0x71424689fd0616 0xce411e80c281ab 0x1b444688afd0daa) (w 0x3542e685d10b4a 0x19e421984bf08ce 0x30e28086770cfa 0x7ec06181950a11))) (q (q (w 0x7140e781d3028a 0x18d425f86790cfa 0x217c0eb86190a02 0x66c0b5825f0412) (w 0x9b413886431632 0x12433f863116a2 0xcc41fe40c3805a 0xb427e80c281ab)) (q (w 0x18d418e40c38d06 0x73c1378501049a 0x17ac36b8741072e 0x51425f8afd0bd2) (w 0x121a0b2c2350cfe 0x10cc270848d12f2 0x6561e385fa82ff 0x8fc01681650091)))) (q (q (q (w 0x30e34180c30486 0x17a41fe830b02fd 0x1b5c1c8839d0b9a 0x1b241fe41658f66) (w 0x30a0dbc3a30b36 0x2bc2061c02d09fa 0x73c135422d8282 0x2a3c25a423d84b2)) (q (w 0x9b4138825904aa 0xe5c0b242b18186 0x19e40a282d10cae 0x8fc02480c3046a) (w 0x1a0c33e82b10486 0xf8c053809e8187 0x13f4061409f8fca 0x2b2016c681005a))) (q (q (w 0x24ac4da832702de 0x18545618644814f 0x1de4056c64d156a 0x43c30940c38222) (w 0x43e31386230226 0xc4441880e70121 0x26fc339810f0cfe 0x15742a685f9024e)) (q (w 0x44429486d7015a 0x103c05386830186 0x26fc18889128123 0x19cc41886430c32) (w 0x444294855d026e 0x203406a40c38d06 0x2c0c09a855081ab 0x29c32180e78c62))))) (q (q (q (q (w 0xaba087c657081e 0x1922089cb3b1652 0x1954328862d03ca 0x43c280811301ce) (w 0x5741048a6f156e 0x195c0258b1904be 0x9340e2819b01de 0x1245a8826d04e2)) (q (w 0x2b432a404b805a 0x1c0419840ad8c9e 0xe4405f880d07fa 0x140a073c185161e) (w 0x4b4155806d020a 0x39a036c8ff01b6 0x29c05682d50122 0x1f9426c4091881e))) (q (q (w 0x2c8c082c3250be6 0x9bc3c881a10392 0x103c121823f012a 0x8d4016806d0122) (w 0x195c024804b072e 0x4140d0800e8123 0x166c0a281db14e6 0x8fc47f80db0556)) (q (w 0xb4280804b0486 0x1faa087c0910092 0xa3c21687630456 0xb5406180e68227) (w 0x166c22781130c86 0x19fa061c501046a 0xe0c1fc83c70bf6 0x724082822b085a)))) (q (q (q (w 0x76c137824d0342 0x1a0c121823f028a 0x43c061859b089e 0x195c1cb80910a02) (w 0xb4024804b0486 0x2b543b1809a8097 0x1bd2048c28f1316 0x190c3188673026a)) (q (w 0x13fc0a380bf0122 0x7c44938b01045e 0x9c40e2819b04be 0x24632b8b5104da) (w 0xd40028a250191 0x108c52f84ba8137 0x287c49a81f3071e 0xd404d8009069e))) (q (q (w 0x26e06d812d0262 0x267c216822b1281 0x2b0c30c40c3851e 0x19f4087c67b0ce6) (w 0x18443564113937e 0x18f432a86930c56 0x44e08986c10d76 0x19cc33b81350245)) (q (w 0x144091c6310cf6 0x41405f80dd004a 0x1e440d081c90616 0x8fc321809504de) (w 0x30c27f81130486 0xe5c04d81b7089e 0x13f432b80910486 0x12e01680490096))))))) (q (q (q (q (q (q (w 0x9bc0de81970f21 0x12c0ac821f04e2 0x1c74096404b805a 0x24647f80db14f2) (w 0x2564df8765021d 0x39e312813901cd 0x39c34180950cad 0x1d9420780a7015a)) (q (w 0x195c024804b0122 0x24601680ef046a 0x27c40688f104f5 0x964137819d023a) (w 0x2c9c077823f028a 0xb402580910a02 0x95406040918092 0x29944468b2704da))) (q (q (w 0xb45938091111a 0x10ac11940918096 0x23940ae829512f6 0x40409880090192) (w 0x36c5a88a79025a 0x28c413a87ba812b 0x13f44cf80c3089e 0x19cc5068676813f)) (q (w 0x13fc088867b0c32 0x25459c8243013e 0x195c01684fd0092 0x19f43418657137e) (w 0x22345328114812b 0x12c0488095146e 0x90c0e989a08097 0x118410f81bc8123)))) (q (q (q (w 0x5640488a9f081e 0xd5a04ac04b005a 0x24454f80950812 0xb6340802d0096) (w 0xd0a025c8ff0555 0x12fc25387730806 0xdb433f88470f3a 0x79c104826b038a)) (q (w 0x195c3d4885f03ee 0x293c24d40918ab2 0x2fc4dd40958252 0xe442188643012a) (w 0x17a425f883109c2 0x195c37885430dae 0x24411a823f149a 0x24633f82d50ab2))) (q (q (w 0xcbc126819507f5 0x1c5433f809111b6 0x24651385590c86 0x51411f848f04d9) (w 0x14042cd844d0af6 0x12401687150122 0x299459240918d06 0xb404c8715012b)) (q (w 0x442048c6810122 0x27e0288a4f0eaa 0x2b6159828f0ffd 0x97c1c784211639) (w 0x9ac25482090666 0x8bc11881c503ce 0x2fc423879d0aa2 0x4450f40c18ef2))))) (q (q (q (q (w 0xd4036804b092e 0x36c5a8812d0262 0x2d142704011964e 0x12fc0608235047e) (w 0x19fc36b85e90d06 0x190c593809f05aa 0x6943c8406d8ab2 0xcbc138800f0932)) (q (w 0x3e46d81e3065a 0x2440088b2700da 0x252008c02d0092 0x2c9c008806d8132) (w 0x195c340802d0122 0x186402b899a8023 0x150c048c6770c62 0x13fc5a440958de2))) (q (q (w 0x36c0968131168e 0x190c16a8094813f 0x12640d18790812b 0x236c0f1832f04e2) (w 0x13fc2ac8657012a 0x440168715013e 0xb438a806d0092 0xed40568672812b)) (q (w 0x3cc2aa87531126 0x18d4318867b0122 0x51204fc6830cee 0x2d4411f809b0132) (w 0x27a04dc4fd087e 0x10fc007864305aa 0x156427f865709fa 0x25421f809b00da)))) (q (q (q (w 0xb4024801109fa 0x46121822c801f 0x443bb894304a1 0xb400781d9034e) (w 0xd1c13484ba80db 0x27424d870104f6 0x11ec52a822b044e 0x102c1e7824303a2)) (q (w 0x12403684fd0356 0xb400781d9034e 0x1b650c81448093 0x3c0ec82b70091) (w 0xb54048400f805a 0xf940a281db0c86 0x1bc42a1817907b2 0x12d43b3824304ce))) (q (q (w 0x840078515144e 0x244321402d8cae 0x9c412d8b4c8093 0x3c016826f0a2a) (w 0x246454885e805b 0xb600784f70059 0xb54316813b0c29 0x27639f8144812b)) (q (w 0x1cfc28a8a390289 0x3060a38984815b 0x30e30884fb0ced 0xb600780ad0059) (w 0x18c430c80c30ce5 0x2b633e867b0c86 0x14540258b110289 0x2c9c00786570042)))))) (q (q (q (q (q (w 0xf94056404b805a 0x96c137817903b6 0x29c0258767028a 0x8428a840f164e) (w 0x3c01684f90cae 0x2a7a025c00f09ee 0x12c27b840f0022 0x46007802d09f2)) (q (w 0x195c010872b1191 0x440078211087a 0x1e9c0504021805a 0x13dc593802103b2) (w 0x3e007802d0022 0x4ba008c02316a1 0x7cc55b40218f86 0x12e03c86f8805b))) (q (q (w 0x297a050c58705ad 0x29d2056c4bb09ee 0x1f3c1aa827706ba 0x39e307827a8187) (w 0xc0413a82dd0fc5 0x100c33c40ef906a 0xf401a8532820b 0x44e19f8336821f)) (q (w 0x19ca08ac3a5120d 0xc2208ec67507de 0x14103801d0786 0x13fc06b8081024f) (w 0x190c1f88674826f 0x206a09bc13702cb 0x4dc08e416f8a02 0xe941e0838a826f)))) (q (q (q (w 0x208409bc13701ba 0x5c098810a82f3 0x5e406e83a5071a 0x13fc103410b826e) (w 0x1406b8133002a 0xfc434c41378216 0x4dc0b241798c9a 0x235427d87f4826f)) (q (w 0xd14146827b07ae 0x4541c58aa9071a 0x45609b80dd074a 0x1c64342808113b1) (w 0x4de08a810b0006 0x13a432483f30d0d 0xa4400b89d9030b 0x4dc06e83a5071a))) (q (q (w 0x5e001810b022a 0x20409984ff024d 0x42e0b280d7023a 0x4561b883730829) (w 0xc0a020c4690081 0x1f9418b82bf139e 0xa441c684ff000a 0x20a093c10b01ba)) (q (w 0x20e001812702ae 0x213c1c6834511cd 0xfcc34441278fca 0x2c1c02041338c96) (w 0x1a2c34680eb0d26 0xe44417864307e6 0x10436c884e8083 0x4cc00b876f01ba))))) (q (q (q (q (w 0x49c1eb84ab0ed2 0x37400284fb0106 0x1a3200bc4ff0216 0x12aa020c64f07e6) (w 0x1be2041c0dd000a 0x81c4e787dd0782 0x42c04180dd000a 0x23aa00bc4ff002e)) (q (w 0x37409383d704f2 0x277200bc0170216 0x57445682950696 0x5e280810b002e) (w 0xc4f687b10d09 0x19da041c0170e32 0x12e43f340eb87da 0x1952085c08301ba))) (q (q (w 0x2722093c6ad07da 0xe343f3810b002a 0xd5404180dd0522 0x6144d880050fce) (w 0x42e04180dd002e 0x4c400a84b90191 0x4de085808301ba 0x4c40abc0051299)) (q (w 0x20c06e8017026e 0x41c30440178216 0x19541f986928107 0x1a9c1f6864e81bb) (w 0x19741f6863e8217 0x5763998300826f 0x190a0cac39f0706 0xe140ae40eb81d6)))) (q (q (q (w 0x36c075415d868e 0x1f2a0cec4ff1042 0x69618b8733068e 0x12ec1d2839f0df9) (w 0x7cc1a78935005a 0x6ae27f80ea805b 0x102c01688270011 0x5c0d584f709fa)) (q (w 0x6ae27f8821033a 0x12dc2f780790261 0x6143e7834f0012 0x13fc410819d0356) (w 0xfc4325419d802e 0xfc432741ab8d2e 0xdd42a341b78d36 0x45436a86df0bd2))) (q (q (w 0x10cc32887730bb6 0x4560bc877107e2 0x22e3e8808b0f95 0x137c13e833310ad) (w 0x181c3688861137a 0x148c2fc85ff0d9e 0x187a0bcc4330806 0x5e447041d187da)) (q (w 0x7961f9868e82f3 0x79e32683f30d15 0x26f20f2c1e50ca1 0x1dfc3fa41f38666) (w 0x5e625f81788423 0x148c28487111379 0x7ce0f98386843f 0x89e35483ed0ca1)))))))))) (q (q (w 0x6ac0db81150ce9 0x45627d8501033a 0x8cc11a81470db9 0xd400480af045e) (w 0xc0413e837f078a 0x1f9415f8305032a 0x10cc1c880170a46 0x1f64340839f0e66)) (w 0x1ab8746 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27203745666519785963405327),(6,6775131975356348764950071230414920),(7,136351723815006),(8,118209782210623),(11,12282028127),(16,120407194714246),(17,118209916428351),(18,6494010598407284031622),(19,8633909488645743829134),(22,9298253512118308888723),(25,792727552393306248),(32,1080977170870698079),(33,16980336848),(34,118209245339793),(36,708167594758280282535406985248),(37,7932924206644854997131),(38,815238954265763984),(39,53199082445646305766228104),(42,673463562802440916150167601159),(46,1116971878398484496),(47,1121528813870096557),(48,16175038609),(49,708130115142863273691581767702),(54,98967859060904),(55,792729753027223687),(56,1040445877024596103),(65,986402128519151755),(68,9187564020133684224177),(69,968387733029568659),(70,5030631862445602009796291798106159),(71,343045836833112708383660386748562493915192),(72,8486331036855090684078),(74,86871888756769),(75,7600842272124739649670),(76,16174653597),(77,623996742166850879899051679903),(78,139100301942952),(79,23021338346300825220270937383258958247069604904991),(80,12802522322347705884742),(83,74962330121229603585056975),(86,74962366951659658565591218),(89,1035943925054292115),(90,1121528814205788361),(91,12215279762),(92,16712007861),(94,9298280542510018601129),(96,1053938529602715687),(97,599232500292500697545736077446),(100,118211594018951),(106,1080982671650783376),(110,1135020366399242335),(112,9150639022733872726223),(114,1040432681274564746),(115,76473708761179823500034248),(116,136355885326525),(117,14631026783),(119,614091105900292572028834799814),(126,4206091864025759563782),(130,126451555590243),(133,1080983767940464735),(135,8486466158036507517062),(136,927828394320977935),(137,34759827421229969580310534),(138,614090803521214173985262256223),(140,729169),(141,510079053478241298186129104918),(142,14362984543),(144,136353804845256),(145,4746623651377054822690260215054350),(147,1135026963469008991),(153,1035941174596911199),(155,981880386882363438),(158,222104838832168),(168,15385147569556775780426),(171,8929206034601757237383),(174,8966086009755096662167),(178,14362591327),(182,128655277023401),(183,986405979963605087),(188,4361027586369179789662458217226332),(191,511845826933355506030479615454063041642543),(192,1135026967362044060),(194,119860593147999),(196,95669055742111),(200,37783396492986990186717239),(201,63140926257732844179407098236942032968),(202,977399330532573335),(206,133606099312735),(210,1094492920978464918),(213,5030579865034980008090387734126687),(214,100949475365900790123339790),(215,91276186993368266130579473),(217,38689094494803009225408526),(221,792729753094307879),(227,9150666042132076757136),(228,936845490791784588),(232,981863889979564048),(238,316950433453541338962274746424),(242,1089984370125455455),(243,1053955573106425951),(246,623996742093032377854448730280),(247,108202661326189092844003375),(249,916140918998432321601505419367),(250,14497259731),(251,73148498417721920294600872),(258,63140926257734053179022696360545189960),(259,1089971726278901906),(263,227808473537925018619830550550),(264,41875732786451682312195097052533342408),(265,8117522242974917017740),(271,2535588437306175303799484397092946),(275,1089990967195222111),(276,101716839293074),(285,11812569256),(286,101166815223965),(313,118208171581587),(324,1139537714150498503),(333,1035947225669755014),(337,1121514518809747640),(338,1121528813870252208),(339,1135044011537080521),(341,69823399006950929938382982),(343,118209782145162),(346,136903627784342),(349,2292179712603247737977171568050193),(357,130305953980587),(360,11745468573),(361,911161652310523858267926855728),(381,16644751449),(398,14020088512500852293692),(416,856689267197407851383156326406),(420,1135028616763613340),(424,995415378779332754),(429,1058460275534053515),(432,74055635715979087561023695),(435,74055192922060975312060616),(457,1824024375511933004),(470,8634125661978016186537),(478,133055739748507),(489,1769565),(500,8855473062466562695215),(525,13577857549290095378480),(532,1044962122311188519),(543,1135039612953878697),(556,1914089222441615402),(558,2170445636063934506370168323809294),(561,914328042880680078),(568,87421241925767),(569,1139543209292456105),(572,16980582641),(575,1080994218401956011),(577,1135039063399211180),(583,73148498440240468388593832),(608,8195009592078595304595239553302568),(612,1139547611231748280),(615,8633868956249298886791),(619,623997044361407791257462694068),(622,63145794043468081231188187460934246448),(629,139102718132424),(643,62481180045575623294736281731837919280),(648,134704805904540),(650,16980041909),(652,85768014127131),(654,1116994424628740273),(660,237503102304318),(664,213856219643910),(666,216055242899462),(667,213308745809960),(668,222652312666118),(669,224851335921670),(670,37783396502000237560561704),(672,3481969),(673,3514655),(674,3547439),(677,8043496574249822437514),(678,3547409),(684,16174530623),(685,113810125045899),(686,3547423),(687,38689906390261073732845630),(688,3285347),(689,96217939001483),(690,3318087),(691,4722722293080878473238),(692,2089320948200596116642836349575182),(693,2810191),(695,38386042693122816755359914631568482326),(696,3449143),(697,3547447),(698,3350845),(699,136355079839911),(700,222656742391880),(701,16175136941),(702,1085489020795486384),(703,1044962122311065775),(704,4722762847470307696671),(705,224306009833544),(708,623996742093032377856596467912),(710,1704029),(712,184176788357182),(713,3514703),(716,3383639),(717,138553096478876),(718,3449175),(720,3514711),(722,3383643),(723,1089998115766198441),(724,16711549097),(725,3514715),(726,16175005903),(727,190773858123838),(728,8486470664938361307336),(729,38689574245281106435366974),(731,761945),(732,316946806196426614562297086022),(733,4908912642396202648349303235002568),(734,3449191),(735,3481959),(737,7969961829223346978962),(738,3416427),(739,3481963),(740,309521584070648513799190675530),(741,1072082673193328156631864844298),(745,15680308985534809243696),(748,121510196502728),(749,9298275992726473170974),(750,3449203),(754,36272091640008665385730100),(755,108202698242195238399959087),(758,2535600816102068336287974356025400),(761,14228791441),(762,38690090862203210962714679),(763,8486488679886492393677),(765,37783396492988639789695036),(766,38690238436163497690366014),(770,316946806048807612779791245329),(771,3383667),(773,230906032537662),(774,233105055793214),(794,119857237434461),(812,963883581632667694),(813,1080981572138434655),(817,8154438261760695328822),(818,119861331779735),(822,9150675031733708955702),(823,136901815558313),(834,119861130412127),(858,316950433269073898224575283262),(868,1094495120404390089),(869,14832836817),(870,113813011112078),(872,3449209),(874,13872496542763753201752),(875,227057741840446),(877,38690090862203211029659704),(879,36574286196931022469922886),(880,316947410622438425180156444710),(881,1697913690944749606),(882,38690090808160015501213752),(883,9150666051479267770566),(884,972895730972352647),(885,119311240405195),(886,977397681265098894),(888,235304079048766),(891,113812742217870),(893,10671472667),(895,13577348635934796931113),(896,118211527385238),(899,10670530575),(900,9335137988668561154249),(902,1040449725315334286),(903,113811198828698),(905,3481935),(906,16174735529),(907,16175005897),(908,119861130018911),(909,3121499),(911,1135011022027235484),(912,138550814605468),(914,121510733422799),(915,16980312271),(916,1040449725382910154),(917,16980353224),(918,138554573168849),(919,87421577486478),(920,3481903),(921,14228791503),(922,117661569892447),(923,3088727),(925,38689426680315922522431502),(927,16979976365),(928,3416445),(929,12081045679),(930,76473745663680668939780273),(931,788217356300238987),(932,132503769120943),(933,120410952949907),(934,120408805466259),(935,3383631),(936,11437373169657520111647),(937,3416411),(939,8117553796209989271686),(940,1139547611231748312),(942,16980517037),(943,954877484105007302),(944,1040435430053781679),(946,10603716655),(947,11678236735),(949,1085481321395232934),(950,1117012564959494239),(951,1117005967889727583),(954,972895731307430035),(956,38689094494794762149871630),(957,132505715417264),(958,3383659),(961,96217939001489),(962,136351858475181),(963,70730204160225930347012234),(964,8634058125027579117706),(965,96768768532615),(966,9298244509318241452204),(968,1135011022362738844),(969,2454451367623817491130021256298518),(970,16174973137),(971,1918659564040838266886),(973,1630414672786972770),(976,37783101309053563100954672),(977,936862532081139847),(978,69521315265629591570571398),(979,139100503318704),(980,1135039609597927580),(981,93695551328666912121282582),(982,132505379938511),(983,14020088508102268911676),(985,316949224232528776009641082936),(986,11476918411),(987,103915594293390),(988,8486322025257252274310),(990,9187577558973266985127),(991,14698610895),(992,132505916866767),(993,120407194820742),(995,12617969311018801094687),(996,932336942758183047),(998,8634116654778761445545),(999,8486470663288824971398),(1000,118211393167510),(1002,13577366650333239574576),(1003,1040449725315760270),(1004,121510733488328),(1007,121510599155912),(1008,936862535503962271),(1009,9150670557827942711496),(1010,14564384972),(1012,16711885004),(1013,118211191816342),(1014,9298280542513307254996),(1015,14832853192),(1016,13872528070710125060152),(1017,113643749973274493660618808),(1019,1121515066820534441),(1020,1058442130840871051),(1021,932356186828955793),(1022,932356186829086879),(1023,132505044336838),(1024,8486326528306385674374),(1026,1482928),(1027,131953543463056),(1028,7674746342009553911947),(1029,87421510361227),(1030,1769677),(1032,10671513742),(1034,1507501),(1035,1802441),(1036,16980336841),(1037,1053959974374162527),(1038,963883579619401744),(1039,14630510679),(1040,14631485535),(1041,963886330949066886),(1042,119310837670039),(1043,113810125013131),(1044,10551929457416452956186),(1045,133056142303399),(1046,1049465169229701263),(1047,14765629585),(1048,37783396492988639521259576),(1049,38689094629935189986885658),(1050,8634058125577939419334),(1051,1135037413930541228),(1052,132506990739625),(1053,13356005721448725102666),(1054,9298244509318241820880),(1055,1040449725517127830),(1056,114363102093451),(1057,38689094494794762149904406),(1058,1035925232752582790),(1059,228707009282110),(1060,117659958239255),(1061,38689094494807957900247062),(1062,38690090763120169191923762),(1064,114363102478471),(1065,1745104),(1066,8486475169637500305608),(1068,8486479672687237652682),(1069,9187577558973267239112),(1070,136903963369680),(1074,1040455771153162409),(1075,1121523315976364201),(1076,37783212016548400826384464),(1077,8560329705974331457736),(1078,1040455772629491847),(1079,1121530463808970968),(1080,8671005660219488985293),(1081,1135039612953878729),(1082,9187514494833246453960),(1083,1040450275608510671),(1084,1121528814205984976),(1087,10671538315),(1088,316941062728683098577054122001),(1089,136905573990583),(1090,9298244509318241714380),(1091,9187573055923462799573),(1092,26297235985448724523532298),(1095,8966158070098450620623),(1096,37783101309060161110409278),(1097,104576695564619044209549341),(1098,12618090910408166268950),(1099,13758603409),(1100,13614273655877214765116),(1101,309520072839564486373655674928),(1102,127558852591655),(1103,127006881423399),(1104,127000640020519),(1105,119857237680263),(1107,76171514199766513923891408),(1109,1094492920239800467),(1111,1121529914053157073),(1112,499761),(1113,2535600816705940855691743997435930),(1114,1540153),(1115,16711622828),(1116,792729752087707787),(1117,225331384385924658206408327174),(1121,37783101318056363772248104),(1123,1080965077316993168),(1124,16175038679),(1126,16712081628),(1129,12214067223),(1131,114852675792886373922201692),(1132,8929206035155875692742),(1133,16174776465),(1134,1089999768255258822),(1135,132506722107537),(1136,114852565094406983399596124),(1137,9150666051479267508390),(1140,828762947421692051),(1141,16175038676),(1142,76171219020326789786992841),(1143,1089990971021205705),(1144,8929264583050610270409),(1145,12765628834750780792858),(1146,972895730300870791),(1147,76171514204260216671379655),(1148,7637780809464317075622),(1149,136901815623856),(1150,8560329705972183711912),(1152,136905572950073),(1153,136903762043084),(1154,1121523315976560841),(1156,8560329705974532849870),(1157,9298280542513307295960),(1158,76171514204273961841959128),(1159,9298280542513911234761),(1160,1121528814138884313),(1162,626472924366146514227314466984),(1163,1085495068377850032),(1164,1612416766616059942),(1165,1135041812513849533),(1166,9298244509318241558704),(1168,16980312264),(1169,9298244509318174679241),(1170,10551960978765486727194),(1171,103916131229862),(1172,76171514199765411257778348),(1174,1121515068766748853),(1175,9187564044322335940742),(1176,10551929453568162258958),(1177,16711647415),(1179,9298244509318241714379),(1180,1058460275534569670),(1181,1094493471136465043),(1182,111611101716619),(1183,113812742332555),(1186,16174940333),(1188,9298244509316631068777),(1189,544759813907237043329574289551),(1191,1040450275608486035),(1193,9150666051479267909830),(1194,819751349247926335),(1195,108203104088588605979025455),(1196,14765686991),(1198,12617900177),(1199,69823620530030295048118476),(1200,8154447288208987906249),(1202,1139547609419415733),(1203,16980582608),(1204,8892375600151817486536),(1205,136903761993935),(1206,136904768684201),(1207,1135044011537260713),(1209,1121523863249158325),(1211,1117024664621359281),(1213,131957033476281),(1214,37783396483989687744757812),(1215,14832697501),(1216,932356186829086859),(1217,981904030141407378),(1218,1053938531213361290),(1219,1053939081573400742),(1220,1117013668431315156),(1221,14765645969),(1222,12349513885),(1223,12684951709),(1224,1049465169229701254),(1225,1035948325181448397),(1226,117659959222411),(1227,74962293182699961126068424),(1228,66498447057536491931697290),(1230,1089998118115131558),(1233,1053938531213467790),(1234,1121523315976298665),(1235,1040432681274695830),(1236,968361341193633926),(1237,118208171532426),(1238,8523413684433464967302),(1239,118208171458695),(1241,136901480038566),(1243,120407194714251),(1244,69823804979453883109982342),(1246,13651113095330943262802),(1247,131951059410991),(1248,936862535235256395),(1249,41875732786451682312181585703694098631),(1250,1062978720112394410),(1251,1878064824006098994),(1253,126447528566823),(1254,968370137823592586),(1256,127008760782983),(1257,995413729444282515),(1259,100615985488010),(1262,1089999768187879590),(1263,1121528813870399654),(1264,121510532079773),(1265,119310971920584),(1266,16980525283),(1267,91819892392071),(1268,932336942758117514),(1269,16980582607),(1271,136903963386063),(1272,16711909583),(1273,1049465171377447046),(1275,96217939026059),(1276,1121515618052587615),(1278,111225898279992691517685777),(1279,9298280541963685331113),(1281,96217938968711),(1282,11677458487),(1283,12802463769505168965646),(1284,12214329375),(1285,12215107647),(1287,309521584107519482296520900664),(1288,2535581007247460636867287574519822),(1290,788217355763310730),(1291,1116996073896149165),(1293,8523413693231168536710),(1294,16643727447),(1295,100616455315603),(1296,833262149740863630),(1297,12215238719),(1301,1035929631335964806),(1302,69520060742900351029821599),(1303,72543260834744847966658703),(1306,995415928669397190),(1307,12282306705),(1308,12282355881),(1309,128453091209501157257248785),(1310,623997044361407792359121993872),(1312,1103483076057931942),(1313,8597218685024632193230),(1314,139100570378413),(1315,96768768655499),(1316,1089972277175812262),(1318,132503232192680),(1320,136901614207144),(1321,74962256293718159898493070),(1323,119311441731791),(1324,120960843440335),(1325,14430109900),(1326,7822360836893427728552),(1328,121510733488343),(1329,70428415458710739180142726),(1332,136905573892279),(1334,1121529913448792245),(1336,10588994098295986184221),(1339,101167351849095),(1341,75264635363083714307678375),(1342,75264635363083714307678358),(1343,16242204843),(1346,1139511873076887718),(1348,7674746342010225041547),(1349,936862533691826311),(1351,98967926202540),(1355,132503500611645),(1356,121510599254173),(1359,74962256293718160435437736),(1360,9298249016208954138736),(1361,12618090910408166268983),(1362,108203325485551235583762502),(1363,113643749955257346237980728),(1365,9187455916698049331334),(1366,85221950218374),(1367,12618117945200271351830),(1368,10403111055),(1369,309519165923766788373264859153),(1370,8855148803289835233310),(1373,114363102224523),(1374,132506722099376),(1375,8486484121854260568154),(1376,12214329391),(1377,309519165923775795572653817873),(1379,7895918079570966880271),(1380,963870386419318807),(1381,1914089222441812010),(1382,87421711687819),(1384,623997044324487282614945054891),(1385,1058463573800632415),(1386,14497210513),(1387,118761282838673),(1388,14496800913),(1389,963870386218524806),(1390,136905506881717),(1391,16711590045),(1392,14497251473),(1393,133605025366111),(1394,139102583504991),(1395,9298276009773467353244),(1396,136905372565705),(1397,16711811276),(1398,16711811229),(1399,14698545309),(1401,16711909580),(1402,16711909521),(1403,16980582545),(1404,136905372704925),(1405,932332543839166598),(1407,86446239585457752233992206),(1408,1080963428250927248),(1409,113260301246479),(1410,911200037070355696843114283038),(1411,8855364976073895190575),(1412,139104395657389),(1416,16979959953),(1417,79167991570447),(1420,1089975026022015142),(1422,132506721910957),(1423,69823804979456082334638231),(1424,91282754466612317631332366),(1427,133056410607785),(1429,1040450275608486038),(1430,8523373161384681005198),(1431,8486430081957669707854),(1433,119857236664347),(1438,940906973449409311594649436220),(1440,120407194738827),(1445,130304208887976),(1447,828762947421692047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261234,get4 s2261234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d40a386e309c5 0x24057822f0466 0x9f41bf894b006a 0xafc1828301032a) (w 0xe4400b85230fca 0x1af420187d90e66 0x6ac35f86b71542 0xe8c1cf84fb0a02)) (q (w 0x6ae08a819d0cf2 0xa1c13d41b787f2 0xf5c1ea83bb070e 0x6ae08a81ab036e) (w 0x1b7c2e482ed0ce5 0x6de25f84030722 0x173413e860703e5 0xfdc18584870b72))) (q (q (w 0x5e423483c7036e 0x1dbc2198403097e 0x1040f381e501ba 0x148c08a81ab0266) (w 0x45627d8501033a 0x216c269824509ad 0x59442e831b0e66 0x6ae08a84fb033a)) (q (w 0x1ccc3f48a630fd9 0xe944e18386836f 0xf541dd83bf036e 0x67400b81ab07ae) (w 0x8420d5c11509f6 0xeec52141b789f6 0xa9c3f683f703e7 0x1cd44fc81b704ee)))) (q (q (q (w 0x67427d81150356 0xe7c4ac8184822b 0x45407541858e32 0x72c0e88ab4822b) (w 0x6141fc41ab8216 0x1a7c1f78690830b 0x7463a68114836f 0x744004807b0f49)) (q (w 0x4b2108c115002e 0x8b606d822b8f86 0x84608a80170422 0x74400489b70229) (w 0x72c0464233802e 0x207411980790cb2 0x74400481071016 0x45400b85230cb6))) (q (q (w 0x45400b822d0422 0x7461538330811b 0xa62119c2110239 0x1f3c1c6834511ee) (w 0x84411980db074a 0x67400b84fb011a 0x214400408d822a 0x2082108c0170262)) (q (w 0x8440044233811a 0x45411980db002e 0x45411980db104e 0x30c058812c8423) (w 0x84434280db0f9e 0x5c0ce8115011a 0x1f6456988ec811b 0x17dc2d683fb10b2))))) (q (q (q (q (w 0x1c6427d8719063e 0xe8c07340c3811a 0x39e18f83a5073e 0xe8c3f182e507f5) (w 0x2343f283a5063e 0x30e04685ad0186 0xb0c2c482ad126d 0xefc3e087e910b2)) (q (w 0x140444289f30602 0xc7c00b899309f6 0x8aa08ac821011a 0x30c08a80db002e) (w 0xc7c07384ea833b 0x24016850281cf 0xb74205830500f6 0xe943f287e308ea))) (q (q (w 0x39c18f819d002e 0x45406180db0fa2 0x2cc57d402d811a 0xe2c2ec87e1060a) (w 0x36c3e8802d0f82 0x5c18f80c3022a 0x1d343ab402d811a 0xf5439a801706ba)) (q (w 0xb408e40b38d0a 0x19cc1f986428187 0x19da08ac02d01cf 0x1f920cec67307d6) (w 0xff41d283a3132e 0x846061808d07f6 0xa6408a80db0fd5 0x30c10883290646)))) (q (q (q (w 0xb600b808d005a 0xfec1ea83d712be 0x30e03d835a811b 0x23608e808d1041) (w 0x22aa08ac94f0011 0x8462078009055e 0x24e410888c90dcd 0xe941d187e50fbe)) (q (w 0xa3c1838039022a 0x23401680170e52 0x5c11680e70423 0x236108819d011a) (w 0x4b409880b11559 0x23418f80e68423 0x8b61a287328457 0x103c05383a510ee))) (q (q (w 0xb4115808d0a02 0x2c7c279423381ce 0x1232128c877014e 0x15142a081b1113e) (w 0x149c29185e10bbe 0x956046830b005a 0x129425f8a690ed9 0x14409b81ab04aa)) (q (w 0x103c22f87d71302 0xe3419982510802 0x1f9443b8361022a 0x8cc0858227024e) (w 0xb41158017051e 0x23407383170642 0xd1443b410b82ca 0x23418b87330fca)))))) (q (q (q (q (q (w 0x942093c0e7005a 0x1f941c6836113ca 0x8ac016828f024e 0x42c04680e7062e) (w 0x223a085c10b15ca 0xc5c01687330fca 0x2b8c085808d01ce 0x287c004410b8216)) (q (w 0x4c4155803502b2 0x5c1cf85f3025a 0xb408580db011a 0x42c00b8210806b) (w 0x42c06d80350716 0x2408383c4806b 0x2cc3a686eb06a6 0x1a14085808d002e))) (q (q (w 0x2372059c3f9006a 0x9ec154829f0a02 0x1a1405983d707aa 0x2ce01a808d005a) (w 0xea437382fd0041 0xb418f801704f6 0x103c05983170636 0x5e085808d0a02)) (q (w 0xfe2010c8650b4d 0xf5413d4017802e 0x2cc18b831b002e 0x5e01a8821011a) (w 0xd60ce802d89fe 0xd433a80db0349 0xb440f8017011a 0xfcc33040178216)))) (q (q (q (w 0x10a2016c0170c82 0x8e401640358862 0x2ce15f87e4811b 0x39c1fd8a5702c9) (w 0xf1405485c28217 0xd141c5838705f2 0x42c07383f7002e 0x39c08583f70e66)) (q (w 0xb043f240e782ca 0x37e00980de8217 0x2b22093c45f0fad 0x39c0c241378196) (w 0x11a410f813281cf 0x10419984bd0882 0x243c15184f309ea 0x39c1e3808d0ede))) (q (q (w 0x23611a80dd03ca 0x1b44111803509c1 0x2fc30185ff0ae6 0xa2c020838d11c2) (w 0xf1c293852310e6 0x12fc0f3802d01ce 0x290c442402d81ba 0x39c1eb87e507b2)) (q (w 0x17a44a484e0806b 0xd419989bd0c0e 0xf1c29181790082 0xf6406e84bf07ae) (w 0xb40f3813301ce 0x1f941ea827b07b2 0x7ca016c0e707ae 0xb43b787ed0882))))) (q (q (q (q (w 0x79c046840f03ca 0xf5c3f283d504f6 0xb628080e707b2 0xd341dc80df0605) (w 0x9ec14387d1070e 0x10653080e6806b 0xf541eb80170069 0x13fc073802d0082)) (q (w 0xa7c1fa8a34805b 0xd61ea83d704f6 0xb60b2802d01ce 0x148c1c8823909c5) (w 0xb601680ea8083 0xf12046c3a507f9 0x11c206ec02d0f86 0x198c33040df81b2))) (q (q (w 0x29840ce40e7802e 0x1a4a075c3fd07f6 0x1fbc1fd413387de 0x3ae075868502cb) (w 0x12ec05680e904d9 0x4b403d8109015e 0x654182837f0816 0x25fc3ef875f0e52)) (q (w 0xb442980eb07fa 0xfea056c50307f6 0x24ea056c0ad0e56 0x1c82074c02d01a6) (w 0x11940c481430f0a 0x10341fd897f05ca 0x1f9427c87290fc2 0x3ac01680170216)))) (q (q (q (w 0x2b605683fd09fa 0x22e01680d30115 0xc04428837f01b9 0x2b407580b30fb2) (w 0xff2056c12107fa 0x19d4059c0ad0746 0x4cc35040dd903e 0x4ce27f80dc81d7)) (q (w 0x5e634e83ef0d1d 0x5ba020c04101cd 0x119c24a865b11c2 0x1042f587410a12) (w 0xf1c0998179097e 0x148c1fe8817055a 0x3ac0db80dd015a 0x37405688190166))) (q (q (w 0x2b44b083fc8083 0x1061fd804101ba 0x2b6016829111e9 0x1041fe83a51041) (w 0xff41d581648167 0xe1a020c0b30082 0xaa414f84ef095a 0x142c45887d48167)) (q (w 0x17ac2f887410a82 0x221c1a3887481bb 0x17640ae40e7874a 0xb443b8115104e) (w 0x1041fa80ad0636 0xd7c1b584ba815b 0x2b420580b704f6 0xc6c18b801701d2))))))) (q (q (q (q (q (q (w 0x140c0ce804107ea 0x67402083f50e4e 0x3a63f283f8815b 0x6740568041062e) (w 0x27c2056c81f0cea 0x4c2099c31b12fe 0xc220aec81101c6 0xd40204165859a)) (q (w 0xc2c29180dc806b 0x1f5206ec4690082 0x9b40e2824d1132 0x374271823504e2) (w 0x104185852308d2 0x5be25f867b01bb 0x2406c80c90261 0xb43a583c5020e))) (q (q (w 0xf041c0812c8193 0xfe41cf86eb0192 0x2b4020802d006a 0x9c4573826e806b) (w 0x61639280408193 0x12fc1f78b2f10d1 0x103c0bc8675084a 0x1fbc14f82a909fe)) (q (w 0xf543ca865b08d2 0xd440d83d901d6 0x10418583c7015a 0x2b43928035036e) (w 0xd408e40eb8082 0x10418f867c823b 0xa4c0ae4179823a 0x32c359856f05fa)))) (q (q (q (w 0x149c29186b90bda 0x104185802d002e 0x103c0bc811d006a 0xd433a817902de) (w 0xe4405684ff0472 0x37201ac0eb07f2 0x5c01a86690cda 0xe4405684ff02f2)) (q (w 0x1a0c34080eb07f2 0x2b200bc0ad09f6 0x1ccc0204035830a 0xd41fc80170752) (w 0x6742808017823a 0xec39689c4806b 0xbf417c812f0212 0x22c1af8877070e))) (q (q (w 0x5c016873312fe 0x19d418d831f062e 0x1041fa8035103e 0x10401a831701d2) (w 0x5c280881f0cea 0x274a00bc01709f2 0xb60c0810901a6 0xd609880d90011)) (q (w 0xd4558870104f5 0xb7c01683df01fe 0xd600b86d6805b 0x19cc33d80a111e5) (w 0x14ac36040418cee 0x9f4020408b8a5e 0x4040c0835f070e 0x13f427b83c7005a))))) (q (q (q (q (w 0xb61fe830b01da 0x28601689ab0259 0x1642056cb3d0d49 0x19cc34082f50a56) (w 0xe1c560827d0d06 0x1441af865701ce 0x158c185833101b6 0x2034096812f0302)) (q (w 0x202c27b834907fa 0x37600b802d0142 0x5fc05685b30d6d 0x2b43d58670815b) (w 0x9c41378235049a 0x22c0e28b0707d2 0x1a0c20d867c815b 0x15c43a08541015a))) (q (q (w 0x182c423860d0da2 0x195c56086810116 0x12cc21280b3002e 0xaa414f83870666) (w 0x36c3ca8331053a 0x4b42b1830b017e 0x3741ef83e307fa 0xf1c01680a11016)) (q (w 0x16ba016c4fd09ee 0x18c433e88930a5a 0x19dc339867b0d06 0x28600b8a0b0c86) (w 0x2b6295852d0d7d 0x10206dc017001e 0x190c33b863101e6 0xc2c1af838704fa)))) (q (q (q (w 0x13dc1e383fd0302 0x25fa020c02d09fa 0xccc2d940dd8e2e 0x14b41fe829f070e) (w 0x1a0c4bf80dd0cfa 0x282c33b86730cf6 0xb427e84f7078e 0x2cc06d402d8082)) (q (w 0x1a0c4bf80dd07fa 0xb627b8041005a 0x122c020c8b10f5d 0x2ce23485cd0bf2) (w 0x1694179870711e5 0x39e00b82b90e9e 0x252074c2390dc9 0xe8c2be897f03c6))) (q (q (w 0x1043ea40eb87ea 0x197c56080e88083 0x1a043f1852b0136 0x10c43418391074a) (w 0x13f427b883d055a 0x12440ec8657002e 0x13f427b883d0afa 0x39c059409b8d96)) (q (w 0x10040a840b38a5a 0x77c50288fd108e 0x25dc00b852d03ae 0x2cc18886190192) (w 0x197c11c81dd0cf2 0xe8c4bf868101b6 0xae41c883c7074a 0x26c341867d0a5a)))))) (q (q (q (q (q (w 0x13f433d84f70cee 0x25fc04f87e28137 0x15f424882ad074a 0x195c00b86cb107a) (w 0x15f42ac81e303b2 0x13f436584f701d6 0xb4339809b0c86 0x25fc06d80a0813f)) (q (w 0x27c34183a50746 0x13dc01686730136 0x7842d4402d89fa 0x5c0a681b28137) (w 0x28616f8996813f 0x8a2059c32b07f9 0x1c6c47940db8156 0x1fdc2d440e78f5e))) (q (q (w 0x22c36340e98492 0x3fe0e985a881d7 0x1caa08ec2b91075 0xd7c2d841518746) (w 0x2b605680ea82df 0x122075c1350c65 0x1a0c318864314e2 0x53430b40498cee)) (q (w 0x56c21741798c42 0x201c28e417f852a 0x19aa0c2c26f04da 0x18620c4c6b1029a) (w 0x5c305419580b2 0x69600b8832833b 0xec20d5c1710e89 0x6ce00b82b9140e)))) (q (q (q (w 0xb442a816f0b75 0x25fc54c88f0836f 0x49600b812483bb 0xdda094c0170251) (w 0x5c09541df802e 0x79600b83b48257 0xec20f3c0170765 0x5c1bd41f3802e)) (q (w 0x87e00b837c8423 0xeda113c01706f1 0x5c1794229802e 0x8ce00b82f48457) (w 0xbda128c01705e1 0x5c3bc4255802e 0x99e00b883084b3 0x2132134c0171095))) (q (q (w 0x5c36d4287802e 0xa4600b8528851b 0x1bc2149c017108d 0x5c3064295802e) (w 0x3600b800c8533 0x210a14ec0170be9 0x5c44842a3802e 0xaae00b86e0854f)) (q (w 0x2492157c0170abd 0x5c2fe42b1802e 0xafe00b85fa856f 0x1cea160c0171585) (w 0x5c2b442c3802e 0xb5600b8880859b 0x1eca047c017011d 0x5c35a42d7802e))))) (q (q (q (q (w 0xb9600b860485bb 0x1b92091c0170245 0x5c08d42ed802e 0x3e00b800e8237) (w 0x6da00bc01700c5 0x2b7c0a240638fde 0x25b2178c09b0132 0x91c49642f3888e)) (q (w 0xbde2d0821085eb 0x4de42481370c81 0x48a17cc1f10289 0x48e3218673032a) (w 0x65622284fd1079 0x4fc0b888370939 0x13dc194819482e3 0x48a0cac67f119a))) (q (q (w 0x36c057812d026e 0xd7c20584bb016e 0x604441886f09e6 0x13f446684f70a22) (w 0xb4185832f0cfe 0x23342d683fd0132 0x2b7417981450cfe 0x65446687ef0cfe)) (q (w 0x19ec22e86308133 0x122057c6770ce6 0x19940028097012a 0x82425d83331306) (w 0x149432b826d0e42 0x9c40f181d912fe 0x216420584e709da 0x13f4453883d0fbe)))) (q (q (q (w 0xeac1d2867f09ee 0x13fc466809907ea 0x540b140058cfe 0x15543a981e68093) (w 0x6f441681be8133 0x48e28c812481b7 0x4a20b1cac70c39 0x4c0ab419580b2)) (q (w 0xbce1ec88ee82af 0x8ca0eec3db03b9 0x13ca181c42d04fa 0x512191c2411482) (w 0xcb613883278336 0xff219bca371266 0xd3441f433f8afa 0x21e40cf82a48687))) (q (q (w 0xd2e13e8210868f 0xa421a6c57d07f5 0x15f21abc12b0aba 0x147c24e435b83c2) (w 0x5140d081c886c3 0x236c40283fd06b6 0xd6e0f1832f00c2 0x22e21b6c7410525)) (q (w 0x72c0d74371800e 0x1fc20d7c11f0eca 0xdce55784bf0e6e 0x6921bac159085d) (w 0x2aec0c641a58676 0xa26144883486ef 0x1eb413d887910e1 0xf1c0f940b5816a)))))))) (q (q (q (q (q (q (q (w 0xde62f983fa83e7 0x24821bdc0b31241 0xb0c32f437d8e2e 0xcec0f3437f8cf2) (w 0xe1619d821e83cf 0x5921c6c1230ced 0x596497801d0006 0xe5e435829f0849)) (q (w 0x31e1cc80c7044d 0x87a1d8c52d0d25 0x271c14943b38b42 0xede033812a876b) (w 0x8a409582ef043d 0x3ce07982b08257 0xa62114c39d0681 0x116414c42b18e26))) (q (q (w 0xd06106897285df 0x6f21dcc24714d9 0xa32024c1bf0092 0xd42f4428d8472) (w 0x11e43c28b088777 0xbbe15c82ee8783 0xa6216dc2db0601 0xbdc14a43cf8e62)) (q (w 0x26ba1f4c28105ef 0x12fc15b43eb80fe 0xc1c15087de87db 0x167406342a1860a) (w 0x6c2063c33b0aae 0x8e431443cf879e 0x3ce53880f287df 0x190a05ac4750169)))) (q (q (q (w 0x19c12a426384c6 0xfce365857c87e3 0xfde4bf889715e5 0x13ca1c2c2810709) (w 0x11c0124409874a 0x6ac52440258006 0x22bc1a3404782d6 0xd1e18882328357)) (q (w 0x20ea206c73315d9 0x75c13842b38566 0x47c1318356882b 0x1ee43eb80e286af) (w 0x2a400d80090076 0x21410c870f0262 0x32c10844198ffa 0x106620c86428837))) (q (q (w 0x27a2211c8b704d5 0x640044429858e 0x2143878131007a 0x1c3a215c08508c6) (w 0x10aa216c0850e5e 0x1e1a215c0851022 0x243e4801d0786 0x6fc01f81c10852)) (q (w 0x106440880850856 0x28143398643010a 0x4c41228b4e807f 0x1fea1e1c525001e) (w 0xd040b08b010842 0x1c840a089270112 0x244f58101007a 0x35c49982710ce6))))) (q (q (q (q (w 0x3c12288e90786 0x156c004403d8a4a 0xf406b80d10ce6 0x197a01ec03d025a) (w 0x190c01e803f807e 0x43c3b08270807b 0x91449980d713ae 0x4bc00781310022)) (q (w 0xfc32180850a4a 0x3a008c673007a 0x2a2a01ec5251366 0x1d0c1918aab12d6) (w 0x19cc01e88f90156 0x149400782450ece 0x24ca01ec011023e 0x91453d803f842a))) (q (q (w 0x1d9c292800f0ab2 0x3461c1829a8157 0x2ac0a281cf04e1 0x3c122803d029e) (w 0x4408f85250ece 0xf6008811f1416 0x135a055ca090021 0x53c2578145148a)) (q (w 0x269c118822f0416 0x1d9c007824514fa 0x47c2ac803d0156 0x9c2008c5250022) (w 0x135a01ec00f048a 0x9140ac8a7b007e 0x2c64499403f801e 0x3c122803f0157)))) (q (q (q (w 0x3c12280aa807f 0x29ec26887428157 0x3c122803f0156 0x29ec2668742807f) (w 0x73c01f82f91366 0x3c122803d03a6 0xc2416c8306807b 0x5140cd8932807f)) (q (w 0x914138800f02d6 0x91446340ab801e 0x43e0a0800f01af 0xc844c582a115a9) (w 0x2ae055810f029f 0x64122884504e1 0x9140aa88c6821f 0x278c180410f821e))) (q (q (w 0xab421088050126 0x58410a83411106 0x43c49980190282 0xcb200cc00f0156) (w 0x24cc00c80ab946e 0x660078245021e 0x9c458c819b05f1 0x26cc1228a371266)) (q (w 0xf1c4f7410f801e 0x12f4341836d0a1a 0x2c640b984f10992 0x9c446380e9049a) (w 0x91400c810f1266 0x5ac1934019801e 0x8c4499820904e2 0x640078245045e)))))) (q (q (q (q (q (w 0x43e28a81448033 0x1d7a0b0ca371622 0xc9a105c32110a6 0x24cc1388a370412) (w 0x64339429b848a 0xcda00cc011007a 0x14b4349803d8a2a 0x82a16cc2450d1a)) (q (w 0x2441d583410842 0x24cc1388ad50156 0x2464d98245082a 0x2ea01ec2450079) (w 0x259410b8369014a 0x1ef2052c4d104ae 0x24416c40ab8a26 0x58405640918032))) (q (q (w 0x2b414d8090815b 0x2ac13540918032 0x2a14121816b02aa 0x1a32056c2430282) (w 0x1c841d4840d0762 0x50400c80ad01d2 0x14bc34040ad8486 0x6405680bb8cfa)) (q (w 0x55605d8018815b 0x554056809101ad 0x56428a8a488123 0x51206bc4f7048a) (w 0x24452280d7122a 0x1a0c0aa8245015a 0x6600c867d0a5a 0x512048c9271265)))) (q (q (q (w 0x2461228091102a 0x2b6341852b0d01 0x35e11f892704d9 0x9c2048c0910159) (w 0x3c12280d7149a 0x592048c0190122 0x29dc27e84ff0632 0x68c497848f0932)) (q (w 0x23ec0a28b1d00be 0x9c20aaca4d048a 0x9140aa89330112 0x586056800e82ab) (w 0x24600c809102aa 0x17602b805d02c5 0x24600c87150121 0x10c1fd87090e55))) (q (q (w 0x244021c31f0e4e 0x1f02048c6730032 0x113407783bf0ef6 0x15dc0ac84770ffe) (w 0xc7c55e876b0932 0x8fc1218145048a 0x764339827103b2 0x193200cc0190122)) (q (w 0x5a048c64f160a 0x14ac3f9401784ca 0x9609f802481df 0x420aac2bb0021) (w 0x1e4c00841639422 0x5be13b816e82cb 0x5c2050c2750141 0x14ac1b9417182ee))))) (q (q (q (q (w 0x17608f805c8417 0x29210bc52d05b9 0x14bc28340a5848e 0x22e045808e847f) (w 0x23e19080750609 0xb5a00dc01b01a1 0x98404f40d18a5e 0x90e29583ec813f)) (q (w 0x22a120c2411229 0x13dc33f408b89b6 0x73c3db826e84c3 0xa6e3ae816084cb) (w 0xa6c38a810f02c1 0x43c05d800e821f 0x3c1228046801f 0x14b434140478282))) (q (q (w 0x5861228a84821f 0x91422184c9164d 0x11e023829b801e 0x43c1388515028a) (w 0x91440a800f048a 0x1e9c0b0410f801e 0x43c33e4161801e 0x7c441289dc821f)) (q (w 0xba40a089650482 0x91411889b30032 0x15ac1084141801e 0xbac2e941f1835a) (w 0x2a2215dc2f70532 0x191c09780e514ba 0x43c02880670576 0xab400c8431038a)))) (q (q (q (w 0xe44104822f017e 0x231c32b83a9074a 0xd0406b87bd14f6 0x66c0a282151106) (w 0x3c499824504e2 0x85453d8657079e 0x66c0a280d7028e 0x91413881c51266)) (q (w 0x2022033c10f001e 0x39452e87e905ce 0xd04156876706f2 0x51410a88830752) (w 0x24cc12282710336 0x19c33e40e5801e 0x1ef453d88c701ca 0x66c0a280d7042a))) (q (q (w 0x3c499824504e2 0x16c14081f080cf 0x19f430c86790cea 0x13c405f84b110ce) (w 0xe441d289b30462 0x5ac05e81730cae 0x19c51b8a3901d2 0x3c122801904e2)) (q (w 0x23ec05581608033 0x19e0078019048a 0x9040a28a4503ed 0x3c1228745008e) (w 0x231a033c01900ce 0x11c0078245007a 0x13e40a0403d8032 0xf45228159028a))))))) (q (q (q (q (q (q (w 0x640078245008e 0xa6c0a2403d80ce 0xf447d87a704b6 0x66007801900ce) (w 0x51201ec1d904e1 0x26c138819b0112 0x6400782451266 0x660578642801f)) (q (w 0x122023c00f1415 0x2a9c32940678306 0xa040ef40898c96 0x23c4f18ad48157) (w 0x2aea057c59b0642 0x1b2c4b440bd863e 0x32c33340d786ca 0xfda055c0ab044e))) (q (q (w 0x2b5a072caed0656 0x43e44b8a5b0fca 0x50621d80d71219 0x5861d285ad00c5) (w 0x5ae02d81cb0599 0x8aa0cdc0030f11 0xa0455241cb8572 0x26604c812483bf)) (q (w 0x1a9434a81df0d45 0xe408a41f18d56 0xe63748729060e 0x45611c800f0c5d) (w 0x105a0fbc4ff0059 0x2d20b3c16902ce 0x41433d40b584f2 0x1ee400e819a820b)))) (q (q (q (w 0xfea00ec0850386 0x16f40f7416992fe 0x95404f819d08a6 0x16b204fc2810562) (w 0x66e224844d055a 0x89a044c5db0111 0x4c3d141ef8b42 0xc4c88a468413)) (q (w 0x1240cb818d1252 0x8be3a481d913fe 0x8c64e8815b14a5 0x906213817711c5) (w 0x10dc4be81ff0981 0x12fc29784e1154e 0x80c12941ff88de 0x160c2bc857503fe))) (q (q (w 0x90c2ee846f08da 0x85c297819d057e 0x45427141ff897e 0x14bc1dd84bf0a5e) (w 0xe6c0ff42038c76 0x80c01a85e9073a 0xe441e9863b0a5e 0x45631d811504ce)) (q (w 0x7fe188805b0395 0x20fa101c03f04f5 0x1ec004834f01a6 0x80a122cb2d0102) (w 0x1a40124203851e 0x4bc2b18a14804b 0x94e0078a2280d3 0x265212ac0b10f9d))))) (q (q (q (q (w 0x3c136829b8046 0x4c400780e28563 0x28ea15dc0471022 0x226c300833912fa) (w 0x149425f831d1166 0x1a02166c0110622 0x85415d82cd0812 0x7ec158824d0f22)) (q (w 0x75c3a1867d0c32 0x18c431a81c503b2 0x4c4004810106e2 0x4bc07682651022) (w 0x94c02384fd0cfe 0x82a158c505075e 0x2b7c4c68681046a 0x26bc3a188a30cea))) (q (q (w 0x13f433f82b10f16 0x94c09880bf025e 0x19d2105c047075e 0x19fc32f80230322) (w 0x646023800f09fa 0x3b409680d3038d 0x18c431a859b059a 0x19f40a2898f03f6)) (q (w 0x7640e981cf049a 0x644138826d038a 0x186400882e90d02 0x3c4aa84fd0cfe) (w 0x94c105804700e6 0x19d20c8c505075e 0x17442ce83a51546 0x13cc218839113fa)))) (q (q (q (w 0x91c136821509e2 0x74c0e7867d028a 0x3c32f81c503b2 0x71e33f80730c32) (w 0x107c40682c908c9 0x172c2d141fb92f6 0x83c44a82cf01ee 0x28f419d83910fd2)) (q (w 0x1240de805f03f6 0x60c31886350196 0x22dc4c786750346 0x9bc2d482350046) (w 0x19fc0c881c704e2 0x1cc03c861909fa 0x14941d7865f0416 0x441748505008e))) (q (q (w 0x13ba0c1c253001e 0x6061fc818106d6 0x1ebc07b85cb0c05 0x39e33e861901ce) (w 0x4436589170392 0x32c11a81830cf6 0x18c432f80230cea 0xe440d0824d0c6a)) (q (w 0x9bc0c087e9059e 0x91c0a282d1039e 0x11c129800f0492 0x39a0c8c505075e) (w 0xb3c0c8837911d6 0x6041c883a90fd2 0x8d40c1867b0022 0x197c01186750196)))))) (q (q (q (q (q (w 0xebc16886350c62 0x1414023826f049a 0x9241238145039e 0x36a073c00f04a6) (w 0x99206dc19700be 0x20341fe80db145e 0x9bc2cd80e709da 0x141402383af05a2)) (q (w 0x9241238145039e 0x1c8206dc253001e 0x94c2828143047a 0x74c13840e781b6) (w 0x9345594143828a 0x9c41368619038a 0x19ec0088181882a 0x18d412980db0306))) (q (q (w 0xebc073814315be 0x1d220c8c0db04a6 0x64433e81d9123a 0x36c0c182530a0a) (w 0x3c21d822e8323 0x2b7c31a81808347 0x68c33e80e70286 0x441d780db0322)) (q (w 0x60c33d82530a0a 0x18d437d81e481b7 0x1442e685a5131a 0x186418881630faa) (w 0x74c0e781d7028a 0x11c1d78271038a 0x60c33d82b904a6 0xf433e40e78022)))) (q (q (q (w 0x8ea01ec25301ce 0x92a073c1d902da 0x94c0c1816d100a 0x50e01e80db001e) (w 0x20440e1815b01c5 0x554028817b0262 0x7140eb861902c6 0x11a40b286790286)) (q (w 0xbec06580e70cfa 0x8d401187850cea 0x19ec06d8681007a 0x94c00780470cbe) (w 0x7c02a403d8306 0xf2419a85b2803f 0x2044d74055807a 0xf5c57487ee81b7))) (q (q (w 0x31400b40e7919a 0x50e1a685ac802f 0x1e320aac33f07f5 0x8e41114163836a) (w 0x60e1cc841a8303 0xeb20c8c2a107f9 0x33409541a3827e 0x10ec56840cd867a)) (q (w 0x67c24984828257 0x1f8441584f908ca 0xbf4212419f8ffa 0x24e20e3c2a50876) (w 0x3c06441e5862e 0x7ee09c81948193 0x19fa105c4fd0cfd 0x285c3c6420f89fe))))) (q (q (q (q (w 0x85600781d9123a 0xe618f828f0071 0x1fba11ec90d07f1 0xcc2152c02d0d92) (w 0xac616f81d105e6 0xa220c2c00f0309 0x2c4c12c428987b2 0xdf40a888c88577)) (q (w 0xb3609a86308593 0xf1c1ec83e50032 0x2abc13040198c86 0x32c0e5858f0b3a) (w 0xc2c197861900b6 0x19d4021867307f6 0xb3e27d86770592 0x4bc4ca8013010d))) (q (q (w 0x25a009c00f025a 0x3c00988a315b6 0x236c0f18360810f 0x21c02d8018812f) (w 0xfd415680970c32 0x19cc16783e50e56 0x10c16484fb06fa 0x69c29286810176)) (q (w 0x6633d800f0cbe 0x19fc33a833b0365 0x18643ac88d900b6 0x19dc2f982a9053e) (w 0xf641ee872b07ea 0x225204bc30b078e 0x13ec33b81cb0ad6 0x19d427b80cb0cfe)))) (q (q (q (w 0x18641c883a500b6 0xc2c04b8af507f2 0x644f589670ce6 0x6633d800f0cbe) (w 0x1404bc49f0a05 0x2b4296867d01ce 0x722002c0190d06 0xc7c0a140198be6)) (q (w 0x2e605c81448287 0x6ce341852d0cf9 0x197a0e4ca5104d9 0x20442a542a9801e) (w 0x10c419788de859f 0x16fc32185e7010e 0x87c318859f01e6 0x32c19d828115f2))) (q (q (w 0x1a0c3398679119a 0x14040d3865f0cee 0x1427e867f09f2 0x8f2043c00f0cea) (w 0x13f427c843b1222 0x21c43f440f3800a 0x14043831f0b5a 0x6dc1fc408781e6)) (q (w 0x21c1d285ad0e2e 0x6cc002850101e6 0x12043c00509f2 0x21c056400589f2) (w 0x76405d4005800a 0x21e002865704de 0xe441d288950ce9 0x73c33781c881e7))))))))) (q (q (q (q (q (q (q (q (w 0x9bc0028657010e 0x6b602c81ac810f 0x1407fc0ff0cad 0x21c12b825b028a) (w 0x2ec2398270836f 0x95c0a281d3036e 0x1432b808704b6 0x122056c0ad010f)) (q (w 0x9bc04d88b700be 0x195c00781d904e2 0x21c0d980ad000a 0x9bc0cb88b680bf) (w 0x76402f80ad04e2 0x21c0d980050cae 0x17e188816a800b 0x194a043c0050521))) (q (q (w 0xa22056c6290272 0xf434140bb87c2 0x1414a403d8cee 0x6ce00282d482d7) (w 0x1419d84bf055d 0xf2c23682b6836f 0x3e406641c9800a 0x3e602d8618819b)) (q (w 0x19fa0e9c91909e9 0x127c207421f8976 0x96e24f8354847b 0x1392140c00509c5) (w 0x142704289800a 0xa5624f83528523 0x142a157c0050911 0x1428642d5800a)))) (q (q (q (w 0x7e624f81f885af 0x123216cc4cb0cfd 0x1412c42dd800a 0x9a6002826884b3) (w 0x1602143c005050d 0x1401a42df800a 0x676002819c806b 0xa62149c0050525)) (q (w 0x142d94299800a 0xa76002829c85cf 0x812151c0050545 0x127c4774205800a) (w 0x81e24f820685d7 0x242a179c49f1235 0x127c1de42f7893e 0xaae00282aa85f3))) (q (q (w 0x29fa17ec00513f9 0x127c4b74307893e 0xade00282b68633 0x64a161c0050585) (w 0x142b34193800a 0x22e24f808a863b 0xb92053c49f014d 0x1417642e5800a)) (q (w 0x46e002811a85db 0x55a0e8c49f03a1 0x127c0104157893e 0xb6016867e8043) (w 0xdfa0d2c0050349 0x141f44327800a 0xcb61dc867e8657 0xd5a177c00505dd))))) (q (q (q (q (w 0x6ac33f4331800a 0xcde00283b48357 0x235a0fbc1f70cfd 0x141464339800a) (w 0x50624f8140851b 0x27a122c2450cfd 0x14044409f800a 0x15600280548113)) (q (w 0x7720cfc49f033d 0x1426e41dd893e 0xa96152867e867b 0x2672158c49f0561) (w 0x1415d433f893e 0xff40e882a4800b 0x1e0c1d2880d07f2 0xa9601a85f883a3))) (q (q (w 0xc03c81870f71 0xa642018aca80f3 0xaee00886890d16 0x171c1778abf08ad) (w 0x1ed402343418532 0xd040cc845b031a 0x7b21a0c17b08ce 0x27dc11787a903b2)) (q (w 0x12e02380230096 0xa642e3810508ad 0xf1413c82950096 0x120423e80070076) (w 0x13ec0c6818b106e 0x116c0bd84670682 0x116c15d82cb0332 0x116c33d846702f6)))) (q (q (q (w 0x12441918a9e8097 0x70410383831696 0x5642bf83750042 0x62c01b8007047a) (w 0x19ea010c45b0332 0x8d454b415988b6 0x277c0da812a83db 0x58e0b184268257)) (q (w 0x17e414881ed05a9 0x67401a84bf0da2 0x4bc02341ed8d02 0x58c218868303da) (w 0x8f4233847d0256 0x62c01b803b0096 0x1d1a0b1c45b0332 0xbbc13187490536))) (q (q (w 0x119c33986770cbe 0x13ec01d815902f6 0x62c00781630a2e 0x19da0f6c45b0332) (w 0x108a103c67305de 0x145c0cc818b036a 0x292117c45b02c6 0x296023874713ee)) (q (w 0x7e405284fb040d 0x2d2c1178a1b0042 0x8f40bd8467134a 0xec00181590096) (w 0x58c22d81990316 0x8c1354007800e 0x6d414b8207008e 0x9d40038a530dce)))))) (q (q (q (q (q (w 0x5ec23381ed08fe 0xc0ac804b047a 0x116c0cc818b006e 0x6340b1851709f6) (w 0x19ea003c19908b6 0xf40bd8467040e 0x1c22d8261041e 0x19ec1558678800f)) (q (w 0x116c05e818c8043 0xdda01bc0070332 0x1c01b847f05c2 0x68a003c45b0332) (w 0x12e225803782e6 0x19ec33c89570cbd 0x11a05ec5bd014b 0x31c41440238046))) (q (q (w 0x3640ab8130818f 0x9ec171821281b3 0x22542ce819c82af 0x58e52c83f882b3) (w 0x25fc1f1831b14b5 0x27841fc416382c6 0x4ce0998aec82e7 0xb0a0bdc3db0059)) (q (w 0xcec19b418b80b6 0x66610c83c0831b 0x19da0d1c7510c85 0x12fc14e41b582b2) (w 0x1fc0ad81c283db 0x56e19d81ec80ff 0x79a0e1c3b302d5 0xa943d741e7879a)))) (q (q (q (w 0x1ccc1ae81f483db 0x208c1c083fc83eb 0x7d600781f50412 0x7e6105840b043d) (w 0x6ba104c25b0059 0x23aa0c4c1890352 0x6a613c827512fe 0x5120c0c0cb0301)) (q (w 0x6be402827102da 0x9b40e2824d0679 0x6ba10cc23504e2 0x7d459541af85a2) (w 0x8be481821f90ee 0x7020f2c1e50fc9 0x1b2c39441d583aa 0xe7c376425b843e))) (q (q (w 0x1ca2131c28f043e 0x12f4480410b8216 0x9ae19b826902b2 0x19a0a9c15303a9) (w 0xb7c33a4067827e 0x1f920eac27d051e 0xc2c4e04275905e 0x9c4239814484f3)) (q (w 0x197c0ec8199100a 0x14040b64199801e 0x201413880e70496 0x66401e81d9001e) (w 0x2a3a0b6c00f1446 0x2914136827104ae 0x75c17e86188333 0x5b433e8011038a))))) (q (q (q (q (w 0xa442f8854104e2 0x1a0425f84330472 0x3c32f816d0cfa 0xd141b342578cf2) (w 0x12a13bc2f304ee 0x9dc27984f1074e 0x12e011801105d2 0x12c0bf87c303a1)) (q (w 0x282c0b6801105d2 0x8f412984fb001e 0x1fbc1fc404b8a02 0xa04145839102ff) (w 0x17fc21886d1084a 0x12fc11c82d5141e 0x11a4025868104ae 0x934280867b047a))) (q (q (w 0x3c32f816d0cfa 0x94c27d86830046 0xf2025c02304da 0x3c51180230332) (w 0x1d0c51140238096 0x16a404e404b801e 0x276025800f1446 0x3c09f824b1489)) (q (w 0x5943e6867883a3 0x51417d82390196 0x12c04e868103a2 0x5b433e8a230cea) (w 0x13e400780230cbe 0x5720e8c805013b 0x8f412082310372 0x19e40e8804709f2)))) (q (q (q (w 0x197c11c80cb02ca 0x288c17d86750d02 0x5b4011867d001e 0x11e0078a230332) (w 0x27402382470331 0x44a023c00f1446 0x128413f883b057a 0xfe41c882270422)) (q (w 0x15342cc877d003e 0x175c2e683c707a2 0x11a43ea87a11136 0x19d406580470d06) (w 0xc44007865f0046 0x4ec0b6867d0022 0x7c280867a803f 0x12c30c898d0c62))) (q (q (w 0x9c412681c503ae 0x11c01e8a2304da 0x254c1fc401f801e 0x60c470827d078e) (w 0x17ac33c85990e82 0xbec07781650bd2 0x1a0c0b6867d0d02 0x8c33a80cb008e)) (q (w 0x7c11a800f0cbe 0x5fa04ec23d0cf6 0xffa077c44112f6 0x3bc1cb890905ee) (w 0x51413781970092 0x27412382490096 0x288c00882e9047a 0x11c007803d02da))))))) (q (q (q (q (q (q (w 0xf4280801f0046 0x83c01e4011808e 0x44130401f8022 0x10cc1444011803e) (w 0x8e008816a803f 0x254a01ec011010d 0x4401a4047851e 0x1260088268806b)) (q (w 0x12e008814d0301 0x21e52d83e107f5 0x31404ec0110545 0x44e00881b081df) (w 0x4a2092c0110249 0x4411041298022 0x596008822282bb 0x9620b5c0110449))) (q (q (w 0x44133416d8022 0x666008828682ff 0xa4a0cec0110339 0x4417341b18022) (w 0x74600882a68373 0xafa108c011056d 0x4416042218022 0x6ce00881b28447)) (q (w 0x342045c0110115 0x4410b40d18022 0x89600882e4842f 0x48a118c01105d9) (w 0x441c641238022 0x69600881a48483 0x2c820cac0110329 0x4412142498022)))) (q (q (q (w 0x94e008832a8487 0x26212bc0110519 0x4457f40998022 0x27e008809e84b3) (w 0x1208ac0110229 0x440e440058022 0x6de00881b68393 0x3320fdc01103f5)) (q (w 0x440e140cd8022 0x6d600881b48387 0x31a0acc01102b1 0x441db40c78022) (w 0x7b600881ec84cf 0x81a010c0110041 0x440c042078022 0x9a6008826a8303))) (q (q (w 0x2da008c0110319 0x8241a840b7801e 0x8262678986831b 0x70a135c11f0235) (w 0x1ac124426d8666 0xec3dc427780a2 0x1f416287d70006 0xd141e2427b801e)) (q (w 0xc1436687ef0e66 0x9ee13d82c500fa 0xd404e85cd0121 0x7640eb8095026e) (w 0x140427d8371038a 0x3c0768103020e 0xb1403e83050616 0x6bc12f409184f6))))) (q (q (q (q (w 0x9fe0eb895d100a 0x4bc1e2813704d9 0x260413e86cd0fde 0x19d403e82c50122) (w 0x70a03ec00f04f6 0x19d4184827d026e 0xccc0fa83450106 0xb1400783d5078a)) (q (w 0x20c39983048107 0xd8c4c44083858a 0xf1408b83f90266 0x20c01782c507b6) (w 0x20c03d806b012a 0x45e1ed80948123 0x45c1e2822d07f5 0x1ec03582c50122))) (q (q (w 0x2f40ce40918106 0x2ad40c48178817b 0x1ae03d806b04ee 0x1eb424d84310179) (w 0x151419381c500d6 0x140411e89b9007a 0x195c0078003068a 0x83c041805100fa)) (q (w 0x2fc09486428007 0x71403583f30716 0xf42a18545064e 0xc1e2825b0046) (w 0x1f432b800f058a 0x244041807b00a2 0x150c498865e8007 0x1ec02880230c86)))) (q (q (q (w 0x3c00186750122 0x31415440038106 0x3b403ec09d00d7 0x41c32182cd0006) (w 0x7ba001c0030206 0x95c02480230946 0x1a42041c2390196 0x279c00440918472)) (q (w 0x105451581c0817b 0x322081c00f03ae 0x12fc12b410783c6 0x4a620a8656822f) (w 0x4de1bd815104e9 0x45e34081170d05 0xfec1fe802d0722 0xad409b80c90126))) (q (q (w 0x42403a8ab10162 0x197c3e1810f059e 0x4b2049c0df001e 0x24e06f80931352) (w 0x45c34080650451 0x107413e84ef0466 0x19ec232838702de 0x17e42c985ab0082)) (q (w 0x1a0c33b86730b9a 0xdac01a80230cfa 0xfe41e3802d05f2 0xc9439685f30fca) (w 0x166c404830b065e 0x23c076803b0062 0x2b345a0880b026e 0x3c32f8093127a)))))) (q (q (q (q (q (w 0x186409d86308063 0x23e018810100cb 0xfec1cf815700c9 0x1ec0fb83f9102e) (w 0x1ee018808f025e 0x24e1cf8a990425 0xf6c058c2eb12fd 0x19404983f907fa)) (q (w 0x4bc017803100f6 0x1ca40cd402f811e 0xe9406b87df03c2 0x16b446481550746) (w 0x8e4068407b863e 0x324580871e811f 0xc40324093830a 0x131426182d281af))) (q (q (w 0x95c34189bf0cfa 0x97434080350b9a 0x5a40d4830b030a 0xe441d183a50fca) (w 0x26ac1c44101834e 0x25fc1ed818d053e 0x4041fc83fd07be 0xbc06b827302c6)) (q (w 0xbe018800f0cbe 0x136c11083cd0229 0x27dc13989cc8063 0xbc32b806501af) (w 0xbe0178657008a 0x13bc1c384210379 0x2cc031836b06be 0xe9400c8af515aa)))) (q (q (q (w 0x32409f81970342 0x257410681d704be 0x4dc00cc10f082a 0x19609c8618808b) (w 0x1160178643008a 0x4061fc80b300c5 0x43c01782cd0c85 0xf6c1758a5a8277)) (q (w 0x58c0bd897f07c6 0x4fe017813b012a 0xa1401585350b09 0x8ac06884350296) (w 0x5740b280a30466 0x314198861b0c4a 0x164c11c82310272 0xae01e85730046))) (q (q (w 0x44c13e889d0c95 0x2ad4322834701a2 0x151401586150c9e 0x8c01e84310b26) (w 0x8e4088836f0462 0xe441d2830b015a 0x4fc1fc83fb1192 0x195c09d809502c6)) (q (w 0x3c32f802f008a 0x18f408a86368057 0x116044864e805f 0x5cc1fc80b10059) (w 0x34c3ba40898fca 0x2260448a5a815b 0x15cc02880c102d5 0x6fa058c03d02da))))) (q (q (q (q (w 0x3060ec812b038e 0xe1c11a827d03a5 0x34605f81f502ca 0x19e00781cf00cd) (w 0x19d2088c1950c31 0x45630c810f821e 0xff41f2892312fd 0x42c01c412b87f6)) (q (w 0xb6c41a4039863e 0x2abc08781228217 0x792087c619018a 0x87a091c21f051e) (w 0x7ac0004047808e 0x1240b6809d0ce6 0x10041594001821a 0x19e41c286768093))) (q (q (w 0x7ec087410d8ce6 0x150c06286810cee 0x222087c0230b42 0x2260628241101a) (w 0x3c32f810f0ce5 0x1864130827e821f 0x7ec120865705a2 0x150c33980c5002e)) (q (w 0x197c087820b0046 0x6430c4017801e 0x5b432b805909f6 0x166062867304d6) (w 0x2874041410f802e 0x43c09dc6750d02 0xfe405987ee821f 0x3c087865e8167)))) (q (q (q (w 0x22200bc017041e 0x39430c4089874a 0x33c1208673032a 0x8c2a180890cea) (w 0x5e007865f002e 0x5a044c8930c61 0x99413f405980b2 0x140433981950c32)) (q (w 0x144135865709f6 0x16433a80cf1262 0x197c00b80230a86 0x58c12c4017801e) (w 0x1c3402880230a86 0x5c05f80cf0cea 0x2400a833e80b3 0x1c3402c80030686))) (q (q (w 0x2fc0678675051e 0xe440414015802e 0x1a04599817300b3 0x27402882630cea) (w 0x20e00a801702da 0x5c0b6805104c5 0x4fe0c08680821f 0x1442808985028e)) (q (w 0xc0ce816d0ae2 0x20c08780170cea 0x2cc02e4151802a 0x1bdc30c405d8722) (w 0x14402b805d03aa 0x20c087801702da 0x15e0a88657002a 0x5c06281330481)))))))) (q (q (q (q (q (q (q (w 0x17602b80230a86 0x20e10f83a10405 0x1f5415783150871 0x14c42e08537039a) (w 0x11a411b80530a76 0x19ec30c86830346 0x7a40f581470cfa 0x13ec05889850182)) (q (w 0x1fbc4c580050cae 0x173426d8411023e 0xc0ce8571006a 0x241404186750052) (w 0x17404e8501047a 0x15c00a816d00a2 0x56007865f002e 0x2c07e4057841e))) (q (q (w 0x66412b81810402 0x2742b88029143a 0x33c340819d02da 0x2e15480150cea) (w 0x98c0b1805104b1 0x15c00580230a86 0x4cc599400b802e 0x5c33a80cf013a)) (q (w 0x5602b800b0552 0xfc02880c502d9 0x54154828f045e 0x1a42005c0170016) (w 0xc7c07040158732 0x1efc3f789ee802f 0xfe03b814e8053 0xac33a80590165)))) (q (q (q (w 0x1fba02bc00f0cbe 0x1660598af50756 0x69202bc0570d02 0xfe456c83c71666) (w 0x15c0da86770722 0x197c06781390c32 0x2c0158675001e 0x18c41978aee80af)) (q (w 0x17609c81350c32 0x1de03281e30285 0x4e40aa832f0c31 0x2b52041c65703b2) (w 0x99c07540c18722 0x12418040e19666 0x2ec0ea8683135a 0x262c19080710722))) (q (q (w 0x171433d806515aa 0x3c005865f0362 0xe4419a87c68093 0xc341f883fd1112) (w 0x72c15c80fb0616 0x99c1078677019a 0x195c02486731606 0x19ec02b80cf023e)) (q (w 0x16ac2d085930a86 0x197c01586750046 0x222024c00f0016 0xfc0eb8673035e) (w 0x98430c86770d06 0x16ac0248139041e 0x15c005867b0046 0x12602b820b0cfa))))) (q (q (q (q (w 0x72c599830b0255 0x19dc08f8b0304ce 0x164c041867b0ce6 0x1dc10580230a86) (w 0x33c02b804900ba 0x2c01586750cbe 0xbec047400b801e 0x90409981630d02)) (q (w 0x197c33c806b0a02 0x2c00780230a86 0x1bc10681448093 0x10540eb895d00ce) (w 0x14432b86190206 0x1ac0b6831d032a 0x8c2a180490ce6 0x2cca024c67d0016))) (q (q (w 0x7a02bc09d02c6 0x1a243488091002a 0x1ac02b40158d1a 0x1a040ad8682803f) (w 0x197c59981330086 0x1f0202bc677001e 0x1a041e3859d01e6 0x49406380990aae)) (q (w 0x7c33a833b00ae 0x140433b806b0092 0x12611c8288803f 0x19d200fc01f0415) (w 0x6541c286190032 0xc742a185a10cae 0x19cc33b802300d6 0x140400584f90cf2)))) (q (q (q (w 0x56200fc20b003e 0x19d433b80650182 0x19d406785010056 0x3c00f865f0056) (w 0xe44059861880af 0x19cc12981ad00cf 0x19d406786790cfa 0xac01185930cbe)) (q (w 0x432037c00b001e 0x15c01185a10a02 0xac33a80cf0016 0x7e007801f0cbe) (w 0x82a02bc14d027d 0x17c30c401f803e 0x266202fc6790ce6 0xc5c1b4809d01da))) (q (q (w 0x1ccc001803f018a 0x1c61ed83fb07f2 0x3140ca82530229 0xfe41c880710ce6) (w 0x19e4011854307b6 0x1c6007865f0016 0x4f4184846b0f35 0x414010816704fa)) (q (w 0x1864029853901fa 0x59411a81fd082a 0x3c40288985028e 0x2c404e816d0146) (w 0xf42b98003018a 0x6c42e2819d0b7a 0x3c32f800b0cf2 0x822029c01f0cf6)))))) (q (q (q (q (q (w 0x1440eb810304ca 0x3140ca816d0c32 0x1c431880530ce6 0x8c2a1865f0cfa) (w 0x14e007801f0016 0x14c037803f00c9 0x14028814e807f 0xfc32b806b02da)) (q (w 0x1a040258678800b 0x197c3df89930fd2 0x15cc002802b0cea 0x195c005800f007a) (w 0x31408d4005807e 0x1401f8657023e 0x14037800f0cbe 0x484156883c800b))) (q (q (w 0x1efc07384fb07f6 0x7c01fc31f00f6 0x6cc048404b800a 0x83c02e800107de) (w 0xf6c17880c500c2 0x1400783af0cbe 0x76406440018096 0x195c469826a80a7)) (q (w 0x1407384fb00a6 0x12e000800f0096 0x150c02ec1110ce5 0x13ec083406f8046) (w 0x4025809501ce 0x1a02000c11f000a 0x1633c867d011e 0x1c60b9804b8722)))) (q (q (q (w 0x2c007865f0266 0x4599807c80ef 0x1de03b82cd00ee 0x197c072804b15b1) (w 0x172005c00b001e 0x150c03b800b00d6 0x2c032405d8046 0x2ccc077400b80ba)) (q (w 0x197c000800b00bb 0x65c0dd406b801e 0x75c11a879102ca 0x195a03ec41512ba) (w 0x15cc08f807d1606 0x33c1988051007a 0x197c0158b330cea 0xcc027407d801e))) (q (q (w 0x83412581751442 0x10544ae81d70e7e 0x1f457b80e10cae 0x144011854300ee) (w 0x2ccc33a80cf0662 0x197c01580010016 0x1ac04a800f00d6 0x92a005c11f0016)) (q (w 0x9bc1f28171041a 0xcbc0f1806104e2 0x5a015c2f1001e 0x1ba00bc2f102c6) (w 0x314015801700ca 0x4007801f0cbe 0xbfc42c40178016 0x16b41fd810b0322))))) (q (q (q (q (w 0x17200fc31f00f6 0x3c32f8001002e 0x41ad80648003 0x2e32180018016) (w 0x21421680bd1345 0x7401d80178e1e 0x6c376401d8e1e 0x7e446382d901d2)) (q (w 0x2a40b280b7046a 0x4bc09880bf03ea 0x6e32b824900a2 0xd7449f89a9071d) (w 0x87c14780db048a 0x10b403c80088057 0xee09380468067 0x38c03f830710d9))) (q (q (w 0x4c4216800f0076 0x61c0cf403b810a 0x2b7c08487f9058e 0xec18c8145100a) (w 0x1c3c042842d04ca 0x9940a9823a8077 0x4b2023c08503b2 0x36400480d304aa)) (q (w 0x4b450187c2809f 0x10ec2bd80b880bb 0xfac3e140618136 0x9c2032c74b00d2) (w 0x1a600781d9145a 0x764034880500d9 0x960ed802480d7 0x1c3a024c0490d01)))) (q (q (q (w 0x1c9a036c0331146 0x1caa037c0050722 0x1de04384fb05d6 0x1dc025c04b07f1) (w 0x1a0421980a480ef 0x16f4007867d0cf2 0xbec055407d833a 0x19f400a81f10676)) (q (w 0x168427d80770cea 0x16f401a85e90046 0x56037800f033a 0x982002c2fb0009) (w 0x98200ac4f9002a 0xe9409b83f90562 0x3b40d2406f811a 0x432009c0130cee))) (q (q (w 0x1fe33a80778196 0x8c2d089eb00de 0x54037c26109f6 0x194c11c8044802b) (w 0x82c00080350bd2 0x89403386d4808b 0x19cc32b8433097e 0x19434186790d02)) (q (w 0x22d411f40678cfa 0x26fc0188433049a 0x19e433e86830d02 0x19dc01a85cd0bd2) (w 0x58c01980af0cae 0x14022800f01b6 0x262c03a81908063 0xc410540338642))))))) (q (q (w 0x8c2018c0150a02 0x10cc11c82dd0232 0x1a0433c80350b9a 0x19f406b80c9038a) (w 0x8e43404075808a 0x2fc4e5808382ca 0x1d432b804f10fe 0x1401e8573008a)) (w 0x5428080310416 0x63 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31),(1,14698537099),(2,1117024664420007991),(3,1941675),(5,158),(6,827042477460455760500823244872),(7,183),(8,522480784801194034),(9,4422095194198978188420724334231639),(10,139104328925239),(11,1053956124003524746),(12,138552894939281),(13,3457026608248576797227269436442088378512891942),(14,70730646931628243549544607),(15,1085496168493564111),(16,1053968764359983142),(17,428),(18,95118427299979),(19,8633909488645743829134),(20,136903896195272),(21,1040449725315407986),(22,995415378846400626),(23,9298276037809067155484),(24,1117024664755683383),(25,13892837521),(26,413),(27,128658498248873),(28,1085496718316462287),(29,5111761502371993209386706696134771),(30,432),(31,132506856415439),(32,114861530230040104836759632),(33,16980517071),(35,1085494517682266271),(36,1693489806313193527),(37,1117024664420057143),(38,815238954265763984),(41,1135043461713879196),(42,4612167953621134778447),(43,11438098275038197637167),(44,16711901329),(46,120408268595350),(47,69520835334980020468113455),(48,16712081639),(49,8486497688185728516296),(50,120410953080991),(51,62478827583201969768639941077061853299),(52,1085493965778927775),(53,1085493965778911391),(54,581901339742469331707667669148),(55,1139547611030405175),(56,9150666050928236535863),(59,103371644061222677013782583),(60,8671005642625087955083),(61,16174997711),(62,9150666053128802951215),(63,103371644061227081167429687),(65,1396252227617996822),(69,76171182108771461058199608),(70,16711868624),(73,9298276037810275451024),(75,138554170359923),(77,16712081577),(79,32342566095827116572925966),(80,1117025214175879373),(83,74962256293718162583183475),(86,972895731307503763),(87,9298140911678505844881),(90,9187564045424532250829),(97,1058460275534192779),(100,138555109539996),(104,59489240974911546821687636308655530022),(106,1080982671650783376),(107,118209245339805),(108,981902926938169459),(110,132505983975581),(111,118208171483271),(114,16711393425),(115,16712081627),(121,12618694462029278437398),(124,79170139185167),(127,16711491630),(128,1035946675981107345),(130,128658296430691),(131,1135043461713723537),(133,8634071641874446803142),(137,1360113478899384334),(139,1135043453257449527),(142,109412398870107956041179215),(145,129208120172751),(148,12349218862),(153,16711803037),(155,16980304017),(157,136353804083255),(160,76171514199764863985188979),(161,16174932144),(176,9187564042676223008968),(178,1396146674501730326),(191,563016481593032760),(192,1396182410777255974),(193,1540297598853234743),(197,3800385093794521276433),(201,7707625169460437423097580949741640),(206,420),(213,1121528813869965426),(216,416),(219,4612231017210795745367),(220,481935743771099215),(225,47834259308566),(228,563013732679770189),(229,12322906976431257542670),(232,563012083009781840),(238,1040453024387145843),(239,886401642377635721902182555727),(243,104576695600647841765367834),(246,563012083009683516),(249,1558366973212639306),(255,100949475383917387656323089),(258,7707625170669437038695704552898632),(259,981897975713062954),(261,1925234),(263,1794162),(264,68727262249052),(266,9298276038364058419375),(267,563013732679901276),(268,114861530230044503286054969),(273,4612194984014454849553),(275,1540279456911474710),(286,15705333875),(289,563016481593196636),(292,11142914363599129722894),(296,1504246261309063238),(297,463919145969901590),(299,66528238829623),(304,2072690),(308,616528899539132577154924429334),(316,932353984046964811),(328,1693419988130267192),(336,995414828620832910),(344,616566683267725524062543413363),(353,463901001410535438),(356,16980517079),(359,981872140411322506),(360,11745468573),(363,1711436585662906428),(376,16712081565),(378,136903694917813),(385,100953866267494516076961806),(396,1135044010798555251),(403,1035927973074952206),(406,136904768397426),(412,14020088509751939129436),(420,1135028616763613340),(421,1540340479873966102),(429,1974417),(446,16980517080),(457,1824024375511933004),(459,8560329705974331482318),(543,1135039612953878697),(572,16980582641),(670,37783396502000237560561704),(674,3547439),(688,3285347),(690,3318087),(697,3547447),(700,222656742391880),(710,1704029),(713,3514703),(717,138553096478876),(720,3514711),(725,3514715),(726,16175005903),(731,761945),(734,3449191),(738,3416427),(754,36272091640008665385730100),(794,119857237434461),(895,13577348635934796931113),(899,10670530575),(971,1918659564040838266886),(991,14698610895),(1010,14564384972),(1015,14832853192),(1026,1482928),(1032,10671513742),(1052,132506990739625),(1053,13356005721448725102666),(1056,114363102093451),(1065,1745104),(1080,8671005660219488985293),(1081,1135039612953878729),(1098,12618090910408166268950),(1104,127000640020519),(1105,119857237680263),(1117,225331384385924658206408327174),(1121,37783101318056363772248104),(1123,1080965077316993168),(1124,16175038679),(1126,16712081628),(1145,12765628834750780792858),(1186,16174940333),(1205,136903761993935),(1233,1053938531213467790),(1234,1121523315976298665),(1247,131951059410991),(1253,126447528566823),(1269,16980582607),(1294,16643727447),(1325,14430109900),(1356,121510599254173),(1391,16711590045),(1392,14497251473),(1397,16711811276),(1402,16711909521),(1403,16980582545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x190c00b807d0cad 0xe001820f0002 0x7403880af0125 0xe00780030016) (w 0x83a00bc31103a1 0x190c01a85e900ce 0x195a022c0010006 0x114002404f83ae)) (q (w 0x19cc0ef8680808b 0x19e33a867d0cf6 0x1a0c33980170c31 0x22c1c880d4802f) (w 0x35c2cd86810472 0x19c33c40198032 0x16f403e86570032 0x40018643033a))) (q (q (w 0xb40254001808a 0x1400180450002 0x342000c0150062 0x228c42080e312d6) (w 0x4bc4088131059e 0x5344df82c300a2 0x15cc019800f0266 0x19e40ce85bd007a)) (q (w 0x4cc280806d0cae 0x62a001c00b001e 0x163398619137e 0x660728073059d) (w 0xe9404682b107f1 0x1e400c807f0063 0x8c2d0800b001e 0x40200cc5010006)))) (q (q (q (w 0x168403b8675074a 0x17c33a40458046 0x195c33e80450062 0xe28080030032) (w 0x661d2802d07f1 0xa2001c0030415 0x94a014c7bf0756 0x19d405f83f90722)) (q (w 0x104032805d078e 0x186400283110cae 0x19f434186730cf6 0x17e400580590052) (w 0x19e400180350b9a 0x20ec13c8040800b 0x41431a827d00a2 0x92433e86830cf6))) (q (q (w 0x15cc2a2801b0042 0xd42fc85cd007a 0x7432b81b10b8a 0x2bc32b89cb001e) (w 0xc0078133003a 0x179200dc0050016 0xd64187830d049e 0x85c0dc804103da)) (q (w 0x19dc33d80450c62 0x173426d867d0d06 0x39433980350bf2 0xf1c001801b000a) (w 0xc44128401d95ea 0x186415c811d0826 0x19dc339867b002e 0x164c00e867d0d06))))) (q (q (q (q (w 0xc0d885c50046 0x1633c801b000a 0x94a000c0150002 0x19d433c86730196) (w 0xdf416480430722 0x13400440158002 0x7841f38081028a 0x214c1fd88710542)) (q (w 0x16b40a189450186 0xd6c280831f00f6 0x1f9419480628037 0x7646480a114b6) (w 0x9c40bb80071071 0x1e0ec806900d6 0x15cc33a80570cad 0x1c00d803d003a))) (q (q (w 0x54000800b0cf2 0x7601f801e8037 0x19ec4798707013d 0x2a6406e401f8cee) (w 0x3e419340219192 0x3240838657038a 0x74010867300a6 0x15cc02b4045801e)) (q (w 0xdc10a404b807a 0x19d4025865700d6 0x6c33c800b008a 0x2baa00ac0150002) (w 0x19d4009831f016a 0x82c1e3834902c2 0xbc446680e706b6 0x1e23c800b000e)))) (q (q (q (w 0x19d4339801f0cf1 0x1ac0b085ab0cae 0x26c1e383490046 0xbc4466801d01ce) (w 0x1e23c80070016 0x230a000c001002a 0x84416b802f049e 0xfe421b83c703ba)) (q (w 0xe441cd839d0522 0x1a0408b84bf0472 0x17a427c867d0d06 0x4e10580350bf2) (w 0xe4c0bf821b1129 0x72400884050b6a 0x1a0433b84bf036e 0x8c2d0867d0d06))) (q (q (w 0x114420880130cea 0x4627c820b0a02 0x195a009c1a702bd 0x69c463401580e6) (w 0x7e0138656803b 0x195a013c2d10cad 0x268c32b402f934a 0x1160298656806f)) (q (w 0x195a023c0470cad 0xcec134403b8076 0x201400f824a8097 0x3c02780150252) (w 0x7e09d8260802b 0x3fc56f80270289 0x4ec01f80a6804f 0x1404107823d0052)))))) (q (q (q (q (q (w 0x7a43cb40298002 0x12c0a58149031e 0x3d407b8165028a 0x79c11a82470196) (w 0x4cc18c8631003a 0x19dc09180110cea 0x15cc01185ab0d06 0x13e401d8033007a)) (q (w 0xa4000820b0016 0x225410e817e803b 0x168434186770d02 0xa8402881130046) (w 0xfec33a8391038a 0x1842d68143008e 0x13e400e831f0072 0x82c01e85450016))) (q (q (w 0x4ea00ec0290002 0x8f44f58043014e 0xe6000801d04c2 0xee014801d012e) (w 0x1240c188a10301 0xd2a01fc681143a 0xc4c1fd810b040a 0x104065830b062a)) (q (w 0x4cc33e863508d2 0x15cc01f84db00c2 0x17342f485f90b42 0x19d401a8023007a) (w 0x186433d803b0056 0xcc00e80290d06 0x7601c80010016 0xc0a001c0070005)))) (q (q (q (w 0x7840c984310026 0xe6c1ce829100b6 0x8e41e380450192 0x232401080d9022e) (w 0x4ec3398619097e 0x7400786830d02 0x17a41ad848508a2 0x8c2c980350bf2)) (q (w 0x6c105801109f2 0x22008c5010016 0xbd40568145004a 0xe9401880df15c2) (w 0xfe445d81f28013 0x3cc141839503d6 0x32c0e182270096 0x19cc00486750676))) (q (q (w 0x16ac2d0801d0cee 0x4e18c80098046 0x13e4105850100c2 0xe00580110006) (w 0xdc05f81470105 0x72c028812f0262 0x164c00a86190622 0x19dc01e85730046)) (q (w 0x7433980030cf6 0x186409b813a8023 0x8c2c9801103fe 0x7433980030cf6) (w 0x19f427d82610cee 0xb2400f40118016 0x16dc0bf40118022 0x26fc111401b8486))))) (q (q (q (q (w 0x83a00fc67d0c32 0x17342fc82190036 0x19ec33e8469006a 0xc00886830d02) (w 0xc4421a800c8043 0x5430c8017007e 0x8c2d085930bd2 0x19cc208803d0ae6)) (q (w 0xc33d8035003a 0x3600080110d02 0x7241cd839d0af1 0x1bfc0be853d04ae) (w 0x101c2da8565001a 0x19dc10382b9023a 0x11a410c801b0042 0x19ec340867d0ce6))) (q (q (w 0x17e42e6801d0d06 0x10440d885c5006a 0xc000800b0022 0x1fbc464813a801b) (w 0x40088873041e 0x232200ac003001a 0x25c01f8675005a 0xd42f4801d002a)) (q (w 0xf42b980230b42 0x40018011001a 0x19dc0ff802e8003 0x19f433986190012) (w 0x13ec11e801d0cf6 0x2c13080230b26 0xc0008af700de 0x1041cb858c8013)))) (q (q (q (w 0x7442e685f90862 0x411e8031006a 0x186418880030cf6 0x83c00e86730cfa) (w 0x1a0c000800500b2 0x4c002400d8012 0x34004800b0002 0xce412784c68017)) (q (w 0x3941e3863103da 0x102008c4db15ea 0x7c18880270c6a 0x15842f180110c32) (w 0x17e42e2811d080e 0x15401a81b10b9a 0x19dc00580190cea 0x19ec33e8673001a))) (q (w 0x1044001801d0d06 0x160008009000a 0x10ec0d5832d0289 0x240a088cc8013) (w 0x1c23c843f10e6 0x197c0008003000a 0x1e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h55 h59 h61 h76 h80 h93 h95 h96 h97 h112 h114 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3924 u29 29) u76 76) u93 93)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have good : Claims4 f s2261234 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1297 18),Z2488,Z3877⟩,⟨Z344,Z1763,(R Z2804 u114 114),(R (R Z4063 u29 29) u93 93)⟩,⟨Z646,(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3164 125) 127),Z646⟩,⟨Z1052,Z2200,Z3639,Z1052⟩⟩,⟨⟨(R u12 Z158 12),(R Z1364 u59 59),Z2630,Z3912⟩,⟨(R u1 Z417 1),(R u98 Z1827 98),Z2920,Z4123⟩,⟨Z735,(R u112 Z2046 112),(R Z3229 u128 128),Z735⟩,⟨(R u82 Z1119 82),Z2252,Z3722,(R u82 Z1119 82)⟩⟩,⟨⟨Z249,Z1424,Z2681,Z3964⟩,⟨(R u12 Z513 12),Z1881,Z2969,Z4164⟩,⟨(R u82 Z907 82),Z2083,Z3335,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u125 Z2321 125),Z3800,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z317,(R u63 Z1571 63),(R u125 Z2744 125),Z4038⟩,⟨(R Z560 u76 76),(R u98 Z1943 98),(R Z3093 u59 59),(R Z560 u76 76)⟩,⟨(R Z966 u81 81),(R u98 Z2151 98),Z3495,(R Z966 u81 81)⟩,⟨(R u96 Z1226 96),(R u112 Z2369 112),Z3841,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1319 82),Z2525,Z3882⟩,⟨Z352,Z1778,(R Z2881 u55 55),Z4108⟩,⟨(R Z669 u93 93),(R (R Z2010 u111 111) u119 119),(R Z3198 u61 61),(R Z669 u93 93)⟩,⟨(R (R Z1070 u81 81) u93 93),(R Z2218 u111 111),Z3675,(R (R Z1070 u81 81) u93 93)⟩⟩,⟨⟨(R u1 Z205 1),Z1370,(R Z2643 u119 119),Z3916⟩,⟨(R u65 Z443 65),(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),Z4130⟩,⟨Z749,(R u112 Z2054 112),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z749⟩,⟨Z1130,(R u112 Z2261 112),Z3738,Z1130⟩⟩,⟨⟨Z277,(R u96 Z1438 96),(R Z2695 u114 114),Z3971⟩,⟨(R u12 Z521 12),(R Z1900 u97 97),Z2992,(R u12 Z521 12)⟩,⟨Z922,Z2094,Z3392,Z922⟩,⟨Z1189,Z2335,Z3816,Z1189⟩⟩,⟨⟨Z328,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2755,Z4045⟩,⟨(R u12 Z588 12),Z1958,Z3112,(R u12 Z588 12)⟩,⟨(R u18 Z985 18),(R u98 Z2158 98),Z3542,(R u18 Z985 18)⟩,⟨Z1239,(R u63 Z2394 63),Z3858,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1329 82),Z2594,Z3886⟩,⟨Z378,Z1790,Z2898,Z4112⟩,⟨Z694,Z2021,(R u125 Z3209 125),Z694⟩,⟨(R u18 Z1081 18),Z2223,Z3684,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1392 u95 95) u123 123),Z2647,(R (R Z3945 u29 29) u93 93)⟩,⟨(R u65 Z450 65),(R u98 Z1841 98),Z2947,Z4154⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2060,Z3317,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R Z1154 u55 55),(R Z2297 u61 61),Z3763,(R Z1154 u55 55)⟩⟩,⟨⟨Z300,Z1520,Z2700,Z3978⟩,⟨Z550,(R u34 Z1910 34),Z3004,Z550⟩,⟨Z949,(R Z2112 u97 97),Z3445,Z949⟩,⟨Z1212,Z2349,Z3828,Z1212⟩⟩,⟨⟨Z333,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R Z2776 u50 50),Z4049⟩,⟨Z620,(R Z1979 u55 55),(R (R Z3119 u123 123) u128 128),Z620⟩,⟨(R u82 Z1007 82),Z2171,Z3575,(R u82 Z1007 82)⟩,⟨Z1265,(R u63 Z2401 63),Z3862,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1341,(R (R Z2619 u55 55) u59 59),(R (R Z3902 u29 29) u93 93)⟩,⟨(R Z403 u80 80),(R Z1795 u97 97),(R (R Z2909 u119 119) u128 128),Z4119⟩,⟨(R Z720 u80 80),Z2040,Z3220,(R Z720 u80 80)⟩,⟨(R u82 Z1109 82),(R u12 Z2233 12),Z3716,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u12 Z1404 12),(R Z2671 u50 50),Z3958⟩,⟨Z491,Z1866,Z2958,Z4159⟩,⟨(R u12 Z782 12),Z2070,Z3325,(R u12 Z782 12)⟩,⟨Z1161,Z2307,Z3784,Z1161⟩⟩,⟨⟨Z309,(R u96 Z1540 96),(R (R Z2724 u55 55) u61 61),Z4022⟩,⟨Z556,(R u98 Z1932 98),(R Z3017 u114 114),Z556⟩,⟨Z961,(R u34 Z2125 34),Z3464,Z961⟩,⟨(R u96 Z1217 96),(R u112 Z2358 112),Z3833,(R u96 Z1217 96)⟩⟩,⟨⟨Z340,(R u98 Z1739 98),Z2793,(R (R Z4059 u29 29) u93 93)⟩,⟨Z631,Z1985,(R u127 (R u125 Z3152 125) 127),Z631⟩,⟨(R u82 Z1012 82),(R Z2193 u59 59),Z3620,(R u82 Z1012 82)⟩,⟨(R (R Z1287 u81 81) u93 93),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3873,(R (R Z1287 u81 81) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),Z2499,Z3879⟩,⟨Z345,Z1764,(R Z2805 u114 114),(R (R Z4064 u29 29) u93 93)⟩,⟨Z653,(R Z2006 u111 111),(R u125 (R Z3175 u93 93) 125),Z653⟩,⟨Z1053,Z2205,Z3641,Z1053⟩⟩,⟨⟨(R u12 Z159 12),(R Z1366 u59 59),Z2636,Z3913⟩,⟨(R u1 Z423 1),(R u98 Z1828 98),Z2922,Z4127⟩,⟨Z746,(R u112 Z2051 112),(R u63 Z3235 63),Z746⟩,⟨(R u82 Z1120 82),(R u112 Z2254 112),Z3724,(R u82 Z1120 82)⟩⟩,⟨⟨Z261,(R u96 Z1425 96),Z2682,(R (R Z3965 u29 29) u93 93)⟩,⟨(R u12 Z517 12),Z1892,Z2977,Z4165⟩,⟨(R u82 Z910 82),(R Z2086 u33 33),Z3337,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u125 Z2322 125),Z3801,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z318,(R u63 Z1572 63),(R u125 Z2746 125),Z4039⟩,⟨(R Z562 u76 76),(R u98 Z1944 98),(R Z3094 u59 59),(R Z562 u76 76)⟩,⟨(R Z967 u81 81),(R u98 Z2152 98),Z3496,(R Z967 u81 81)⟩,⟨(R u96 Z1228 96),(R u112 Z2370 112),Z3847,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1323 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3883⟩,⟨Z353,Z1780,(R Z2883 u55 55),Z4109⟩,⟨(R Z670 u93 93),Z2011,(R Z3199 u61 61),(R Z670 u93 93)⟩,⟨(R (R Z1071 u81 81) u93 93),(R (R Z2219 u111 111) u123 123),Z3680,(R (R Z1071 u81 81) u93 93)⟩⟩,⟨⟨(R u1 Z212 1),Z1375,(R Z2644 u123 123),Z3917⟩,⟨(R u65 Z446 65),(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61),Z4131⟩,⟨Z750,(R u112 Z2055 112),(R u63 Z3265 63),Z750⟩,⟨Z1140,(R u112 Z2266 112),Z3739,Z1140⟩⟩,⟨⟨Z289,(R Z1444 u76 76),(R Z2696 u114 114),Z3975⟩,⟨(R u12 Z522 12),(R Z1901 u97 97),Z2994,(R u12 Z522 12)⟩,⟨Z934,Z2102,Z3397,Z934⟩,⟨Z1192,Z2337,Z3823,Z1192⟩⟩,⟨⟨Z330,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2757,Z4046⟩,⟨(R u12 Z590 12),Z1965,Z3113,(R u12 Z590 12)⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),Z3543,(R u82 Z997 82)⟩,⟨Z1251,(R u63 Z2396 63),Z3859,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1331 82),Z2597,Z3896⟩,⟨Z389,Z1791,Z2901,Z4113⟩,⟨Z707,Z2027,(R u125 Z3210 125),Z707⟩,⟨(R u18 Z1094 18),Z2226,Z3686,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1393 u95 95) u123 123),Z2652,Z3949⟩,⟨(R u65 Z452 65),Z1852,(R u125 Z2955 125),Z4155⟩,⟨(R (R Z776 u95 95) u111 111),Z2064,Z3318,(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1155 u55 55),(R Z2299 u61 61),Z3771,(R Z1155 u55 55)⟩⟩,⟨⟨Z305,(R (R Z1521 u29 29) u32 32),Z2719,Z3979⟩,⟨Z551,(R u34 Z1917 34),Z3007,Z551⟩,⟨Z950,(R Z2114 u97 97),Z3458,Z950⟩,⟨(R u96 Z1213 96),(R Z2351 u48 48),Z3829,(R u96 Z1213 96)⟩⟩,⟨⟨Z334,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2781,(R (R Z4053 u29 29) u93 93)⟩,⟨Z622,(R Z1982 u55 55),(R (R Z3120 u123 123) u128 128),Z622⟩,⟨(R u82 Z1009 82),Z2175,Z3579,(R u82 Z1009 82)⟩,⟨Z1277,(R u63 Z2402 63),Z3864,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1344,(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨(R Z404 u80 80),(R Z1796 u97 97),(R (R Z2910 u119 119) u128 128),Z4120⟩,⟨(R Z721 u80 80),(R u112 Z2042 112),Z3221,(R Z721 u80 80)⟩,⟨(R u82 Z1113 82),(R u12 Z2239 12),Z3718,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u12 Z1410 12),Z2678,Z3959⟩,⟨(R (R Z507 u66 66) u76 76),Z1867,(R Z2962 u123 123),Z4161⟩,⟨(R u12 Z788 12),Z2076,Z3327,(R u12 Z788 12)⟩,⟨(R Z1176 u95 95),(R u125 Z2308 125),Z3786,(R Z1176 u95 95)⟩⟩,⟨⟨Z310,(R u96 Z1541 96),(R u125 Z2735 125),Z4023⟩,⟨Z557,(R u98 Z1936 98),Z3071,Z557⟩,⟨Z962,(R u34 Z2131 34),Z3465,Z962⟩,⟨(R u96 Z1222 96),(R u112 Z2359 112),Z3835,(R u96 Z1222 96)⟩⟩,⟨⟨Z341,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2795,(R (R Z4060 u29 29) u93 93)⟩,⟨Z633,Z1988,(R u127 (R u125 Z3153 125) 127),Z633⟩,⟨Z1023,(R Z2195 u59 59),Z3632,Z1023⟩,⟨Z1288,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3874,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1306 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3880⟩,⟨Z346,(R Z1770 u33 33),Z2859,Z4103⟩,⟨Z657,(R (R Z2008 u111 111) u119 119),Z3177,Z657⟩,⟨Z1059,Z2211,Z3644,Z1059⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z1367 u59 59),(R (R Z2641 u119 119) u123 123),Z3914⟩,⟨(R u65 Z434 65),(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61),Z4128⟩,⟨Z747,(R u112 Z2052 112),(R u63 Z3236 63),Z747⟩,⟨(R u82 Z1121 82),(R u112 Z2255 112),Z3733,(R u82 Z1121 82)⟩⟩,⟨⟨Z263,(R u96 Z1427 96),Z2690,Z3969⟩,⟨(R u12 Z518 12),Z1893,Z2978,Z4166⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2091,Z3339,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,(R Z2324 u111 111),Z3803,Z1182⟩⟩,⟨⟨Z319,(R u63 Z1573 63),(R Z2749 u119 119),Z4040⟩,⟨(R u12 Z573 12),(R u98 Z1948 98),(R Z3096 u59 59),(R u12 Z573 12)⟩,⟨(R u18 Z971 18),(R u98 Z2154 98),Z3517,(R u18 Z971 18)⟩,⟨Z1231,(R u112 Z2371 112),Z3848,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1325 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3884⟩,⟨Z374,Z1781,(R Z2884 u55 55),Z4110⟩,⟨Z671,Z2014,(R Z3200 u61 61),Z671⟩,⟨(R (R Z1074 u81 81) u93 93),(R (R Z2221 u111 111) u123 123),Z3682,(R (R Z1074 u81 81) u93 93)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1389 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3940⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),(R u125 Z2944 125),Z4132⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2056,(R u63 Z3266 63),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1146,(R Z2273 u76 76),Z3745,Z1146⟩⟩,⟨⟨(R Z296 u66 66),Z1500,(R Z2697 u114 114),Z3976⟩,⟨Z525,(R Z1903 u97 97),Z2995,Z525⟩,⟨Z935,Z2103,Z3399,Z935⟩,⟨Z1198,Z2339,Z3826,Z1198⟩⟩,⟨⟨Z331,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2767,Z4047⟩,⟨Z618,Z1969,Z3117,Z618⟩,⟨(R u82 Z998 82),(R u98 Z2161 98),Z3560,(R u82 Z998 82)⟩,⟨(R (R Z1256 u17 17) u29 29),(R u63 Z2398 63),Z3860,(R (R Z1256 u17 17) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1332 82),(R (R Z2615 u55 55) u59 59),Z3897⟩,⟨(R Z400 u80 80),Z1792,(R (R Z2906 u119 119) u128 128),Z4114⟩,⟨(R Z718 u80 80),Z2030,(R u125 Z3211 125),(R Z718 u80 80)⟩,⟨(R u82 Z1103 82),(R u12 Z2227 12),Z3688,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1394,Z2664,Z3950⟩,⟨(R u12 Z460 12),Z1854,(R u125 Z2956 125),Z4157⟩,⟨(R u12 Z778 12),Z2065,Z3319,(R u12 Z778 12)⟩,⟨Z1156,(R Z2300 u61 61),Z3773,Z1156⟩⟩,⟨⟨Z307,(R u96 Z1538 96),(R (R Z2721 u55 55) u61 61),Z3980⟩,⟨Z554,(R u34 Z1922 34),(R Z3015 u114 114),Z554⟩,⟨Z952,(R Z2115 u97 97),Z3462,Z952⟩,⟨Z1215,(R u112 Z2356 112),Z3830,Z1215⟩⟩,⟨⟨Z335,(R u98 Z1735 98),Z2782,(R (R Z4054 u29 29) u93 93)⟩,⟨Z625,(R Z1983 u55 55),(R (R Z3122 u123 123) u128 128),Z625⟩,⟨(R u82 Z1010 82),Z2181,Z3604,(R u82 Z1010 82)⟩,⟨(R (R Z1282 u81 81) u93 93),(R u112 Z2472 112),Z3866,(R (R Z1282 u81 81) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1349,Z2623,Z3907⟩,⟨(R Z405 u80 80),Z1799,(R Z2911 u128 128),Z4121⟩,⟨(R Z723 u80 80),Z2043,Z3222,(R Z723 u80 80)⟩,⟨(R u82 Z1114 82),(R u12 Z2243 12),Z3719,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u12 Z1414 12),Z2679,Z3960⟩,⟨(R (R Z509 u66 66) u76 76),Z1868,Z2965,Z4162⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2077,Z3328,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2309,Z3787,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z314,(R u96 Z1542 96),Z2736,Z4024⟩,⟨Z558,(R u98 Z1937 98),Z3086,Z558⟩,⟨Z963,(R u98 Z2145 98),Z3467,Z963⟩,⟨(R u96 Z1223 96),(R u112 Z2367 112),Z3837,(R u96 Z1223 96)⟩⟩,⟨⟨Z342,Z1746,(R Z2801 u114 114),(R (R Z4061 u29 29) u93 93)⟩,⟨(R Z643 u29 29),Z1991,(R u127 (R u125 Z3161 125) 127),(R Z643 u29 29)⟩,⟨Z1027,(R Z2196 u59 59),Z3633,Z1027⟩,⟨(R u18 Z1290 18),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3875,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1316 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3881⟩,⟨Z349,Z1777,(R Z2880 u55 55),Z4104⟩,⟨Z659,(R (R Z2009 u111 111) u119 119),Z3195,Z659⟩,⟨Z1065,(R (R Z2217 u111 111) u123 123),Z3649,Z1065⟩⟩,⟨⟨Z194,Z1369,(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨(R u65 Z437 65),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),Z4129⟩,⟨Z748,Z2053,(R u63 Z3246 63),Z748⟩,⟨Z1129,Z2257,Z3735,Z1129⟩⟩,⟨⟨Z276,(R u96 Z1433 96),Z2691,Z3970⟩,⟨(R u12 Z519 12),Z1894,(R Z2989 u50 50),Z4167⟩,⟨Z917,Z2093,Z3341,Z917⟩,⟨Z1185,Z2329,Z3806,Z1185⟩⟩,⟨⟨Z320,(R u96 Z1643 96),Z2753,Z4044⟩,⟨(R u12 Z574 12),(R u98 Z1949 98),Z3111,(R u12 Z574 12)⟩,⟨(R u18 Z972 18),(R u98 Z2157 98),Z3540,(R u18 Z972 18)⟩,⟨Z1235,Z2380,Z3854,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1328 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3885⟩,⟨Z377,Z1789,Z2897,Z4111⟩,⟨Z681,Z2017,(R Z3201 u61 61),Z681⟩,⟨Z1076,(R (R Z2222 u111 111) u123 123),Z3683,Z1076⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1390 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3944⟩,⟨(R u65 Z449 65),(R u98 Z1840 98),(R u125 Z2945 125),Z4153⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u112 Z2057 112),(R u63 Z3269 63),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R Z1153 u55 55),Z2276,Z3756,(R Z1153 u55 55)⟩⟩,⟨⟨(R Z298 u66 66),Z1519,(R Z2699 u114 114),Z3977⟩,⟨Z531,Z1905,Z3003,Z531⟩,⟨Z948,Z2106,Z3439,Z948⟩,⟨(R u96 Z1210 96),Z2348,Z3827,(R u96 Z1210 96)⟩⟩,⟨⟨Z332,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2768,Z4048⟩,⟨Z619,Z1971,(R (R Z3118 u123 123) u128 128),Z619⟩,⟨(R u82 Z1000 82),Z2170,Z3572,(R u82 Z1000 82)⟩,⟨(R (R Z1260 u17 17) u29 29),(R u63 Z2399 63),Z3861,(R (R Z1260 u17 17) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1337,(R (R Z2616 u55 55) u59 59),Z3901⟩,⟨(R Z401 u80 80),(R Z1794 u97 97),(R (R Z2907 u119 119) u128 128),Z4118⟩,⟨(R Z719 u80 80),(R u112 Z2039 112),(R u125 Z3212 125),(R Z719 u80 80)⟩,⟨(R u82 Z1107 82),Z2231,Z3706,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u12 Z1402 12),Z2665,Z3957⟩,⟨(R u12 Z472 12),Z1860,(R u125 Z2957 125),Z4158⟩,⟨Z779,Z2067,Z3321,Z779⟩,⟨Z1158,(R Z2302 u61 61),Z3774,Z1158⟩⟩,⟨⟨Z308,(R u96 Z1539 96),(R (R Z2722 u55 55) u61 61),(R (R Z4018 u29 29) u93 93)⟩,⟨Z555,Z1929,(R Z3016 u114 114),Z555⟩,⟨Z960,Z2117,Z3463,Z960⟩,⟨(R u96 Z1216 96),(R u112 Z2357 112),Z3832,(R u96 Z1216 96)⟩⟩,⟨⟨Z336,(R u98 Z1736 98),Z2783,(R (R Z4055 u29 29) u93 93)⟩,⟨Z627,(R Z1984 u55 55),(R u127 (R u125 Z3151 125) 127),Z627⟩,⟨(R u82 Z1011 82),(R Z2191 u59 59),Z3613,(R u82 Z1011 82)⟩,⟨(R (R Z1286 u81 81) u93 93),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3868,(R (R Z1286 u81 81) u93 93)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z1352,Z2624,Z3908⟩,⟨Z406,(R u98 Z1826 98),Z2912,Z4122⟩,⟨Z724,(R u112 Z2045 112),Z3223,Z724⟩,⟨(R u82 Z1115 82),(R u112 Z2250 112),Z3721,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1421 96),Z2680,Z3963⟩,⟨Z512,Z1880,Z2966,Z4163⟩,⟨(R u82 Z906 82),Z2080,Z3333,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u125 Z2310 125),Z3789,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z315,(R Z1551 u93 93),(R u125 Z2743 125),(R (R Z4034 u29 29) u93 93)⟩,⟨(R Z559 u76 76),(R u98 Z1942 98),(R Z3092 u59 59),(R Z559 u76 76)⟩,⟨(R Z964 u81 81),(R u98 Z2148 98),Z3488,(R Z964 u81 81)⟩,⟨(R u96 Z1225 96),(R u112 Z2368 112),Z3839,(R u96 Z1225 96)⟩⟩,⟨⟨Z343,Z1751,(R Z2802 u114 114),(R (R Z4062 u29 29) u93 93)⟩,⟨Z645,Z1997,(R u127 (R u125 Z3162 125) 127),Z645⟩,⟨(R (R Z1044 u17 17) u29 29),Z2198,Z3635,(R (R Z1044 u17 17) u29 29)⟩,⟨(R u18 Z1293 18),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3876,(R u18 Z1293 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
