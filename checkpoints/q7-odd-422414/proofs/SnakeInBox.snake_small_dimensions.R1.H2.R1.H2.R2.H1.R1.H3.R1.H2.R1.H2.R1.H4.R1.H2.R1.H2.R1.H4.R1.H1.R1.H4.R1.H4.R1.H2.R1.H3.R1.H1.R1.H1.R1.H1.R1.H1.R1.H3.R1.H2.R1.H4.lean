import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1865022 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 614467) (lf 3490145) (lf 9518817198302440800262)) (node (lf 14161240211) (lf 8929206032956583854226) (lf 10940039198) (lf 14161240211)) (node (lf 18143888220177) (lf 15504007367) (lf 15369453626) (lf 18143888220177)) (node (lf 8855234388183685070992) (lf 139104933028083) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 13355835527) (lf 15503843527) (lf 3506545) (lf 13355835527)) (node (lf 12282159251) (lf 2040033) (lf 11678277678) (lf 12282159251)) (node (lf 1026919682631073954) (lf 1630362445917470794) (lf 16913031292) (lf 1026919682631073954)) (node (lf 16443154611) (lf 208915598835804) (lf 16443154611) (lf 16443154611))) (node (node (lf 15944059559947) (lf 1679437) (lf 3473789) (lf 15944059559947)) (node (lf 87421711769747) (lf 120410617757850) (lf 102266258800686) (lf 87421711769747)) (node (lf 12416589993) (lf 1925351) (lf 12416589993) (lf 12416589993)) (node (lf 12416639145) (lf 3408153) (lf 12416639145) (lf 12416639145))) (node (node (lf 113810124955783) (lf 62127843434513) (lf 95667712540696) (lf 113810124955783)) (node (lf 8043618171440365453450) (lf 1585320401323032608) (lf 13087719478) (lf 8043618171440365453450)) (node (lf 97318524510375) (lf 134706483716307) (lf 97318524510375) (lf 97318524510375)) (node (lf 1532061) (lf 3342661) (lf 1532061) (lf 1532061)))) (node (node (node (lf 1597575) (lf 1859779) (lf 3359079) (lf 1597575)) (node (lf 10182981059645284720658) (lf 16443416787) (lf 13087522846) (lf 10182981059645284720658)) (node (lf 811043) (lf 1044962122311188646) (lf 133053390143546) (lf 811043)) (node (lf 133602945179827) (lf 9298262528114529304756) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 13745036271623) (lf 7047028807) (lf 3408249) (lf 13745036271623)) (node (lf 12282159239) (lf 2039961) (lf 1597603) (lf 12282159239)) (node (lf 127005875314855) (lf 1941613) (lf 138553095848026) (lf 127005875314855)) (node (lf 2007221) (lf 3162371) (lf 2007221) (lf 2007221))) (node (node (lf 43431850270731) (lf 15906513101) (lf 83572547584016) (lf 43431850270731)) (node (lf 102814874558611) (lf 68725718605853) (lf 119858445107246) (lf 102814874558611)) (node (lf 96218878664843) (lf 1892527) (lf 96218878664843) (lf 96218878664843)) (node (lf 16711622837) (lf 3522845) (lf 16711622837) (lf 16711622837))) (node (node (lf 82209907429036952849072140) (lf 132506252353741) (lf 123155503644696) (lf 82209907429036952849072140)) (node (lf 990878240020267148) (lf 106994141370980030466244642) (lf 12214640694) (lf 990878240020267148)) (node (lf 11879702671) (lf 134156727894226) (lf 11879702671) (lf 11879702671)) (node (lf 1417373) (lf 3490127) (lf 1417373) (lf 1417373)))) (node (node (node (lf 1335443) (lf 1745097) (lf 3457387) (lf 1335443)) (node (lf 87421443301523) (lf 16443482325) (lf 15369224222) (lf 87421443301523)) (node (lf 1859747) (lf 66528037642313) (lf 14631329882) (lf 1859747)) (node (lf 133602945163411) (lf 1693419988130267192) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 1138699) (lf 1663051) (lf 3506553) (lf 1138699)) (node (lf 10330428900450345598984) (lf 1117015867118911640) (lf 1876131) (lf 10330428900450345598984)) (node (lf 8486285992611741450374) (lf 68727060930605) (lf 15705350250) (lf 8486285992611741450374)) (node (lf 101167352135830) (lf 3449251) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 96216999387275) (lf 44535523139655) (lf 100065222246416) (lf 96216999387275)) (node (lf 120409073885339) (lf 139103322218709) (lf 126455514972206) (lf 120409073885339)) (node (lf 6862972516324592599178) (lf 62129722499121) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531963) (lf 3309861) (lf 1531963) (lf 1531963))) (node (node (lf 936845489248239752) (lf 8855378520966094717072) (lf 95667980976156) (lf 936845489248239752)) (node (lf 10671571086) (lf 827491) (lf 131953610063926) (lf 10671571086)) (node (lf 11879702701) (lf 133605831098546) (lf 11879702701) (lf 11879702701)) (node (lf 483383) (lf 3473755) (lf 483383) (lf 483383)))) (node (node (node (lf 9597689991) (lf 1026937276964864194) (lf 3408241) (lf 9597689991)) (node (lf 10671562903) (lf 1843413) (lf 133051511095326) (lf 10671562903)) (node (lf 1876137) (lf 136904835915945) (lf 15705071722) (lf 1876137)) (node (lf 8929061900174174208146) (lf 136905574121656) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 11476787339) (lf 99740291233316286277107722) (lf 3375485) (lf 11476787339)) (node (lf 50029859676187) (lf 1558296054712582170) (lf 16241680498) (lf 50029859676187)) (node (lf 7046766601) (lf 1974507) (lf 16913309820) (lf 7046766601)) (node (lf 66524279136281) (lf 3457297) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 113810124972175) (lf 936862535504150670) (lf 123154966773776) (lf 113810124972175)) (node (lf 120407194820747) (lf 193520556802128) (lf 136351119769646) (lf 120407194820747)) (node (lf 1417387) (lf 1657386792259289136) (lf 1417387) (lf 1417387)) (node (lf 102816351084699) (lf 3547567) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10403111059) (lf 14698586323) (lf 119857237147676) (lf 10403111059)) (node (lf 53328528793629) (lf 2007269) (lf 13087752250) (lf 53328528793629)) (node (lf 11879686289) (lf 68727329415221) (lf 11879686289) (lf 11879686289)) (node (lf 450591) (lf 3375457) (lf 450591) (lf 450591))))) (node (node (node (node (lf 1138823) (lf 811075) (lf 3514795) (lf 1138823)) (node (lf 14161436819) (lf 7852433491) (lf 95668115193886) (lf 14161436819)) (node (lf 53328528777241) (lf 15504007335) (lf 126456320278586) (lf 53328528777241)) (node (lf 1466419) (lf 136905641320629) (lf 1466419) (lf 1466419))) (node (node (lf 11208417415) (lf 13893165191) (lf 3539313) (lf 11208417415)) (node (lf 100615985488007) (lf 1843353) (lf 12214255651) (lf 100615985488007)) (node (lf 1368103) (lf 15906726115) (lf 15369617486) (lf 1368103)) (node (lf 1515701) (lf 208915598770268) (lf 1515701) (lf 1515701))) (node (node (lf 24740957921293) (lf 14027432139) (lf 3506557) (lf 24740957921293)) (node (lf 87421711769739) (lf 1810525) (lf 11677491246) (lf 87421711769739)) (node (lf 11879653513) (lf 1925327) (lf 11879653513) (lf 11879653513)) (node (lf 12416639129) (lf 3473689) (lf 12416639129) (lf 12416639129))) (node (node (lf 113811198828687) (lf 62128917192721) (lf 100065759117336) (lf 113811198828687)) (node (lf 10477894764999764770828) (lf 15101296848) (lf 113261912113206) (lf 10477894764999764770828)) (node (lf 97318524510351) (lf 134706483716275) (lf 97318524510351) (lf 97318524510351)) (node (lf 2072763) (lf 3162443) (lf 2072763) (lf 2072763)))) (node (node (node (lf 1204363) (lf 11953940565911115726914) (lf 3408231) (lf 1204363)) (node (lf 954862087250813074) (lf 1810645) (lf 113260301500446) (lf 954862087250813074)) (node (lf 1368227) (lf 1908841) (lf 136351925076026) (lf 1368227)) (node (lf 133603213615283) (lf 9298276040562678857908) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 22541666230281) (lf 1646791) (lf 3424633) (lf 22541666230281)) (node (lf 1253401) (lf 16711950549) (lf 13825761358) (lf 1253401)) (node (lf 100617059360903) (lf 68727060930667) (lf 15369764960) (lf 100617059360903)) (node (lf 1499191) (lf 3187075) (lf 1499191) (lf 1499191))) (node (node (lf 43431850270727) (lf 14027432077) (lf 86871082516496) (lf 43431850270727)) (node (lf 120407060603027) (lf 68725987057693) (lf 123156980039726) (lf 120407060603027)) (node (lf 129205167038635) (lf 1695919) (lf 129205167038635) (lf 129205167038635)) (node (lf 12416524441) (lf 3178789) (lf 12416524441) (lf 12416524441))) (node (node (lf 82209907429036952849072136) (lf 123709085556881) (lf 15369175064) (lf 82209907429036952849072136)) (node (lf 1302559) (lf 8634112179769926238370) (lf 15369420854) (lf 1302559)) (node (lf 11745452175) (lf 134156727894194) (lf 11745452175) (lf 11745452175)) (node (lf 2072749) (lf 3359067) (lf 2072749) (lf 2072749)))) (node (node (node (lf 1597587) (lf 1876169) (lf 3539307) (lf 1597587)) (node (lf 100615582834835) (lf 1728663) (lf 126454441230366) (lf 100615582834835)) (node (lf 10773348927599370633250) (lf 66528037642281) (lf 15033983072) (lf 10773348927599370633250)) (node (lf 133603213598867) (lf 206716307144760) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 5033271307) (lf 50033081294923) (lf 3539321) (lf 5033271307)) (node (lf 12416393367) (lf 1794139) (lf 15436374118) (lf 12416393367)) (node (lf 8486322021408760414342) (lf 132507057873101) (lf 16108003440) (lf 8486322021408760414342)) (node (lf 101167352037526) (lf 3482023) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 87420906365063) (lf 1504246261309063238) (lf 102264245534736) (lf 87420906365063)) (node (lf 102815008776339) (lf 139103322218701) (lf 128654538260526) (lf 102815008776339)) (node (lf 8633859947400709554314) (lf 1657386792527921232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12550824107) (lf 3326245) (lf 12550824107) (lf 12550824107))) (node (node (lf 1204243) (lf 1728595) (lf 100066027552796) (lf 1204243)) (node (lf 10671538318) (lf 893029) (lf 133053121708086) (lf 10671538318)) (node (lf 11879702697) (lf 2007157) (lf 11879702697) (lf 11879702697)) (node (lf 483375) (lf 3490139) (lf 483375) (lf 483375)))) (node (node (node (lf 11208302727) (lf 1630279) (lf 3441009) (lf 11208302727)) (node (lf 12282175639) (lf 2040021) (lf 136350046027806) (lf 12282175639)) (node (lf 1482925) (lf 136905372803241) (lf 16107724912) (lf 1482925)) (node (lf 1482805) (lf 2072701) (lf 1482805) (lf 1482805))) (node (node (lf 13624270987) (lf 129207314784459) (lf 3391869) (lf 13624270987)) (node (lf 50029725442067) (lf 120960977617098) (lf 16644333688) (lf 50029725442067)) (node (lf 11879653543) (lf 1974503) (lf 11879653543) (lf 11879653543)) (node (lf 66524279021593) (lf 3490065) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 96217938911371) (lf 1712209) (lf 131951059927056) (lf 96217938911371)) (node (lf 120409073901723) (lf 193520556802080) (lf 138550143057966) (lf 120409073901723)) (node (lf 1450157) (lf 1990771) (lf 1450157) (lf 1450157)) (node (lf 102816283967642) (lf 3178821) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12013723795) (lf 16309199059) (lf 123155772080156) (lf 12013723795)) (node (lf 18144022437905) (lf 1612345848116297798) (lf 113262180548666) (lf 18144022437905)) (node (lf 16174686381) (lf 68727597867093) (lf 16174686381) (lf 16174686381)) (node (lf 385055) (lf 3408225) (lf 385055) (lf 385055))))) (node (node (node (node (lf 1204359) (lf 1630403) (lf 3539297) (lf 1204359)) (node (lf 15944596496403) (lf 7852433429) (lf 100066161770526) (lf 15944596496403)) (node (lf 53328528777233) (lf 127008828350631) (lf 128655343566906) (lf 53328528777233)) (node (lf 102816619602099) (lf 139104664576213) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 13355901063) (lf 15503777927) (lf 3359091) (lf 13355901063)) (node (lf 10671546503) (lf 2040009) (lf 12215148598) (lf 10671546503)) (node (lf 100617059377319) (lf 15772442827) (lf 131955220676686) (lf 100617059377319)) (node (lf 16443187381) (lf 16980549853) (lf 16443187381) (lf 16443187381))) (node (node (lf 42333143965709) (lf 14832738507) (lf 3539325) (lf 42333143965709)) (node (lf 102815008792731) (lf 68725987057755) (lf 13087653934) (lf 102815008792731)) (node (lf 15637815465) (lf 1925295) (lf 15637815465) (lf 15637815465)) (node (lf 16711622839) (lf 3522841) (lf 16711622839) (lf 16711622839))) (node (node (lf 7600842263877932630150) (lf 123709085573325) (lf 102264782405656) (lf 7600842263877932630150)) (node (lf 10478164982626875818004) (lf 1859683) (lf 119858981978166) (lf 10478164982626875818004)) (node (lf 97318524477583) (lf 134706483585203) (lf 97318524477583) (lf 97318524477583)) (node (lf 1482909) (lf 3359055) (lf 1482909) (lf 1482909)))) (node (node (node (lf 1335435) (lf 1679555) (lf 3506535) (lf 1335435)) (node (lf 954862087519248530) (lf 2007253) (lf 119857371365406) (lf 954862087519248530)) (node (lf 1400995) (lf 66528037642343) (lf 138550948364346) (lf 1400995)) (node (lf 102816619585683) (lf 2039929) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 40133852274697) (lf 1712329) (lf 3449251) (lf 40133852274697)) (node (lf 10330320810210796666888) (lf 16711950537) (lf 14631067738) (lf 10330320810210796666888)) (node (lf 127005875364007) (lf 68726792478797) (lf 138553498501216) (lf 127005875364007)) (node (lf 3825655847) (lf 3326211) (lf 3825655847) (lf 3825655847))) (node (node (lf 43432789811215) (lf 15906611405) (lf 10939924496) (lf 43432789811215)) (node (lf 102814874558603) (lf 68725718556701) (lf 11677769774) (lf 102814874558603)) (node (lf 102816082649227) (lf 1080992568866095278) (lf 102816082649227) (lf 102816082649227)) (node (lf 16711622825) (lf 3195173) (lf 16711622825) (lf 16711622825))) (node (node (lf 82209907429036952849055752) (lf 132506252353737) (lf 86871887822876) (lf 82209907429036952849055752)) (node (lf 87421510402190) (lf 8929260084949279064226) (lf 126456051843126) (lf 87421510402190)) (node (lf 792729753094504590) (lf 134156727763122) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 2072733) (lf 3391835) (lf 2072733) (lf 2072733)))) (node (node (node (lf 873787397950750854) (lf 1745101) (lf 3285391) (lf 873787397950750854)) (node (lf 87421443301511) (lf 1630359) (lf 128653464518686) (lf 87421443301511)) (node (lf 1417385) (lf 62129453998121) (lf 1876163) (lf 1417385)) (node (lf 6863008549520194945170) (lf 206716307046456) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 5033287691) (lf 58829979639883) (lf 3187075) (lf 5033287691)) (node (lf 828746454143238280) (lf 1558296054712647754) (lf 15704809578) (lf 828746454143238280)) (node (lf 1384489) (lf 139104127639757) (lf 16242221170) (lf 1384489)) (node (lf 100617260679318) (lf 3383707) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 96216999387271) (lf 1504246261309063182) (lf 13087408144) (lf 96216999387271)) (node (lf 120407194820755) (lf 123709890863261) (lf 131953073193006) (lf 120407194820755)) (node (lf 8633913990596238000266) (lf 1657386792527921200) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12550824091) (lf 3211577) (lf 12550824091) (lf 12550824091))) (node (node (lf 5570207763) (lf 63228026200147) (lf 102265050841116) (lf 5570207763)) (node (lf 87421510402190) (lf 1876195) (lf 136351656640566) (lf 87421510402190)) (node (lf 11879702673) (lf 68727597867123) (lf 11879702673) (lf 11879702673)) (node (lf 483359) (lf 3539291) (lf 483359) (lf 483359)))) (node (node (node (lf 10134610055) (lf 56630151028807) (lf 3457393) (lf 10134610055)) (node (lf 100615985488019) (lf 1745049) (lf 138549069316126) (lf 100615985488019)) (node (lf 1876141) (lf 8855486620552901755048) (lf 16241942642) (lf 1876141)) (node (lf 12416622771) (lf 1711436585663037532) (lf 12416622771) (lf 12416622771))) (node (node (lf 11476885643) (lf 129206375243915) (lf 3416479) (lf 11476885643)) (node (lf 50029725442059) (lf 120960977617050) (lf 16912769148) (lf 50029725442059)) (node (lf 12416524455) (lf 1974479) (lf 12416524455) (lf 12416524455)) (node (lf 11511308765289750364200) (lf 3522833) (lf 11511308765289750364200) (lf 11511308765289750364200))) (node (node (lf 113810124955787) (lf 62128917192783) (lf 86871619387416) (lf 113810124955787)) (node (lf 120409073868939) (lf 1585320401323032608) (lf 102266795671606) (lf 120409073868939)) (node (lf 1417357) (lf 1666395641519816754) (lf 1417357) (lf 1417357)) (node (lf 1532085) (lf 3260741) (lf 1532085) (lf 1532085))) (node (node (lf 14161207443) (lf 16309248211) (lf 15369207836) (lf 14161207443)) (node (lf 53328528793625) (lf 1612345848116297766) (lf 119859250413626) (lf 53328528793625)) (node (lf 11879653521) (lf 68727597867061) (lf 11879653521) (lf 11879653521)) (node (lf 1515697) (lf 3440993) (lf 1515697) (lf 1515697))))) (node (node (node (node (lf 1335431) (lf 1728707) (lf 3342691) (lf 1335431)) (node (lf 46731190542357) (lf 1745107) (lf 102265185058846) (lf 46731190542357)) (node (lf 53328528744465) (lf 15503777959) (lf 131953878499386) (lf 53328528744465)) (node (lf 100617462112403) (lf 9150688575524852891828) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 13356032135) (lf 8486430125394151096454) (lf 3375481) (lf 13356032135)) (node (lf 12282224791) (lf 1646745) (lf 12483584058) (lf 12282224791)) (node (lf 100616656707719) (lf 1062978719843958954) (lf 123159932829786) (lf 100616656707719)) (node (lf 1482901) (lf 139104597410012) (lf 1482901) (lf 1482901))) (node (node (lf 1171471) (lf 15906480331) (lf 3383707) (lf 1171471)) (node (lf 120407194837147) (lf 53332555816989) (lf 113261375242286) (lf 120407194837147)) (node (lf 15637881001) (lf 1892559) (lf 15637881001) (lf 15637881001)) (node (lf 12416622745) (lf 3391773) (lf 12416622745) (lf 12416622745))) (node (node (lf 9346855575561) (lf 123709085573265) (lf 13087473688) (lf 9346855575561)) (node (lf 10478164982626875817996) (lf 63229100089443) (lf 123157516910646) (lf 10478164982626875817996)) (node (lf 11879702695) (lf 133605898215603) (lf 11879702695) (lf 11879702695)) (node (lf 2072757) (lf 3408207) (lf 2072757) (lf 2072757)))) (node (node (node (lf 1597579) (lf 1745091) (lf 3359083) (lf 1597579)) (node (lf 1237015) (lf 1745045) (lf 123155906297886) (lf 1237015)) (node (lf 1466531) (lf 62129454243913) (lf 13826023502) (lf 1466531)) (node (lf 133603213631667) (lf 206716307144808) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 900812294652502150) (lf 1908937) (lf 3473785) (lf 900812294652502150)) (node (lf 10330428900450345598996) (lf 16711950489) (lf 15033720928) (lf 10330428900450345598996)) (node (lf 127005875298439) (lf 68727060930637) (lf 15436914790) (lf 127005875298439)) (node (lf 101167352135846) (lf 3350935) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 87420906365067) (lf 1695823) (lf 95667175669776) (lf 87420906365067)) (node (lf 120407060603019) (lf 123709890977997) (lf 15369355310) (lf 120407060603019)) (node (lf 129205167022219) (lf 1974385) (lf 129205167022219) (lf 129205167022219)) (node (lf 9150418326558640242840) (lf 3260709) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 936845489248256140) (lf 123709085524113) (lf 10940022812) (lf 936845489248256140)) (node (lf 10671571094) (lf 8929278099347788546210) (lf 128655075131446) (lf 10671571094)) (node (lf 1450033) (lf 1099011914909499570) (lf 1450033) (lf 1450033)) (node (lf 1135009372759752860) (lf 3440987) (lf 1135009372759752860) (lf 1135009372759752860)))) (node (node (node (lf 1105927) (lf 1876181) (lf 3375473) (lf 1105927)) (node (lf 100615985504407) (lf 14094483606) (lf 131951999451166) (lf 100615985504407)) (node (lf 1482921) (lf 136905372803303) (lf 15436636262) (lf 1482921)) (node (lf 8929043885775664726162) (lf 16712016057) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 10403045515) (lf 50033081278475) (lf 3219847) (lf 10403045515)) (node (lf 1269787) (lf 1558296054712647706) (lf 16107462768) (lf 1269787)) (node (lf 3825606697) (lf 130307900154029) (lf 16644874360) (lf 3825606697)) (node (lf 1515577) (lf 3375377) (lf 1515577) (lf 1515577))) (node (node (lf 96217938927759) (lf 1504246261309030414) (lf 113259361976336) (lf 96217938927759)) (node (lf 102815008776331) (lf 1843297) (lf 133052584837166) (lf 102815008776331)) (node (lf 7315234829) (lf 1657386792527724592) (lf 7315234829) (lf 7315234829)) (node (lf 12550758555) (lf 3350935) (lf 12550758555) (lf 12550758555))) (node (node (lf 10134659219) (lf 63228026183699) (lf 13087506460) (lf 10134659219)) (node (lf 18144022470681) (lf 1908965) (lf 138550679928886) (lf 18144022470681)) (node (lf 16174686383) (lf 68727329415253) (lf 16174686383) (lf 16174686383)) (node (lf 450607) (lf 3318163) (lf 450607) (lf 450607)))) (node (node (node (lf 11208351879) (lf 56630151012359) (lf 3482023) (lf 11208351879)) (node (lf 10671546515) (lf 1843401) (lf 11677319203) (lf 10671546515)) (node (lf 1876149) (lf 9150666052578913616040) (lf 16644595832) (lf 1876149)) (node (lf 1482931) (lf 208915598835820) (lf 1482931) (lf 1482931))) (node (node (lf 13624369291) (lf 8634004080183119200394) (lf 3441021) (lf 13624369291)) (node (lf 50031738724379) (lf 120960977551514) (lf 100067235512366) (lf 50031738724379)) (node (lf 15637749927) (lf 1974447) (lf 15637749927) (lf 15637749927)) (node (lf 12416639157) (lf 3277077) (lf 12416639157) (lf 12416639157))) (node (node (lf 96217938911367) (lf 53331750412305) (lf 10939990040) (lf 96217938911367)) (node (lf 8043492070650799079562) (lf 193520556703776) (lf 12214362166) (lf 8043492070650799079562)) (node (lf 1433647) (lf 1666395641519685682) (lf 1433647) (lf 1433647)) (node (lf 1532077) (lf 3293509) (lf 1532077) (lf 1532077))) (node (node (lf 12013756563) (lf 16309182611) (lf 138548935098396) (lf 12013756563)) (node (lf 53328528793617) (lf 128108608413863) (lf 123157785346106) (lf 53328528793617)) (node (lf 16174686377) (lf 68727329169461) (lf 16174686377) (lf 16174686377)) (node (lf 1507504) (lf 3473761) (lf 1507504) (lf 1507504))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86229dc25d04a5 0x111c204453d845a 0x14fe216842a8813 0xff2153c2a70431) (w 0xb7c216c42b085a 0x150e186838e8a83 0xf422a2c409084d 0x82c08983df07ee)) (q (w 0x152613e82ba8a8f 0x105a29ec2430a79 0x1fc1b8454b888e 0xeee20183ba8a9b) (w 0x153e131810705bd 0x64e08781930029 0xe2a2a8c0a701e9 0xa1c29e41a5834a))) (q (q (w 0x154e15f82bd05c6 0xfea2aac1c70241 0x3ba2abc43b087a 0x18c27140998132) (w 0x16c00a4559897e 0x12fc27084a50ab7 0x14842ad84da8abb 0xed421c455b897a)) (q (w 0x158620184008abf 0xfa22b1c17f03fd 0x7c424343e98806 0x32c06780148acb) (w 0x159e22383ea8197 0x32c27e456987f2 0x52065c4f9094e 0x334256c511095a)))) (q (q (q (w 0x32606580d10192 0x52065c5670871 0x52066c4bd0a42 0x52068c4af0a26) (w 0x7ba257c4f9094e 0x862288c1ff02b6 0x1552168c2d305a2 0xa7415345138396)) (q (w 0xa9e2588014853b 0x12c606a80d90029 0x148627084a50029 0x4822aac43d0875) (w 0x129425f81dd02e6 0x15ae0ad84dd09d6 0x136c2b6c1710241 0x144a2b7c539097a))) (q (q (w 0x137427584a503be 0x15bc0b984da894b 0x15be1ed820a8a27 0x12f629c84bd0241) (w 0x140428681eb0241 0x129e0e381cb094e 0x15c627b81f70a25 0xebe08983af07a5)) (q (w 0x34c1e9c09101dd 0x15b60b9856c8ae7 0x15d6085810f0369 0x36c06b80d30959) (w 0x81410382968aef 0x35c06980148af3 0xdc03f80148af7 0x29c07980ef0362))))) (q (q (q (q (w 0xb862ab82e08afb 0xfe42bfc44707c9 0xfb22c1c2570b03 0x43c0d743ed887a) (w 0x67c0d745858216 0x16142b681670b0f 0x120c0fa84c08b13 0x7ec0f984868b17)) (q (w 0x161c2b6458b8b16 0x522b6c585025a 0x522c2c4a1098a 0x522bac5790aea) (w 0x1252255c50f0956 0x4c2287c49905ce 0xbe41cc45878216 0x6340d8458d85ee))) (q (q (w 0xecc20e40938126 0x14b416485268767 0x111c207441d88f6 0x45408d81ce881f) (w 0x149e223842488f7 0x157c212452d882e 0xe841d8843e884b 0x27c00a43b18856)) (q (w 0x1554214442b814a 0x163e21a83a88abf 0x164608980010796 0x2322c9c3750935) (w 0x164c24e428f851e 0xeac1d480008b27 0xeae2aa84188753 0x165608a811703dd)))) (q (q (q (w 0xbb608882f505d9 0xf922cbc06101e5 0x5dc24b454b8a96 0x104620f84108b33) (w 0xf8a2cdc3730725 0x18c2c243e3886a 0xcac1d1443580c2 0x167e14c82188b3b)) (q (w 0xd5a2d0c27d0581 0x9c14b45a38656 0xa2c10c45a58046 0x88e11182968b4f) (w 0x3ba2d4c2ad0431 0x16412c45ab8102 0x117c00a425984ce 0x68c0ff426788ce))) (q (q (w 0x45c08d818108bf 0xed421c83a288cf 0x42c783da876b 0xb401483db8416) (w 0x2bc0588087010a 0x67c0ca458f8202 0xd241a282ea8b5b 0xe940d4838a8b5f)) (q (w 0x16ce0ad81fe8b63 0x3c2136c26d0431 0x1e407945b5809e 0x14f417145b781e2) (w 0x8b611682e28a7b 0xe642d981450301 0xbd417545b383fe 0x16e613182de85d7)))))) (q (q (q (q (q (w 0x4822ddc4030841 0x6d40d1814b027a 0x52e0c781db0362 0x1fc01b801f0b09) (w 0x522dec0ef01e6 0xaf22dfc0a10152 0x6c2160c2c1048a 0x9ac17145c1830e)) (q (w 0xac0dd80b08b87 0x8cc11b83da8163 0xaec01f823e8467 0xed41f54237857a) (w 0xc821dac2b5047f 0xaac2d443218656 0x9b6134826c8557 0xf6e11a80b90571))) (q (q (w 0xda41b883830329 0xc342a0839487d7 0x1bc00c802e8a83 0x88414b401980e2) (w 0xadc2b482da805f 0x1c62dd840080df 0x482110c27d0991 0x4ec2c345a9839a)) (q (w 0xf861f0820a8b77 0xc3417d85450729 0xda22a2c4d109aa 0x171e14685c58646) (w 0x13020a7c14f0325 0x172625f81f103c6 0x172e1a9807105b1 0x7fa2e6c1b703fd)))) (q (q (q (w 0x97416c45cf828e 0x10f41fd8343098e 0x10ee1b9839d0876 0x162a2e8c4db06d2) (w 0x17422e9c297014e 0xccc26a83290646 0x86419a84db058a 0x174626784c50b8e)) (q (w 0xc2c1cc819d0b51 0x135426784a10b96 0x684150838a8b53 0x174426585c5099e) (w 0x133c2628219066a 0x8c2c345c58b8e 0xdc22e8c1af0362 0x12fa2e2c5c50646))) (q (q (w 0x17562c581f9031e 0x91c2e282bb0991 0x13142e38219049a 0xd942d44247899e) (w 0x97421d832306d6 0x91c1948343098e 0x15a416e432389aa 0x136c16283228877)) (q (w 0x862191c335066e 0x133c191833784f6 0x172a191c247098a 0xb141a184c704ba) (w 0xc34194833509b6 0x1354265832309b2 0x1314267833709a2 0xccc19b4323848e))))) (q (q (q (q (w 0x91c26284cf0646 0x120a110c2470442 0xb8a191c4c101b6 0xcdc1108249049a) (w 0x88612384c5099e 0x162c0fc814b097d 0x52e24184cf0942 0x6ba123c1e30b15)) (q (w 0xd0411043338382 0xcd60e281b28443 0x174c1138027004a 0xc9a012c4c5031e) (w 0x53e00a814f047a 0x3d411881d9064d 0xa5c10d80210a76 0x7e4241814f014a))) (q (q (w 0xf9401284bf07d6 0x131425083f9088e 0xd0c26383710442 0x89c14b402589aa) (w 0xb64012800500f6 0x13141a184c704ba 0x136c162837109aa 0x113a012c3690702)) (q (w 0x5140ff414f8b1e 0x4840e68399047b 0x7c4260818b03be 0x62e25084cf097e) (w 0x62c19bc18f0ba5 0xdcc1d0418b86c6 0x100c221818b06da 0x62e16282d90802)))) (q (q (q (w 0xe041b683370b91 0x94113818b09b6 0x97426284cf0432 0x961a184d5098e) (w 0xa5c0c5c02101e5 0x12fc0fc84830856 0xcde00184c50942 0xcdc19ac0a90669)) (q (w 0xc8a012c0250b4a 0x16fa191c1f103f2 0x12c414b858b01ba 0x169419a4337844e) (w 0x128419184bf066e 0x13241608343098a 0x133c2628219004a 0x9415084ca804b))) (q (q (w 0x4fe09f831c804b 0xe72191c25b05c5 0xf7c105433586e6 0xf4417d83f7043a) (w 0x4dc1b4811305ca 0xd641b9837b06fa 0x10342108543072a 0xcc420084030862)) (q (w 0x97418685cb05b2 0x132411d82ba826f 0x131c09b82c3058a 0x127c26184cb0686) (w 0x86412084d1099a 0x136426a84cf098a 0xb941b44337804a 0x63c1c5836c86c7))))))) (q (q (q (q (q (q (w 0x7e425f858b03ba 0xdb61cd84cf0906 0xda41b881a10715 0x29c2d281b2873b) (w 0x6e41b684bf0afa 0x13142508545036e 0xe6c1ce82e509b2 0x163c23843d1899e)) (q (w 0x15ec2da844f03c2 0xf641e281f10982 0x12fc0dc83950866 0x29421580a70062) (w 0x86c14b808f06da 0x128424f84c307a2 0x136418684c5099a 0xa8c23084d109aa))) (q (q (w 0x131410c8241066e 0x120a012c025099e 0x89a19bc4bf03f2 0x91c05382970316) (w 0x136c1a184c50b92 0xb72012c339004a 0x62e02682550b02 0x921b6c58305bd)) (q (w 0xa34012429b8536 0x4dc19785ca87a3 0x97418684c9058a 0xce419284d50576) (w 0x131c266849f0986 0x136414c84cb0686 0x136c1b484d10536 0xf44012828b074e)))) (q (q (q (w 0x175424140258442 0xa2e0f884c0826f 0x10c41ca81ad05f9 0xb441d341ad881a) (w 0x74c0ac81508537 0x961a0802482a3 0x100c0da81ad097d 0xadc07983f3003e)) (q (w 0x5426480b701be 0x52a06fc4a1098a 0x135418680df01de 0x7040d840df8672) (w 0x77c0ee84bf0242 0x1284241858b03f2 0xdc079414b899e 0x52c192c0ef035b))) (q (q (w 0x11c416480de87a3 0x12fc0f884c103c2 0x1324079801f036a 0x52c25084c5002a) (w 0x136c1b382e504e6 0x131411083610536 0x94149827f099e 0xa4c1e840df89a2)) (q (w 0x9f4012836701be 0x71425f40df804a 0x37c15084d88297 0x6d409e813081bf) (w 0x91429e41318362 0x86406f8221064e 0x133c262802504f6 0x3bc0ec80e08443))))) (q (q (q (q (w 0x9fc1498137064a 0x131413d821905aa 0xa842d841d9899e 0x9ec06f81d906d6) (w 0x76611084cf004a 0x128409b832502a1 0x49c0da41518526 0x5642e481210262)) (q (w 0xb8c13584670716 0xce415084cf0942 0x7640a8836b0526 0x133c13d82190442) (w 0x9f406f8025098a 0x8241764025804a 0x49e08882ea81bf 0xe1a098c10f0331))) (q (q (w 0xbe41c4415185f2 0x76608882ee8333 0xa020cbc10f032d 0x4340aa4221840e) (w 0x54e086815282ab 0x89a099c10b0265 0x43c0ca4205840a 0x69617c81a4832b)) (q (w 0xc72113c2f90715 0xbdc18f424585ee 0xbae02e84348503 0x16c2176c1110b5d) (w 0x80411c42ef8522 0x42608482e88473 0x16b2174c1c30949 0x7f42b6431d821e)))) (q (q (q (w 0x8061008232863f 0x44a000c3ad0001 0xf3408942338796 0x44e1e7811286c3) (w 0xf1a105c3dd0415 0x107c1dc4387887a 0xe2e1ec83bc8713 0xf221d6c3d90789)) (q (w 0x10dc1b043b987b2 0x44e20a811286c3 0x2105c4150415 0x42c00a400187ae) (w 0x44608880148217 0x52086c10d0029 0x120400a410f821e 0xf162598014877b))) (q (q (w 0x521e3c4b90029 0x11bc00a43c9896e 0xf3625d80148797 0x521e7c4b50029) (w 0x1c0904015889a 0x360068120800f 0x482008c0110241 0x80c08441218952)) (q (w 0x1454153410985e2 0xa9e10481268407 0xbb20ecc2f503b1 0xbe417742ed85ea) (w 0x446104811085df 0xef2090c5150241 0x145c1e242f18912 0xef628e83c685f3)))))) (q (q (q (q (q (w 0xf2a1e2c51b0791 0x147c1e643c788ee 0xf2e28c83ce8793 0x162200ac4550029) (w 0xd0401243cd83fa 0xf3e1f683e6804b 0x12fa0a5c1f10295 0x4dc1e8c1f1014e)) (q (w 0x1314093836887af 0x86414683d9804a 0x86413d84c5099e 0xdaa1eec4c5099e) (w 0x75407043df8106 0xd3413482e305aa 0x3cc19280ef05d6 0xf7c149836b026e))) (q (q (w 0xf741ec84c5024e 0x1c08743d9804a 0x9941a643df801a 0xbbc171426984d2) (w 0xf7401282690542 0x90c171426987b2 0x9a413e82cf0576 0xa241b8426987ba)) (q (w 0x2dc078428986d6 0x1314267859e8577 0x32e06582b8869b 0xf6616480bf0746) (w 0xdc060812f0215 0xf7607980ef036a 0xd8a1f2c2c907b5 0xb94190436384e6)))) (q (q (q (w 0xfc4177841106d6 0x120c09b83db0542 0xb0c01284d3046a 0x16d41d6814e826f) (w 0x12fc2c284130372 0x23c053809f0642 0x3c407782e5003a 0x9cc05b80bd073a)) (q (w 0x133426782b50572 0x90410a849f0986 0x118411f84d90736 0x4dc05ec2a10546) (w 0xd3416182d508e2 0x131c11a84d50656 0x942698269068e 0xf940f08470826f))) (q (q (w 0x13412a83e707da 0x162c2e1844f04c2 0x2f20a7c2350906 0x53c11a832b0592) (w 0x9a41a384c7026e 0x94269834d09aa 0x1dc0d3808a817b 0x6ca03bc0ef01d2)) (q (w 0x12fc0e280a3025e 0x304260858503e2 0xabc03b80c50186 0x6cc0a382808117) (w 0xa5c2de83670612 0x89405284bf07ba 0x304260858503e2 0xa8c03b80c50186))))) (q (q (q (q (w 0x11c4171824b0116 0x131c09b814f017a 0x9a426984c5068e 0x9426a834d042a) (w 0x77c01c8152804b 0xe7a03bc0f103b6 0xd1c263408b8756 0x9419d8268817b)) (q (w 0x440038584804b 0xd940da40e9801a 0x194112812f052e 0x172405380f3064a) (w 0x9ac124829b048e 0x9a41a384cf098a 0x9426d82d305c6 0x2740d84025869a))) (q (q (w 0xcac1ec41378322 0x90c1678548829f 0x54e1a680250992 0x16120d3c2cf05c5) (w 0x132211fc0a10152 0x54c1a68025034e 0x54e1128296804b 0x102a0d3c2770401)) (q (w 0x73407442438aaa 0x162a124c4cf0392 0x1302125c4c107a2 0x2742c2414b8296) (w 0xec41c942698146 0xcc4197854684ef 0x7fc0ad81808537 0xb3e1958352855f)))) (q (q (q (w 0x2e605c82c9056d 0x65a0a8c1a902a1 0xeb42c742d383ba 0xb96010829685ab) (w 0x3a20a8c151074d 0xe6e0f380e9899e 0xda21d3c3750741 0xf4614683b184f6)) (q (w 0x3a21c2c3850761 0x8e21d8c1e702fa 0xd612b8253006a 0xb6a054c0a902a5) (w 0x16120a9c3a10aae 0xb4c0ed4239803a 0xb4e03f81b084a7 0x6ba1ecc29f0049))) (q (q (w 0xdcc1cc43db831e 0xf9606380ee87bb 0xb2c16e85570745 0x1f401d823887d7) (w 0xf9415e82bf01e2 0x674098407d818e 0x4bc063c1b50366 0x6a40cc419d8146)) (q (w 0x84410a834c8473 0x69e13a81a68423 0x174213ac25d059d 0x51412242cf831e) (w 0xfb6083846087cb 0xfce131810505b9 0xb6a1fbc07106ad 0x5e41d843f9885a)))))))) (q (q (q (q (q (q (q (w 0xe6e0f5839a8763 0x88219ac5550669 0x1e40174401850e 0x1c41ac44038102) (w 0x102e04e80ee80e3 0xb42206c183035d 0xaaa208c2e3055a 0x92c0d8426584ca)) (q (w 0x13040f884bf0557 0x56c07481dd033e 0x104e1cb81ff028a 0x8bc14081450b9d) (w 0xa340cc44138826 0x16e220fc399082b 0xe621fbc26307ee 0x274098442b8352))) (q (q (w 0x7c425f81af0366 0xa6a216c4c10b16 0xde41bb84d1061e 0x134c1ac83a10682) (w 0xfec19583b30aaa 0x41416d83f707fe 0x78413184710596 0x4ec0be842d089e)) (q (w 0x5bc0ad80e9026a 0x130c26684d703fe 0x10ac26d84d5093e 0xdde1658152861f) (w 0x12fc0d783d70365 0x4140a9437983e2 0xde426041538596 0x113c0a9847103c2)))) (q (q (q (w 0x56c074813b02fa 0xc3c1cc837303fe 0x104c26584db0856 0x52c0ef8248861f) (w 0x1f42c5430f861e 0xb2c264847103c2 0x158416c82c3058a 0x97418683590842)) (q (w 0xd0c1a084c709a2 0xfda03ec1ff02de 0x6cc227809707da 0x7c409d817d097e) (w 0x794260858b01d2 0x25e0ad816f03c2 0xc3412e80bd09a1 0x11041d9835506ae))) (q (q (w 0x25c23882cb0746 0x5bc03e84d30656 0x42417d407d83fe 0x25e1d7821d080e) (w 0x135426c807d0995 0x16405980f280fb 0x131c227848308c2 0x97413180f90206)) (q (w 0x15841ac82db00b3 0xe5421784310766 0x70425f40b3836e 0x7a426080e903e2) (w 0x9da05ec1a303c2 0xd4416c40f986ea 0x10c42aa85610746 0x6dc1ca80b30852))))) (q (q (q (q (w 0x16416c40b38596 0xe8c221856105b6 0x13441a084d30656 0x11c416580b3061a) (w 0xc3c26c807d017a 0x16626584db09aa 0x1f61be837b0535 0x2ce18981bb0729)) (q (w 0xdc05ec0c10a41 0xc44189829a8213 0xc3e05280f28377 0x148205ec0c30179) (w 0xd462758011001a 0xd42037c2c700dd 0x160412a4379800e 0xde6275837887af))) (q (q (w 0xd460f481e506a1 0xfb60f481e506f1 0x13cc29f859b06d5 0xb2415c80f907de) (w 0x2dc06d84e5046a 0x13bc19e84e300ee 0xce4270833b024e 0x78423981e309ee)) (q (w 0xde40bf81ff036e 0xb5203bc1df03ba 0xad41da83f5065a 0x9dc1b9836904e6) (w 0x168427282350592 0xc4027803b08a2 0x1ec00e81970326 0x75407880ef011e)))) (q (q (q (w 0x6dc0e5846300ee 0x11cc1bc817f03fe 0x49c27b81e103ba 0x77c0f184e309de) (w 0x138419e83390676 0x1de27484a309be 0x8d41da83630641 0xc34276834709c6)) (q (w 0x10fc207853f072a 0x49e195859d0872 0xe8c198809700f9 0x109c21484090aaa) (w 0x13b4271830d072a 0x49c27783410686 0x1dc0e784f1026a 0x7cc24284dd05d2))) (q (q (w 0x128c26f815f03f6 0xdd4279837d09d2 0x13c203bc1a309ea 0xd1419f84ef024e) (w 0xdd42798077097e 0x7741bc407789ea 0x984228409783be 0x72c1bc412789e2)) (q (w 0xb842ce42b5838e 0x78c24342d584c6 0x88e200822285c3 0x1532196c07b021d) (w 0x8ac102436384fe 0xdc21dac297040b 0x6841b843ef84fa 0xdc2203c27d06d2)))))) (q (q (q (q (q (w 0x65613e8407032a 0x6ca1b8c3ab0b39 0x27c0774413825a 0x4f409881b0885b) (w 0x10c60638587022e 0x14da21ac08b06a9 0xe9411c44378b1a 0xa5c0108204874b)) (q (w 0xafc1268326840b 0x7c063423b8476 0x6641cc424d8862 0x6bc051832c8333) (w 0x157c1cf43278366 0x10f608a81ee8863 0x6bc05185950b0d 0xcac1cf44438362))) (q (q (w 0x1040218590888f 0x2ec04280e48083 0x113613083588177 0x11560fd81f70909) (w 0xf5e12e83d705bd 0xae21b4c27d06d1 0xef221dc2c70876 0xef629a800d000e)) (q (w 0x119e0b98171000d 0x11be0b9817107bd 0x124223bc15902a9 0x1c25744818ae6) (w 0x12ba250c501001a 0x16c2ae84a583e2 0x57c07780f1012a 0x12c602f80f28953)))) (q (q (q (w 0x12942904095812a 0x13f40f884e4894b 0x25406c84a48967 0x159424244b58952) (w 0x12d406a83d2896f 0xa2e0fb828a8973 0xa2c17481f3097d 0xd2409944bb8386)) (q (w 0xf3c12a413382da 0x8d40a743cf8572 0xd1419f84ef09e2 0xba423984f70ab2) (w 0x4cc0af81eb03d2 0x70c0e58159012a 0xf3a0a7c1df0976 0x1414283823504c2))) (q (q (w 0x1242174c345067e 0x534006813300b6 0x76c11a8576829b 0xbc4086810f0956) (w 0x1242261c121029a 0x10ea28ac007012a 0x2dc2bb84c3020a 0xf2c1e283c704ba)) (q (w 0x784255801503b6 0x18c02b8345067e 0x43408780d10266 0x14540a6812105e2) (w 0x42086c37903f2 0xde40fc810d0902 0x5361a58236821b 0x71c0e181df0219))))) (q (q (q (q (w 0x3a2086c2a30396 0x8de04b81df03ee 0x72c0e381c3021a 0x137221dc4bb021b) (w 0x12da240c1f903ea 0xf4e254848107a6 0x12ca254c481096e 0x12dc15a814f096a)) (q (w 0x70c086843b0902 0x3540a784b2896b 0x10ec15a84a9096a 0x70c0868481096e) (w 0x13ec1748452829f 0x12cc023806300ae 0x12dc00280d50266 0x35605b82cb0902))) (q (q (w 0x25425280370265 0xf4c24084b701aa 0x12dc0f4815908ea 0x4425040958902) (w 0x13fc253809501ab 0x10ec0a781f10a02 0x71c0e182a3021a 0x115419b40958396)) (q (w 0x2560fe8094821b 0xbc20a7c481096d 0x71e2488007001a 0x8d42d1854b04a9) (w 0x440e341cb84c2 0x32c2ce41c78922 0x10c41c840cb846a 0x69215ac32b061a)))) (q (q (q (w 0xe4a174c36b0512 0x18c2c3433787f2 0x1fc2054393803e 0xdd415a43d3836a) (w 0x50409e816c87f3 0x97c13185248863 0xb14163847e8877 0x35c06980d088ab)) (q (w 0x2a4102447f89fe 0x129e02f85748903 0x3ca254c27d01c1 0xbc1c944b5814e) (w 0x11940818474805f 0xbc18382048727 0x1fc0da84b5027a 0x29c2ba8081052e))) (q (q (w 0x1fe176836a805f 0xbe05381ad005d 0x150209ec25f06d9 0xbc07741ad84c6) (w 0x41c0d6402f814e 0x84c0f48006860f 0xdb604a82138562 0x940f981e90941)) (q (w 0x384002836d053e 0x17c240827d04f6 0x31c2cb80f301de 0x7040df80050006) (w 0x3ca1b6c0a7005e 0xbc053836d003e 0xc94252402f838a 0x12921b6c02f0962))))))) (q (q (q (q (q (q (w 0xde2258c05f00b6 0xdb2250c4a103e2 0x5b40a484a5014a 0x73425884a102e2) (w 0xed21b6c02f0392 0x3d404083490696 0x140225bc09f000a 0x12ee008837903e2)) (q (w 0x18c1a485ab0409 0xdb61b6809f096e 0x4f614b821b0279 0x11cc08082a109ce) (w 0x114407781090102 0x4cc02380570ab2 0x7c40af8005013e 0x4cc01180f28213))) (q (q (w 0xdb408484b1096f 0xde40b8809508c6 0xbc0e481cd03e2 0x7340f8837902b2) (w 0x11fa084c02f0392 0x204080813d0542 0x12ec0f480ef08ea 0x12c427d8453013e)) (q (w 0x11c02f806300ae 0x5c40a48132827b 0x27c01184a1094a 0x424232813d01e6) (w 0x7240e6809506da 0x7cc26e4023805e 0xbc011828b0296 0x4260fe81328047)))) (q (q (q (w 0x294252803d0862 0x12fc07980f1013e 0x4f60f8802f03e6 0x3bc04083490769) (w 0x17c2ae8063013e 0xbc0f984bf027a 0xf40aa413d83e2 0xed20a4c0f10862)) (q (w 0x17c258809f04fe 0xb440e781510292 0xca4195850d0346 0xe5421783b306a6) (w 0x11ec0db829f0532 0x141428084f9012a 0xd24281830d068a 0x13ec13080230a16))) (q (q (w 0xa2c19f85070696 0x52e09e802f09ba 0x141c0a5830709fd 0x6dc1a4833f0a06) (w 0x8c285809508ca 0xbc09e84dd0516 0x4ce21881328047 0x27c05284af007a)) (q (w 0x5d402b80f301e2 0x1374145802308a6 0x4ca011c02f027a 0x540ba803d83ae) (w 0x3c404f80a501ae 0x10b204fc02301e6 0x16c00a413381a6 0x27a00ac05f00ae))))) (q (q (q (q (w 0x4cc00a80f3014e 0x29c2ba409f8046 0x29c25380f2827b 0x5ac0eb80f08297) (w 0x29c08441518046 0x5440798431014a 0xf3c16480cc8213 0xcfc1e2826103c6)) (q (w 0xf2c0aac235008e 0x3142bb83c7068a 0x18c255809f016e 0x4cc084805b00be) (w 0x7341ce409f8046 0x65c103820f0242 0x68c0ed81df065a 0x52c04f80ef03c6))) (q (q (w 0x17c02d81110406 0x8c09981510212 0x13c0298574813f 0x1004240404f814e) (w 0x35c06d857500c2 0xde40fb824880a7 0x77c0e681c9038a 0x1392030c023013e)) (q (w 0x1482084c4c903ee 0x14a20a5c58503ee 0x54622a84790596 0x8a0b5c13d0295) (w 0xcec15341d783c6 0xf6402c42038672 0xb2403b8276840f 0x7dc23984f509ee)))) (q (q (q (w 0x8841b58203040e 0x6d41438109034a 0x3e20d2c1b7052e 0x136c26c84d70592) (w 0x7540d2420f88e2 0x8400f80db018a 0x27c05280f301de 0x75c011813300c2)) (q (w 0x9dc1b980768043 0x11cc27a84f70592 0xf441ce4077836e 0x1dc0fb82070406) (w 0x4642d081090526 0x76c0f081cf032e 0x75c03080950346 0x29c07880390076))) (q (q (w 0x840b580d701de 0x860118133013e 0x8e27881f709a9 0x94a030c0210219) (w 0x168203bc14b0072 0x4cc0a580770076 0x43407780f1003a 0x1de0ee82368077)) (q (w 0x5ae08681330295 0x43405280ef0219 0x73e1cc84f4834b 0xd641d0830d06e6) (w 0xffc1fd83b30aaa 0x80e15084f483af 0xd042768359061a 0x41bf83e08443)))))) (q (q (q (q (q (w 0x11410f821d0082 0x2ec1d083e904ae 0xe2c1dc855500d2 0x88421184210832) (w 0x118c08082dd09ce 0x13a425184df0132 0x13b413084730592 0x4240e584ef0682)) (q (w 0x8c08680f1008e 0x13bc1a084ed03ae 0x138c16481cb04c2 0x784018847308a2) (w 0x11c0118145026a 0x5fc0be80f100ba 0x7740f1857100ee 0x42403081ff02de))) (q (q (w 0x4340d2816b0076 0x76c10381968003 0x3c401c800103ee 0x18408681ff02fe) (w 0x78c0d2816b0016 0x812000c07703ba 0x13d2018c2730682 0xdcc03e80398b66)) (q (w 0xecc21c83570742 0xc415b83f10ace 0x13bc27484a309be 0x9840ff816f0396) (w 0x11c271802308a2 0x13b2018c10d01e6 0xe201dc21d0682 0xe841ac83730622)))) (q (q (q (w 0xf9c2bf8555082e 0x13bc018803b04ae 0x138c16481cb04c2 0x7fc0b7847308a2) (w 0x43407980470046 0x95c11483588063 0xedc1dd857f0842 0xe6130802d00d6)) (q (w 0x13340d3820709ad 0xa14100403b893e 0x10e405d80e50742 0xadc1fa85670772) (w 0x118408080390076 0x98404683cf016a 0x113c26382c90422 0x133424f847100b2))) (q (q (w 0x165c023803103ee 0x5c084810d01e6 0x8c0ff857102de 0x50c0bf817d014a) (w 0x31405b806103fe 0x36c06b80d30296 0x40ee81e3021a 0x2d2000c077026a)) (q (w 0x17c1874017851e 0x7fa018c0010047 0x118c04a80398ad6 0x40af81d10077) (w 0x12440ee846680bb 0x7e422e809503fe 0x176000803100ba 0x71a030c09503fd))))) (q (q (q (q (w 0x1840b9817103ba 0xea030c00108ba 0x57c0e8806103f2 0x35c078403b8002) (w 0x1de0b9812080c3 0xd2c1e580cb0955 0x77428982c9068a 0x5dc1e2815f03c6)) (q (w 0x7fc0788577016e 0x3b2046c00100c2 0xf1a048c0d30122 0x2540488061011a) (w 0x48408781da8123 0x5c40b9816303ba 0x78c2ad40b580b6 0xf141a283cb0396))) (q (q (w 0x15dc0ff816f02ee 0x57c00a84ab0132 0x18c02d8047012a 0x24604881330002) (w 0x402d813304cd 0x26602e803b0122 0x99a05dc0d301e1 0x17401d809100c2)) (q (w 0xec04c80bb0132 0x7e41bc403b83c2 0x2d40ff405d838e 0x3c4000805f013e) (w 0xd1401183ca80c3 0x8e03080d70002 0x40b480210119 0x35c0f08031078e)))) (q (q (q (w 0x554255409180c2 0x12b405b8063002a 0x23200ac0d701b6 0xf1c0488015007a) (w 0x18406b80230062 0x56099800103c2 0x125a011c1510839 0x7fa018c4f103f2)) (q (w 0x64c174403d839a 0x2e0058013000a 0xd1427983f909dd 0xbb401884ed0016) (w 0x7fc0db833f0692 0x40fc84f709ea 0x17401e81e30026 0x18600a81df03ba))) (q (q (w 0xc424982b50929 0x164c19f8349068a 0x126c0dc849d0932 0xbb4005408d890a) (w 0x4c01d8001011a 0x77402e803d03c6 0x7fc030801503be 0xdec0dd80708017)) (q (w 0x98c0a983f70a9e 0x77402e40138202 0x2c030c17102e6 0x13c2005c0150002) (w 0xe8c1ca81bb067e 0xfec1fe85550a7e 0xcdc16d837b06fa 0x13a425184df0596))))))))) (q (q (q (q (q (q (q (q (w 0xb242a984e480e3 0x24627584e10586 0x26621f853f0729 0x1fc0ea80910b3a) (w 0xc341b9837509e6 0xd1427684ef056a 0x11cc0db84e10692 0xc401e84f503c2)) (q (w 0x540008097067e 0x3dc27a807109ce 0x78404b8473007a 0x7e401d8001036e) (w 0x40af81d10072 0x78c27b403983f2 0x17201cc1f90072 0x77401c817102e6))) (q (q (w 0x201cc0150002 0x125202ec01500c2 0x6b416a84930682 0x1232030c1010596) (w 0x122416182c90aa6 0xdc41a940718922 0x754195826100e2 0xba424a848b061a)) (q (w 0xbb41a2834b0926 0x1224030848f0692 0x18624d849d036e 0x10c402a805105e1) (w 0x112c17682e903a6 0x23419f803100c2 0x7740e3846d007a 0x7fc0ef81e103c6)))) (q (q (q (w 0x2c01c848900ba 0x6000803b002a 0x2e135826f0431 0x561cc822f027d) (w 0xc341aa4031882a 0xee0e281fe8073 0xe5c0a3822f0501 0x1560e281ae80a3)) (q (w 0x3cc0d9816503fd 0xbe0e880a7005e 0x5cc02ec1c103fd 0x1fe05381b280c3) (w 0x4c2046c09d07a5 0x20e0d083650106 0xbf2048c425073d 0x1ec09840978486))) (q (q (w 0x71a04fc1b3035e 0x71a05ac1e903ca 0x15d205dc17f02f6 0x29c2a880d701a6) (w 0xb0c15e8022818b 0x9b400581808047 0x32e10481d88017 0xe92076c20905d9)) (q (w 0xbdc09f40f78522 0x4d600883de8213 0x128209fc4b1029d 0x140ce41438976) (w 0x562c68014828f 0xa6a0a5c3450299 0xbcc03e414d85e6 0x4d6090813480fb))))) (q (q (q (q (w 0xdaa06ac50101a9 0xb920a8c289044e 0xb340a64155803a 0x79c23984f7074e) (w 0x7fc0b9835082c7 0x4142318473012a 0x114402f82df020e 0x53c0f984bf00ae)) (q (w 0x7fa02fc1f103a2 0x12fc0b4816b8042 0x7440a781f103e6 0xe0422384f68327) (w 0xdac1b9854309ea 0x3b418e84ed09de 0xcfc2788349068a 0x109c0f881f3097e))) (q (q (w 0x3cc07880790872 0x1e60c981d1029e 0x128c26f81e502c5 0x5dc0b541638336) (w 0x65e23b816c8327 0x58a0cec16b029d 0xe6427a83110626 0x50c010830b0352)) (q (w 0x5c40b9835906ae 0x64c278819d02de 0x7cc25f807909e6 0x53c21c841703e2) (w 0xc54089407983a2 0xa0c04483bf0416 0x2fc03780e500ea 0x13c427484a309be)))) (q (q (q (w 0x5cc0a1819b02ee 0x5d4228810502e2 0x7c40f984bf03a2 0x1bc25c84b280df) (w 0xffc1dc83b306b2 0xcc419782df080a 0x54c08283eb0596 0xfb40f3847309ee)) (q (w 0x11440b7814f0156 0x50c0bb84f102ea 0x7cc25f817102e6 0x73a037c1d103e2) (w 0x79c23984f70026 0x137c0fe83ed0352 0x50c0cd84e90946 0x5bc231817102e6))) (q (q (w 0x5dc278817508a2 0x7c40e881f3097e 0xffc1d983590616 0x13c403784630a9e) (w 0x5bc0ba817708a2 0x4e0f881f3097e 0x50c0ac84b702d9 0xd140a44075829e)) (q (w 0x7fc0d18075022a 0x53c0f984bf0026 0x672009c1f103a2 0x55c2c8407583a2) (w 0x1a401481390066 0xd640cd810700d6 0x13c40a1846306ae 0x5dc0b8817300de)))))) (q (q (q (q (q (w 0xe2c1d9807502de 0x1cc228840507fe 0x4fc02b805f04aa 0x139c00980470ab2) (w 0x7cc25f81d1029e 0x7c427484a309be 0x12fa009c0790afe 0x16dc0f881f302d2)) (q (w 0x9c2014c1d1029e 0x8b4171856f0482 0x38c01682c3010e 0xe2c1dc806d01ce) (w 0x79c27b40338202 0xcc21183570662 0x128c26f82330082 0x5d4228816f09d2))) (q (q (w 0x50c0cd817709e2 0x2dc127817102e6 0x12fc014813f01e2 0x53c00981f103e6) (w 0x724215403383a2 0x2cc18584f50083 0x5bc211843306b2 0x5cc0a1817709e2)) (q (w 0x7c40f984bf02e2 0x2c4101405783a2 0xea40198057075a 0x3cc04784a309be) (w 0x4c0a78029027e 0x114408080490096 0x7cc25f81d102ea 0xeb4056403383e2)))) (q (q (q (w 0x5d4228802b00ae 0xae0f881f3097e 0xee4056806701c5 0x6f2024c101075a) (w 0xb341ea83a100fa 0x13dc198814d06c2 0x13a425184df03ce 0x50c0cd817709e2)) (q (w 0x7cc25f817102e6 0x38a025c1d103e2 0x12c05783c1070e 0x1114080802d00ce) (w 0x12fc0ba84510092 0xf82016c1f103e6 0xb2416680350452 0x79c07284f70b46))) (q (q (w 0x10c11983af07c6 0xe241c3806d008a 0xb405683c30782 0x124211835706b2) (w 0x40401980850056 0x15fc27484a309be 0x5d4228816f00f2 0x50c0cd817709e2)) (q (w 0x3cc047817102e6 0xa409f80f1016e 0x53c0f881f3097e 0x29405e402b83a2) (w 0x53c07980f103e2 0xd14277402d83a2 0x129406c84e5046a 0x53c07880f3014a))))) (q (q (q (q (w 0xb4239802b04aa 0x118c014857f027e 0x7440f984bf00f2 0xd2c271402983e2) (w 0x7c40f984bf0052 0x7440ce80130546 0x5d40bb81268027 0x12fc1a584e3033a)) (q (w 0x4c0f881d103e6 0xa601081b08027 0x3a2015c09d0b81 0xaaa016c1c1037e) (w 0x142c34033833e 0xcfc2c540358262 0x6ca021c1d102d6 0xec009401d803a))) (q (q (w 0x116060840a8077 0x6ca024c0a70025 0x12600980490042 0x123c025c2c30645) (w 0xcac13a859d06a6 0x7ac2aa83b3093a 0xe540e38429085e 0x7fc22f81b70382)) (q (w 0x124c24a848b061a 0xd2c02484970936 0x4c0fa8349068a 0x62024c03b0086) (w 0x123c225815d053e 0x6612d825d04c2 0x127419583450929 0xecc00c835303d6)))) (q (q (q (w 0xec24d830d085e 0x4b42498043092e 0x4940df81c7012a 0x660fa80130092) (w 0x6402bc34b0915 0xec24d830d072a 0x4b42498043092e 0x7fc0fa80130092)) (q (w 0xb4c20540198b9a 0x5ac00c403b813a 0x7440b5858a8033 0x92c0d940198032) (w 0xb5c1d880588087 0x10e09d80428093 0x7441a7802d0302 0x56c0f980130032))) (q (q (w 0xd3c0f980190092 0x17e0ad80188093 0x4c00c80430735 0xdaa033c1f303a2) (w 0x67c0d780698606 0x984227817d01d2 0xbbc0168347098e 0x96c1718025055a)) (q (w 0x1614125832480d7 0xecc1ab806b028e 0x134c195859d0882 0x162c01d801902de) (w 0xb403384db03a2 0x19e1a081f30026 0x2c08b813b013d 0x8b4012834d041a))))))) (q (q (q (q (q (q (w 0xb403382c305c6 0x124265821100be 0x7cc26781d10032 0x744019400b8026) (w 0x5fc0748013005a 0x6400584d502f6 0x67c221400b83e6 0x45c0df81e50736)) (q (w 0x4c0218018804b 0x3a2019c1f303a2 0x2c012803302b6 0x7cc00980190b16) (w 0x7442c5802103a2 0xc9c095810a8017 0x2c0178012804b 0x112c1308056805f))) (q (q (w 0x640fa802f02ea 0x2d423640338016 0x2c0b982d9058e 0x6ba021c1f50032) (w 0xe640d0804982ce 0xd24249830d0936 0xffc1d983590616 0x5bc04d845d0a9e)) (q (w 0x6fc0ba844b0066 0x2c0b98171038e 0x15e00981f50032 0xc2c18683990935) (w 0xa74067823a80bf 0x41422e848d08da 0xb7c2a780430a1e 0x1084204856105fa)))) (q (q (q (w 0x3c02f8359082e 0x4ac0b080df05e2 0x6240d081870246 0x104c0d881b30926) (w 0x112c248803302de 0x5c40e381bf02ea 0x7d400c800b02e6 0xd2424940438026)) (q (w 0x10e02b804280bf 0x640058491063d 0x126a02bc01303ea 0x15c249830d0542) (w 0x15e0fa8043091e 0x71c0df81890091 0x2c0b9801302e2 0x164a024c1f50032))) (q (q (w 0x150c024849903ce 0x5cc0b881c70936 0x15c1ac841b0a7e 0x7d4005801902de) (w 0x10c24782a10066 0x7d4005805f03ea 0x3400882f88067 0x10e0b9817108ce)) (q (w 0x1c00680110791 0x8401940498a6e 0x17e04e82d280af 0x94033c0a70af1) (w 0x2c02d80f280d7 0x17c07a406d8066 0x15c0d9802502ca 0x5c401980130242))))) (q (q (q (q (w 0x15e00c800b02e6 0x15c0df802b00d5 0x2c019801300da 0x4e0198013014e) (w 0x2c009802f0b31 0x3a2005c1f50032 0x162a009c0bb03f6 0x6c200cc33f03ba)) (q (w 0x5fc009402b8136 0x4e00c833f02f6 0xdda017c23f0365 0x11b424784990b26) (w 0x7ec0e34033893a 0x7fc0ef81c1005a 0x6419f810d0b16 0x63c17440138026))) (q (q (w 0x54409482a68033 0x124c0fd84d080af 0x12740fd84da80d7 0x1be165833680db) (w 0x162c016c1df0059 0x3740174073821a 0x83c16184c90aa6 0x4ec1ed84d701f2)) (q (w 0x56c0ee81e101d2 0x1b4086858b03fe 0x1cc1c684c5099e 0x5141ed8198805f) (w 0x3a2039c1170276 0x25c1cf407583ba 0xc2203cc32b05ce 0x95c1a9821b0616)))) (q (q (q (w 0x10e4220857f0766 0xcac130804d073e 0xd1c26980cb098e 0x1734017407d8682) (w 0x113a042c2a109b2 0x4ec0be83db00fa 0x162c0ad81dd01d2 0x434241801309aa)) (q (w 0xe84025835880fb 0x10a421785550766 0x1ac186816f0a86 0xbc0db808500fa) (w 0x135403682a109b2 0x4ec1ed402f8026 0x5e403a404b859e 0xb40ff406b82fa))) (q (q (w 0x135a035c06b005b 0x1cc1ed84d906ea 0xb40fe82af0276 0x1b4108802f00d6) (w 0xb6009858b021a 0x660e280ed0031 0x14dc29a83750a71 0x3341ba83bc805f)) (q (w 0x1c00680110792 0x6fc0ef806b805e 0xb400c81c1038a 0xf1415a83ca80db) (w 0x4406683c905f2 0x442039c007001a 0xbd4003800d0022 0xc84128835280eb)))))) (q (q (q (q (q (w 0x102420783b305f6 0xc341c88427085e 0x14e4297832b05ce 0x148c29985370a6a) (w 0xd141a580730a62 0x6403681df0692 0x6dc0df81c50382 0x4d200cc02d0026)) (q (w 0x44085402d830a 0xd74296835480db 0x53a039c2e7061a 0x5f40e3407d8002) (w 0x2160ff81df03ba 0x168a043c1050896 0x121a044c59d0756 0x126a047c00b03c2))) (q (q (w 0x15541d383a107ba 0xf6c1f9849907f6 0x21409d81450896 0x7740ef81fd038e) (w 0x121c03e808f08da 0x4c24b848f0016 0x77402e81c6811f 0x1f4005848703be)) (q (w 0x6c2047c08f012b 0x77c0e381c10142 0x121c03e818d03ba 0x78423640978016) (w 0x71c09d8094813b 0x1f40d781dd03be 0x15e411585a6812b 0x77c0e340a1852e)))) (q (q (q (w 0x7040058487037e 0x29600584870002 0x2ae0058001090d 0x26004800f05e1) (w 0xc22007c01f0039 0x2c170401d852a 0x23c165809c803f 0xa840058487091e)) (q (w 0x25200fc01f093a 0x2560058487014a 0x294248846f03fd 0x2ac0c280970012) (w 0x2604a800b090e 0xe3a039c32b00e5 0xc3421f80978a7e 0xe9a04ec013092e))) (q (q (w 0x7c24d809d00e2 0x21c019409d8932 0x121c249809d091e 0x164c24e80a50016) (w 0xd04236801f0932 0x112c13080888067 0x7fc042807102de 0x125c052800b090e)) (q (w 0x8c04740718026 0x124c1a3848b00e2 0xd741af850f04e6 0xcac1cf84390a4e) (w 0x125c2368033092a 0x4c0f0849d0b26 0x75424c8009048e 0x121c04a8183031e))))) (q (q (q (q (w 0x2600f80ab0016 0x7e1ba830d00f1 0x6c40d981290059 0xce048835c8047) (w 0x11ac006801104cd 0xf2a038c46b000e 0x14c4008800d000e 0x70403a815080f3)) (q (w 0x2c2604085838a 0x22600580d4810f 0x1372047c3810731 0x342048c00b03ee) (w 0x2560068011000e 0x27607d80fd08b1 0xaf204ac52b0129 0x28613e82c10142))) (q (q (w 0x13ea052c1fb0011 0xf92055c00b0002 0x6ba056c08f045e 0x27a057c19f0346) (w 0x5dc2e840b1824a 0x116a059c1c5062e 0x2d621d845704ba 0x27a05bc10b035d)) (q (w 0x43c05b40bb8252 0x1c00883c6816f 0x441e240bd801a 0xe6205fc00d000e) (w 0x46c0c040c18706 0x24404340cd822e 0x2fa067c0010123 0x5f401e40bf8a66)))) (q (q (q (w 0x5141ed841e807b 0x3460e081170276 0x36607f810708b9 0x36422580fd0891) (w 0x3760e0856281b3 0x4d206fc0af013d 0x9c1da40e3886e 0x912013c1b3052e)) (q (w 0xdba072c399054a 0x15c19940e7851a 0x6fc0424057822e 0x5440ef8074810b) (w 0x3b6005850a80eb 0x31e063812f0ae9 0x1b205dc1170175 0x1b60068121000e))) (q (q (w 0x8ac18083850561 0x8ac15840f1852e 0x42c02a40f5852e 0xc404f40f98022) (w 0x67c2e840fb8b1a 0x174401a809e81fb 0x542080c19f006b 0x63c1ed81dd0606)) (q (w 0x2f623e80bc820b 0x7fc0f4817f0111 0x3842a8410783ca 0x9f42c38003001e) (w 0x4dc05380270366 0xcec083815f067a 0x110c0c4843d014a 0x2940af833b020e)))))))) (q (q (q (q (q (q (q (w 0x41e05380ee804f 0x7940ff817f0069 0x110c2ca81008217 0x9c052815f0216) (w 0x4ec03f40278676 0x9c05281ff055e 0x13c25a402782be 0x9c052803b009f)) (q (w 0x1fe0078574804f 0x40605280450279 0x84a085c0c3020d 0x6fc16b815504f6) (w 0x3cc0e081c50386 0x9c08581010146 0xc140734101814a 0xc22073c29701ea))) (q (q (w 0x100c2ba410b86ce 0x2a2032c03700ca 0xdc03280050952 0x57c05380ef01e6) (w 0x232054c101014a 0x552086c0050b0e 0xdc070857504fa 0x43405380ef01e6)) (q (w 0x2940af81010152 0x232054c0270382 0x13c0c8827f01ce 0x7140e182d7014e) (w 0x23605280a9004e 0x2a4046810d009d 0x9c0e080a502be 0x11d41ba806e811b)))) (q (q (q (w 0x2c28685090a16 0x3bc03280f28153 0x2940af8147014e 0x93407940e7811a) (w 0x39c080c0a7021a 0x9c0e080a502be 0xe4c05440e7811a 0x11402740a98016)) (q (w 0x71404680e70152 0x29401381b70386 0xa60538028804f 0x2ca021c52f0085) (w 0x29400c404f8636 0x1be081806e8033 0x3ca018c58d0061 0x9c09980ef00a6))) (q (q (w 0x212029c0a5014e 0x14c0c781b103be 0x9e0528027014e 0xea029c17d00b9) (w 0x3cc080824d0382 0x85c008405d814e 0x7ac02981c301ea 0x31c032803b0102)) (q (w 0x79c0f1805d028e 0x29c07780f3006e 0xdc01d807e8023 0xee05380ef01e6) (w 0x55413e81ed01c1 0x3bc07980370aea 0x3c4086405d814e 0x440f1805d04fe))))) (q (q (q (q (w 0xec0e181c1014e 0x294013803b038a 0x11d2008c15f05ae 0x122013c4fd0592) (w 0x3e2024c1df03ba 0x4840718007001a 0x16341c681dd01a2 0xe62003c15b038a)) (q (w 0x7140cf81a9009e 0x12e082804a801b 0xb9c091840d0065 0x134400f83750656) (w 0x135426c84d309b6 0x1cc297401f89ae 0xbc29c85350a66 0xb42988183005a))) (q (q (w 0x1c403780bc805b 0x3a2017c06b097a 0xce04381dd03be 0xe2017c02f0129) (w 0xd1403c832b0116 0x5cc05f816f0086 0xca01cc15b03ba 0x292021c0dd067e)) (q (w 0x1760fe804f8076 0xc3419583750869 0x136c26884d709a6 0x5bc02e84d509b2) (w 0x19601080a480bb 0x6202ec05d03fe 0x16400f806f8042 0x36c200401f80ba)))) (q (q (q (w 0x3cc0778133040a 0xd0c052805d814e 0x25c20d4071803e 0xcc029844f089a) (w 0x135418681ff02de 0x14e26d84d706ea 0x131c029805d0031 0x1c402c84d909a2)) (q (w 0x54200fc01f0686 0x12c0ff405383ba 0x7c0c781df010a 0x4ac02d80c4803f) (w 0x840c681b3004a 0x9603380a70052 0x29c079806300b9 0x1ac01c404b803e))) (q (q (w 0x7740b985130092 0x7c0af81df03fe 0x77c0f0802e8073 0x640e081bf036e) (w 0x12c01c81c10092 0x640c780528033 0x6600f8345054e 0x5bc09d81df0059)) (q (w 0x7fc09d8049031e 0x70c015809b0366 0x6c00b401f8032 0x26c0d9813b0b0e) (w 0x7c1a281ff0386 0xac04981e1030a 0xd200bc0190386 0x3f200cc09f0276)))))) (q (q (q (q (q (w 0x660ff8019022e 0x6e0b881730111 0x6400d811f0799 0x162a00cc1ff002e) (w 0xfe4281401f8042 0x143428485070a0a 0x640db80170016 0x162a00cc01701da)) (q (w 0xda4013402b8076 0xb61cf83a306e6 0x5c015801b03fd 0x9cc2b380b88037) (w 0x11d4016836f0872 0x13f400481e50352 0x6c0c484070052 0x14141958019054e))) (q (q (w 0x6e00b800b0a1a 0x141a017c00b0a05 0x5c00d80358016 0xa9c0f4802c8037) (w 0x6fc06a832b0032 0x26400b801b0382 0x2c186801b036e 0x6400585048033)) (q (w 0x2c2864019802e 0x5c01780170032 0x5c0768017006a 0x6e1a2801e8033) (w 0xaa016c1170161 0x5c00c83450036 0x660378058802f 0x1d200dc1c10175)))) (q (q (q (w 0xd040c7805703ba 0x51400e8022805f 0x56c15781190252 0x7fc019817d03fe) (w 0x5c1a080cb009e 0x19400c401d8056 0x7c00e4019803a 0x6a403440198032)) (q (w 0x56c0f78189015e 0x64017801f03fe 0x7600b8349002e 0x42c0da402383c2) (w 0x554097822500a2 0x3bc06180f30aea 0xbe053803b008a 0x292019c00b09fd))) (q (q (w 0x6400b8087005e 0x5c1a4801d0046 0x4c032803a802f 0x5e00b80198086) (w 0x5a00ec1c10059 0x7c015802383c6 0x184044401f8046 0x7c01181e703d6)) (q (w 0x63c0144017802e 0x160028222803f 0x364234809d091d 0x3fc12f818a8047) (w 0x504056402b846a 0xbe0c480e2805b 0x9d201ac1e3000d 0xc2c16d83ff0766))))) (q (q (q (q (w 0x72406040398732 0x2c00084dc8077 0x71400381fe8087 0x1161328410800f) (w 0x27a003c1e3000d 0x7fa016c13b005a 0x6ac055404982ea 0x4260404b8696)) (q (w 0x12c0fb81ab0016 0x63417585508097 0xa6014800b0982 0x9a42c2801f0009) (w 0x12fc06d80d301ae 0x16004800b0982 0x131c0028029097d 0x12ba002c04b0012))) (q (q (w 0x2c007803703aa 0x6c407981c500be 0x96200fc017038a 0x1042c380cd05fe) (w 0x144408b80af001a 0x12bc02280c3007e 0x7fc01a84f909f6 0x17c00f80a308fe)) (q (w 0x7141c684370016 0x10c0088107002e 0x160258009000a 0x12006c04b0085) (w 0x9427d401f8696 0x24002800d003e 0xd2c27d40058016 0x1c00b800c8013)))) (q (q (q (w 0x242c5400d801a 0x2c00280eb001a 0x5e401780de800b 0x7141c681ff02fa) (w 0x8bc084400980aa 0x360c4803b00aa 0x2200fc17703fd 0x72c0024009800e)) (q (w 0x5c0e2802c804b 0x23c00d4029822e 0x6e00b81c50632 0x10dc071806d035d) (w 0xb600b81c5071a 0x79c016801b0051 0xa8400b401b83fe 0x5c0e2801a8053))) (q (q (w 0x6e00b800703d6 0x4400b80070065 0xbe00d802900b2 0x6840724035868a) (w 0x6c0e280fb003a 0x1c02a802f0692 0x119c0cb401d802e 0xe3421b800f006a)) (q (w 0x740068007038a 0x3e00b802f0692 0x2dc0ff817100ed 0x1ec00e800d001e) (w 0x5c0e280550366 0x1442007c02f0692 0x3401681e903be 0x49400d8017038a))))))) (q (q (q (w 0x360178349001e 0x6c00681a90061 0x5c1a481c5002a 0x52006c02f001e) (w 0x6c40d983b50106 0x714002824f014e 0x3e0068003002e 0x141200ac0290065)) (q (w 0x13f4162802b068a 0x1434014801100b2 0x7624380050036 0x11d2015c3d70009) (w 0xb0c16582bf0192 0xcd41fd402d8566 0x8c401682dd0072 0xd14282832b0056))) (q (w 0x114c243804d003a 0x16400585070a1a 0x93c00a8011016a 0xa400b81c5000a) (w 0x3c00680030036 0x8c017000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1532086),(2,78),(3,16711639223),(4,136901479940241),(5,59),(6,16107626634),(7,1080990366889861279),(8,1080990366688215072),(9,1974430),(11,2031799),(12,1974455),(15,16174743727),(16,1515679),(17,1008893188151312417),(18,37783101309053011197304846),(19,8043618171438351753274),(20,1843383),(23,16107626670),(30,16711491729),(36,12349464721),(62,1491102),(72,12483739822),(80,1094500068474699926),(103,1491118),(106,837768498281513018),(123,16443654365),(161,837769598330044584),(165,8117553796213009563823),(167,12483739806),(201,16174669983),(202,8966135553747634798738),(284,138554908754132),(286,15637872809),(290,1080992019110232232),(339,15705358563),(349,10671472667),(433,133605830647955),(473,3481969),(503,133605831172274),(550,13577312602188029493265),(601,119859251167322),(604,8080511673882778001561),(691,3383643),(707,1035923583082487942),(721,13577366650333239574576),(733,1035925232752582790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1865022,get4 s1865022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1865022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x4400b81c50091 0x6e0048016802b 0x5400d803d0b0d 0x3400180170022) (w 0xc0b385ba8023 0x3c15480228007 0x1c0ff80030012 0xa400b81c50022)) (q (w 0xd240174003801a 0x1f4001c0190006 0x26001814e800f 0x33a006c0030001) (w 0x461a2800f8006 0x79401382bb0571 0x168c02384170ace 0x3542298261004a))) (q (q (w 0x5bc0b9817102ea 0x3c00382b303fe 0x2c0088505046a 0x7c2834011800a) (w 0x84005800f0022 0x342844007800e 0x561f780118016 0x2c25980070a19)) (q (w 0x5e0ca8010800f 0x3da00cc35b0471 0x284008401b86b6 0x461b18010803b) (w 0x72004c0210011 0x5c00a801100f6 0x47c00681428023 0x44001811d0232)))) (q (q (q (w 0x3c0c980128023 0x79c0b981428027 0x560f5800303fe 0x5e0068009001e) (w 0x6410a82790295 0xe6411e82448033 0xd240048013054a 0xc25c814e803b)) (q (w 0x5d42268452803f 0x2c283800502de 0x10bc1d981ff0026 0xdd418681b90722) (w 0x137400985070a16 0x2c28184650006 0x7400d8018800b 0x2427c8349000a))) (q (q (w 0x7c00580170a1a 0x1a002c00f001a 0xc0488009002a 0x60018001000a) (w 0xc00683490121 0x41538010800b 0x340018007000a 0x340018091068a)) (w 0x24400480148003 0x680030002 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h31 h55 h59 h61 h80 h94 h95 h96 h107 h108 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1865022 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1666 1) 34),Z3762,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z450 65),Z2115,Z3962,(R u65 Z450 65)⟩,⟨Z788,(R u119 Z2632 119),Z4058,Z788⟩,⟨Z1231,Z2992,Z1231,Z1231⟩⟩,⟨⟨(R u65 Z127 65),(R u107 Z1789 107),Z3831,(R u65 Z127 65)⟩,⟨(R u107 Z554 107),(R u108 (R u107 Z2255 107) 108),Z3982,(R u107 Z554 107)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2721 u55 55) u61 61),Z4102,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1323 82),(R (R (R Z3200 u30 30) u61 61) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z249,Z1905,Z3877,Z249⟩,⟨Z645,(R (R Z2328 u111 111) u125 125),Z4018,Z645⟩,⟨(R u82 Z1007 82),(R u127 (R u119 Z2843 119) 127),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u96 Z1425 96),Z3433,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z344,Z2021,Z3922,Z344⟩,⟨Z669,(R (R Z2461 u44 44) u64 64),Z4037,Z669⟩,⟨Z1156,Z2946,Z1156,Z1156⟩,⟨(R u96 (R u94 Z1529 94) 96),Z3641,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R u65 Z1695 65) 98),Z3784,(R u65 Z27 65)⟩,⟨(R Z483 u2 2),(R u98 Z2151 98),Z3968,(R Z483 u2 2)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2644 u123 123),Z4062,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1265,Z3016,Z1265,Z1265⟩⟩,⟨⟨Z146,(R u34 Z1802 34),Z3859,Z146⟩,⟨(R u107 Z558 107),(R u108 (R u107 Z2259 107) 108),Z3992,(R u107 Z558 107)⟩,⟨Z952,Z2753,Z4132,Z952⟩,⟨(R u94 (R u82 Z1332 82) 94),Z3317,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z304,(R u98 Z1943 98),Z3895,Z304⟩,⟨Z650,Z2339,Z4024,Z650⟩,⟨Z1052,(R u127 (R u119 Z2850 119) 127),Z1052,Z1052⟩,⟨(R u96 Z1433 96),Z3458,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨Z377,Z2051,Z3931,Z377⟩,⟨(R Z719 u80 80),Z2513,Z4042,(R Z719 u80 80)⟩,⟨(R u119 Z1165 119),(R (R Z2959 u123 123) u125 125),(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z3686,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1736 98),Z3806,(R u65 Z31 65)⟩,⟨Z539,(R u98 Z2160 98),Z3974,Z539⟩,⟨(R u82 (R u65 Z866 65) 82),Z2664,Z4084,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1277,(R (R Z3093 u59 59) u64 64),Z1277,Z1277⟩⟩,⟨⟨Z194,Z1852,Z3863,Z194⟩,⟨(R Z590 u44 44),(R u108 Z2275 108),Z4004,(R Z590 u44 44)⟩,⟨Z966,Z2768,Z4144,Z966⟩,⟨(R (R Z1390 u95 95) u123 123),Z3333,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z329,Z1959,Z3901,Z329⟩,⟨Z654,Z2367,Z4028,Z654⟩,⟨Z1070,Z2875,Z1070,Z1070⟩,⟨Z1447,Z3495,Z1447,Z1447⟩⟩,⟨⟨(R Z405 u80 80),Z2060,Z3943,(R Z405 u80 80)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 (R u18 Z2551 18) 34),Z4046,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1210 96),(R (R Z2964 u123 123) u125 125),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3738,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 (R Z1745 u66 66) 98),Z3827,(R u65 Z115 65)⟩,⟨(R u107 Z545 107),(R u108 (R u107 Z2250 107) 108),Z3978,(R u107 Z545 107)⟩,⟨(R u82 Z909 82),Z2682,Z4094,(R u82 Z909 82)⟩,⟨Z1286,(R (R Z3119 u123 123) u128 128),Z1286,Z1286⟩⟩,⟨⟨(R u65 Z232 65),Z1877,Z3873,(R u65 Z232 65)⟩,⟨Z622,(R (R Z2300 u47 47) u61 61),Z4012,Z622⟩,⟨(R u18 Z986 18),(R u127 (R u119 Z2834 119) 127),Z4152,(R u18 Z986 18)⟩,⟨Z1404,Z3395,Z1404,Z1404⟩⟩,⟨⟨Z335,(R Z2006 u111 111),Z3909,Z335⟩,⟨Z659,(R (R (R Z2456 u44 44) u47 47) u64 64),Z4032,Z659⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z2884 u55 55) u64 64),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1490,Z3620,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z443 65),(R u107 Z2091 107),Z3951,(R u65 Z443 65)⟩,⟨Z781,(R u98 (R u82 Z2587 82) 98),Z4052,Z781⟩,⟨(R u96 Z1222 96),Z2972,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3758,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1669 1) 34),Z3763,(R u65 Z24 65)⟩,⟨(R u65 Z452 65),(R u34 Z2125 34),Z3963,(R u65 Z452 65)⟩,⟨Z790,(R u119 Z2633 119),Z4059,Z790⟩,⟨Z1235,Z2995,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z128 65),(R u107 Z1790 107),Z3832,(R u65 Z128 65)⟩,⟨Z555,(R u108 (R u107 Z2256 107) 108),Z3983,Z555⟩,⟨Z917,(R u119 Z2727 119),Z4107,Z917⟩,⟨(R u94 (R u82 Z1325 82) 94),(R (R (R Z3201 u30 30) u61 61) u64 64),(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z261,(R u98 Z1932 98),Z3878,Z261⟩,⟨Z646,Z2329,Z4020,Z646⟩,⟨(R u82 Z1008 82),(R u127 (R u119 Z2846 119) 127),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u96 Z1426 96),Z3436,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨Z346,Z2031,Z3923,Z346⟩,⟨(R Z692 u30 30),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4038,(R Z692 u30 30)⟩,⟨Z1158,Z2947,Z1158,Z1158⟩,⟨(R u96 (R u94 Z1530 94) 96),Z3661,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R Z1729 u2 2) 34),Z3786,(R u65 Z28 65)⟩,⟨(R Z509 u66 66),(R u108 (R u98 Z2154 98) 108),Z3969,(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2647,Z4063,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1268,Z3017,Z1268,Z1268⟩⟩,⟨⟨Z158,(R u108 (R u98 Z1827 98) 108),Z3860,Z158⟩,⟨Z565,(R u108 Z2261 108),Z3994,Z565⟩,⟨Z960,Z2755,Z4134,Z960⟩,⟨Z1341,Z3318,Z1341,Z1341⟩⟩,⟨⟨Z307,(R u98 Z1944 98),Z3897,Z307⟩,⟨Z651,Z2345,Z4025,Z651⟩,⟨Z1058,(R u127 (R u119 Z2852 119) 127),Z1058,Z1058⟩,⟨(R u96 Z1437 96),Z3488,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z378,Z2052,Z3933,Z378⟩,⟨Z724,Z2537,Z4043,Z724⟩,⟨(R u119 Z1171 119),(R (R Z2960 u123 123) u125 125),(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z3733,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1737 98),Z3809,(R u65 Z32 65)⟩,⟨Z541,(R u108 (R u107 Z2200 107) 108),Z3975,Z541⟩,⟨(R u18 (R Z900 u2 2) 18),Z2665,Z4086,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1280,(R (R (R Z3094 u44 44) u59 59) u64 64),Z1280,Z1280⟩⟩,⟨⟨(R u1 Z201 1),Z1854,Z3864,(R u1 Z201 1)⟩,⟨(R u108 Z601 108),Z2276,Z4006,(R u108 Z601 108)⟩,⟨Z967,Z2782,Z4146,Z967⟩,⟨(R (R Z1392 u95 95) u123 123),Z3335,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z331,(R (R Z1979 u47 47) u55 55),Z3902,Z331⟩,⟨Z656,Z2369,Z4029,Z656⟩,⟨Z1072,(R (R Z2880 u55 55) u64 64),Z1072,Z1072⟩,⟨(R u94 Z1478 94),Z3496,(R u94 Z1478 94),(R u94 Z1478 94)⟩⟩,⟨⟨Z406,Z2064,Z3944,Z406⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 (R u18 Z2560 18) 34),Z4047,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1213 96),Z2965,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3739,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1746,Z3828,(R u65 Z117 65)⟩,⟨(R u107 Z548 107),(R u108 (R u107 Z2252 107) 108),Z3979,(R u107 Z548 107)⟩,⟨(R u82 Z910 82),Z2691,Z4096,(R u82 Z910 82)⟩,⟨Z1288,Z3177,Z1288,Z1288⟩⟩,⟨⟨(R u65 Z233 65),Z1886,Z3874,(R u65 Z233 65)⟩,⟨Z625,(R (R Z2323 u111 111) u125 125),Z4014,Z625⟩,⟨(R u82 Z997 82),(R u127 (R u119 Z2837 119) 127),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1414,Z3397,Z1414,Z1414⟩⟩,⟨⟨Z340,Z2011,Z3914,Z340⟩,⟨Z660,(R (R (R Z2458 u44 44) u47 47) u64 64),Z4033,Z660⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2912,(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3632,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u107 Z2093 107),Z3952,(R u65 Z446 65)⟩,⟨Z782,(R (R Z2615 u55 55) u59 59),Z4053,Z782⟩,⟨(R u96 Z1223 96),Z2977,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u63 (R u31 Z1573 31) 63),Z3759,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 (R u65 Z1689 65) 98),Z3764,(R u65 Z25 65)⟩,⟨Z460,(R u34 Z2137 34),Z3964,Z460⟩,⟨Z792,Z2636,Z4060,Z792⟩,⟨Z1262,Z2997,Z1262,Z1262⟩⟩,⟨⟨(R u65 Z129 65),(R u107 Z1792 107),Z3833,(R u65 Z129 65)⟩,⟨(R u107 Z556 107),(R u108 (R u107 Z2257 107) 108),Z3984,(R u107 Z556 107)⟩,⟨Z948,(R u119 Z2738 119),Z4110,Z948⟩,⟨(R u82 Z1329 82),(R u94 Z3222 94),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z262,(R u98 Z1936 98),Z3879,Z262⟩,⟨Z647,Z2332,Z4021,Z647⟩,⟨(R u82 Z1009 82),(R u127 (R u119 Z2847 119) 127),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u96 Z1427 96),Z3439,(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨Z349,Z2039,Z3924,Z349⟩,⟨(R Z694 u30 30),Z2488,Z4040,(R Z694 u30 30)⟩,⟨Z1161,Z2948,Z1161,Z1161⟩,⟨(R u96 (R u94 Z1538 94) 96),Z3680,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1731 98),Z3791,(R u65 Z29 65)⟩,⟨(R Z510 u66 66),(R u108 (R u98 Z2157 98) 108),Z3971,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2652,Z4064,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1273,Z3071,Z1273,Z1273⟩⟩,⟨⟨Z159,(R u108 (R u98 Z1836 98) 108),Z3861,Z159⟩,⟨(R Z587 u44 44),(R u108 Z2266 108),Z3998,(R Z587 u44 44)⟩,⟨Z961,Z2761,Z4140,Z961⟩,⟨(R u31 Z1346 31),Z3327,(R u31 Z1346 31),(R u31 Z1346 31)⟩⟩,⟨⟨Z309,(R u98 Z1948 98),Z3899,Z309⟩,⟨Z652,Z2348,Z4026,Z652⟩,⟨Z1063,(R u119 Z2855 119),Z1063,Z1063⟩,⟨(R u96 Z1438 96),Z3489,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨Z379,Z2054,Z3940,Z379⟩,⟨(R (R Z771 u80 80) u95 95),Z2538,Z4044,(R (R Z771 u80 80) u95 95)⟩,⟨(R Z1176 u95 95),(R (R Z2961 u123 123) u125 125),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z3735,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1739 98),Z3823,(R (R u65 Z34 65) u66 66)⟩,⟨Z543,(R u108 (R u107 Z2205 107) 108),Z3976,Z543⟩,⟨(R u82 Z906 82),Z2666,Z4090,(R u82 Z906 82)⟩,⟨Z1282,(R (R (R Z3096 u44 44) u59 59) u64 64),Z1282,Z1282⟩⟩,⟨⟨(R u1 Z207 1),Z1866,Z3866,(R u1 Z207 1)⟩,⟨(R Z612 u80 80),(R (R Z2297 u47 47) u61 61),Z4008,(R Z612 u80 80)⟩,⟨Z970,Z2787,Z4148,Z970⟩,⟨(R (R Z1393 u95 95) u123 123),Z3341,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z332,(R (R Z1982 u47 47) u55 55),Z3905,Z332⟩,⟨Z657,Z2370,Z4030,Z657⟩,⟨Z1074,(R (R Z2881 u55 55) u64 64),Z1074,Z1074⟩,⟨(R u94 Z1479 94),Z3582,(R u94 Z1479 94),(R u94 Z1479 94)⟩⟩,⟨⟨(R u1 Z415 1),Z2070,Z3945,(R u1 Z415 1)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u82 Z2577 82) 98),Z4048,(R (R Z776 u95 95) u111 111)⟩,⟨(R u96 Z1216 96),Z2966,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3741,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1752,Z3829,(R u65 Z125 65)⟩,⟨Z550,(R u108 (R u107 Z2253 107) 108),Z3980,Z550⟩,⟨(R u82 Z912 82),Z2696,Z4098,(R u82 Z912 82)⟩,⟨(R u82 Z1316 82),(R (R Z3198 u61 61) u64 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1888,Z3875,(R u65 Z237 65)⟩,⟨Z627,(R (R Z2325 u111 111) u125 125),Z4016,Z627⟩,⟨(R u82 Z998 82),(R u127 (R u119 Z2840 119) 127),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1416 u32 32),Z3399,(R Z1416 u32 32),(R Z1416 u32 32)⟩⟩,⟨⟨Z341,Z2019,Z3919,Z341⟩,⟨Z664,(R (R Z2459 u47 47) u64 64),Z4034,Z664⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z2934 u59 59) u61 61),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z3637,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩⟩,⟨⟨(R u65 Z447 65),(R u107 Z2102 107),Z3954,(R u65 Z447 65)⟩,⟨Z784,(R (R Z2616 u55 55) u59 59),Z4055,Z784⟩,⟨(R u96 Z1225 96),Z2978,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z3760,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 (R u65 Z1694 65) 98),Z3774,(R u65 Z26 65)⟩,⟨Z472,(R u108 (R u98 Z2145 98) 108),Z3965,Z472⟩,⟨Z795,(R u119 Z2639 119),Z4061,Z795⟩,⟨Z1264,Z3015,Z1264,Z1264⟩⟩,⟨⟨(R u65 Z130 65),Z1795,Z3858,(R u65 Z130 65)⟩,⟨(R u107 Z557 107),(R u108 (R u107 Z2258 107) 108),Z3986,(R u107 Z557 107)⟩,⟨Z951,(R Z2751 u125 125),Z4124,Z951⟩,⟨(R u94 (R u82 Z1331 82) 94),(R (R Z3224 u125 125) u128 128),(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨Z300,(R u98 Z1937 98),Z3881,Z300⟩,⟨Z648,Z2333,Z4022,Z648⟩,⟨(R u82 Z1011 82),(R u127 (R u119 Z2849 119) 127),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u96 Z1432 96),Z3452,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z354,Z2046,Z3927,Z354⟩,⟨(R Z695 u30 30),Z2499,Z4041,(R Z695 u30 30)⟩,⟨(R u119 Z1162 119),Z2958,(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z3682,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1732 98),Z3801,(R u65 Z30 65)⟩,⟨Z512,(R u108 (R u98 Z2158 98) 108),Z3972,Z512⟩,⟨(R u82 (R u65 Z864 65) 82),Z2653,Z4080,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1274,(R (R (R Z3092 u44 44) u59 59) u64 64),Z1274,Z1274⟩⟩,⟨⟨(R Z191 u66 66),(R u108 (R u98 Z1839 98) 108),Z3862,(R Z191 u66 66)⟩,⟨(R Z588 u44 44),(R u108 Z2268 108),Z4000,(R Z588 u44 44)⟩,⟨Z963,Z2767,Z4142,Z963⟩,⟨(R (R Z1389 u95 95) u123 123),Z3328,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z328,Z1958,Z3900,Z328⟩,⟨Z653,Z2357,Z4027,Z653⟩,⟨Z1069,Z2859,Z1069,Z1069⟩,⟨Z1444,Z3493,Z1444,Z1444⟩⟩,⟨⟨(R Z403 u80 80),Z2055,Z3942,(R Z403 u80 80)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2539,Z4045,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1182,(R Z2962 u123 123),Z1182,Z1182⟩,⟨(R u94 Z1551 94),Z3737,(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1742 98),Z3826,Z88⟩,⟨Z544,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3977,Z544⟩,⟨(R u82 Z907 82),Z2678,Z4092,(R u82 Z907 82)⟩,⟨Z1285,(R u108 Z3117 108),Z1285,Z1285⟩⟩,⟨⟨(R u65 Z231 65),Z1867,Z3868,(R u65 Z231 65)⟩,⟨Z618,(R (R Z2299 u47 47) u61 61),Z4010,Z618⟩,⟨(R u18 Z981 18),Z2789,Z4150,(R u18 Z981 18)⟩,⟨Z1394,Z3392,Z1394,Z1394⟩⟩,⟨⟨Z334,(R (R Z1983 u47 47) u55 55),Z3906,Z334⟩,⟨Z658,Z2435,Z4031,Z658⟩,⟨(R u18 Z1095 18),(R (R Z2883 u55 55) u64 64),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u94 Z1481 94),Z3613,(R u94 Z1481 94),(R u94 Z1481 94)⟩⟩,⟨⟨(R u65 Z434 65),Z2083,Z3948,(R u65 Z434 65)⟩,⟨Z778,(R u98 (R u82 Z2583 82) 98),Z4049,Z778⟩,⟨(R u96 Z1217 96),Z2971,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3756,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1765,Z3830,(R u65 Z126 65)⟩,⟨(R u107 Z551 107),(R u108 (R u107 Z2254 107) 108),Z3981,(R u107 Z551 107)⟩,⟨(R u82 Z914 82),Z2699,Z4100,(R u82 Z914 82)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R (R (R Z3199 u30 30) u61 61) u64 64),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨(R u65 Z238 65),Z1901,Z3876,(R u65 Z238 65)⟩,⟨Z628,(R (R Z2326 u111 111) u125 125),Z4017,Z628⟩,⟨(R u82 Z1000 82),(R u127 (R u119 Z2841 119) 127),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u96 Z1421 96),Z3417,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z343,Z2020,Z3921,Z343⟩,⟨Z666,(R (R (R Z2460 u44 44) u47 47) u64 64),Z4036,Z666⟩,⟨Z1129,(R (R Z2935 u59 59) u61 61),Z1129,Z1129⟩,⟨(R u96 (R u94 Z1528 94) 96),Z3639,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩⟩,⟨⟨(R u65 Z449 65),(R u107 Z2106 107),Z3960,(R u65 Z449 65)⟩,⟨Z786,Z2630,Z4056,Z786⟩,⟨(R u96 Z1226 96),Z2984,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3761,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
