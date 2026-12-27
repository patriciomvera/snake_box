import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (lf 155655) (lf 33539064438813) (lf 139104127639757) (lf 16241279077)) (node (lf 15944596496403) (lf 58829979639883) (lf 3178773) (lf 15944596496403)) (node (lf 123705863938201) (lf 16443416725) (lf 10469269532) (lf 123705863938201)) (node (lf 35737416622097) (lf 1843407) (lf 113262180548666) (lf 35737416622097))) (node (node (lf 11208417415) (lf 106115490054304) (lf 63228495937586) (lf 11208417415)) (node (lf 118209782145159) (lf 1695823) (lf 3318163) (lf 118209782145159)) (node (lf 12282355879) (lf 66526963769431) (lf 12214255646) (lf 12282355879)) (node (lf 133603213598867) (lf 63229100089443) (lf 128655746220096) (lf 133603213598867))) (node (node (lf 13624500363) (lf 1745097) (lf 136355885498580) (lf 13624500363)) (node (lf 7969822190145161560200) (lf 12396644407632368042000) (lf 85771570872336) (lf 7969822190145161560200)) (node (lf 1908921) (lf 123709622395033) (lf 737315) (lf 1908921)) (node (lf 31339772813337) (lf 57181517430822) (lf 16644595832) (lf 31339772813337))) (node (node (lf 1187857) (lf 127008023044231) (lf 139104597410012) (lf 1187857)) (node (lf 121508719730837) (lf 102158438002440724053245970) (lf 10200834072) (lf 121508719730837)) (node (lf 3288703019) (lf 68725987057693) (lf 133052584837166) (lf 3288703019)) (node (lf 1116998273120780440) (lf 1925227) (lf 133055269191766) (lf 1116998273120780440)))) (node (node (node (lf 1597575) (lf 139100906021021) (lf 15906709681) (lf 133056342933606)) (node (lf 117108525703317) (lf 129206509478091) (lf 3326251) (lf 117108525703317)) (node (lf 123708011454617) (lf 48384350765078) (lf 10469531676) (lf 123708011454617)) (node (lf 12953460911) (lf 6510321753) (lf 128655343566906) (lf 12953460911))) (node (node (lf 40133852274697) (lf 614467) (lf 134156727894226) (lf 40133852274697)) (node (lf 1253401) (lf 43985767284750) (lf 3178857) (lf 1253401)) (node (lf 15503646887) (lf 66526963769369) (lf 13825064990) (lf 15503646887)) (node (lf 133053390676114) (lf 133606435250403) (lf 13826023502) (lf 133053390676114))) (node (node (lf 112710479093899) (lf 47834058006599) (lf 136905641238745) (lf 112710479093899)) (node (lf 50031738724379) (lf 14027448465) (lf 105562780467216) (lf 50031738724379)) (node (lf 32438747504683) (lf 8265118743802991411352) (lf 16643981347) (lf 32438747504683)) (node (lf 66524279119897) (lf 1044962122311188646) (lf 13825163342) (lf 66524279119897))) (node (node (lf 6493974569610265067656) (lf 7047028807) (lf 1024121) (lf 6493974569610265067656)) (node (lf 8117414155484147122316) (lf 5973385299) (lf 105563317338136) (lf 8117414155484147122316)) (node (lf 1433647) (lf 123709890928797) (lf 105565330604086) (lf 1433647)) (node (lf 32989308665882) (lf 58830449360938) (lf 827482) (lf 32989308665882)))) (node (node (node (lf 106662426919046) (lf 138551150198940) (lf 15839592624) (lf 136355146301546)) (node (lf 30238650343447) (lf 14832738507) (lf 3195205) (lf 30238650343447)) (node (lf 1008911880453030032) (lf 119311441748119) (lf 123155772080156) (lf 1008911880453030032)) (node (lf 12953460881) (lf 15101304993) (lf 12885450816) (lf 12953460881))) (node (node (lf 2730307288387953983499) (lf 1663171) (lf 2007157) (lf 2730307288387953983499)) (node (lf 119307280507029) (lf 14027448519) (lf 3309933) (lf 119307280507029)) (node (lf 1450151) (lf 136904298930391) (lf 15435874334) (lf 1450151)) (node (lf 30790016974870) (lf 827491) (lf 1597530) (lf 30790016974870))) (node (node (lf 25840603766799) (lf 56630151012359) (lf 136905574121656) (lf 25840603766799)) (node (lf 102814874558603) (lf 14027399313) (lf 123154966773776) (lf 102814874558603)) (node (lf 58827026554891) (lf 50583642390554) (lf 105564793733166) (lf 58827026554891)) (node (lf 136902151184567) (lf 1621361843598295112) (lf 133054732320846) (lf 136902151184567))) (node (node (lf 5570453523) (lf 15638012103) (lf 991297) (lf 5570453523)) (node (lf 35736342749209) (lf 14564368595) (lf 123155503644696) (lf 35736342749209)) (node (lf 26391433494542) (lf 139103053717661) (lf 12214550582) (lf 26391433494542)) (node (lf 103366643826858) (lf 129758144512170) (lf 16912449626) (lf 103366643826858)))) (node (node (node (lf 2582715319200744800263) (lf 292766964886405152) (lf 1990771) (lf 138555109113976)) (node (lf 100615582834835) (lf 15906513101) (lf 3162439) (lf 100615582834835)) (node (lf 1368103) (lf 14430134423) (lf 133051376877596) (lf 1368103)) (node (lf 63225878470707) (lf 123709890896033) (lf 12885639232) (lf 63225878470707))) (node (node (lf 11476787339) (lf 1646787) (lf 136905641320661) (lf 11476787339)) (node (lf 6789122479188201341064) (lf 1712209) (lf 3187075) (lf 6789122479188201341064)) (node (lf 1515697) (lf 136904298930389) (lf 16912449566) (lf 1515697)) (node (lf 101167352135830) (lf 1892455) (lf 15705071722) (lf 101167352135830))) (node (node (lf 96216999387275) (lf 127008023060679) (lf 2072701) (lf 96216999387275)) (node (lf 3394345040695296950284) (lf 50033618231379) (lf 136349106503696) (lf 3394345040695296950284)) (node (lf 129205167022219) (lf 53332555816989) (lf 11677679662) (lf 129205167022219)) (node (lf 12953526425) (lf 16712016103) (lf 123159664394326) (lf 12953526425))) (node (node (lf 12013723795) (lf 8560262142083443769480) (lf 3187075) (lf 12013723795)) (node (lf 18143888220177) (lf 16443449557) (lf 133051108442136) (lf 18143888220177)) (node (lf 96768768655502) (lf 1135030266232471708) (lf 136351656640566) (lf 96768768655502)) (node (lf 1548349) (lf 1941613) (lf 133055940280416) (lf 1548349))))) (node (node (node (node (lf 9518817198302440800262) (lf 68723570860061) (lf 16980484301) (lf 16643981413)) (node (lf 46731190542357) (lf 50033081278475) (lf 3178789) (lf 46731190542357)) (node (lf 106113677893777) (lf 1761367) (lf 95667980976156) (lf 106113677893777)) (node (lf 12953460911) (lf 1761487) (lf 117660227125306) (lf 12953460911))) (node (node (lf 13356032135) (lf 106115489988768) (lf 134706483716275) (lf 13356032135)) (node (lf 819738705199775878) (lf 44535523139655) (lf 3162467) (lf 819738705199775878)) (node (lf 11745419399) (lf 53332287348761) (lf 12482723870) (lf 11745419399)) (node (lf 102266796662930) (lf 106993846205060452603936802) (lf 133053792796736) (lf 102266796662930))) (node (node (lf 15944059559947) (lf 1745101) (lf 138554908754132) (lf 15944059559947)) (node (lf 1269787) (lf 14027448525) (lf 9663922192) (lf 1269787)) (node (lf 1908873) (lf 136904298930329) (lf 15033172003) (lf 1908873)) (node (lf 35737953558553) (lf 56631426072614) (lf 16912449603) (lf 35737953558553))) (node (node (lf 44531361882121) (lf 7896134315035445444742) (lf 139104597409980) (lf 44531361882121)) (node (lf 8117288054694580748428) (lf 133605092925651) (lf 95667712540696) (lf 8117288054694580748428)) (node (lf 4094009387) (lf 105181121531399715726983244) (lf 136351119769646) (lf 4094009387)) (node (lf 1531963) (lf 59380809351242) (lf 136353804124246) (lf 1531963)))) (node (node (node (lf 1204363) (lf 139101174472861) (lf 15906513073) (lf 136354877866086)) (node (lf 116558434312338) (lf 927853687049044106) (lf 3211577) (lf 116558434312338)) (node (lf 123708011454609) (lf 48384350666774) (lf 113260167282716) (lf 123708011454609)) (node (lf 12953460881) (lf 436899747296051232) (lf 133053390143546) (lf 12953460881))) (node (node (lf 10268844169) (lf 680003) (lf 134156727894194) (lf 10268844169)) (node (lf 3246771085906328846344) (lf 43435675926542) (lf 3211625) (lf 3246771085906328846344)) (node (lf 15503515783) (lf 136903762043093) (lf 14362001438) (lf 15503515783)) (node (lf 3825639475) (lf 128658297348290) (lf 14362001475) (lf 3825639475))) (node (node (lf 112159850864778) (lf 56630151028807) (lf 136905641238713) (lf 112159850864778)) (node (lf 50029859659787) (lf 15101206733) (lf 113259361976336) (lf 50029859659787)) (node (lf 58827026571307) (lf 9150593986187708924056) (lf 16912449571) (lf 58827026571307)) (node (lf 11511308769138242387992) (lf 127558852591782) (lf 123159127523406) (lf 11511308769138242387992))) (node (node (lf 7674638247921714299016) (lf 7047094345) (lf 1024097) (lf 7674638247921714299016)) (node (lf 8117414157133615890572) (lf 6241820755) (lf 113259898847256) (lf 8117414157133615890572)) (node (lf 26941189349415) (lf 139103322218701) (lf 13087719478) (lf 26941189349415)) (node (lf 32989308600346) (lf 130307900334251) (lf 15704342618) (lf 32989308600346)))) (node (node (node (lf 1105927) (lf 1581121) (lf 15839396016) (lf 138554169589866)) (node (lf 47830836387863) (lf 15906480331) (lf 3227973) (lf 47830836387863)) (node (lf 352291) (lf 14564384967) (lf 10469810204) (lf 352291)) (node (lf 1466419) (lf 15101272273) (lf 13087801408) (lf 1466419))) (node (node (lf 10403029131) (lf 1728707) (lf 68727597867123) (lf 10403029131)) (node (lf 88520954929289) (lf 114912858267791) (lf 3342701) (lf 88520954929289)) (node (lf 1515687) (lf 136903762043081) (lf 15704342558) (lf 1515687)) (node (lf 30790016876566) (lf 860261) (lf 15033172035) (lf 30790016876566))) (node (node (lf 43432789811215) (lf 98531217785703672605851654) (lf 136905573990584) (lf 43432789811215)) (node (lf 85772310036618) (lf 15101206673) (lf 126453501706256) (lf 85772310036618)) (node (lf 90068884478223274941366282) (lf 50033282596890) (lf 13087653934) (lf 90068884478223274941366282)) (node (lf 12416639129) (lf 16712016103) (lf 136353267253326) (lf 12416639129))) (node (node (lf 10403094675) (lf 14564335817) (lf 794689) (lf 10403094675)) (node (lf 35736342749201) (lf 14832804051) (lf 10201374744) (lf 35736342749201)) (node (lf 25841342136334) (lf 139103053652125) (lf 123157516910646) (lf 25841342136334)) (node (lf 103366643826842) (lf 129758144315562) (lf 15033213024) (lf 103366643826842)))) (node (node (node (lf 11208302727) (lf 106115557105825) (lf 63779392733266) (lf 11208302727)) (node (lf 100615582834823) (lf 15906611405) (lf 3244369) (lf 100615582834823)) (node (lf 30239724199943) (lf 972895731106496662) (lf 136349911810076) (lf 30239724199943)) (node (lf 102816619585683) (lf 123709622460577) (lf 123158187999296) (lf 102816619585683))) (node (node (lf 13624270987) (lf 1679555) (lf 139104664576213) (lf 13624270987)) (node (lf 7969822190145161576596) (lf 44535523155985) (lf 3219847) (lf 7969822190145161576596)) (node (lf 1450121) (lf 123709622493337) (lf 12214255651) (lf 1450121)) (node (lf 101167352037526) (lf 56631493189671) (lf 16241279043) (lf 101167352037526))) (node (node (lf 927820697673220230) (lf 127007083520135) (lf 139104664527069) (lf 927820697673220230)) (node (lf 121506840682651) (lf 47834460741651) (lf 138548129792016) (lf 121506840682651)) (node (lf 102266259726474) (lf 51133398294557) (lf 123156980039726) (lf 102266259726474)) (node (lf 16711688377) (lf 16712016073) (lf 14362124374) (lf 16711688377))) (node (node (lf 14161207443) (lf 1663051) (lf 3293443) (lf 14161207443)) (node (lf 53330676293649) (lf 14564368533) (lf 136349643374616) (lf 53330676293649)) (node (lf 96218677297294) (lf 1135030266232406172) (lf 138550679928886) (lf 96218677297294)) (node (lf 35738222026805) (lf 13429788191944442740780) (lf 136354475212896) (lf 35738222026805))))) (node (node (node (node (lf 1138823) (lf 106115557187741) (lf 138554371817676) (lf 16912449637)) (node (lf 10182981059645553156114) (lf 58829174300683) (lf 3195173) (lf 10182981059645553156114)) (node (lf 123708011454621) (lf 48934106587207) (lf 102265050841116) (lf 123708011454621)) (node (lf 11879702673) (lf 15034138830) (lf 12482986042) (lf 11879702673))) (node (node (lf 7305658333200028598407) (lf 106115221553312) (lf 134706483585203) (lf 7305658333200028598407)) (node (lf 963853893275631750) (lf 43985767317574) (lf 3309923) (lf 963853893275631750)) (node (lf 15503581351) (lf 48934106505241) (lf 12885426206) (lf 15503581351)) (node (lf 133053390700723) (lf 106994141352965631956762658) (lf 136352327729216) (lf 133053390700723))) (node (node (lf 24740957921293) (lf 116561924391106) (lf 138555110105300) (lf 24740957921293)) (node (lf 32437673631771) (lf 14027448521) (lf 95667175669776) (lf 32437673631771)) (node (lf 1044936280432230536) (lf 136903761928345) (lf 15704342563) (lf 1044936280432230536)) (node (lf 66524816023607) (lf 127558852821190) (lf 16913031292) (lf 66524816023607))) (node (node (lf 2951695242168969052172) (lf 8486430125394151096454) (lf 139104597278908) (lf 2951695242168969052172)) (node (lf 8117414157133615939732) (lf 133605092909203) (lf 100065759117336) (lf 8117414157133615939732)) (node (lf 7315234859) (lf 105181121531399715324264476) (lf 138550143057966) (lf 7315234859)) (node (lf 33539064487979) (lf 59380809351210) (lf 138552827412566) (lf 33539064487979)))) (node (node (node (lf 1597579) (lf 105565801365660) (lf 15638077617) (lf 138553901154406)) (node (lf 116558702747794) (lf 7315529805) (lf 3350935) (lf 116558702747794)) (node (lf 1008894837687255184) (lf 47834259308566) (lf 117658213859356) (lf 1008894837687255184)) (node (lf 1581233) (lf 15101305049) (lf 136351925076026) (lf 1581233))) (node (node (lf 13490069641) (lf 811075) (lf 134156727763122) (lf 13490069641)) (node (lf 3246879176145877778452) (lf 14027448523) (lf 3309929) (lf 3246879176145877778452)) (node (lf 100617059360903) (lf 119311441764505) (lf 737310) (lf 100617059360903)) (node (lf 3557187605) (lf 133056343859394) (lf 14362894422) (lf 3557187605))) (node (node (lf 112160656171146) (lf 56630687948871) (lf 136905641107641) (lf 112160656171146)) (node (lf 50031738740763) (lf 14027432081) (lf 117657408552976) (lf 50031738740763)) (node (lf 32438747488267) (lf 50033349713947) (lf 100067235512366) (lf 32438747488267)) (node (lf 12953526455) (lf 127008761233574) (lf 126457662455886) (lf 12953526455))) (node (node (lf 7674638256168252833928) (lf 14027399367) (lf 1024065) (lf 7674638256168252833928)) (node (lf 1318945) (lf 7852433491) (lf 117657945423896) (lf 1318945)) (node (lf 26391433527334) (lf 123709890863261) (lf 113261912113206) (lf 26391433527334)) (node (lf 32438948806682) (lf 130307900137643) (lf 16241279066) (lf 32438948806682)))) (node (node (node (lf 4764803079) (lf 4362575929) (lf 15570960560) (lf 136355683172466)) (node (lf 47832447000599) (lf 13758980237) (lf 3293509) (lf 47832447000599)) (node (lf 811043) (lf 14564384919) (lf 126454307012636) (lf 811043)) (node (lf 32439284441139) (lf 15101272225) (lf 113262583201856) (lf 32439284441139))) (node (node (lf 13624254603) (lf 1859779) (lf 112434676557187076642734132) (lf 13624254603)) (node (lf 119307817394327) (lf 14027448463) (lf 3342709) (lf 119307817394327)) (node (lf 1368201) (lf 119311441666201) (lf 16241279006) (lf 1368201)) (node (lf 30239925518358) (lf 893029) (lf 15033983072) (lf 30239925518358))) (node (node (lf 43433863553039) (lf 98531217821732469624815622) (lf 136904768684216) (lf 43433863553039)) (node (lf 102264984453258) (lf 8265082710607389065360) (lf 128652524994576) (lf 102264984453258)) (node (lf 102816082649227) (lf 1810525) (lf 113261375242286) (lf 102816082649227)) (node (lf 16711622839) (lf 15638257865) (lf 138552290541646) (lf 16711622839))) (node (node (lf 12013707411) (lf 15638077641) (lf 1729450434685042752) (lf 12013707411)) (node (lf 53328528793617) (lf 16443416787) (lf 126454038577176) (lf 53328528793617)) (node (lf 96768768688294) (lf 1135030266232471756) (lf 12214640694) (lf 96768768688294)) (node (lf 103366643761306) (lf 1062978719843958954) (lf 126458870415456) (lf 103366643761306)))) (node (node (node (lf 10134610055) (lf 106115288670369) (lf 63779392733234) (lf 10134610055)) (node (lf 118209782161559) (lf 14832738445) (lf 3162451) (lf 118209782161559)) (node (lf 56628540203047) (lf 1777753) (lf 138548935098396) (lf 56628540203047)) (node (lf 133603213631667) (lf 1013430876934635680) (lf 12885729344) (lf 133603213631667))) (node (node (lf 11476885643) (lf 1745091) (lf 139104933028053) (lf 11476885643)) (node (lf 7969822186296669536392) (lf 44535523123217) (lf 3309953) (lf 7969822186296669536392)) (node (lf 1908913) (lf 136903762026649) (lf 12885426211) (lf 1908913)) (node (lf 100617260679318) (lf 57181517660230) (lf 16241942642) (lf 100617260679318))) (node (node (lf 927837190414786698) (lf 127008023109831) (lf 139104664527037) (lf 927837190414786698)) (node (lf 103914386186381) (lf 63228026216531) (lf 85772107743256) (lf 103914386186381)) (node (lf 128654538793098) (lf 51133398229021) (lf 126455514972206) (lf 128654538793098)) (node (lf 136902151184537) (lf 2040041) (lf 126458199326806) (lf 136902151184537))) (node (node (lf 12013756563) (lf 50033081294923) (lf 3350935) (lf 12013756563)) (node (lf 88521223381137) (lf 16443482325) (lf 138548666662936) (lf 88521223381137)) (node (lf 1450033) (lf 1135028616360984732) (lf 105565599039546) (lf 1450033)) (node (lf 35738222026781) (lf 16980484331) (lf 138553498501216) (lf 35738222026781))))) (node (node (node (node (lf 1204359) (lf 139101174472891) (lf 15906709713) (lf 128658296356966)) (node (lf 86321931657363) (lf 58829979607051) (lf 3326245) (lf 86321931657363)) (node (lf 106113677861009) (lf 48384350765126) (lf 105563585773596) (lf 106113677861009)) (node (lf 1450159) (lf 1843297) (lf 123157785346106) (lf 1450159))) (node (node (lf 13745036271623) (lf 581699) (lf 133605898215603) (lf 13745036271623)) (node (lf 963870385950048390) (lf 43985767317518) (lf 3342691) (lf 963870385950048390)) (node (lf 12282290311) (lf 66526426882073) (lf 1597470) (lf 12282290311)) (node (lf 133053122240658) (lf 106994141370980030466244642) (lf 138551351017536) (lf 133053122240658))) (node (node (lf 9887797121271134789642) (lf 1630279) (lf 2039929) (lf 9887797121271134789642)) (node (lf 50029859676187) (lf 15101206735) (lf 100065222246416) (lf 50029859676187)) (node (lf 1400875) (lf 9150593986187843240136) (lf 16241279011) (lf 1400875)) (node (lf 66524279136281) (lf 127558852821158) (lf 117661569302606) (lf 66524279136281))) (node (node (lf 114909770817679) (lf 8486466154191170060422) (lf 139104060407996) (lf 114909770817679)) (node (lf 8117414157133615939724) (lf 963886882651390098) (lf 102264782405656) (lf 8117414157133615939724)) (node (lf 4094042157) (lf 139103322218709) (lf 102266795671606) (lf 4094042157)) (node (lf 32989308665898) (lf 59380809154602) (lf 15033172058) (lf 32989308665898)))) (node (node (node (lf 1597587) (lf 1135012671898730652) (lf 15839592656) (lf 133056611369066)) (node (lf 1237015) (lf 14027432139) (lf 3178821) (lf 1237015)) (node (lf 1008911880453062800) (lf 14564384979) (lf 10469720092) (lf 1008911880453062800)) (node (lf 1450129) (lf 15101305041) (lf 138550948364346) (lf 1450129))) (node (node (lf 13490135177) (lf 1630403) (lf 133605831098546) (lf 13490135177)) (node (lf 3246879176145877778440) (lf 114912858300559) (lf 3342697) (lf 3246879176145877778440)) (node (lf 127005875364007) (lf 123709622509769) (lf 15033171998) (lf 127005875364007)) (node (lf 1499191) (lf 133056612294850) (lf 737347) (lf 1499191))) (node (node (lf 1171471) (lf 47834057990151) (lf 136905574121688) (lf 1171471)) (node (lf 102814874558611) (lf 15101206729) (lf 9664413712) (lf 102814874558611)) (node (lf 58827831894059) (lf 50583642456090) (lf 102266258800686) (lf 58827831894059)) (node (lf 106115288719513) (lf 1908841) (lf 128656685744206) (lf 106115288719513))) (node (node (lf 5570207763) (lf 14564270279) (lf 991329) (lf 5570207763)) (node (lf 35736342749213) (lf 5704933397) (lf 10201284632) (lf 35736342749213)) (node (lf 26391433527310) (lf 139103322218653) (lf 117659958689846) (lf 26391433527310)) (node (lf 103916399648939) (lf 129758144512202) (lf 16643981402) (lf 103916399648939)))) (node (node (node (lf 1543626759) (lf 4362575921) (lf 129757943038128) (lf 138554706460786)) (node (lf 47832447049751) (lf 14832771277) (lf 3342661) (lf 47832447049751)) (node (lf 1315106070263595042) (lf 14430134471) (lf 128653330300956) (lf 1315106070263595042)) (node (lf 32439284424723) (lf 15101206689) (lf 117660629778496) (lf 32439284424723))) (node (node (lf 10403045515) (lf 11953940565911115726914) (lf 139104933028083) (lf 10403045515)) (node (lf 119309428072601) (lf 936862535504150670) (lf 3252619) (lf 119309428072601)) (node (lf 1908903) (lf 136903762043033) (lf 16643981342) (lf 1908903)) (node (lf 101167352135846) (lf 958565) (lf 15436636262) (lf 101167352135846))) (node (node (lf 43433863667727) (lf 127007486189767) (lf 1121530463204868280) (lf 43433863667727)) (node (lf 1286173) (lf 1728595) (lf 133050571571216) (lf 1286173)) (node (lf 129205167055019) (lf 68725987057755) (lf 117659421818926) (lf 129205167055019)) (node (lf 136901614297241) (lf 1908967) (lf 14362034262) (lf 136901614297241))) (node (node (lf 10403111059) (lf 15638143177) (lf 3162371) (lf 10403111059)) (node (lf 53330676293663) (lf 14832836821) (lf 128653061865496) (lf 53330676293663)) (node (lf 96768768688270) (lf 1008927826794610844) (lf 133053121708086) (lf 96768768688270)) (node (lf 102816283967642) (lf 129207784521898) (lf 128657893703776) (lf 102816283967642)))) (node (node (node (lf 11208351879) (lf 106115490054320) (lf 63779392602162) (lf 11208351879)) (node (lf 118209782145171) (lf 15906480269) (lf 3244381) (lf 118209782145171)) (node (lf 56628003266567) (lf 48934106603545) (lf 11677319198) (lf 56628003266567)) (node (lf 133602945163411) (lf 1859683) (lf 126456722931776) (lf 133602945163411))) (node (node (lf 13624369291) (lf 1679561) (lf 138555110105330) (lf 13624369291)) (node (lf 7969822190145161576584) (lf 53331750412305) (lf 83572547584016) (lf 7969822190145161576584)) (node (lf 1515657) (lf 136904298930377) (lf 14362001443) (lf 1515657)) (node (lf 1515577) (lf 57181517660198) (lf 16643981379) (lf 1515577))) (node (node (lf 927837190414786694) (lf 127007486173319) (lf 139104127525053) (lf 927837190414786694)) (node (lf 121508719763613) (lf 50033618214931) (lf 10200793112) (lf 121508719763613)) (node (lf 128655344099466) (lf 68725718605853) (lf 128654538260526) (lf 128655344099466)) (node (lf 16711622809) (lf 1908937) (lf 128657222615126) (lf 16711622809))) (node (node (lf 14161436819) (lf 58829174317131) (lf 3326221) (lf 14161436819)) (node (lf 106113677893785) (lf 14832803989) (lf 10469228572) (lf 106113677893785)) (node (lf 26941189365777) (lf 1843415) (lf 13087752250) (lf 26941189365777)) (node (lf 33539064504349) (lf 15906726093) (lf 15704342629) (lf 33539064504349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ba30dc2730489 0x4741e1461d80a2 0x1886139834a8c3f 0x6e219ac3350489) (w 0xfba311c1bd0266 0x5ea312c231046a 0x4740b6462782ae 0x18ae0ce81f08c53)) (q (w 0x5ba316c0990371 0x3cc268462f829e 0x684008463181ee 0x99416182448c67) (w 0xff4207463584da 0x18e61e984108c6f 0x10b231dc33708a9 0xf6c227463d886e))) (q (q (w 0xdc421b82450c7f 0x164c2d285a306e6 0x63411246418b4e 0x191623985248c87) (w 0x191e08080ff0a5e 0x19262be84730b0d 0x1662325c46d0bf9 0x42326c5e708e6)) (q (w 0x844110464f8b6a 0x8dc23e84968ca3 0xd9c1224653890e 0xcb419a465586d6) (w 0xcd60978174865b 0x195e1d883b507c5 0x178a2b5c56b0021 0x19662cb856f038a)))) (q (q (q (w 0x15cc2cd81c50bf5 0x122c25d8484838b 0x60c2b24485822e 0x196e24782368917) (w 0x11f608b847d090d 0x114a243c03702f5 0x197e1a1865d886e 0x7c2330c13708a9)) (q (w 0xfca331c1f3007a 0x62410f466582ae 0x19a621b842a8ccf 0x14e2335c2cf0ca9) (w 0x19ac29c466d88d2 0x11b423485a48cd7 0x19c61e9860c8cdf 0x17ea339c3d30bb9))) (q (q (w 0x14da33ac46b08d2 0x169233bc52f08de 0x17ea33cc59b08de 0x19e633c847308e2) (w 0x49433dc3d70795 0x19fe23785788cfb 0x38404646818ae6 0xaa42aa40e185fe)) (q (w 0x8bc11a83cc85ff 0xc2c15485c68d07 0x55424381f48d0b 0x14d41d08532890f) (w 0x144406385e68d0f 0x17d4237860a8d13 0x18d631a84148d17 0x5e2346c1370829))))) (q (q (q (q (w 0x6e2347c1210306 0x10520cdc0990336 0x179a348c27304ee 0x1a4e28885fd06be) (w 0x7aa34ac0950365 0x6640f44697829e 0x104414c84048d33 0x1a760a0869b882a)) (q (w 0x120c34fc4b908ed 0x6ca241c1170006 0x1a8e27886a18122 0x11de23c84770005) (w 0x79a23cc1930369 0x71c0d946a58332 0x1aa60c981b08d4f 0x634355c211043d))) (q (q (w 0x16340a785628d5b 0xb1616282448d5f 0x1072358c3fd07e1 0xff423046b38862) (w 0x1ade08e81708d6b 0x6c235cc0910361 0x7e40f446bb8332 0x1afe21884628d7b)) (q (w 0x7aa360c1cd043d 0xfe423346c383f2 0xf5420746c583f2 0x1b2617e84668d8f) (w 0x127624784b90939 0x6d2365c20708c9 0x113c2d246cd811e 0x104a219c4310866)))) (q (q (q (w 0x9122d2c40f027a 0x9bc12246cf867e 0x1b4e221844e8da3 0x107a36ac05502dd) (w 0xe7c1f146d78332 0xc34f848e8db3 0xa4013848f846e 0x2b405780830102)) (q (w 0x65c241408181f2 0x4e4110469f832a 0xb3c12246db8446 0x1b7e1cf842a8dbb) (w 0x45a370c19d0379 0xbe423041178ca6 0x1b8e21b84608ca7 0x169a016c02d0489))) (q (q (w 0xdea372c46b08e6 0x10a21bcc3790486 0x504229437b85fa 0x67421746e7889e) (w 0x9f4141848e8dd3 0x1bb606281ea8dd7 0x1052377c18d0821 0x3fc11046f187a6)) (q (w 0x1bd606683508de7 0x123e16f82d9091d 0xcee1a0833b0489 0x1b721a0c3390d9d) (w 0x31c1a846cf8596 0xa041f446dd8502 0x1be619083068def 0xf3237dc1310829)))))) (q (q (q (q (q (w 0xea437ec3c5026e 0x1c0623785628dff 0xc2a381c1910449 0x14c1554705812a) (w 0x1aa42164707898a 0x1c2615f82a68d53 0x11a4385c3fd0ac9 0x1c3e04b830a8e1b)) (q (w 0xf1a385c46b0e15 0x1c4e094871187ae 0x1b9c1a0870b0ab5 0x154c38685630872) (w 0x934185470b8486 0x1c5e0ec87028e2b 0x6ea38cc2090a05 0x1c76093871b83a6))) (q (q (w 0x1b8238fc2050de5 0x125c11b4127824e 0x1b8610586f2892f 0x4ae1d4812b0e21) (w 0x1142390c407089d 0x564319472387ba 0x1c9e1af85028e4b 0x892394c39f0779)) (q (w 0x504112472b83b2 0x1cbe08482208e5b 0x1152398c18d043d 0x99c15b4733863a) (w 0x24c18542678706 0xc741a184e3056f 0x1cde1ff82448e6b 0xd3a385c5530e16)))) (q (q (q (w 0x9341834739819a 0x1cf60e681b68e77 0x115239fc6e70ac5 0x1d061ec83c70266) (w 0x1d0e1ec8129078d 0x98a249c493046d 0x1d161e283c70046 0x113a3a3c0cd03d5)) (q (w 0xf5c3a2474987a6 0x1d3606681ec8e97 0x8da3a7c1d70375 0x11142144495892a) (w 0x1d4e1e883bc8ea3 0xa5c3aac3dd081d 0x11ac2b247578dc6 0x1c2c2a982450eae))) (q (q (w 0xb2c3aa47578ab6 0x154c122870b0eae 0x31c38c854e8eaf 0x1c042ad4719819a) (w 0x1c2c3ab85a50d9e 0x14c15447018aa6 0x127624e82368eaf 0xef23acc0970361)) (q (w 0x3241a8475b849a 0x1b8c17b86e68ebb 0xd04373475f8aca 0x90c2a9846b0ab6) (w 0x1c2c21c875f0872 0x104145475f8e02 0x11823b0c3f107de 0x1d9621d876386ce))))) (q (q (q (q (w 0x11a423785650ab6 0x1da60fc821e8ecf 0x1c043af87670ac5 0x195423047018e16) (w 0x1d7e1ec87448e17 0xd3a3b3c3d3081d 0x840db476b818e 0x14c262476d8372)) (q (w 0x1dc60e884528edf 0x2321d6c2350759 0x8cc173477380ea 0x98e117826285cf) (w 0x992145c2310515 0x44c0a94265845e 0x956113825482a7 0x10d21d9c3b307a1))) (q (q (w 0xed41fd43b7876e 0xb8611582e0876b 0xe92129c22704a5 0x4541d143a5822a) (w 0x45608a83a68747 0x19aa1d3c09b0e39 0x8a437543d18a4e 0x10d6115848e87f7)) (q (w 0xa247c22f0c69 0x124411b400388f6 0x11d625e8474846f 0x126223dc4b90945) (w 0x12ec11b44918972 0x124e25b8492846f 0x1252001c4a10005 0x123423f44958942)))) (q (q (q (w 0x1226246848888ff 0xe8a1d2c22d0749 0x8b408a43a3845a 0x8b61d883a4822b) (w 0x4521d1c3b10745 0x8d41d541158762 0xec611a8010874b 0x42246c5270021)) (q (w 0x170400844998b6e 0x128e2dc80108943 0x12de1f7828f0b49 0x12e62a680970619) (w 0x1fc008826105cd 0xb9c03f842a8977 0xa6c20944bd8852 0x18d601e815c8b6f))) (q (q (w 0x34a335c07b0c45 0x7a2375c1f3007a 0xa041a9471d819a 0x2541844775819a) (w 0x1de620185a48eef 0x10ba1bdc2f306f5 0x140a17ac42b05ea 0x15541aa836d0dba)) (q (w 0x1dee2ac851f0702 0x10e42b284690ac5 0x1c641a9477d8876 0x1cfc234856508ca) (w 0x1df421482d705e2 0x154c1d5824506f6 0xe042aa82810a3e 0x1cfe380855f0ab2))))))) (q (q (q (q (q (q (w 0x1cfc380877b0abd 0x111c3bc87508ef7 0x42c383477f8486 0x1c1c39a839c8e0f) (w 0x10dc2b2846d0aa2 0xeac214877f0ac6 0x1564140851f0aa6 0x155412687010abe)) (q (w 0x15741bf85570702 0xeae3bd873f0596 0xb9c03f866b0971 0x1cfc12183ab05ae) (w 0x155c2aa851f049a 0xeae2ae837f0702 0x1d22202c405081d 0xd7c36e44b98872))) (q (q (w 0xb4c3b782a68cd7 0x1ec17347078572 0x1cd609c845480f7 0x1b6239fc1d90441) (w 0xf4c207874507f2 0x1dbe08c83ca8db3 0x18d60f9863503e1 0x7a41f181930dbd)) (q (w 0x153e0fc82070a9e 0x1da236fc20708cd 0x12e42b14769837e 0xbdc1b3856508d2) (w 0x12e619c84b88ef7 0xe723bfc4690ac6 0x1c642a747078e0e 0xe042aa851f0502)))) (q (q (q (w 0x154438583f90abe 0x1c0425c856308e2 0x15943be877b08ca 0xeac2a982450efe) (w 0xf5c207454f8ab2 0xeac23485650806 0x158a38cc54f0596 0x156414087190db2)) (q (w 0x154c1bf83810aaa 0xb2c1d587010abe 0xe8420d454f8a9e 0x1c0616e876a8db3) (w 0x6fc11047198a3e 0xc9c04983088ed7 0x138c28f82dd0ef7 0x7c008477d8212))) (q (q (w 0x1e060e786428eff 0xf8a39dc2dd0e75 0x10f437347838742 0x31c1af834e8f0b) (w 0x1e1e220846086bf 0x912170c49d05c1 0x12ca1b8c37106e6 0x4a438d449d88fa)) (q (w 0x194e17b86528967 0xf541e247878f0e 0x644111478984b2 0x1e3611f87608f17) (w 0x1e3e20982750821 0xaaa3c8c1910829 0x5e127830b002e 0x10a23c9c3a907dd))))) (q (q (q (q (w 0x2f23cac43b05c6 0x9c41e347978ee6 0xa443b04271879a 0x18da3b0c3a90f26) (w 0x7d23ccc27304ee 0x2c17340d181a2 0x6740db479b8516 0x1e7e14082a68f3b)) (q (w 0xfba3d0c1390821 0xf6c12247a387fe 0xccc19582448f4b 0xd1419e82448657) (w 0xbdc14b861a8f4f 0x9041ed86d28c37 0x1ea61ff840e8da7 0x9123d5c7350821))) (q (q (w 0x77422a47ad8802 0x7d403e81a68f5f 0xe7c3a047b183e2 0x75422a47b38836) (w 0xff41ee87aa8f6b 0xae01580be8f57 0xf123dbc6cf0c6d 0x1b3c3d447b98626)) (q (w 0x1eee1d487408f53 0x7ca3dec4370dcd 0x4e420a47bf833a 0x1f0e1d083bc8f83) (w 0xff43cc8653068d 0x1e8e14487a28f8b 0xdda3e3c10d0449 0x81c0f847c98482)))) (q (q (q (w 0x1f3608182208f97 0x10a23e7c1d10441 0xb123e8c2e30872 0x194c12242c58586) (w 0x1bba3ccc3fd0f32 0x4c41e347d387ae 0xf640ef84548fab 0x1de63bc82448faf)) (q (w 0x24c3ecc2dd0611 0x1f760c981b68fb7 0xf743efc18d0829 0x11bc2b184730aa2) (w 0x76c17c84508fc3 0xf743778403048a 0x11cc2a8855304e6 0x11ac2b2846f0ac6))) (q (q (w 0x117410f47e38fc2 0x102c0ed84570fcb 0x1f843f183dd0dde 0x11bc2b184730aa2) (w 0x1f862ad846b0aca 0x6340ed87e508a1 0x118430d844e8fc7 0x1f9e36e855e8fcb)) (q (w 0x1c6608287190a05 0xbfe2aa824d05fd 0x103a3f4c1db08a9 0x1fae20184610892) (w 0x153c27187db0ac1 0x155c18e833f0686 0x1fb63f0851f06fe 0x153c3c384090e59)))))) (q (q (q (q (q (w 0x15942a887df04ee 0x1fb42b1846908e2 0x1f841c683950726 0x1e1e3f186ee8813) (w 0xbfa204c4090ab1 0xae416984c500a6 0x157428f8555073a 0x1c9c38c42ff87a6)) (q (w 0xeac2b082ff020a 0x154420483d307b6 0xdfc2ab838108da 0xbfe235855b0ab2) (w 0x76c22982fd0885 0xf4c1ed82ff0756 0x11b42ad85510fd2 0xbfe204856508d6))) (q (q (w 0x157a38cc3dd0f0d 0x9342b087ab0f86 0xf4c1ed855d0756 0x155c1c08555079e) (w 0x1544239855b06fe 0xeae20482ff0e32 0x115421e86cf0f81 0x156c1d58727889e)) (q (w 0xbfc38c855108e6 0x1cb217fc4090aa6 0x15721d5c39d081a 0xc9c2a7871507aa) (w 0x1df427185610126 0x155423885510212 0x147c1bf85570702 0x158c237855b0ab2)))) (q (q (q (w 0xf7c32a440d85fe 0x10242a9840d0756 0x11a42b2846f0ab6 0xbfc2b184710aa2) (w 0x147c20487068757 0x1bbc386855f0502 0x156423885510756 0x11bc2ad83810aaa)) (q (w 0x1f7a204c2ff0ac6 0x11c42a88409072e 0xbfc2b1846f0ab6 0x1f9c28144098756) (w 0xd541c7836f0c6e 0x147c2ac83ab0812 0x156c2b283810aaa 0xbfc2b1846f08d2))) (q (q (w 0xeae0be821e85ff 0x1144204c2f90885 0x110e0a383e4881b 0x7da271c14702dd) (w 0xda4122450382ae 0xa341da436986da 0xdb61c08572851b 0x154e17c82f10851)) (q (w 0x43c05c45558752 0x15761eb84148ab3 0x157e19c87a90681 0x3aa03dc2f100f5) (w 0x1b2039c0e700e6 0x4940ba406d8286 0x7d403e81f081cf 0x158e14d85a48ac3))))) (q (q (q (q (w 0x13c21a8c28106a1 0x7160e181c5066e 0xf32383c14f07c9 0xa3c16a470d8232) (w 0x1df603c80108e5b 0x15ca3c3c1a3085d 0xb2426841c5838a 0x56c1fb47a98302)) (q (w 0x1f8e14d83768fc3 0xefa3f3c46508c6 0x4741e047ed879e 0x1fc61d083be8fdf) (w 0x1f723f9c14f03cd 0x4742fa47f58232 0xf961d083e48fef 0x12f23fcc6910e6d))) (q (q (w 0x120a3b1c4370ec6 0x103a241c043008a 0x7bc0d147fb87b6 0x1184231829107ea) (w 0xcac25e43f58802 0x10a403f83f50466 0x1b9c2a984370856 0xa4c1fb43f5886e)) (q (w 0xc3c25e47fd87e2 0x15402b84c28fff 0x14a402884ca9003 0x1fdc2b944cb9002) (w 0x200e04b83089003 0x1142402c5530979 0x154c3ff48078272 0x14923ffc6e70852)))) (q (q (q (w 0x1dfa404c59500ae 0x1dfe0bb8175006e 0x107a2b0c1f50ac2 0xbf4220441f85ba) (w 0x1112405c46708c6 0x106a406c42b05ea 0x9342cb480f85ba 0x4cc0ba48118b3e)) (q (w 0x91c1e648138272 0x10fc3648440879b 0xd5c1ac851c887f 0x1b26367841486af) (w 0x6f240ac3fd0821 0x69c0f941bd825a 0x143c1b085f0902f 0x10dc231435786ae))) (q (q (w 0x206602a82a886c3 0x206e141827d0869 0x8921abc3570d25 0x55c34d469383b6) (w 0x207e0a08813103b 0x5e240ec81d02e9 0x1df400ec01d0042 0xdda3bec1bb036e)) (q (w 0xbf41b882970caa 0x208e239852e9043 0xb52412c1330795 0xe40af48278486) (w 0x4cc409882982f2 0x87a416c1391057 0x2084233482f840e 0x4e420b482188c6)))))))) (q (q (q (q (q (q (q (w 0x18fc22a845b1063 0x149c32a83d1067e 0x1e821e8c3dd08b2 0xf74373845508b6) (w 0x19160ed86448f43 0x103a1e8c3d10a5e 0x186c1e8845108b6 0xf461ee85270f42)) (q (w 0x11423d0c1db105d 0x20ce1ee86458c8a 0x20ba41ac6870839 0x11cc2928837831a) (w 0x1faa419c833089a 0x14bc41cc3410596 0x20ce1e885271066 0x4e429286c91045))) (q (q (w 0x1b9c22a843d03b6 0x20ce29383dd1066 0x148429881991069 0xebc09981d5078e) (w 0xf7429387ab08aa 0x148c21b85350862 0x108241ac6e71066 0x1914297483b85ba)) (q (w 0x149c23084030682 0x147c3438706907b 0xf1c1fc81870a62 0xebc20784150df6) (w 0x18dc299883d086e 0x208a28fc5230a4e 0x149429386530d9e 0x194e28f818d0816)))) (q (q (q (w 0x1912343c1db08a1 0xd04122852f087a 0x149c32984110806 0x20d4419851f04e6) (w 0x14b21e8c3d107ba 0xb44122451f8502 0xcd60a383348c8b 0x4940d1800b0fc1)) (q (w 0x10bc39286538252 0xc1a37dc3a90a4e 0x1ff418e86fb05ae 0x914144852b0752) (w 0x11241e385270aaa 0x97412383a9100a 0x97e3dd825704be 0x14ba183c3a90f45))) (q (q (w 0x14ac16b83810df2 0xf5c32983c68aab 0xea429383f70e4a 0x10a421d866c8ca7) (w 0x14dc18382450aaa 0x149c12e825704be 0x1c4212bc2470752 0x1041d4815b024a)) (q (w 0x12ec233875084bb 0x7bc3b0828b0486 0x95c1d4852704ba 0xb9a12ec04107da) (w 0x123212fc263000e 0x97a183c26105ca 0x10bc17a83070f1a 0x149c1f6804104ba))))) (q (q (q (q (w 0x1d4212ec2570752 0x90412c879b07fa 0x9743fe83f104ae 0x1e5433643ed8752) (w 0x914145800504c6 0x149c12e87fd07da 0x97629b82570752 0xfb61d4865305e9)) (q (w 0x1e4c29380050e6e 0x1eb43a844bb84ba 0x149c130830707da 0xfb612e87930752) (w 0x12ec1f6812b04c5 0xff43c9412b84ae 0x90412c84bd088a 0x4ae1d4825d0256))) (q (q (w 0xea412ec26f0e81 0x95c183825f0256 0x1bea12fc12b0872 0xea41ec83c70046) (w 0xa4c3b340238256 0x9143fe8023051e 0xea409584390a4e 0x4ac1d4825f04ba)) (q (w 0x123412d875e8047 0x10a4215830700fe 0x95c1d485270046 0x1d0c09540238256) (w 0x974122425b8752 0x10e40d187250ffa 0x2c00283a90a4e 0x1ffc12d812b0046)))) (q (q (q (w 0x1e6a12dc12b0752 0xfdc3fe824504b2 0xbd421782570a4e 0x1d0212bc3a904b6) (w 0x4c41ff82450d22 0x1043c983d9078e 0x8c12d82f504ae 0x1bfc1d485270256)) (q (w 0xfe01f80d48047 0x19d42fe846f0c31 0x1b94325859a8257 0x96e0e881b684af) (w 0x9762c6832709cd 0x97e2bc832709c9 0x13c2137c1d108a9 0x17ea149c321064e))) (q (q (w 0xa4e14984fb0646 0xc1e2ec832909d9 0xc86212807f0351 0xa4e14983070bc5) (w 0x6a201cc03902e9 0xc1e0dd81b700f2 0xe40bc43298242 0xfb614f804a8073)) (q (w 0x1a6c22882f90ff1 0x4dc0bc444588aa 0xf7434d448d827a 0x15560ee872e8977) (w 0x192e18e84550525 0x14ba329c1250749 0x3ee31884c301f6 0x7a201ac0350099)))))) (q (q (q (q (q (w 0x8d41d744c3818a 0x1ee188807a875f 0x6f2188c1070e2d 0x84c0e241bd8142) (w 0x8ae11582e0838b 0x17602e800500bd 0xfbc1f880410515 0x93415f881880bf)) (q (w 0x175415f84da85c3 0x1b9641481748c63 0x93430646f98242 0xf43bf46fb8baa) (w 0xfbc020815a8dff 0xf4c228404187e2 0x1c5e16e835287e3 0x17e42f387d90bb1))) (q (q (w 0x1cbe1cb84148e4b 0xa7c02647378282 0x1cbe09b872e809b 0xf743a1c40d04dd) (w 0x7440ce818d0f42 0x1e3618a83488ebf 0x1b7a03bc07703e5 0x634360479387fa)) (q (w 0x1e6e04e81b88d83 0x6e23d0c1290759 0x1e8e0ce879d0042 0x11523d6c3270fb1) (w 0x9cc22a47bb87a6 0x11ac29c427384ea 0x1fe6297820704eb 0x1152011c0230a65)))) (q (q (q (w 0x8923ffc4510812 0x1a52402c1d90212 0x48c0ba4695838e 0x100c16a4819831a) (w 0x15b2414c411082a 0x143a2e6c5cd023a 0xe843ad4833818a 0x20d602881708eb7)) (q (w 0xf9a41ec43708a1 0xa042f3483f829e 0x33441948418b96 0x210e1ed870a9067) (w 0x5d2422c2810de9 0x13b2423c119028e 0x161a424c0970122 0xcc025484b88de))) (q (q (w 0x5da019c0eb01ca 0x12e002801f02be 0x32606480cd09fd 0x212427280930add) (w 0x13fe02886b681d7 0x182a426c1990c29 0x1872427c579023a 0xb2420a4851829e)) (q (w 0x3400780d490a7 0x93402b82aa90ab 0x216604b81b290af 0x5c20bdc13102f5) (w 0x1ccc392485b80ae 0x1b5e16e86d68e4b 0x8d4119823d0ea1 0x21760ce842c8e67))))) (q (q (q (q (w 0x171a00ac015015d 0x3342eb485f8702 0x17741d4871090c3 0x175a388c119023a) (w 0xa241f947478e8e 0x165a431c3ff0513 0x1c742eb486588da 0x219e1ee84548e3b)) (q (w 0xb9a434c71d0a55 0x88a173c42f05ea 0x3aa17ac1050312 0x5d408c81b3100a) (w 0x17640f581470312 0x21ae066856f08d6 0x143423582f50bb1 0x175c43581f90406))) (q (q (w 0x3fc39542f58a56 0x7ac42381b28e57 0x219417a8582908f 0x8941ca886685eb) (w 0x11a42ec85e30312 0xbd40df886508d6 0x21ae261850c85eb 0x2052395c1830e55)) (q (w 0x11cc2cb486d87ae 0x21c6080886f8bb2 0xb3405f801d00b5 0xb143678245068e) (w 0x12340a1843b0072 0x11843718141026e 0x16b420984110f1e 0x1b94329842a868f)))) (q (q (q (w 0x17941a3845d07fa 0x117c3c7434785ea 0x17942d6834706e2 0xd1e438818705ea) (w 0x2fc0608087014d 0x20b4348802f0096 0x100c1fe82450dca 0x179423284670876)) (q (w 0x1762017c5ad05ea 0x3061b7804b88e6 0xd1c17a85e5005e 0x8342cb8871030e) (w 0x114c1fe882a805f 0x178c21b83610686 0xbd42f2859708e2 0xbe0c3802f10de))) (q (q (w 0x15bc0e181f90431 0x11c42f1420d82fa 0xdbc1068465086e 0x862025c5e50096) (w 0x5f4025850d03fa 0x178a025c56f0386 0x194c372420d88de 0x10dc33486b5068f)) (q (w 0x13b402584710bc6 0xbd42f2836f0b06 0x20ae09b86e48cd3 0x119c2d683fd0d92) (w 0x19a4437487186de 0x211a334c597005e 0x14340fe80c50386 0x13b4075804b0cd2))))))) (q (q (q (q (q (q (w 0xbd42b78583005e 0xeda017c52b0b2e 0xf74208404b85da 0xf7422b42ed88ba) (w 0x17642f1834303be 0x21c21dbc47308e2 0x17642f1843d05da 0x61c1db847308e2)) (q (w 0xbb617a85e50b2e 0xede1ee87a708a9 0x16b422bc1df0806 0x21c6169839c8cd3) (w 0xbb428681fd0985 0x17840cc852b0b2e 0x130e2c1856f005e 0x14ac2c182ed10d5))) (q (q (w 0xfb2176c4c30326 0x1d407280e901fa 0xc843c3800b00fa 0x69423284670846) (w 0x7e40fe850d01cb 0x17942c184c305da 0x1782074c59705ea 0x160c0c98199005e)) (q (w 0x70c0d8402f8ade 0x13b42b7852b01d6 0x3a601780e90b2e 0x14320d2c3db0d91) (w 0x165c43481fd0182 0x17942c1802f01d2 0x197c32c402f85ea 0xd0c43840c1837e)))) (q (q (q (w 0x14341b784710bc6 0x3bc2ec84ed099a 0x3b407b80f101e6 0xbd42f2852b005e) (w 0x10dc232402f8b2e 0x88408484ec81d3 0x20b2077c1bf038e 0x1762078c141102a)) (q (w 0x71c42340f3841a 0x7e440284ed01d6 0x3c410f40f78ade 0x3cc295886101ee) (w 0xbd42f285830312 0x179438c85e3005e 0x1792017c02f05ea 0xe7c38340f790ca))) (q (q (w 0xbd6140883e85db 0x16b433984b90d91 0x9a41d943218bba 0x912134c3bf0786) (w 0x104c34883bf8536 0xfb607581b28787 0x176225cc19110a5 0x1152261c5e508d6)) (q (w 0x11a42f146598abe 0x474190465f8bca 0x15bc0b7817302fa 0x211e02b885e8ce7) (w 0x9a2339c52b0ce6 0x11f425384af022a 0x176c0b8817d0642 0xc8622384190a7e))))) (q (q (q (q (w 0x5240a6811b0d3d 0x16ac0ca832110bf 0x5242b7853f0bb6 0x3aa0cac71d029e) (w 0x1c440da43218aaa 0x6540fc81e50642 0x53c2ef852b0ade 0x3dc261865f0ce6)) (q (w 0x211c01785570b06 0xbc261852b0aae 0x79623485e4832b 0x15bc190876b0d75) (w 0x7e4101850d020a 0x6642f2886103d2 0x15bc0f285e30bc2 0x160c26181950a56))) (q (q (w 0x15c0b9419581ee 0x130e21e82c48643 0xe8c20e804b0841 0xea41fa404b896a) (w 0x1fe03f81a28747 0x17640ca87190419 0x10ec232420d90de 0x12e253804a87eb)) (q (w 0x14aa20ec3fd0825 0x11c42cb44a781d6 0x1d9436744b58bc6 0x16b40c683fd083a) (w 0xf0e17b83c28aab 0x177c0a787470a55 0x15bc0cc85e10aaa 0x15562aa85e08cbf)))) (q (q (q (w 0x1cfa1f6c3ed0add 0xfb429546738212 0x1bd21f6c1f90ce6 0x175c100869f050e) (w 0x16ac1aa836f0a1a 0x1f7a143c53f0bb6 0x10ec367824507aa 0x16b423384650806)) (q (w 0x1c44143852a8e23 0xfb408e811b0bba 0x197c0fc85550bbe 0xa1e2b781990bc2) (w 0x13b408481bf0c85 0x15bc2c18287038e 0x8340ca802f0aae 0x6c2143c4b50bc6))) (q (q (w 0x19cc295856f01d6 0x7e4077886903f2 0x8342b7858310d2 0x3be14384b50bc6) (w 0x1aca143c8610d31 0xff43588463073e 0x7b40a3814f0bbe 0xb1c20a43ed83f2)) (q (w 0x3a41b7850c858f 0x210a2aac1f903fa 0x16b41a1844f0cd2 0x217c0d9465f886e) (w 0x16ac32f80eb03d6 0x21842b7853f0bb6 0x13b229fc5550a56 0x165c2b781c30182)))))) (q (q (q (q (q (w 0x30429f81e88183 0x14ac2cb88610aaa 0x21841f682868183 0x17842b781990a56) (w 0xbc2ab85830182 0xbe077820d032a 0xba060c1f90d31 0xbe0ca80ef0e32)) (q (w 0x5e2077c2cd0c89 0x61c0784195856a 0x70e01c877c81e3 0x836209878f1041) (w 0x20f4074827706e1 0x12741da42878cba 0x118c3b0843e876b 0x10fe18e865c87db))) (q (q (w 0x1b1a231c3df0489 0x1d8c38583a5059e 0x1eda167c5ad086e 0x1c2c3b282cf07b6) (w 0x1e92167c5ad086e 0x12762298455087a 0x16b4201834103aa 0x19541c6863e89db)) (q (w 0x61c209453f88c2 0x13b429f843d0d9e 0x3dc437802f0b5a 0x4641834555896a) (w 0x103c0be844b02e2 0x14fc21e86cf0826 0x12d401785ad059e 0x15542ab805701ee)))) (q (q (q (w 0x21bc29583810b8e 0x21bc01784b509da 0x111420842cf81ee 0x2409681c2888b) (w 0x3460aa80d0825b 0x12ea225c3d710a5 0x60430e44b582ae 0x14ae09b81ba89db)) (q (w 0x6e40db80b50cc1 0x1556126861e8a7f 0x63c2abc3dd0889 0x147438085f08adf) (w 0x187e09e840e8b57 0x19162b481bf0eb1 0xf1a29fc1d70a7d 0x19c432fc3f10846))) (q (q (w 0x7bc0ba46698c1a 0x4742b2848b0cce 0xb7408c86170cd2 0x17c4063834f036a) (w 0x25c28e819306ae 0x77407f846b0af6 0x15963fc87308917 0x122e09581dd0916)) (q (w 0x8d4334c18d0aad 0xb5c16e8617085e 0xd5c2f880c7069e 0x77407f846b0a3a) (w 0x77609582750916 0x6dc05a81370f5d 0x185a245c1cf0372 0x122c0ce846b0b56))))) (q (q (q (q (w 0x95c0ee80ff06ae 0x7740e785650256 0xf4c32f41dd84ae 0x16d4334867486af) (w 0x76412b81dd0bfa 0x36c0f941dd84ae 0x63c20a40df81be 0x137a0f9c2c907ba)) (q (w 0x122e18180eb012a 0x33c06d80e9034d 0x77c43340db8412 0x15961fe815c834f) (w 0xd8607487e306c1 0xe943d384010511 0x20f425e83d9046a 0xa2619e8383086e))) (q (q (w 0x119a200c1f3021d 0x37c0f886630aca 0x23405e45658412 0x15962b284008b57) (w 0xfc437886830985 0x46408e817d0b3e 0x14432281b502de 0x11cc2b484c9012e)) (q (w 0x166c27684d08987 0x36c0fa81470986 0x82432380fd0326 0x100c23340db83ba) (w 0x10f41ed8371048a 0x1faa261c45308aa 0xcf43d38371058a 0x164c1a2c4c3068a)))) (q (q (q (w 0xd12276c1d708e6 0x36c0eb84ed0b6a 0x167a06dc1dd0412 0x46408e85a306ae) (w 0x6fc1a781b505ba 0x31c0c980970eb2 0x36e06d8400868b 0xb5c16e863d0b45)) (q (w 0xd64063834f06af 0x100623985250a0e 0xbfc0ee80db0ac9 0x1e3a06dc38310de) (w 0xff430845658c3e 0x18f609b81b68c3f 0x19e2322c4e303e1 0x63c20840db81b6))) (q (q (w 0xc741c5465f87ba 0x197e22b865e8ce7 0x20a412086910b55 0xc0618087728b57) (w 0xc6a341c7d70be9 0xf7431d426584ca 0x115a359c38503be 0xfb423346c78b6a)) (q (w 0x1ace359867887db 0x27429540db81b6 0xe140eb863b0a57 0x33e06780108c77) (w 0x74c0c7868d0375 0x17d415687668de3 0x51c08e83fd07e6 0x214430e81710bee))))))))) (q (q (q (q (q (q (q (q (w 0x15cc268818100a2 0xbfc12b864908e6 0x1c06087864701b6 0xb5c0df843f1005) (w 0x217c21b842d10b2 0x7a40f585f90326 0x1a242c381fd0d32 0x150c2d985730a22)) (q (w 0xbfc12b84730be6 0x1c0407e8823059e 0x1fba21fc38501b6 0x10fc33c4701849a) (w 0xd5c32080e4887f 0xc741c4834f05ba 0x1902072c46b08de 0x168c0748287016e))) (q (q (w 0x11bc2c980e50fb2 0xa243de40b788d6 0x1a640a385a303be 0x25c05b81f903d6) (w 0x19340878525019a 0x95c2be85690b36 0x53434f40b78cf2 0x216c0da817302fe)) (q (w 0x93c1e983cb0232 0xb84154859f048e 0x164429e859d012e 0x168a072c055057e) (w 0x3a621884370dae 0x19cc3a482e10b3d 0x141c326835901d2 0x165415f80e50c8e)))) (q (q (q (w 0x132412b8679016e 0x166c16782ff01da 0x36c21f857d0ad2 0x10041ac8344816f) (w 0x19e42cc85250a0e 0x15a405b80fd04ae 0xb3c17f843f0b36 0x4f431b40b781b6)) (q (w 0x10742e740e5883a 0x46432e830681d3 0x17dc43181710f4e 0x14430e8851028e) (w 0x197a0bfc5b503ae 0x6040bf42e18b6a 0xbfc17084d102ff 0x19e406d864904ae))) (q (q (w 0x4c4208434588e6 0x2dc1a28384869f 0x13b21a2c4730a5e 0x95c2cd810f0d7a) (w 0x7cc32680cd0cf2 0x14fc0c980db0afa 0x2de05b8679068a 0xe12087c7a1060d)) (q (w 0x1e3c39640b7816e 0xd5e1fe83f3083a 0x2de1a280b70a49 0x7ec2fc847d0095) (w 0x217c2fa81e90746 0x150c2f98573023a 0x17f40a485f70b66 0x2743a7404b888e))))) (q (q (q (q (w 0x11b433c81190096 0x604428816f02e2 0x161c2f384d1019a 0x36c17f84cb08e6) (w 0x1eaa0a4c0b70706 0x7ee12b8679066e 0x7f40f5814f0bee 0x11cc2c385110d12)) (q (w 0x36c17f814901fa 0x168206dc823016e 0xafc153828103f6 0xe0c2ca859b0992) (w 0x197c33c40fd8b32 0x164c40480fd04ae 0xbfc05b838301b6 0xb9c33183b0816f))) (q (q (w 0xf1206dc19d0f46 0xd8207ec235045e 0x112a0a4c65d067a 0xbec3b941fb831e) (w 0x6ec00d80bf0172 0x35200dc09b0eda 0x15ea04dc005000e 0x7cc1c240bf88d6)) (q (w 0xbee17e86e685cf 0xeda1a2c03704cd 0xfc1a2435983ae 0xfe04d885501aa) (w 0x127203ec07d0c59 0xc1a04dc1d70f4e 0x35622a865d026e 0x6ec0d481371079)))) (q (q (q (w 0x12407180b10372 0x75c06a83a70022 0x4d405c404986e6 0x12404380990376) (w 0x1abc308404983ae 0xae0e9802a810f 0x26611382290555 0x25c0d881930c89)) (q (w 0x2e632f84d08163 0x85c10a80b100a2 0x16d417f857304ae 0x11cc2ec85fb03f2) (w 0xdcc16187ea8163 0x38e0eb84c306b2 0x64c20f86c70d7d 0x38c00d864f0cc6))) (q (q (w 0x66c06d85f904ae 0x16d405b80b103ae 0x17ec2f3838503f2 0x1c9200dc4730bb2) (w 0x4742fa83d3107a 0x14410c8171037e 0x2e42ec80970302 0x17ec2da82ff04ae)) (q (w 0x6e23985730036 0x1b1c04d82c30b49 0x17ec2da838504ae 0x17ea00dc01b08e6) (w 0x11cc00d80fb05ce 0x12c0b8401b88e2 0x60402888510c3a 0x179c06682e109a2)))))) (q (q (q (q (q (w 0xbfc23686790bfa 0x12e239801b0b0e 0xfa058c2e10cf1 0xc1c02480730252) (w 0xdcc2338299053e 0x75c143809b047e 0x11b42fe86790b6a 0x12c239801b016e)) (q (w 0x19e40df8148807f 0x7ac2fc885f0366 0x11b42fe869903d2 0x150c2f982ff012e) (w 0x179c06685d90b66 0x144400d858703fa 0x161a01fc473007e 0xb84268407382fe))) (q (q (w 0x2e633c82ff00e6 0xfc2b9846d0bfa 0x134201fc4730036 0x4c409a807300d2) (w 0xdc01e8289060e 0x12406e807d0c9e 0xe9c2da809b01aa 0x17f433c82ff03a6)) (q (w 0x11cc00d80b708da 0x83a024c04b007e 0xfc02580490172 0xb0200dc4730036) (w 0x5ca01fc4930936 0xe12024c1e70fea 0xb34196401b8036 0x5c408e86828097)))) (q (q (q (w 0x172c02b8679066e 0x1342034c5730706 0x95c03481810162 0x1a623982ff0036) (w 0x15c0b881190e35 0x27417f83830b96 0x1ce239801b00d2 0x274015804b0de1)) (q (w 0x1a4039818109a2 0x6c2da82ff016e 0x4cc1e3401b88e6 0x3c24c402b8282) (w 0x22405d404b801a 0x66441d4069867a 0x15042d7811680e7 0x1fc215407d8bd2))) (q (q (w 0x8c43f0407f8852 0x17a044c235001a 0xfb204dc3fd096e 0x6c41140b18b6a) (w 0x2de0ef883c8037 0xf4c1fe87e50c6d 0x14432f84c88173 0x12140e540bb8b26)) (q (w 0x21640da81610356 0x25c05d817102e6 0x2a435983830b2e 0x474292853d0b3a) (w 0x19e412b85690b3e 0x6c2a8859b08de 0x35623c81f08177 0xc741e582470d09))))) (q (q (q (q (w 0x18dc3eb81310572 0xf3206dc3d3102a 0xf4c05b40dd8232 0x115c0988638816f) (w 0x36a071c3d3078e 0x1f5c19b8597012e 0x18dc21e82c51012 0x2dc07183af0172)) (q (w 0x2ec12b867907a6 0x164c2a885690a4a 0x75c39140b78036 0x2dc31d86788173) (w 0x115c16285a48177 0x1d3205cc0b9087a 0x2e405d40db829e 0x164c05b82570cf2))) (q (q (w 0x764379401b8036 0x1c340b940b7840a 0x1c6430840b9848e 0x76441740bb8c26) (w 0x3ee0ec883681c7 0x1abc08bc3210ced 0x1a0408e86110ba6 0x6c38c868b08de)) (q (w 0x764321414985fe 0x1bb20bfc01b02c3 0x4f43ea4181829e 0x1d5a0cdc1d9044a) (w 0x136433b82bf0172 0x132c23785d30d5e 0x11bc05d871905fe 0x9fc1da40b988b2)))) (q (q (q (w 0x1c1c1f481ff0402 0x1abc33b80c503d6 0x174c30185490a36 0x1c640d4c2ff0b1a) (w 0x3fc08380b9073e 0x52423780bb02c2 0x6c07d84590036 0x526321801a8173)) (q (w 0x4aa0d5c0ff0d59 0x6c0e5c18d0976 0xa1401840b98172 0x65c08d84830d3e) (w 0x5bc0b9816703fe 0x132c06281eb03da 0x41c28884d10a5e 0x16cc2a185f301fe))) (q (q (w 0x161c0b0814f0b96 0x15cc2fb82ff0036 0x3ee00d80fb0172 0x3ec2fe866b0bcd) (w 0x5fc07f85110a5e 0x6c05c85cb0bee 0x3ee23786108173 0x46e04e87970f35)) (q (w 0x1a2c30a83a10351 0x11641d7871308de 0x73c370871901f6 0x5120b0c0b90036) (w 0x4a425983d70166 0x4dc09a85aa8167 0x2743cd81bb033e 0x93415f87568253))))))) (q (q (q (q (q (q (w 0x1a2c2e984d90bc6 0x584094846f0cee 0x2cc37081070e32 0x2e400d81cf0f02) (w 0x1c0a059c01b031a 0x2cc1084129820e 0x73c112821f01fe 0xe12059c01b0172)) (q (w 0x6340594145813a 0x53c02440b38036 0x73c41b81ca8093 0x2ce059801b0172) (w 0x1240fc83ab0c5d 0x4a4268805502c3 0x14ac2ec4129839e 0x73c11281dd0d36))) (q (q (w 0x4a42c38837031a 0x17dc00d81cf05fe 0x2ce05c80b30b96 0xf5c237884f02e5) (w 0x132c1ab8815028e 0x6ac17f818d0e32 0x6c0598149020e 0x4a61fe87d28173)) (q (w 0xd5c10f81470d85 0x5c405887f682cf 0xff40b3817d0436 0x2c62c385730e32) (w 0x217c0b8817d0d55 0x17f410181eb03d2 0x16cc2a185f30162 0x31428885870ae6)))) (q (q (q (w 0x2e42c385110a5e 0x52407f81070996 0x76400d82ff0166 0xcdc2d640b18036) (w 0x4ac05cc669034e 0x764071822503ba 0x2c6058801b031a 0x89407f88150421)) (q (w 0x2740dd8131026e 0x2c40e780b3070a 0x5140dd40c58036 0x73c062821f0262) (w 0x46a062c01b0162 0x8c4196872d0482 0x7bc1fb87fd082a 0x4dc09a83ad043e))) (q (q (w 0x6ec259819d0262 0x1c7c188809d0f36 0x2c40628385039e 0x6a04ec01b0166) (w 0x29c05e40b18e32 0x1ad4002800b01c2 0xeb41f9843b02b6 0x1040a182ad058a)) (q (w 0x1f144368815083a 0x29e1c1808907fa 0x163428d81810c21 0x7e4053846f0cee) (w 0x1b8417f818d043e 0x2c404e801b03b2 0x2c600d81d9106e 0x63441780a7043d))))) (q (q (q (q (w 0x7e434b40a783b2 0x20bc10f85f70b0e 0x1a240c68719014e 0x2c429781d90dc2) (w 0x29e00d82ff013a 0x8440ee846b0bc9 0x634112821f01fe 0x6c04e838303b2)) (q (w 0x77410840b1814e 0x2ce112821f01fe 0x29c05885d9031a 0x2741c1801b03b2) (w 0x29e0c987ca813b 0x20540f481370fb9 0x31c02880490c22 0x146c2f784d90b1a))) (q (q (w 0x87c0fc846f0cee 0x63438c82ff105e 0xc4404e81cf0dc2 0x18f440a40498036) (w 0x5840f485f70326 0x20bc10f858703f2 0xc442688051031a 0x1242ad852f0d12)) (q (w 0x6c04e81cf0dc2 0x73c07f86428093 0x2d43ce86508163 0x9bc22881bb0812) (w 0x2d60e7813d0262 0x73c05a80b30171 0x6c04e812b0162 0x1ee43a0401b8092)))) (q (q (q (w 0x2760ce86228093 0x87c110818b0219 0x62c08186928163 0x2d61ee826e8167) (w 0x2e60c581030449 0x4c409e879d0e85 0x73432140bd839a 0x3861ee87b4818b)) (q (w 0xada071c20b0f99 0xff40204107849a 0x27c05083b08083 0x46e0a78320813f) (w 0x5162c7814f0c25 0x52641781310375 0x6340adc3d70d35 0x5be0d7848a82cf))) (q (q (w 0x1da024c3d90091 0x9040d2407780f2 0x5fe0e8874282e3 0x5c20cbc7190cd1) (w 0x90441341718472 0x5260e68148833f 0x14e427e86fb056d 0x6a61198428834b)) (q (w 0xc9c0d2c1a50bc9 0x6be171842c8357 0xc2c304824d0ba1 0x20442ca41cb8fb2) (w 0xf7c0168278839f 0xce0888032805b 0xdd2088c2af0515 0x10ec0d741d386f6)))))) (q (q (q (q (q (w 0x776172842e835f 0xfba0b7c16f094d 0x12ea0efc2910536 0x79e1e983c70262) (w 0x8d4119800f0f0d 0x17541a885f083fb 0x1adc2b441ff8c26 0x14ba100c8090b3e)) (q (w 0x17dc42082038dea 0x9041ba420f8bce 0x6343494215847e 0x8661bf8256842f) (w 0x74a097c12f0dc9 0x74e3b083a90536 0x63410dc2970b6d 0x89e14b85628443))) (q (q (w 0xdd417e81db08a5 0x199a10dc18d0436 0x64c35c4229839a 0xbf4229842d037e) (w 0x1ce416b822106ea 0xde41aa80ff09e2 0x14bc10b80b50ae6 0xdfc235867506fe)) (q (w 0x1e413240b58432 0x89c1ba4221800e 0x40c036841684cb 0xa7414d82970322) (w 0x2d423585e680db 0xd540ff40b586fe 0x68e11081a283ff 0x9a2110c37f0255)))) (q (q (q (w 0x11c0a9806502d6 0x4540f681e902c6 0x122423d84ad00e2 0x196c24a83fb08fe) (w 0xa0c13e82e9092e 0x92c37a87390716 0x136c3ab805304a2 0x18142e1854b0c62)) (q (w 0x68a023c0cd0baa 0xbcc17e842d0ee2 0x136c07a804680cb 0x1834032837500da) (w 0x111c0ff83e103a6 0x14e406682190442 0x85405a85fd0be2 0xd541bf837901ae))) (q (q (w 0x80a023c1e30832 0x172c2fb828106aa 0xbdc1c6826480cb 0x11c42cc4047808e) (w 0x21043ae406d8bde 0x17ba05ac5f70a22 0x54e2f380f588de 0x1e3a0b1c37f0cf1)) (q (w 0x8fc3e4416b87fa 0x11c3de81628347 0x174c42280ba83a7 0x11bc2f7846f0cee) (w 0x11bc2e941ed841e 0x11bc2fb41ff8b96 0x78c17f814f010e 0x11641aa81ec83c7))))) (q (q (q (q (w 0x11c0e9837f03db 0x1f4c22d842c8407 0xf2c01080a300f2 0x6c1ea82590636) (w 0x7b4023402186fe 0xdc40c6816a80f3 0x1e2101c203041f 0x3240f4407986fe)) (q (w 0x6bc0fc819302a6 0xff42d283771042 0x68c0238079044e 0x74c10181d306fe) (w 0x1e602387bd008e 0xdda0e9c32f0ca9 0x1e417b81d3044e 0xe3433c4203808e))) (q (q (w 0x74c05a421580f2 0x2d6023807906aa 0x11c05a836f00c9 0x194113879880cb) (w 0xf0a032c04700f2 0xd2c10a801b0312 0xbdc1bb82970346 0x2d6032838700f2)) (q (w 0x11c032838703d9 0xdcc3cc4065842a 0x1e40238065016a 0x1940e9815280cb) (w 0x80a032c04700f2 0x1e4032833306e2 0xdfc1ba4047808e 0x16e2032c23b047a)))) (q (q (q (w 0x19422d83ef06a2 0x16a42148527019a 0x8d411982310b62 0x169a023c355008e) (w 0x1e6337861908e2 0x16141aa86dd0a45 0x11c28285890b02 0x142c1af8528816b)) (q (w 0x134c08e84c683a7 0x11c1bf864883db 0x1efc01e80ce8407 0x11ac2ea40cf8c56) (w 0x11a42c642158b96 0xbf442e42278b1e 0x6341e1423185e6 0x88410c821b0c36))) (q (q (w 0xa6c3aa421986fe 0x8f6237858c8437 0x11c1bf824b8b0e 0x864101871904a3) (w 0xdc4195863e84cb 0x1b742d0427d86e6 0xa26351852e850f 0x1f2a145c11d0d41)) (q (w 0x13ea14cc2070dd6 0x1ae4144829d88de 0x1a2c33b8681023a 0x14ca144c82f037e) (w 0xaa415280570a3e 0x91c0bc82ff03fe 0x1e441e582b900ce 0x43410e83d70266)))))))) (q (q (q (q (q (q (q (w 0x81c36d82070162 0x864132816306fe 0xddc14b877880cf 0x86403383a50f2a) (w 0x199a033c37f0346 0x19c00d820703b2 0xdfc10c826502c6 0x1ae414e84f080cf)) (q (w 0x37c0c986770d02 0x199c0c481bf0446 0x58c103806706fe 0x1a42058c21904ca) (w 0x37c2138021031a 0x63414440218f12 0x1b6c06f80210326 0xdc41bf80b105fe))) (q (q (w 0x9940b1820700ce 0x99403380b70432 0x20842d2402182c6 0x77c1bb40b187fa) (w 0x68c05840df8f2a 0x8641328163040e 0x84107802106fe 0xbea010c21902c6)) (q (w 0x20c441e40b185ee 0xddc22f829707ba 0xdfc21b80b10fce 0x10dc13e82190042) (w 0x92a010c2190042 0x86402380b506de 0x1efc01e862a8163 0x2d40de815c816b)))) (q (q (q (w 0x19c10480cf0c56 0x8410c80b1033a 0x1634238857c80cf 0x27c04e4047808e) (w 0xa6c14883f302b2 0x8411880df06ee 0x49a04ec37f0432 0x27410480cf0142)) (q (w 0x8410c8067008e 0x33c0508148808f 0x9441038067013a 0x11e0108219008e) (w 0x75432e807b0371 0x19e21b819d10ba 0x11c03387190405 0x16d2010c2190042))) (q (q (w 0x10dc2e0837f08de 0x8d411980650852 0x1c6430b40218042 0x1fac1a0404788d6) (w 0x5c41ed873480cb 0x91203dc33f00cf 0x1d542de84030f0a 0x16f403d865500ca)) (q (w 0xebc10e865880cb 0x18241e983c5082a 0x16f415b8715048e 0x13e404983810ba2) (w 0x11b42d185350212 0x17b203dc0650c2e 0x27630b830506be 0xf4c36982630795))))) (q (q (q (q (w 0x1d4c00c86090232 0x206c08a8013004e 0x151c30084470cd6 0xc0c2e880530c2e) (w 0x11ec2f68093061a 0xaec11b865b0956 0xc7c04e82ab0552 0x16ec300831d064a)) (q (w 0x174408584d700a6 0x14d408484f90702 0x19430b846d0b46 0xdfc2f0401380f6) (w 0x85c2d140138026 0x4c032861708da 0x146408282168027 0x185c23685a30026))) (q (q (w 0xce43c2401380ca 0x6600985bd0d9e 0xce4013c3dd0fd1 0x168c00985bd0d9e) (w 0x4e00c861708da 0xf740ed840d004d 0x8d40d440198e32 0x10dc201824500cb)) (q (w 0x1f041f8407b8dc6 0x2761ff83a507a6 0x73c27482b70a49 0x28623681a4813f) (w 0x1b3c1a0809d0ea9 0x148204ec0650852 0x157a058c0eb02de 0x15a205ac3a507ba)))) (q (q (q (w 0x15ea067c4e90eee 0x33c23684fd0eee 0xfc434381d501ee 0xcc418e80b507a6) (w 0x19419f807b0686 0x15a204ec09d05ae 0x13f205ac57b08da 0x167a067c4e908da)) (q (w 0x12f206fc60d08da 0x164a04ec331013a 0xf1a075c5c508da 0x15f2093c54f05da) (w 0x153c26585a10c5e 0xe040c3856f031a 0x1ec34d817d089a 0x52604e8449067e))) (q (q (w 0x163c0c38131024d 0x1a6c0a4846d0c26 0x103c1fc833f00f6 0x49e04e84490d9e) (w 0x1e7412387050169 0x3dc27e81310796 0x52634d821308da 0x13a412387050ad1)) (q (w 0x6341e5879d01ee 0xc7409381490262 0x1a6c22683430662 0xcfc03d809d0892) (w 0x49e04e844901fa 0x2840c6809f01ed 0xcc418e86c90702 0xe4c202409f8686)))))) (q (q (q (q (q (w 0x1ec093809f0476 0x27e04e8449067e 0x3ac0c683930829 0x274224809f0abe) (w 0x9c04ec33f00f6 0x8e403d80ea813f 0xf7439a86c880f7 0x1ee04e809f00f6)) (q (w 0x2762ea846d0b29 0x33a04fc24d0e51 0x25c04980b503ae 0xce421c86e68143) (w 0xdea03dc01300f6 0x37c10d837d013e 0xefa04ec0f7013a 0x27e227840f0872))) (q (q (w 0x27c1e783d30139 0xe3c1c6806706d2 0x1ec009837f0702 0xd04033409d81d6) (w 0x10dc032836b0caa 0x19c013809c80cf 0x1ec1c6801300f6 0x9e41981ea8027)) (q (w 0x74a033c13702e9 0x171c2ea85c905ba 0x4c20c8018813f 0x9341af85148033) (w 0xb74181809f0df6 0x2d602b82a8813f 0x104422284030655 0x33e1ee81d501c2)))) (q (q (q (w 0x44206fc00b0dfd 0x11c30a40f7851e 0xae4152404788de 0xaac02985248223) (w 0x5261aa8350824f 0xe0402f836b08cd 0x6d406e830c82b3 0xc4c1e5820081bb)) (q (w 0x115413982c50692 0x4e421e82ff0036 0x1f940be8131030e 0x95c33c83dd0822) (w 0x6c3c641638b26 0x61c21e82730376 0x1f940ea80e10262 0x19e41ee81630822))) (q (q (w 0x19e43aa859304ae 0x5be3aa867882c7 0x6c22a82730691 0xf7420881870272) (w 0x71414585f482e3 0x14bc0dd83cb0ae6 0x5c427883150626 0x10f417f801b08aa)) (q (w 0x1f9409881870272 0x11cc2da83dd0822 0x95c33c816302de 0x9341e585f482c7) (w 0x4cc18e830b048e 0x11440ea8573012a 0x13c419585d9080e 0x95c20187210f4e))))) (q (q (q (q (w 0x5be33c81630b6a 0xbfc2fa87a909fd 0x14bc26881790796 0x172c42982b50562) (w 0x4cc0ea857302de 0x101c205867908a2 0x1ec20b7c59b02c6 0x1ae40cc85870886)) (q (w 0xe8429785730bf2 0x69c0df85f509e2 0x9cc13683c501c2 0x9142fc83af0d22) (w 0x5bc22e843d086e 0xfe433c840b080e 0xff42fb84030b6a 0x10520b7c25702c6))) (q (q (w 0x69a0b8c3dd100e 0x6962da81a38f4e 0x17d418e81070bb1 0xebc1e384550666) (w 0x10dc0988139048a 0xf740b88415087a 0x5bc1fe85b50a5e 0x58c20181a509e2)) (q (w 0x1f6a083c67904ae 0x10dc09c85f90c96 0x13c41ee8171082a 0x179c29783830bb2) (w 0x5bc0d281070b96 0x58c12b86790806 0x91c1e28810820f 0x91417886a882df)))) (q (q (q (w 0x1b9c2b48691012a 0x10dc0df813903aa 0xf742c98403107a 0x19e4239816304ae) (w 0x1f6c29241a5820e 0xc8c2cc81a50b46 0x69608384730b2e 0xebc1e387830b3d)) (q (w 0xa0421b81330b46 0x16642ca844f08aa 0x13a40d283830656 0x164c2d083dd0346) (w 0x41c239840307fa 0x19e412b816307f2 0x58e1ee8726820f 0x58e0b1838d1071))) (q (q (w 0x6961c9840902e1 0x106c186839f02dd 0x58c2d381a50866 0x4c1ee841905ba) (w 0xe042ca85990b26 0x14941bf85970126 0xd0c0d341a5820e 0x69608381a509d2)) (q (w 0x8fc12182cb0ef1 0x6a623187b6834f 0x6a43b2880f0b45 0xff40d3805f073e) (w 0x16641bf85970b26 0x69403c81070702 0x1d1436c859e834f 0x165c16e83810b26))))))) (q (q (q (q (q (w 0x6f6083859906fe 0xf5c2cf81cf0f85 0x168c1d781bd079e 0xdfc1c082410876) (w 0x16840d28079020e 0x49a0dec431034e 0x63c13c84c9048e 0xa041ef86c90276)) (q (w 0x166421881a70b42 0x6f436783810b2a 0x1b3c3bc81070b26 0x1e42c98107037a) (w 0xf2c0e74127834a 0x15415581a7848e 0x61c0c782ff0992 0xa041bf84150262))) (q (q (w 0x1e409386b50b42 0xe042ca8599034a 0x5bc08841bd820e 0xf8c1cf837f037a) (w 0x1684140846107f2 0x69403c81270d6a 0x41c1c085950b32 0x5d442b82fe8223)) (q (w 0xf5c09e81370b3e 0x14941f381470222 0x11841fc837f0b2e 0x49c35a85a10502) (w 0x16542cc81a500f2 0xa1a088c1070702 0xd9c1b585070352 0x164c088835506de)))) (q (q (q (w 0xe042ca85990a4a 0x4460d28079020e 0xcec27481a7056d 0x103c20a84030262) (w 0xdfc2cb85250b26 0xc740d280790702 0x49e08381110726 0xe9439d85530b45)) (q (w 0x4f42cf8779083a 0xe4c09383d707be 0x69403c8111063a 0x16641bf85970b26) (w 0x44608383810b2a 0x12a093c2810e2d 0xb7420d80fd0742 0x242d685b10b72))) (q (q (w 0xdfc1ee807b02c6 0xe843a5860a80f7 0xebc220841b0482 0x1704218841905ba) (w 0x934305416f8bc6 0x7c421182ab04e2 0x132c317858d09c6 0x4c40c3818f05fe)) (q (w 0x9141ef86c902fa 0xa040b786150876 0x178c30f85ef0ba6 0x100c1fe807b0b82) (w 0x119c238838106fe 0x4440b7c4650862 0x1b9a0c7c10706de 0x6d20b8c1710726))))) (q (q (q (q (w 0x15e403f8097109a 0x1b9408c81210ca6 0xa0441f82ff030e 0xe040b8861f0ba6) (w 0x15fc0b141a587f2 0xf4429b41a78b1a 0x16c40b1806c837b 0x1ad423081a7034a)) (q (w 0x11c40de837f059e 0x58a036c1070222 0xe4c39a41a58b62 0x69e1ee840f0822) (w 0x1d5c26c41c588ba 0x182c15c82d3049a 0x11c409e83d70826 0xc1c36b8578827b))) (q (q (w 0x4c409c843b0c2a 0x4f420784110d9e 0x17042f785d30b1a 0x1b4218845d038a) (w 0x63c10482cf037a 0x444238838106fe 0x1852036c10706de 0xb5c16e839f0852)) (q (w 0x5ba09ec35307c6 0x174c2f7861f0292 0x15920a4c38108e2 0x5242338655071e) (w 0x6a20a4c4710b82 0x18520b7c36706d6 0x17c21d839f101e 0xe040b784610862)))) (q (q (w 0xb2c2f7837f0bc6 0x17e2e085a50d9e 0x17c15382810c21 0xae416984d900a6) (w 0x174c29b85ef0b4a 0xa0409e416f8702 0x5bc1fc861f08ba 0x14dc2e980c70292)) (q (w 0xdfc28d85e30bde 0x5c209ec4710702 0x444036813d08ba 0x69c09e4149820e) (w 0x524083811100da 0x293 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048975366),(9,16711950450),(10,26598987721399481596559367),(11,396364601266618375),(12,16711950529),(13,15033811097),(14,96768768532615),(16,133605495595214),(17,133606165790750),(19,702594531178397727),(21,15503999161),(22,534854177714488233604045881489),(23,117660227911766),(25,4543804506497560939118584090755216),(26,112163810410637),(28,96768768655499),(31,247617025176164643819313709072),(32,1139539913509126318),(35,133053859905633),(36,136904701657303),(37,126456924520550),(38,130302598029450),(46,113261375783055),(47,9335169523762765504632),(50,16376553667),(51,128104917229738),(52,75263491412736369298186390),(54,16980115613),(57,4243192539750297198647),(59,103366643605651),(60,16913465536),(61,9335174026262210117748),(62,3320792277422692532268),(63,1099011914909302966),(64,136127569817955574348880391086603411529738),(67,9150639005139001606187),(68,129205704016046),(76,5302149134),(77,139103993348302),(78,1135044010396090482),(79,5111736734803727834029551564415007),(80,76171513979063184482623511),(83,1139516821147566131),(88,117659959230487),(89,136902150955153),(90,360331405596942367),(91,106115422724249),(92,106115221397649),(93,1053948423999258730),(94,9298280515572252205233),(95,138550679707702),(96,851243555451494426),(98,12953510048),(100,85768014356507),(103,1121514517735858352),(104,846779546028187787),(106,6936818038307289350166),(109,3948013091778883608607),(110,69823804402924402805981206),(111,873795096478441611),(112,16711876791),(113,1139516820946133137),(114,16980467920),(115,127005405601962),(116,9334989363281035870286),(117,16913031360),(119,116562259886225),(120,139100704678063),(121,136354475982934),(122,16643792986),(123,114912589373578),(125,136355146186849),(126,15571148995),(131,1835200),(135,1089995916877168823),(136,1572928),(138,194621209395299),(139,9150593910310332350502),(141,3947959048583153762335),(147,4243233072146943696922),(148,139103993389249),(149,16913465568),(150,828762948562706567),(151,8634116660276856488111),(158,1139547060267352129),(162,9298212957725321977899),(164,16980115645),(169,16644833370),(172,9335115480016877265084),(173,138554170466480),(176,58337460022442542435262478),(177,139104932864194),(179,138554170466497),(181,139103993143472),(189,97318524502158),(191,9298280542513307066551),(192,3947873480190233665565),(202,941366133386502310),(203,136902218358968),(205,1040455771689844889),(207,1008923428546789520),(209,136902889455769),(210,139104932864090),(213,5111736737223424314317511305388057),(215,1139544310817661106),(222,16979525662),(225,7158165463547868733606),(229,73148498516750528387145750),(238,1094498968694833299),(241,9150639026029722034219),(242,138552827387990),(243,1135044011000389858),(246,8486322008206566809616),(249,16711803025),(253,15503843473),(254,133603750527158),(255,136354475917390),(262,1139540461117472944),(266,138553499172942),(267,16711688352),(272,16913465559),(275,138555109621818),(276,106115490046127),(277,282280555275775397087943393298),(278,194621209362531),(286,136351924887610),(293,136354475753530),(297,12027736546106405347334),(298,12027736550504451858438),(301,1121502422369714342),(302,9150422813659485626426),(303,9150404799260976144438),(307,569515289851756770775348134022),(308,1621361843464060966),(311,1121523865061171383),(314,16912228382),(326,1639378441399312428),(329,1117015867252736089),(332,9334921798841399476370),(347,396364600662286361),(355,127558450012336),(359,117660630597718),(378,3984978655114472939567),(383,1425454),(384,134702188167317),(387,1089973376754573478),(392,12953264273),(404,1089973376754573487),(406,977399330331181209),(410,1040432131049119787),(416,1121520016837673154),(419,1053967119858139311),(423,15839592615),(424,481935743771074586),(427,76473229069259516830630032),(436,1013431425616593053),(438,113811668074550),(466,15705358563),(470,16242229475),(471,16242262243),(473,197920146923592),(498,517973337956999210),(506,1139544311153205436),(516,138554908754137),(526,139103993200816),(538,2028466291749516060052333485178886),(546,9298280537013198717104),(570,1819522427232452672),(571,14351864145614343323654),(573,3187043),(574,1842027226665943074),(577,2028404384167642876792489273040902),(579,846779546028261515),(582,15637799054),(583,8560325194677115814022),(584,3187015),(585,14647165200672710262850),(586,14942313105852063088706),(592,1116972981198831736),(593,1053922586415644778),(602,9298280512272979058859),(604,127557241938065),(605,138555177124016),(613,113259361722383),(641,1058448728716075162),(682,3800470679781707800623),(683,1135044008315650224),(684,4543735175809403536546901261418632),(686,15503851696),(687,9187537022178238865602),(688,7158183480145401471146),(693,819735405792378934),(722,1933520),(742,8486430115490425069607),(782,216198623455862801),(783,1139547061072363626),(784,9150593986187708997784),(786,15839617219),(787,1058448728514674830),(788,463901001410535466),(789,1094478076094898346),(793,8965991420966902775942),(794,1053945679448522926),(807,1008886590141939808),(809,128658095595687),(810,1139534415615557826),(811,7181475914),(813,14315123807345938333762),(816,136903694680231),(817,103366643826827),(818,1062978718233223343),(819,106115490054319),(822,16912424990),(824,1135044010932404326),(827,16644833310),(829,15503769766),(830,15503769775),(831,136351656452150),(832,136354475720758),(837,136354878718054),(838,13960085671),(839,106115154436238),(840,14564270256),(842,544983387358937113),(844,517946946456313882),(845,138554170474672),(846,138554170089648),(850,517946946456313898),(851,544965794031935510),(854,1135013221453201564),(856,139103993348266),(858,139104597401820),(860,252231819058208793),(861,517946396499173398),(864,12953551031),(866,139102985756733),(868,1044958822836748464),(869,1139544860908855483),(870,83016819294246),(871,123709286916290),(872,977397681063780546),(873,1135044011537137865),(874,355810761995796497),(877,12953551008),(878,3948017612972643049501),(879,1139540462862344379),(882,1053944579198673062),(883,16712106200),(884,1094498968359362743),(886,270248416054075421),(887,15839592641),(891,481939042305957930),(892,1053944579668443311),(893,9298194954321929101383),(894,15503999174),(896,3837386685927263756335),(900,436892599530430478),(903,396364600662482975),(906,463919145969901590),(908,16980582593),(917,106114617417881),(919,123706870653089),(920,12953551032),(921,138555110088899),(923,123707474706593),(925,4243215057748501389391),(926,106115154460838),(928,136904701657304),(932,136905574113496),(936,9298276039463033012434),(939,360331405596811281),(941,4243233079294843084879),(943,1121502422638190771),(946,1139544312227045589),(947,136905037242576),(948,106114683740217),(950,101167352135815),(951,127558852591655),(954,3948013104425213583391),(957,544983389170819097),(959,7158129430352400441490),(963,8966135548799832473746),(965,106115489857681),(969,1139539913106530491),(970,1139544311555875029),(975,481935193277063182),(982,4464630029828476837910),(984,1089974476467519658),(985,9187518998976320659538),(986,136904768684215),(989,136904701575352),(991,1094478076094898330),(995,67706967170390784600113296),(997,1139516821147631786),(999,1121502422705299616),(1000,1121529913046393045),(1001,15839584449),(1005,4243161012903637934105),(1014,128100017651750),(1016,517972787999858726),(1017,481918149437308975),(1021,136905037054153),(1023,1135044011537268920),(1024,8486511180284925698087),(1026,123708011577497),(1029,1139547061408858300),(1030,1135043461848514738),(1033,12416573610),(1034,139103993397424),(1035,8929070911221920907410),(1036,106114617524359),(1037,2028466291749516073564784185065478),(1038,9298203951079313760422),(1039,1135009922851143855),(1040,9335115465721481019580),(1042,127558852591801),(1045,1053970418393022639),(1046,128655344214191),(1047,1139516821147680944),(1049,85765866643483),(1050,216198623187427345),(1051,139101174456504),(1055,486447588594638895),(1056,1008919573410086987),(1060,963853886832238615),(1061,123157785550906),(1063,9150620988537844391975),(1068,391843957598109727),(1078,139103993389232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640691,get4 s1640691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x564025875b0945 0x3400785ad0b52 0x19541d683cf0012 0xe3c3fd8767081e) (w 0x10641c0837f08ce 0x19543ad85b88097 0x116c22783cf07b6 0x49a0acc3fd071a)) (q (w 0x10c403d416f818e 0x4c02583fd08ca 0x5bc28a407b827a 0x116c0ac87490c0e) (w 0x6f41fe807b071a 0x11c409e80130096 0xdfc2d681628097 0xe042d4816280f7))) (q (q (w 0x56402581a482b3 0x41c09e814900f6 0x1d22025c06d0222 0x114a036c3d30abe) (w 0x1cec186831d0142 0x1754036860d013e 0xb7407585390702 0xdfc2f28079013a)) (q (w 0x11b4083804b0be2 0x27c186406d8222 0x68c07087410162 0xe7c1f783ff0682) (w 0x184c03684310836 0x17541a9827b0502 0xb7407585390702 0xdfc2f28079013a)))) (q (q (q (w 0x11b4083804b0be2 0x1b3c1ce406d8222 0x24c27e810100d2 0x179429c808f0142) (w 0x1064369836906fe 0x4442368079013a 0x1a6083804b01d6 0x1bec1cf86710789)) (q (w 0xc3420d8247049a 0xb741c085d500d2 0xdfc2f28079013a 0x11b4083804b0be2) (w 0x10c4204806d0222 0x12c03c809d0832 0x1f6c27e407b820e 0xc3204fc31d0686))) (q (q (w 0x1d2403480a18df6 0xe04036807b013e 0x1e404e82dd0a72 0x12c2f8837f0bca) (w 0x1b6088846d020e 0xb741c087490141 0x1ee2f8837f0bca 0x10c43d9846d0141)) (q (w 0xb741c0806900f6 0xdfc2f28079013a 0x17c403680c70a3a 0x44423681070a72) (w 0x1e404e809f0096 0x12c29c85e50be2 0x41c1bf811108da 0x1a641f82fe8097))))) (q (q (q (q (w 0xa9a036c3d301f9 0x93c12483091036 0xa9a03cc0530eae 0x9343ab407b80a6) (w 0xff43128820813b 0x62c0858224813f 0x48401c805a8143 0xb2420940eb8d1e)) (q (w 0x55c0c380e681fb 0x40640f822481cf 0xf22083c2810bad 0x4940bc84150566) (w 0x1ac2088c18707ae 0x41c1f3413d82ae 0x4f42ef81110b8e 0x6242d68561028e))) (q (q (w 0x1772083c3f9040e 0x51c1fc810707ca 0x62410385611016 0x177c2f085ad0096) (w 0x41e223802f027a 0x178c088c7190095 0x4f60f28107820e 0xabc13d82a70b8d)) (q (w 0x105402783f70572 0x52603381770976 0x6240a481890969 0xbc09e85e30096) (w 0x39c1d64107820e 0x39e0178107075e 0x1762083c1050db5 0x11a423585e30032)))) (q (q (q (w 0xf440b413d8096 0x1ec41fe815d0016 0x179438c82071016 0xbc073804b027a) (w 0x1b241cc83f4807b 0x1c642d6841501e6 0x63410f81410446 0x12c017803d040e)) (q (w 0xf60778414805f 0xbe017813d0bc9 0x37e0bb80df00b5 0x14d2073c66d0a6d) (w 0x14a42968533024e 0x49e38c857a81e7 0x1bda09ec7ad0af1 0x11ec23b822d02a2))) (q (q (w 0x129408a83bc8293 0xa0c40d800304d6 0xf02001c2df0502 0xbac06c411f823e) (w 0x18c05541518106 0x18e041815105d2 0x20e29a870f0aed 0x2ae25f81c709b1)) (q (w 0x2f60e880bd0449 0x18520acc2d706a5 0x189a0aec4690026 0x58e0ab81770262) (w 0x27a0b7c1371029 0x3da0b8c41d02d6 0x1d7c025403b8076 0x5e61ee87fe81ef)))))) (q (q (q (q (q (w 0xd20c5c6cb0095 0x7540bc4035852a 0x81c3604179833a 0x63c0bc812b031f) (w 0x10e4348834882f3 0x1ed42288315031f 0x6e409b81310ffe 0x5e412d81210036)) (q (w 0x12820d1c71903a2 0x1dc0d2c64f08de 0x1db40dc81a30cc6 0x81c095407782f2) (w 0x1de0e681a300ee 0x70a010c3830041 0x5e60c18121039a 0x5d40e1862502bd))) (q (q (w 0x60c09081cd0072 0x70a0d3c0770347 0x4840e6832900ca 0x8a4032c45d0306) (w 0x70a0d3c077034e 0x4840e683290e66 0x17da0d3c1a70306 0x2cc07541a98f3e)) (q (w 0x68c0328211025a 0xe0c0e882290306 0x69a059c077034e 0x3fc05240eb80ee) (w 0x84409681bb001e 0x4840d1817900ca 0x3ac0e882290306 0x19603b80c50166)))) (q (q (q (w 0x6c052800f032d 0x5fa007c1d100ca 0x4dc3da8451031e 0x19400d800f0376) (w 0x240cb400f83a2 0x3e0c681d1001e 0x296007831501c1 0x4c425d8089019d)) (q (w 0x19400780a50376 0x3e38c81d100ee 0x53c0db816f0bed 0x7e40f481eb0326) (w 0x73405c821f0d5a 0x19dc2f380cd0322 0x19417f8587001e 0x82c095408980ee))) (q (q (w 0x6c06286c1021a 0x226032800f0112 0x10ec1c280210d69 0x10407782c9021e) (w 0x82c086818d083a 0x31400d812b0d82 0x22423785c1039a 0x296007806500ee)) (q (w 0x146c05281e30dd9 0x163436081f90416 0x19dc044846f0256 0x3e0328077001e) (w 0x19604381e31095 0x21e0ff87190429 0x2263e782070179 0x1362052c15d0c2d))))) (q (q (q (q (w 0x174a059c4d108de 0x58407440b988d2 0xe5c08284cb0422 0x1b0406280a105fe) (w 0x16042d48179039a 0x2860c6800f0702 0x1da05ec0f704b5 0x2240e88661072a)) (q (w 0x13aa044c0a1017a 0xb740c688050ef6 0x17442e985290b92 0x1dc1bf83810b8e) (w 0x1cf2044c0890142 0x1dc0c680c50e5e 0x1de0508089033a 0x12a023c0470095))) (q (q (w 0x10dc2144089801e 0x6600c804a8143 0x65a043c0870095 0x90401640bd83b6) (w 0x18e07c8062805b 0x5da001c2a30005 0xb4401640cf82ae 0x38608e8694805b)) (q (w 0x179202ec05d0049 0x42423484fd0356 0x3ae0c486f881d3 0xe5c073818d0839) (w 0x20fc29140f7801e 0x7340bc882f05fe 0xa04293841307f2 0x14cc073818d00ee)))) (q (q (q (w 0x3c296839701ee 0x3a42e0817881ef 0x3c1bf80770542 0x3c1cb81890aba) (w 0x3c1cb855c81f3 0xb7408f800281ff 0x274126830d0556 0x182c2f185ef0126)) (q (w 0x152430184fb09b2 0x3fc1e780e90b7e 0x424150818d082a 0x3c1cb837f0216) (w 0x1dc07c82ff00ae 0x11a42f8400381ee 0xd6c24a409d8bde 0x11a426c40e986ba))) (q (q (w 0x59414640f989b6 0x12c411683e907c6 0xaec0318495094a 0x1bc06c406380f6) (w 0x127c23b804506c6 0x1504249865b00fa 0x120a022c5e90b5e 0x724022815105b6)) (q (w 0x18c142827f0102 0x24c2f485af0a82 0x81c3df4045864e 0x11406188330b0a) (w 0xadc124824d049e 0x17ac2f683270ef6 0x175c277850f099e 0x424076838700ee))))))) (q (q (q (q (q (q (w 0x3dc007810b020a 0xfa022c00308b2 0x1e7c1ae865700c6 0x31c04c82810dba) (w 0x18e103862a807f 0x53417f818d025d 0xc40a380630b12 0x1e415d84350086)) (q (w 0x135430786071036 0x93c01f85450bfe 0xadc16c8249049a 0x1dc19380930ef6) (w 0xcd201fc0c708b2 0x52401882ff031a 0x10d432d84f50086 0xaf4126824f05be))) (q (q (w 0xaac1a9835d06b6 0x12fc14086dd00f6 0xfc27084f709e6 0xc603b80c70132) (w 0x160c07580db05fd 0x9541dc83a50dd2 0x8ac248800100e2 0xd6c15e82d70cb6)) (q (w 0x1ec155835306ba 0x17842ef82810dba 0x26401884cd0bb6 0xc0228387018e) (w 0x3c07b81090216 0xd941a8400180ee 0x10d424980cb093e 0x1e400b82490576)))) (q (q (q (w 0x24c14082d9056e 0x137428b877b064e 0x1404289850d0982 0xe1c03b80010a12) (w 0x3c08581050212 0x114001845901ee 0x3c1cb80e48003 0x3c1bf80010006)) (q (w 0x81c34683068003 0xe5c0e686c1031a 0x420c8003001e 0x1ec15e80e88003) (w 0x5e063828106a2 0x5c30f805f0c21 0x146c26c85ef08ea 0x84c00085bf0c06))) (q (q (w 0x42c082838700ee 0xc22c80f7001e 0x14c34784c48003 0x3dc000804f00ae) (w 0x31400780770216 0x9bc1cd84148003 0x40c6800f018a 0x222000c00107ba)) (q (w 0xc3c373400386fe 0x18cc0d78244801f 0x98437280390806 0x494208815b04b2) (w 0x5e1eb81870cfa 0x882018c141043d 0x14ba01cc7950fa2 0x4c42b0403f84ea))))) (q (q (q (q (w 0x1bf2021c155090e 0x11601c8751062e 0x100c1eb834f078d 0x1bf41178259048a) (w 0x11602480450072 0x12618081dd0119 0x10ba029c0bd0095 0x88202fc2e50342)) (q (w 0x2c02d405380a6 0x1d40ee4007800e 0x2f4095405b8116 0x11ac2e280638096) (w 0x16d4031406f86fe 0x1632031c37f00de 0x1be33b846f0eea 0x5dc033803d000d))) (q (q (w 0x1b1417a403d830e 0xf417f823d0fe6 0x1e1c0c9800b02be 0x7f403782d7085e) (w 0x57c01e406f83fe 0x1bc07d400b8016 0xe0c010837f01ea 0x2c0ac8786807b)) (q (w 0x200408d400b83fa 0x334140800b05fe 0x179c2e585f70b0e 0xe41bf803d0a5e) (w 0x18c03f84370706 0x18c04d8003008a 0x3c05040038706 0x62a005c063086e)))) (q (q (q (w 0x3e03180030042 0x34c01b817b0efd 0x2dc14c403783ee 0xc02f80630096) (w 0x12a01ec00f084a 0xc02f80630532 0x9140168032808b 0xb610484670806)) (q (w 0x60c098813b00b9 0x179c0d485ca8067 0x17bc140861e80bb 0x1be043846f054e) (w 0x205415c805d80ba 0x4fc012804f082a 0xcc10f81330282 0x4401686db0206))) (q (q (w 0x11410484670cc6 0x841bf803d00b6 0x17c1c180630072 0xc64119800b0006) (w 0x3e0078425062e 0x100c077826d05a9 0x461178411082a 0x7bc0f088130035)) (q (w 0x42012c4670dbe 0x18c1c1803906fe 0x3bc265805c8023 0xbfc04d84150572) (w 0xe41bf8009003a 0xc6c031800b0706 0x6c42b5401d8022 0x10bc0c9805f003a)))))) (q (q (q (q (q (w 0x23c0df80030dd2 0x28a00ec0110636 0x7400284870036 0x9422e80110636) (w 0xdfc09c81330282 0x2c02f80630042 0x3c3748429085e 0xdfc0d2400f8006)) (q (w 0x46001800b00be 0x12a00ec2070095 0xc031801d0e62 0x1642ac400f801e) (w 0xb60ba8177026a 0xce09d81850ab1 0x5d401681230021 0x12410383150066))) (q (q (w 0x940f780390412 0x10bc374842908ba 0xc005800f061e 0x961bf802100c6) (w 0xd2c3108277081d 0x9400d402d86fe 0xe41bf845d005a 0xc3c214800b00c6)) (q (w 0x340214025801e 0x100c196402d81a6 0x119c004c0110012 0x7d40aa802100c6) (w 0x9402f800f005a 0x34400440118006 0x94233800f0022 0xe001802100c6)))) (q (q (q (w 0xc1a581870d21 0x3c005803906fe 0x6c348834a8007 0xdfc00580390006) (w 0x6340254003801e 0x19a001c0030013 0x2e209841507d6 0x64c21386cd0635)) (q (w 0x14b437b8022801f 0x64c31a40118a52 0x81c2118634804b 0x15c037402d8d96) (w 0xf8a019c1ff05fe 0xfe401985f71082 0x148c0a780108067 0xae401680330046))) (q (q (w 0x1f4c00b855d05fe 0xdfc1c183a502b6 0x2f40c6839f0042 0x460258003046a) (w 0x3940b5820b013d 0x8d40294017831a 0x3bc3e340238006 0x205400b843b0282)) (q (w 0xdfc01180e50d6a 0x63400182350042 0x92a00bc0110096 0x51c011c677004e) (w 0x841c1879306ae 0x1cac1888235017a 0xc008837f0036 0x5c0ec821f03f2))))) (q (q (q (q (w 0x15ca010c04b031a 0xcb40078027817e 0xdc08c848f07fe 0x19c0ba88190cca) (w 0x58c0ab803b000e 0x2c0cf80210d5a 0x6c18881d90e56 0x63400883a9002e)) (q (w 0xc11a837f0706 0xd1a001c04b0002 0x401740078306 0x324282400b859e) (w 0x3e4198585018e 0xe4436d845f0b49 0x66a008c04b071e 0x2c406e40178212))) (q (q (w 0x2c16e8001002e 0x1ca00bc19906fe 0x2c2968017073e 0x1484291853506fe) (w 0x26c07940178002 0x2c1c08017075a 0x148c064804b06fe 0x1b3c07240178a5a)) (q (w 0x149c010c3fd0eca 0xfe40038068805b 0x148c000846100fe 0x1b3c2d240338a66) (w 0xe6293803788ba 0xee0c1882d043d 0x14b401d82f505fd 0x14cc29183810a52)))) (q (q (q (w 0xe4008846707f2 0x14cc14080330876 0x14b42948017005a 0x5e02580110702) (w 0x12c1118737043d 0xdc016c04b031a 0x12c00081fd0876 0x89412388248067)) (q (w 0xf5c15c8397016a 0xbfc01bc18d0aba 0x403f83a9000e 0xe401083a48073) (w 0x403f81fd002e 0xbfa010c04b0066 0xff400385cf0302 0x7e4010850b0b02))) (q (q (w 0xcc230846500fe 0x12c00080110702 0x1da434c4007802e 0x4f42b840118d76) (w 0x1dba010c0010022 0x72c42c824707ae 0x185419381c70106 0x401085ed0aee)) (q (w 0x139400884f88043 0x3c00583810042 0x40588007002e 0x12c38c880506fe) (w 0x162c12e87da801f 0x1c6400784e70b0a 0x1c00b837f0016 0x12c0c6804b100a)))))))) (q (q (q (q (q (q (q (w 0x12c1058106800f 0x740164007800e 0x12442404007800e 0x6b4014808504a6) (w 0x1c405680af05de 0x1ae400a83270ef6 0x2e0e383270122 0x12c237846b0175)) (q (w 0x4740288172801f 0x17e400380a48023 0x64c2814015808e 0x760c4869a802f) (w 0x86237871909f5 0xaa014c46b09fa 0x1c1c2402b875e 0x4cc0ca8414805b))) (q (q (w 0x624103821f0282 0xa4278402d805a 0x1c016801a8067 0x5cc0a380d48073) (w 0x81c36d403b823a 0x10e00080b0807b 0x401780e105fd 0xc425c4045805a)) (q (w 0x134a018c2070322 0x1c6401884d9008a 0x173434a85d2808b 0xbc38c82ff008a) (w 0x6f2022c02d0002 0x47401d80510d4e 0x182c00582b6808f 0x43406b80470a62)))) (q (q (q (w 0x3b4103804500c2 0x1c64149803d05fe 0xb4000802f000e 0x940d8400b8086) (w 0x2c38a868a804b 0xbc00387190526 0x12fa005c0430002 0x15c02884eb0062)) (q (w 0x2c27a84df0076 0x10c01682ff040e 0x1c6400386808017 0x19fa005c00b0002) (w 0x15b41b687190002 0x206c2b840318002 0x93c12485750a76 0x1c2400385728077))) (q (q (w 0x148415b877b0076 0x1c642bc802f04be 0x42a6805509ca 0x42638031005a) (w 0xc4103878a8063 0xec08586808077 0xc638c80010062 0x87c0df886d0049)) (q (w 0xc40168207031a 0x84278400b8016 0x4017800b012a 0x2e01c80070062) (w 0x17da010c71900c9 0x1842012c00f000e 0x9430984690032 0x512012c00f0bee))))) (q (q (q (q (w 0x12c010858708d6 0x86012814f02d2 0xb62e284690b81 0x892018c0b90ba9) (w 0x12c0c680398d3a 0x85c025403b800e 0x10c01e812a8087 0xee01d80210096)) (q (w 0x8400c8007044d 0x183201ec025029e 0x640b3884f08d2 0x1f2c0f88205021a) (w 0x1ae40d98193023a 0x12c01e81470002 0x10e054803b00c2 0x213c0da81931019))) (q (q (w 0x12c0008167074a 0x182c1d08268808b 0x59c0258001109e 0x12c0e38045002a) (w 0x52c0e0847d095e 0x20dc0898043004a 0x10c025803d037e 0x17d4235860c808b)) (q (w 0x4341028730808f 0x10c0df80450032 0x184025803d0076 0x29c35c40438152) (w 0x12c23481c70c0a 0x181423585f2808b 0x11430187190032 0xf40a3804b0086)))) (q (q (q (w 0x11600d84f08087 0xa2024c01902d2 0x5a400c80490036 0x11a427d40298096) (w 0x12c095810909fa 0x6c40df88368093 0xa402487cb0326 0xf401d81470086)) (q (w 0x11bc26840298096 0x64405584d90212 0x64c0d881bf105e 0x10e02587cb0e32) (w 0x12ea024c46b09a1 0x10c095804b031a 0x51c01d803d0052 0x12602484da80a7))) (q (q (w 0x14c085801901f1 0x12c01e80290086 0x15ea014c03b028e 0x642bc8469000e) (w 0x49a01ec04b0002 0xf42b9868108d6 0x13f201ec04b0002 0x11ac02240438036)) (q (w 0xc3d840438086 0xdfc0218207008b 0xa404b802f0122 0x40b48147007a) (w 0x42427340438096 0xa404880430042 0x53c01d803d0096 0x40224021804a)))))) (q (q (q (q (q (w 0x39c025800b040e 0x940a780190a46 0x19da012c021028e 0x12a014c0250042) (w 0x1c6401f40338066 0x9402580210052 0x3e00785f68043 0x960258001004d)) (q (w 0x42bd84690af1 0x7cc02440278096 0xfc02b8051042a 0x11ac2c740298256) (w 0x5f4314403b8b0e 0x10e0b3804a807b 0x11c08e802902e5 0xa601280210086))) (q (q (w 0x39a021c80d0029 0x6401380f90022 0x182a008c0210052 0x59c022c60d08d2) (w 0xa400880190096 0x12c08580388023 0x14c2008c0290022 0x84008817d0c3a)) (q (w 0x4c20c83af03ce 0xebc0f381ed0052 0x401480130832 0xe602580110322) (w 0xe408e861d0a41 0x440c8817d03da 0x10641d781e70042 0x12c00080290026)))) (q (q (q (w 0x84008817d02da 0x184c23486108073 0x840be86d480a7 0x12c008819101f2) (w 0xe0401840118072 0xa401c801100ab 0x1a2a014c0070023 0x46408e82470cf6)) (q (w 0xbc1498173056e 0x14400d83830066 0x1a0401081690166 0x1c6433b80870002) (w 0x6e014804b0022 0xd4002800d04cd 0x5cc027806b009a 0x1a2c08e804b01c6))) (q (q (w 0x7ec1ef81410286 0x64425c80fd0592 0x1c6434080210036 0x21c02580010022) (w 0x11bc2e040058052 0xc005400d8b6a 0xf9434540038096 0x1a2c08e81168017)) (q (w 0x1400086810fa6 0x12c00887190042 0xf9c14081528037 0xfe400780050042) (w 0x12c00887190036 0x39a002c011000e 0xe04018804b006e 0x1a9c27e4011800e))))) (q (q (q (q (w 0x12a41d9401b88d2 0x1c0420c811508f6 0x13ec18583250aaa 0xf8408e824d0036) (w 0x11200dc027000a 0x2c4017801b0022 0xc4025800106fe 0x4600c80070702)) (q (w 0xc3412680370089 0xc4008801505ba 0xbc05880e7013a 0x41bf80070702) (w 0x2012008c0190096 0x460258011031a 0x1b43dd86d10795 0x9408c811d008e))) (q (q (w 0x6e008804b0e32 0x1c640088835007d 0x11ac2e240218096 0x76c02540298b6a) (w 0xc61ee8455005f 0x644024801b0041 0xbe4224844502fa 0x1c640148031089a)) (q (w 0x1bba00dc0110096 0x1400d83ff07ba 0xbc228401b8096 0x12a00dc3dd0036) (w 0x6c002812b0252 0xf40b840218022 0x1a2c02580010d02 0x4ac35881470042)))) (q (q (q (w 0xc600280110036 0x12c01882070081 0x6c095800502d2 0x1fb437740318022) (w 0x474002812b07fa 0x4400d86810d16 0xc41cf804b0002 0x3410640058042)) (q (w 0x12c00282ff0312 0x54015800a801b 0x3c44098003028e 0x5c4007800d07f2) (w 0x1417f81890cce 0x2122001c0070096 0x1c64001400b86fe 0x1c01140038096))) (q (q (w 0xc103820b03f2 0x205403381470096 0x12c38c800505fe 0x12c00282ff0312) (w 0x460608002801b 0xf8c210834d02a5 0x3c0cc83a10022 0x1b94092868b07f2)) (q (w 0x12c103882b0822 0x1417f8009001a 0x52007c0070006 0x194c22e800f00fe) (w 0x2441584110dca 0x81c006800505fe 0x1c6402580030002 0x1c64340400f8096))))))) (q (q (q (q (w 0x3c003804b0002 0x46400581b2800f 0x139c0e386e50a46 0x444125858d100a) (w 0x3400385670306 0xbfc0008003040e 0x1ab2000c04b000a 0x62409581050e6e)) (q (w 0x4025800505fe 0x7ac066809c8007 0x88c40981f9028e 0x1417f8189044a) (w 0xc00082270096 0x402001c00101ce 0xbfc000804b0312 0x5c0da4007800a))) (q (q (w 0x55c08c801f01be 0x7440e82c7019e 0x2014073800b005a 0x9c00282ff0312) (w 0x12c00180070216 0x10a003c0010256 0x7bc02283cf0fe2 0xe9402981410cce)) (q (w 0x12c0c4806702ae 0xf5c001800505fe 0x272005c001000e 0x272006c0010dee) (w 0x341dd82ab0502 0x123402780450016 0x19c0ab8053028e 0x1c025818907ae)))) (q (q (w 0x4001800505fe 0xe000812b00aa 0x403381db0889 0x1417f81890006) (w 0x6400080290096 0x425a40078006 0xbfc0258189000e 0x155a005c003000a)) (q (w 0x40098029005e 0x2600480030832 0x7e400586a50075 0x640178025043e) (w 0x51c00180010096 0x6240048015000e 0x25800505fe 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h64 h79 h84 h90 h95 h109 h119 h120 h123 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u55 := (R u64 (R u63 Z3234 63) 64)
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1508,Z2787,Z4147⟩,⟨Z460,Z1866,Z3412,Z460⟩,⟨Z816,(R u98 Z2163 98),Z3941,Z816⟩,⟨Z1190,(R u127 (R u111 Z2416 111) 127),Z4053,Z1190⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1655 u95 95) u128 128),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u65 Z128 65)⟩,⟨Z558,Z1958,Z3756,Z558⟩,⟨(R u84 Z948 84),Z2229,(R Z3964 u79 79),(R u84 Z948 84)⟩,⟨Z1280,Z2499,Z4074,Z1280⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1736 98),(R (R Z3015 u90 90) u114 114),(R u65 Z239 65)⟩,⟨Z617,(R Z2037 u56 56),Z3896,Z617⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2267,(R Z3997 u109 109),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1397,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4100,Z1397⟩⟩,⟨⟨Z353,Z1792,(R (R Z3224 u125 125) u128 128),Z353⟩,⟨Z716,Z2088,Z3920,Z716⟩,⟨(R u18 Z1077 18),Z2345,Z4031,(R u18 Z1077 18)⟩,⟨(R Z1443 u90 90),Z2700,Z4121,(R Z1443 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1536,(R u120 Z2898 120),Z4155⟩,⟨Z498,Z1881,Z3525,Z498⟩,⟨Z822,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3947,Z822⟩,⟨(R u120 Z1217 120),(R u64 Z2447 64),Z4060,(R u120 Z1217 120)⟩⟩,⟨⟨Z159,(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),Z159⟩,⟨Z565,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3793,Z565⟩,⟨(R u84 Z952 84),Z2242,(R Z3969 u79 79),(R u84 Z952 84)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2525,Z4080,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z282,Z1751,Z3111,Z282⟩,⟨Z628,(R u120 Z2047 120),Z3903,Z628⟩,⟨Z1025,Z2271,Z4013,Z1025⟩,⟨Z1410,(R Z2643 u119 119),(R Z4104 u109 109),Z1410⟩⟩,⟨⟨Z400,(R u34 Z1802 34),(R u64 (R u63 Z3265 63) 64),Z400⟩,⟨Z722,(R u34 Z2119 34),Z3925,Z722⟩,⟨Z1129,Z2368,Z4035,Z1129⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4125 u109 109),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1551 u86 86) u90 90),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4160⟩,⟨Z518,(R u98 Z1936 98),Z3633,Z518⟩,⟨(R Z828 u79 79),Z2200,Z3952,(R Z828 u79 79)⟩,⟨(R u120 Z1228 120),(R u111 Z2465 111),Z4065,(R u120 Z1228 120)⟩⟩,⟨⟨(R Z218 u133 133),(R u98 (R u65 Z1692 65) 98),Z2965,(R Z218 u133 133)⟩,⟨Z595,(R u111 Z1989 111),Z3816,Z595⟩,⟨(R u84 (R u82 Z997 82) 84),Z2255,(R Z3975 u79 79),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R u34 (R u18 Z2551 18) 34),(R Z4084 u109 109),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z308,Z1765,(R (R Z3119 u123 123) u128 128),Z308⟩,⟨Z652,(R u120 Z2056 120),Z3909,Z652⟩,⟨Z1039,(R (R (R Z2300 u47 47) u61 61) u173 173),Z4019,Z1039⟩,⟨Z1427,(R (R Z2673 u20 20) u56 56),Z4111,Z1427⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1828 98),(R u64 (R u63 Z3271 63) 64),(R u1 Z426 1)⟩,⟨Z783,(R u98 Z2145 98),Z3931,Z783⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2374,(R Z4040 u109 109),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),(R Z4132 u109 109),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),(R (R Z1627 u31 31) u160 160),Z2912,Z4167⟩,⟨Z541,(R u98 Z1943 98),Z3642,Z541⟩,⟨Z917,(R u111 Z2209 111),Z3958,Z917⟩,⟨Z1248,Z2476,(R Z4069 u109 109),Z1248⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1730 98),Z2994,(R u65 Z232 65)⟩,⟨Z612,Z2011,Z3866,Z612⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2261,(R Z3980 u79 79),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2594,Z4094,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z329,Z1780,Z3177,Z329⟩,⟨(R Z693 u142 142),Z2065,Z3916,(R Z693 u142 142)⟩,⟨Z1069,Z2333,(R Z4024 u109 109),Z1069⟩,⟨(R u84 Z1437 84),(R u84 Z2682 84),Z4115,(R u84 Z1437 84)⟩⟩,⟨⟨(R u65 Z446 65),Z1850,Z3318,(R u65 Z446 65)⟩,⟨Z788,(R u98 Z2157 98),Z3937,Z788⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2378 u109 109),Z4048,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1500,Z2753,Z4138,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1510,(R u120 Z2793 120),Z4149⟩,⟨Z472,Z1867,Z3488,Z472⟩,⟨Z817,Z2170,Z3943,Z817⟩,⟨(R u84 Z1213 84),(R u127 (R u111 Z2425 111) 127),Z4054,(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1656 u95 95) u128 128),Z2947,(R u65 Z130 65)⟩,⟨(R Z559 u79 79),Z1959,Z3765,(R Z559 u79 79)⟩,⟨(R u84 Z949 84),Z2230,(R Z3965 u79 79),(R u84 Z949 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2511,Z4076,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z249,(R u98 Z1739 98),(R (R Z3016 u90 90) u114 114),Z249⟩,⟨Z618,(R u120 Z2040 120),(R Z3897 u79 79),Z618⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2268,Z3999,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1400,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4101,Z1400⟩⟩,⟨⟨Z366,Z1794,(R (R Z3225 u125 125) u128 128),Z366⟩,⟨Z719,Z2093,Z3922,Z719⟩,⟨(R u18 Z1081 18),Z2350,Z4032,(R u18 Z1081 18)⟩,⟨Z1447,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4122,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1542,(R u120 Z2901 120),Z4156⟩,⟨(R (R Z509 u66 66) u90 90),(R Z1900 u109 109),Z3582,(R (R Z509 u66 66) u90 90)⟩,⟨Z823,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3949,Z823⟩,⟨(R u84 Z1225 84),(R (R Z2457 u47 47) u176 176),Z4062,(R u84 Z1225 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),(R u84 Z184 84)⟩,⟨(R Z587 u140 140),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3794,(R Z587 u140 140)⟩,⟨(R u84 Z953 84),Z2252,(R Z3970 u79 79),(R u84 Z953 84)⟩,⟨(R u18 Z1290 18),(R (R Z2537 u81 81) u114 114),Z4081,(R u18 Z1290 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1752,Z3112,(R (R Z296 u66 66) u86 86)⟩,⟨Z633,(R u120 Z2051 120),Z3906,Z633⟩,⟨Z1027,Z2275,Z4015,Z1027⟩,⟨(R Z1420 u20 20),(R (R Z2645 u119 119) u123 123),Z4105,(R Z1420 u20 20)⟩⟩,⟨⟨Z402,(R u34 Z1811 34),(R u64 (R u63 Z3267 63) 64),Z402⟩,⟨Z723,(R u34 Z2122 34),Z3928,Z723⟩,⟨Z1130,Z2369,Z4037,Z1130⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),Z2733,(R Z4128 u109 109),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨Z88,Z1606,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4161⟩,⟨Z519,(R u98 Z1937 98),Z3635,Z519⟩,⟨(R u18 (R u1 Z836 1) 18),(R u111 Z2201 111),Z3953,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1235,(R u111 Z2466 111),Z4066,Z1235⟩⟩,⟨⟨(R u65 Z225 65),(R u98 (R u65 Z1694 65) 98),Z2966,(R u65 Z225 65)⟩,⟨Z596,Z1991,Z3817,Z596⟩,⟨(R u84 (R u82 Z998 82) 84),Z2257,(R Z3976 u79 79),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R u34 (R u18 Z2557 18) 34),Z4085,(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z309,Z1769,(R (R Z3120 u123 123) u128 128),Z309⟩,⟨(R (R Z666 u79 79) u109 109),(R u120 Z2057 120),Z3912,(R (R Z666 u79 79) u109 109)⟩,⟨Z1046,(R (R (R Z2302 u47 47) u61 61) u173 173),Z4021,Z1046⟩,⟨(R u84 Z1428 84),(R u120 Z2678 120),Z4112,(R u84 Z1428 84)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1836 98),(R u64 (R u63 Z3274 63) 64),(R u65 Z437 65)⟩,⟨Z785,(R u98 Z2148 98),Z3932,Z785⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2375,Z4041,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4133,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1646,(R (R (R Z2933 u59 59) u61 61) u185 185),(R u65 Z117 65)⟩,⟨Z546,(R u98 Z1948 98),Z3691,Z546⟩,⟨Z934,(R Z2220 u123 123),Z3959,Z934⟩,⟨Z1273,Z2479,Z4070,Z1273⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1731 98),Z2997,(R u65 Z233 65)⟩,⟨Z614,Z2015,Z3868,Z614⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2262,Z3983,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2610,Z4097,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z348 u79 79),Z1782,Z3220,(R Z348 u79 79)⟩,⟨Z701,Z2068,Z3917,Z701⟩,⟨(R (R Z1070 u81 81) u86 86),Z2336,Z4025,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u84 Z1438 84),(R u120 Z2690 120),Z4116,(R u84 Z1438 84)⟩⟩,⟨⟨(R u65 Z447 65),Z1852,Z3325,(R u65 Z447 65)⟩,⟨Z797,(R u98 Z2158 98),Z3938,Z797⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2379 u109 109),Z4049,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1501,(R Z2779 u56 56),Z4139,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1529,(R (R Z2804 u86 86) u114 114),Z4151⟩,⟨(R Z484 u2 2),Z1868,Z3489,(R Z484 u2 2)⟩,⟨Z819,Z2172,Z3945,Z819⟩,⟨(R u84 Z1214 84),(R u111 (R (R Z2430 u79 79) u109 109) 111),(R Z4055 u109 109),(R u84 Z1214 84)⟩⟩,⟨⟨Z139,(R (R Z1657 u95 95) u128 128),Z2948,Z139⟩,⟨(R Z560 u79 79),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3773,(R Z560 u79 79)⟩,⟨(R u84 Z950 84),Z2232,(R Z3966 u79 79),(R u84 Z950 84)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2512,Z4077,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z261,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3017 u90 90) u114 114),Z261⟩,⟨Z621,(R u120 Z2043 120),Z3900,Z621⟩,⟨(R u84 Z1021 84),Z2269,Z4007,(R u84 Z1021 84)⟩,⟨Z1401,(R (R Z2641 u119 119) u123 123),Z4102,Z1401⟩⟩,⟨⟨(R Z377 u136 136),Z1795,(R (R Z3226 u125 125) u128 128),(R Z377 u136 136)⟩,⟨Z720,Z2106,Z3923,Z720⟩,⟨(R u18 Z1083 18),Z2355,Z4033,(R u18 Z1083 18)⟩,⟨Z1452,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4123,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1547 u86 86) u90 90),(R u120 Z2904 120),Z4157⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1917 34),Z3613,(R (R Z510 u66 66) u90 90)⟩,⟨(R Z825 u79 79),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3950,(R Z825 u79 79)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u111 Z2462 111),Z4063,(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨(R u84 Z186 84),(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),(R u84 Z186 84)⟩,⟨(R Z588 u140 140),(R u111 Z1986 111),Z3799,(R Z588 u140 140)⟩,⟨Z960,Z2253,(R (R Z3971 u79 79) u109 109),Z960⟩,⟨(R u18 Z1296 18),(R (R Z2538 u81 81) u114 114),Z4082,(R u18 Z1296 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1763,Z3113,(R (R Z298 u66 66) u86 86)⟩,⟨Z634,(R u120 Z2053 120),Z3907,Z634⟩,⟨Z1037,Z2294,Z4017,Z1037⟩,⟨(R u84 Z1425 84),(R (R Z2646 u119 119) u123 123),Z4108,(R u84 Z1425 84)⟩⟩,⟨⟨Z405,(R u98 Z1826 98),(R u64 (R u63 Z3268 63) 64),Z405⟩,⟨Z777,(R u34 Z2125 34),Z3929,Z777⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2370,Z4038,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z2736,(R Z4130 u109 109),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z1619 64),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4165⟩,⟨Z522,(R u98 Z1938 98),Z3639,Z522⟩,⟨(R u18 (R u1 Z840 1) 18),(R u111 Z2203 111),Z3955,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1236,(R u111 Z2468 111),Z4067,Z1236⟩⟩,⟨⟨(R u65 Z227 65),(R u98 (R u65 Z1695 65) 98),Z2991,(R u65 Z227 65)⟩,⟨Z598,(R u111 Z1993 111),Z3849,Z598⟩,⟨(R u84 (R u82 Z999 82) 84),Z2258,(R Z3978 u79 79),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R u34 (R u18 Z2560 18) 34),Z4086,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z310,Z1770,(R (R Z3122 u123 123) u128 128),Z310⟩,⟨(R (R Z670 u79 79) u109 109),Z2059,Z3913,(R (R Z670 u79 79) u109 109)⟩,⟨Z1063,Z2329,Z4022,Z1063⟩,⟨(R u84 Z1429 84),(R u120 Z2679 120),Z4113,(R u84 Z1429 84)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1837 98),(R u64 (R Z3290 u56 56) 64),(R u65 Z440 65)⟩,⟨Z786,(R u98 Z2151 98),Z3934,Z786⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2376 u109 109),Z4042,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2751 u125 125),Z4135,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1649,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z125 65)⟩,⟨Z548,(R u98 Z1949 98),Z3697,Z548⟩,⟨Z935,Z2223,Z3960,Z935⟩,⟨Z1274,(R Z2487 u128 128),Z4071,Z1274⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1732 98),Z3003,(R u65 Z237 65)⟩,⟨Z615,Z2018,Z3891,Z615⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2265,Z3987,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4098,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z350 u79 79),Z1789,Z3221,(R Z350 u79 79)⟩,⟨Z705,Z2076,Z3918,Z705⟩,⟨(R (R Z1072 u81 81) u86 86),Z2338,Z4028,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1439,(R u120 (R u84 Z2691 84) 120),Z4118,Z1439⟩⟩,⟨⟨(R u65 Z449 65),Z1854,Z3328,(R u65 Z449 65)⟩,⟨Z814,(R u98 Z2160 98),Z3939,Z814⟩,⟨Z1182,(R Z2380 u109 109),Z4050,Z1182⟩,⟨Z1503,(R u120 Z2781 120),Z4140,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1530,(R u120 Z2897 120),Z4153⟩,⟨Z486,Z1872,Z3496,Z486⟩,⟨Z820,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3946,Z820⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2435,Z4056,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1663 1) 34),Z2958,Z146⟩,⟨(R Z564 u79 79),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3774,(R Z564 u79 79)⟩,⟨(R u84 Z951 84),Z2233,(R Z3968 u79 79),(R u84 Z951 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2513,Z4078,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R Z272 u2 2),Z1746,Z3071,(R Z272 u2 2)⟩,⟨Z622,(R u120 Z2045 120),Z3901,Z622⟩,⟨Z1023,Z2270,Z4011,Z1023⟩,⟨Z1404,(R (R Z2642 u119 119) u123 123),Z4103,Z1404⟩⟩,⟨⟨Z388,Z1796,(R (R Z3227 u125 125) u128 128),Z388⟩,⟨Z721,(R Z2112 u109 109),Z3924,Z721⟩,⟨(R u18 Z1087 18),Z2367,Z4034,(R u18 Z1087 18)⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4124 u109 109),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1549 u90 90),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4159⟩,⟨Z512,(R u98 Z1932 98),Z3632,Z512⟩,⟨(R Z827 u79 79),(R u111 Z2197 111),(R Z3951 u109 109),(R Z827 u79 79)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u111 Z2463 111),Z4064,(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u84 Z187 84),(R u98 (R u65 Z1689 65) 98),(R (R Z2964 u123 123) u125 125),(R u84 Z187 84)⟩,⟨(R Z590 u140 140),Z1988,Z3800,(R Z590 u140 140)⟩,⟨Z961,Z2254,(R Z3972 u79 79),Z961⟩,⟨Z1341,(R (R Z2539 u81 81) u114 114),(R Z4083 u109 109),Z1341⟩⟩,⟨⟨Z300,Z1764,(R (R Z3118 u123 123) u128 128),Z300⟩,⟨Z650,(R u120 Z2054 120),(R Z3908 u109 109),Z650⟩,⟨Z1038,(R (R (R Z2299 u47 47) u61 61) u173 173),Z4018,Z1038⟩,⟨Z1426,Z2647,Z4109,Z1426⟩⟩,⟨⟨(R u1 Z415 1),(R u98 Z1827 98),(R u64 (R u63 Z3270 63) 64),(R u1 Z415 1)⟩,⟨Z780,(R u34 Z2126 34),(R Z3930 u109 109),Z780⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2371,Z4039,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨Z1478,(R (R Z2747 u119 119) u125 125),(R Z4131 u109 109),Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z1621 64),(R (R u120 Z2911 120) u128 128),Z4166⟩,⟨Z531,(R u98 Z1942 98),Z3641,Z531⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u111 Z2207 111),Z3956,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1247,(R u111 Z2470 111),Z4068,Z1247⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R Z1729 u2 2) 34),Z2992,(R u65 Z231 65)⟩,⟨Z610,(R Z2007 u119 119),Z3854,Z610⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2259,(R Z3979 u79 79),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z4092,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z320,Z1778,(R Z3123 u128 128),Z320⟩,⟨Z671,Z2064,Z3915,Z671⟩,⟨Z1064,Z2332,Z4023,Z1064⟩,⟨Z1430,(R u120 (R u84 Z2680 84) 120),(R Z4114 u109 109),Z1430⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1839 98),Z3317,(R u65 Z443 65)⟩,⟨Z787,(R u98 Z2154 98),Z3935,Z787⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2377 u109 109),Z4047,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4136,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1654 u95 95) u128 128),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z126 65)⟩,⟨Z554,(R u98 Z1950 98),Z3745,Z554⟩,⟨Z936,Z2227,(R Z3963 u79 79),Z936⟩,⟨Z1277,Z2488,Z4073,Z1277⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1735 98),(R (R Z3013 u90 90) u114 114),(R u65 Z238 65)⟩,⟨Z616,Z2020,Z3895,Z616⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2266,Z3995,(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1394,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4099,Z1394⟩⟩,⟨⟨(R Z351 u79 79),Z1791,Z3223,(R Z351 u79 79)⟩,⟨Z713,Z2077,(R Z3919 u79 79),Z713⟩,⟨(R (R Z1074 u81 81) u86 86),Z2339,Z4029,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u84 Z1440 84),(R u120 (R u84 Z2692 84) 120),Z4119,(R u84 Z1440 84)⟩⟩,⟨⟨(R u65 Z452 65),Z1855,Z3380,(R u65 Z452 65)⟩,⟨Z815,(R u98 Z2161 98),(R Z3940 u79 79),Z815⟩,⟨Z1185,(R u127 (R u111 Z2414 111) 127),Z4052,Z1185⟩,⟨Z1506,(R u120 Z2782 120),Z4143,Z1506⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
