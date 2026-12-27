import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 14228750536) (lf 3424599) (lf 17314168838)) (node (lf 7969714099905612644488) (lf 14027399313) (lf 100066161770526) (lf 7969714099905612644488)) (node (lf 12282306727) (lf 120960977551514) (lf 12282306727) (lf 12282306727)) (node (lf 12685058227) (lf 1666395641519816786) (lf 12685058227) (lf 12685058227))) (node (node (lf 17043571204107) (lf 14564335817) (lf 3244397) (lf 17043571204107)) (node (lf 120409073901723) (lf 16309248211) (lf 119859250413626) (lf 120409073901723)) (node (lf 1400875) (lf 6376054815) (lf 1400875) (lf 1400875)) (node (lf 101167352135830) (lf 3187075) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1728661) (lf 5436448843) (lf 3416479) (lf 1728661)) (node (lf 10551960966121102950414) (lf 12617996333166656897046) (lf 1917034) (lf 10551960966121102950414)) (node (lf 15906349229) (lf 16242229475) (lf 15906349229) (lf 15906349229)) (node (lf 33539064487963) (lf 3522847) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 47830836371463) (lf 114912858267791) (lf 126453501706256) (lf 47830836371463)) (node (lf 88521357598865) (lf 14564384969) (lf 88521357598865) (lf 88521357598865)) (node (lf 63225878470707) (lf 1925227) (lf 63225878470707) (lf 63225878470707)) (node (lf 103916399665309) (lf 3522871) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 2617434119) (lf 118211393167559) (lf 3490139) (lf 2617434119)) (node (lf 32437673631771) (lf 63227757764691) (lf 128653464518686) (lf 32437673631771)) (node (lf 126456052383911) (lf 14832853205) (lf 126456052383911) (lf 126456052383911)) (node (lf 16443220149) (lf 134156727894194) (lf 16443220149) (lf 16443220149))) (node (node (lf 9961593089371192508422) (lf 1663051) (lf 3482023) (lf 9961593089371192508422)) (node (lf 121506572230797) (lf 7852499029) (lf 119860592590926) (lf 121506572230797)) (node (lf 15772000427) (lf 1810641) (lf 15772000427) (lf 15772000427)) (node (lf 3825655861) (lf 3293443) (lf 3825655861) (lf 3825655861))) (node (node (lf 1466523) (lf 14027432139) (lf 3441023) (lf 1466523)) (node (lf 87971601793166) (lf 119311441649815) (lf 87971601793166) (lf 87971601793166)) (node (lf 11812520078) (lf 1612345848116297798) (lf 11812520078) (lf 11812520078)) (node (lf 1414163272302936090) (lf 3260709) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 12282175639) (lf 114363102445710) (lf 86871619387416) (lf 12282175639)) (node (lf 10805813401) (lf 14564270233) (lf 10805813401) (lf 10805813401)) (node (lf 12550840499) (lf 129207851638955) (lf 12550840499) (lf 12550840499)) (node (lf 103915929829532) (lf 3375425) (lf 103915929829532) (lf 103915929829532)))) (node (node (node (lf 109962438312073) (lf 117661570236615) (lf 3260771) (lf 109962438312073)) (node (lf 50031738740763) (lf 120410953392339) (lf 113261912113206) (lf 50031738740763)) (node (lf 11879653543) (lf 121510733389981) (lf 11879653543) (lf 11879653543)) (node (lf 31339772796951) (lf 1675403390463148084) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 13892837519) (lf 58829979607051) (lf 3342709) (lf 13892837519)) (node (lf 8117414157133615890572) (lf 14295916693) (lf 1687630) (lf 8117414157133615890572)) (node (lf 7315234859) (lf 1777825) (lf 7315234859) (lf 7315234859)) (node (lf 3825655833) (lf 3482023) (lf 3825655833) (lf 3825655833))) (node (node (lf 10537345173) (lf 14832771277) (lf 83572547584016) (lf 10537345173)) (node (lf 2214846493) (lf 118761685827734) (lf 2214846493) (lf 2214846493)) (node (lf 401453) (lf 127008828350631) (lf 401453) (lf 401453)) (node (lf 103366643826858) (lf 3211559) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12282224791) (lf 5436465225) (lf 117657945423896) (lf 12282224791)) (node (lf 1417385) (lf 12765570287955625001034) (lf 1417385) (lf 1417385)) (node (lf 133603213631667) (lf 7315742797) (lf 133603213631667) (lf 133603213631667)) (node (lf 175925887434800) (lf 3178821) (lf 175925887434800) (lf 175925887434800)))) (node (node (node (lf 112710479126669) (lf 14027399367) (lf 3424615) (lf 112710479126669)) (node (lf 12550643867) (lf 14698586323) (lf 128655075131446) (lf 12550643867)) (node (lf 11879653513) (lf 6376087639) (lf 11879653513) (lf 11879653513)) (node (lf 1396146124410372118) (lf 206715971371064) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 7674638256168252850316) (lf 129207314800843) (lf 3449251) (lf 7674638256168252850316)) (node (lf 18144022421519) (lf 14832803989) (lf 126458467762266) (lf 18144022421519)) (node (lf 15906218155) (lf 63229100089443) (lf 15906218155) (lf 15906218155)) (node (lf 101717107974297) (lf 3244303) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 30238650343447) (lf 12322848423588720623686) (lf 102264245534736) (lf 30238650343447)) (node (lf 2214830097) (lf 5973401673) (lf 2214830097) (lf 2214830097)) (node (lf 11879686289) (lf 127008761233574) (lf 11879686289) (lf 11879686289)) (node (lf 1548349) (lf 3277107) (lf 1548349) (lf 1548349))) (node (node (lf 101715094462601) (lf 14027448521) (lf 86871887822876) (lf 101715094462601)) (node (lf 1368103) (lf 121510733439179) (lf 1368103) (lf 1368103)) (node (lf 3825639475) (lf 202317388120112) (lf 3825639475) (lf 3825639475)) (node (lf 178126521466952) (lf 3490127) (lf 178126521466952) (lf 178126521466952))))) (node (node (node (node (lf 1543626759) (lf 1630279) (lf 3490135) (lf 1543626759)) (node (lf 7969822190145161576596) (lf 941365585509941392) (lf 113260301500446) (lf 7969822190145161576596)) (node (lf 15503532199) (lf 120410617757850) (lf 15503532199) (lf 15503532199)) (node (lf 16443154611) (lf 1666395090623021106) (lf 16443154611) (lf 16443154611))) (node (node (lf 17043571204103) (lf 15638077641) (lf 3285391) (lf 17043571204103)) (node (lf 14698373275) (lf 5973385299) (lf 126456320278586) (lf 14698373275)) (node (lf 1342104577746755594) (lf 6375989279) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 101167352037526) (lf 3195139) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1269911) (lf 6241755211) (lf 3359103) (lf 1269911)) (node (lf 10551960965571011592206) (lf 12617996333166656798742) (lf 1982578) (lf 10551960965571011592206)) (node (lf 11476983951) (lf 16242262243) (lf 11476983951) (lf 11476983951)) (node (lf 32439015923739) (lf 3178789) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 47832447049751) (lf 113813078204559) (lf 128652524994576) (lf 47832447049751)) (node (lf 10805829785) (lf 14564384921) (lf 10805829785) (lf 10805829785)) (node (lf 1378164162030895155) (lf 1630362445917470794) (lf 1378164162030895155) (lf 1378164162030895155)) (node (lf 103916399599773) (lf 3391803) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 4765048839) (lf 127007486189767) (lf 3178845) (lf 4765048839)) (node (lf 50029859676187) (lf 63228026216531) (lf 133051511095326) (lf 50029859676187)) (node (lf 1384489) (lf 14832853197) (lf 1384489) (lf 1384489)) (node (lf 9002857885867424759956) (lf 134156727763122) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 10671497359) (lf 50033081294923) (lf 3391859) (lf 10671497359)) (node (lf 121506572181645) (lf 14564368595) (lf 126457662455886) (lf 121506572181645)) (node (lf 15772115115) (lf 1810593) (lf 15772115115) (lf 15772115115)) (node (lf 3825655849) (lf 3326211) (lf 3825655849) (lf 3825655849))) (node (node (lf 1728667) (lf 14832738507) (lf 3473791) (lf 1728667)) (node (lf 87971601760398) (lf 118761685926086) (lf 87971601760398) (lf 87971601760398)) (node (lf 11409866894) (lf 1612345848116297766) (lf 11409866894) (lf 11409866894)) (node (lf 103916399648939) (lf 3309861) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 14429659287) (lf 113813011087502) (lf 100065759117336) (lf 14429659287)) (node (lf 10805813393) (lf 1794139) (lf 10805813393) (lf 10805813393)) (node (lf 133603213615283) (lf 129758144512202) (lf 133603213615283) (lf 133603213615283)) (node (lf 4094107697) (lf 3440961) (lf 4094107697) (lf 4094107697)))) (node (node (node (lf 1812062219) (lf 126457663258823) (lf 3309923) (lf 1812062219)) (node (lf 10404369013426366930954) (lf 133605092925651) (lf 117659958689846) (lf 10404369013426366930954)) (node (lf 12416524455) (lf 14832803997) (lf 12416524455) (lf 12416524455)) (node (lf 1396146674501828646) (lf 16443408564) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 114908697059465) (lf 120410416455883) (lf 3252619) (lf 114908697059465)) (node (lf 1302559) (lf 14832836821) (lf 119861129461846) (lf 1302559)) (node (lf 7315365933) (lf 1712289) (lf 7315365933) (lf 7315365933)) (node (lf 466997) (lf 3514795) (lf 466997) (lf 466997))) (node (node (lf 99516339658901) (lf 15906513101) (lf 85771570872336) (lf 99516339658901)) (node (lf 2214846489) (lf 118211594469526) (lf 2214846489) (lf 2214846489)) (node (lf 3288670225) (lf 127558852821190) (lf 3288670225) (lf 3288670225)) (node (lf 103366643826842) (lf 3309863) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14429708439) (lf 5436465169) (lf 119856968712216) (lf 14429708439)) (node (lf 1482921) (lf 12765570287955625000986) (lf 1482921) (lf 1482921)) (node (lf 16308953267) (lf 1639370194860736556) (lf 16308953267) (lf 16308953267)) (node (lf 175925887434784) (lf 3293509) (lf 175925887434784) (lf 175925887434784)))) (node (node (node (lf 112161729937549) (lf 14564270279) (lf 3457383) (lf 112161729937549)) (node (lf 14698127515) (lf 133605361377491) (lf 1490998) (lf 14698127515)) (node (lf 15637815465) (lf 6376087631) (lf 15637815465) (lf 15637815465)) (node (lf 101717107859607) (lf 206715166064696) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 7674638256168252850312) (lf 119860593524939) (lf 3539321) (lf 7674638256168252850312)) (node (lf 17044242358287) (lf 9003002018649834406036) (lf 1785946) (lf 17044242358287)) (node (lf 12685025453) (lf 194621209395299) (lf 12685025453) (lf 12685025453)) (node (lf 101717107875993) (lf 3244315) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 47830836387863) (lf 12322848423588720590862) (lf 113259361976336) (lf 47830836387863)) (node (lf 2214797329) (lf 5973401625) (lf 2214797329) (lf 2214797329)) (node (lf 11879653521) (lf 860263) (lf 11879653521) (lf 11879653521)) (node (lf 4094124085) (lf 3309875) (lf 4094124085) (lf 4094124085))) (node (node (lf 119307280507017) (lf 114912858284177) (lf 119857237147676) (lf 119307280507017)) (node (lf 56628540137479) (lf 121510733373595) (lf 56628540137479) (lf 56628540137479)) (node (lf 4094074931) (lf 202317119488048) (lf 4094074931) (lf 4094074931)) (node (lf 1679561) (lf 3342675) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 2617368583) (lf 56630687948871) (lf 3539287) (lf 2617368583)) (node (lf 7969822190145161560200) (lf 1728595) (lf 117658348077086) (lf 7969822190145161560200)) (node (lf 127005875314855) (lf 1810525) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685090997) (lf 133605898215603) (lf 12685090997) (lf 12685090997))) (node (node (lf 43432789794827) (lf 14027399305) (lf 3375473) (lf 43432789794827)) (node (lf 981886983952629915) (lf 6241820755) (lf 1523770) (lf 981886983952629915)) (node (lf 1342130966025822218) (lf 14832836817) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 100617260679318) (lf 3227907) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1466519) (lf 6241787981) (lf 3383707) (lf 1466519)) (node (lf 88521357615255) (lf 12617996332616565440534) (lf 88521357615255) (lf 88521357615255)) (node (lf 11812552870) (lf 1892455) (lf 11812552870) (lf 11812552870)) (node (lf 1414163272303001642) (lf 3195173) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 47832446984199) (lf 114363102478534) (lf 1179664) (lf 47832446984199)) (node (lf 10805829777) (lf 119311441666201) (lf 10805829777) (lf 10805829777)) (node (lf 12282405043) (lf 1630361895557480490) (lf 12282405043) (lf 12282405043)) (node (lf 103916332548252) (lf 3522875) (lf 103916332548252) (lf 103916332548252)))) (node (node (node (lf 110511187435657) (lf 127008023060679) (lf 3318163) (lf 110511187435657)) (node (lf 32437673615371) (lf 1522279351986061395) (lf 1294366) (lf 32437673615371)) (node (lf 3288670247) (lf 14832853149) (lf 3288670247) (lf 3288670247)) (node (lf 1499191) (lf 133605831098546) (lf 1499191) (lf 1499191))) (node (node (lf 113810124972175) (lf 58829979639883) (lf 3424627) (lf 113810124972175)) (node (lf 8117288054694580748428) (lf 14832804051) (lf 128656685744206) (lf 8117288054694580748428)) (node (lf 128655344107691) (lf 1777873) (lf 128655344107691) (lf 128655344107691)) (node (lf 3825655833) (lf 3350935) (lf 3825655833) (lf 3825655833))) (node (node (lf 1728691) (lf 15906480331) (lf 3506559) (lf 1728691)) (node (lf 87421510402190) (lf 118761685926038) (lf 87421510402190) (lf 87421510402190)) (node (lf 1450033) (lf 1612345848116068390) (lf 1450033) (lf 1450033)) (node (lf 103916399583387) (lf 3326245) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 100615985504407) (lf 1712209) (lf 102264782405656) (lf 100615985504407)) (node (lf 10805780625) (lf 51133398278219) (lf 10805780625) (lf 10805780625)) (node (lf 16308936883) (lf 129758144512170) (lf 16308936883) (lf 16308936883)) (node (lf 4094107681) (lf 3522881) (lf 4094107681) (lf 4094107681)))) (node (node (node (lf 5033287691) (lf 126458200129735) (lf 3342691) (lf 5033287691)) (node (lf 10671595675) (lf 14430150867) (lf 119858981978166) (lf 10671595675)) (node (lf 15637749927) (lf 14832738461) (lf 15637749927) (lf 15637749927)) (node (lf 1396146674501828630) (lf 206715971502168) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 114908697043081) (lf 129206509478091) (lf 3375481) (lf 114908697043081)) (node (lf 18144022454295) (lf 16443449557) (lf 126458199326806) (lf 18144022454295)) (node (lf 11879686315) (lf 120960776274080) (lf 11879686315) (lf 11879686315)) (node (lf 466985) (lf 3547567) (lf 466985) (lf 466985))) (node (node (lf 117108525703317) (lf 1695823) (lf 86871082516496) (lf 117108525703317)) (node (lf 2214846481) (lf 1777753) (lf 2214846481) (lf 2214846481)) (node (lf 401449) (lf 127558852821158) (lf 401449) (lf 401449)) (node (lf 103366643761306) (lf 3244331) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14429905047) (lf 14027448525) (lf 126454038577176) (lf 14429905047)) (node (lf 1482925) (lf 12765570287955624935450) (lf 1482925) (lf 1482925)) (node (lf 16308986035) (lf 15906472108) (lf 16308986035) (lf 16308986035)) (node (lf 175925887369248) (lf 3342661) (lf 175925887369248) (lf 175925887369248)))) (node (node (node (lf 112161730035853) (lf 15638012103) (lf 3391851) (lf 112161730035853)) (node (lf 12550660251) (lf 14698602707) (lf 113262180548666) (lf 12550660251)) (node (lf 12416524425) (lf 6376087583) (lf 12416524425) (lf 12416524425)) (node (lf 828762948696850582) (lf 3129438) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1237141) (lf 128656686547147) (lf 3187075) (lf 1237141)) (node (lf 10551960966121102983190) (lf 48934106587207) (lf 133056342933606) (lf 10551960966121102983190)) (node (lf 15906250925) (lf 133606435250403) (lf 15906250925) (lf 15906250925)) (node (lf 101716906541208) (lf 3359007) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 47832447000599) (lf 12322848423038629232654) (lf 117657408552976) (lf 47832447000599)) (node (lf 88521357631641) (lf 14564384981) (lf 88521357631641) (lf 88521357631641)) (node (lf 1466419) (lf 860233) (lf 1466419) (lf 1466419)) (node (lf 4094124077) (lf 3359031) (lf 4094124077) (lf 4094124077))) (node (node (lf 119307280490633) (lf 14027448465) (lf 126454307012636) (lf 119307280490633)) (node (lf 1324087979945549830) (lf 120960977617098) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 7852204085) (lf 1990771) (lf 7852204085) (lf 7852204085)) (node (lf 1745097) (lf 3359063) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 4764852231) (lf 56630687883271) (lf 3391835) (lf 4764852231)) (node (lf 1269787) (lf 50033618231379) (lf 119857371365406) (lf 1269787)) (node (lf 15503646887) (lf 1567303803253391388) (lf 15503646887) (lf 15503646887)) (node (lf 16443187381) (lf 134156727894226) (lf 16443187381) (lf 16443187381))) (node (node (lf 43432789794823) (lf 15638143177) (lf 3457393) (lf 43432789794823)) (node (lf 1286173) (lf 7852466261) (lf 117661569302606) (lf 1286173)) (node (lf 12550774955) (lf 1810649) (lf 12550774955) (lf 12550774955)) (node (lf 1515577) (lf 3285391) (lf 1515577) (lf 1515577))) (node (node (lf 1728663) (lf 7315529805) (lf 3408255) (lf 1728663)) (node (lf 87971601793174) (lf 119311441748167) (lf 87971601793174) (lf 87971601793174)) (node (lf 11812552846) (lf 56631493189671) (lf 11812552846) (lf 11812552846)) (node (lf 1414163272303001626) (lf 3227941) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 10671562903) (lf 114363102478478) (lf 85772107743256) (lf 10671562903)) (node (lf 88521223381137) (lf 14564368537) (lf 88521223381137) (lf 88521223381137)) (node (lf 133602945179827) (lf 130307900137643) (lf 133602945179827) (lf 133602945179827)) (node (lf 103916332482716) (lf 3350935) (lf 103916332482716) (lf 103916332482716)))) (node (node (node (lf 109962438246537) (lf 127008023109831) (lf 3514795) (lf 109962438246537)) (node (lf 50029859659787) (lf 1522279352254496851) (lf 102266795671606) (lf 50029859659787)) (node (lf 3825606697) (lf 121510733455517) (lf 3825606697) (lf 3825606697)) (node (lf 31339772796967) (lf 2007157) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 13892722831) (lf 50033081278475) (lf 3277173) (lf 13892722831)) (node (lf 8117414157133615939732) (lf 16443416787) (lf 133054732320846) (lf 8117414157133615939732)) (node (lf 3288703019) (lf 14564335777) (lf 3288703019) (lf 3288703019)) (node (lf 466999) (lf 3449251) (lf 466999) (lf 466999))) (node (node (lf 945853788618670228) (lf 13758980237) (lf 3539327) (lf 945853788618670228)) (node (lf 1318945) (lf 972895731106496662) (lf 1318945) (lf 1318945)) (node (lf 3288702993) (lf 1612345298024710182) (lf 3288702993) (lf 3288702993)) (node (lf 102816351084699) (lf 3162407) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 118208171548823) (lf 5436465229) (lf 113259898847256) (lf 118208171548823)) (node (lf 160532187676712) (lf 50033349713947) (lf 160532187676712) (lf 160532187676712)) (node (lf 12550856883) (lf 129207784521898) (lf 12550856883) (lf 12550856883)) (node (lf 3825606689) (lf 3547567) (lf 3825606689) (lf 3825606689)))) (node (node (node (lf 2885902347) (lf 5973286983) (lf 3359079) (lf 2885902347)) (node (lf 120407194837147) (lf 133605361361107) (lf 126456051843126) (lf 120407194837147)) (node (lf 12416589993) (lf 995415378645057692) (lf 12416589993) (lf 12416589993)) (node (lf 1396146674501730326) (lf 206715971502136) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 7674566190327676371080) (lf 129207314784459) (lf 3424633) (lf 7674566190327676371080)) (node (lf 18144022454287) (lf 16443482325) (lf 1753174) (lf 18144022454287)) (node (lf 12684992683) (lf 1859683) (lf 12684992683) (lf 12684992683)) (node (lf 466969) (lf 3383707) (lf 466969) (lf 466969))) (node (node (lf 1237015) (lf 43435743043599) (lf 100065222246416) (lf 1237015)) (node (lf 2214830105) (lf 5973401685) (lf 2214830105) (lf 2214830105)) (node (lf 401425) (lf 127558852591782) (lf 401425) (lf 401425)) (node (lf 102816283967642) (lf 3309867) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 118209782210711) (lf 114912858316945) (lf 1245208) (lf 118209782210711)) (node (lf 12081004712) (lf 12765570287405265141786) (lf 12081004712) (lf 12081004712)) (node (lf 1482805) (lf 202317388120144) (lf 1482805) (lf 1482805)) (node (lf 175925618933792) (lf 3457359) (lf 175925618933792) (lf 175925618933792)))) (node (node (node (lf 1171471) (lf 13490512009) (lf 3457387) (lf 1171471)) (node (lf 14698143899) (lf 16309215443) (lf 117660227125306) (lf 14698143899)) (node (lf 15637881001) (lf 6376054863) (lf 15637881001) (lf 15637881001)) (node (lf 101167352135846) (lf 3162371) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1269909) (lf 128657491853515) (lf 3219847) (lf 1269909)) (node (lf 10551960966121102983182) (lf 12617996333166656897094) (lf 1884262) (lf 10551960966121102983182)) (node (lf 12684992653) (lf 15705358563) (lf 12684992653) (lf 12684992653)) (node (lf 1531963) (lf 3490079) (lf 1531963) (lf 1531963))) (node (node (lf 30238650327047) (lf 114912858300615) (lf 119856431841296) (lf 30238650327047)) (node (lf 10805829789) (lf 119311441764505) (lf 10805829789) (lf 10805829789)) (node (lf 32439284441139) (lf 15638003880) (lf 32439284441139) (lf 32439284441139)) (node (lf 4094124061) (lf 3424567) (lf 4094124061) (lf 4094124061))) (node (node (lf 119309428007049) (lf 14027432081) (lf 1277980) (lf 119309428007049)) (node (lf 1324114368224616454) (lf 120960977617050) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 12416622771) (lf 64329148555347) (lf 12416622771) (lf 12416622771)) (node (lf 1745101) (lf 3408215) (lf 1745101) (lf 1745101))))))
set_option maxRecDepth 65536 in
private def p2457769 : Prog := (q (q (q (q (q (q (q (q (q (w 0x802262c29b0595 0x86413344c78442 0x80c1a444c984d6 0x105e22284168997) (w 0xfa21dec4450779 0x24405e44cd888a 0x134613b8266899f 0xed41f644d3805e)) (q (w 0xfac21c843687db 0x10de0ab81f687d7 0xb4a26ac33d06a5 0xb9410044d7853e) (w 0x136e1ad839489b3 0xecc26ec44d0739 0x138606084df877e 0xede1db84430739))) (q (q (w 0x13961cc84e3886a 0xbf220dc3b10835 0x4541af44e78472 0x13ae14d82fc89d3) (w 0x9a4263c249098d 0x9dc13d820089db 0xf061da83c084f7 0xdcc1e384330841)) (q (w 0x4ac0a5437381de 0x52c08881088843 0x1a40d04111828e 0x13c602b81a089df) (w 0xd3e1a780f90349 0x9aa279c091017d 0x47c0cf44ed89da 0x9a2082c10506ae)))) (q (q (q (w 0x39406544f584fa 0x13e60d7819289ef 0x131a27dc1870725 0x41c1aa44c78556) (w 0x13fe01880c889fb 0xfe21fbc42907ed 0xebc1ef43f9881e 0xf7e18c8486875f)) (q (w 0x140625d8319096d 0x140e18582790401 0x1362224c4490739 0x9d410044d985be) (w 0x123419084b68a0b 0x120c19084a68a0f 0xc8c18f84848a13 0x11141ee45098a12))) (q (q (w 0xe661f5839887bb 0xff2200c4390801 0x41c0d243fd888a 0xece1d983be888b) (w 0xf240b183a707b1 0x3bc1d683cc874f 0x75402481d0875b 0x31a1e4c127077f)) (q (w 0xf6604e83cd80ce 0x332285c29d0599 0x1cc063450d8062 0x144604f80c68a1f) (w 0xffc203c441080d 0xf7e1ef848487ff 0xf7c190831d0965 0xd5e083835687bf))))) (q (q (q (q (w 0x11fa242c1070295 0x1334221451383be 0x11f2221c39d03ea 0xd3223ec4a303be) (w 0xa54166434d86b6 0x103c22644cd85be 0x1a40b781a0889b 0xec61d884268a2b)) (q (w 0x8fa213c4390859 0x92c11e442d8492 0x74a11ec2ff0606 0x10d41cd451782de) (w 0x5fc0c281d28a33 0x147621e839e8a37 0x147e07780010786 0x672215c4410855))) (q (q (w 0xe7c000452182ba 0x4d4096439f8742 0xed61da83e48743 0xe6a1f2c047018d) (w 0xa74181452386b6 0x28c17f45258146 0x107e214841e8a4f 0x10a609b813b028d)) (q (w 0x140220ec4410839 0xc242814529813e 0x14ae02583008a07 0xcac1f2452d85fa) (w 0x14be04f83010606 0xb3410482dd0401 0x86c109453185a6 0xb42109c2d3059a)))) (q (q (q (w 0x1062299c2e10412 0x83c13544198872 0x14d618582008873 0x80229bc30b05f9) (w 0xc413345398566 0xbfc02182cc8a77 0x14fe10d82cc8a7b 0xb422a0c24b05fd)) (q (w 0xb8410044c7898e 0x12c166454385ba 0x151e19880c68a8b 0x14d22a4c2ad0401) (w 0xcac064454b8612 0x153e12f82ca8a9b 0xfc2282c2790a09 0xfc60fc80010a3a))) (q (q (w 0xe4a0afc15f0a3d 0xc6c239451d8312 0x5c40d2451f88de 0x154e0b881d68aa3) (w 0x117622e831f08b5 0x1556238831908e5 0xe1a2abc29b0599 0x156614b82ff056e)) (q (w 0x9921ecc0e307b1 0x14fc169455b8472 0xe9e1d380ee8a7f 0x2f22a0c5410605) (w 0xe322aec32100b6 0xd441a0455f82e2 0x158e0b281a08ac3 0xfc22b2c407088d)))))) (q (q (q (q (q (w 0x7ca117c22b045e 0x2840e943998732 0xd940e183828acf 0x4610f80108387) (w 0x8022b4c28707e1 0x742173c2e905ce 0xb4a2b5c1830312 0x384065456d841e)) (q (w 0x134611984d081c3 0x100a2b7c0710199 0x133a226c39d089a 0x111c1ce44df89be) (w 0xfd61fa81f8888f 0xe722b8c0450599 0x33c063444b8896 0x100e20784028ae7))) (q (q (w 0x113c1f0c3ef07c1 0x6c41f7c39d032a 0x3b419a457580ba 0x15e602485588aef) (w 0x6822bdc21504c9 0x60c1c9457d80ea 0x15fe02381a08307 0xe6a2c0c0630179)) (q (w 0xd6c1a444e389c6 0x161602683888b07 0x13a61a984e906b1 0xf8e1f18441088d) (w 0x8dc29b41c98392 0x7e61f981f88883 0x60e1c381830719 0x6521f9c40f0811)))) (q (q (q (w 0x15415d440980c6 0x103e03880c68577 0x71a29bc23b06d5 0x159417943e387c6) (w 0x15e41c642f3873a 0x15e615b851c8acb 0x133a266c06b0999 0x14a428344cf863a)) (q (w 0xea61d480008a53 0x21d5c3ab0001 0xe9400043a38746 0xe961e180ee8003) (w 0x3ba1e1c3c501dd 0xf2c07743c5878e 0xe76227839c81df 0xe8a1e3c43d079d))) (q (q (w 0x10fc1e143a3887e 0x621980008787 0x10421e2c4330789 0x10341d443cb8846) (w 0x7e620681f88753 0x16021d5c3e70755 0xb5c0fc43cf8642 0xa5c2b241f985b2)) (q (w 0x10360ef81f287cf 0xf6a208c3b707d1 0x8cc2bd43db8752 0xe24157838c8847) (w 0x10ce11f8264855f 0xfea21ec41103ed 0x1c40d0443f8756 0xecc05e444f82e6))))) (q (q (q (q (w 0xfb40f940bd89ba 0x104620881f28acb 0x4e61b7813906e9 0xa6417f458186d6) (w 0x160611c85808b0f 0xb2a2c4c06f0599 0x6822c5c2d1008e 0xcf40c1458d8372)) (q (w 0xdae19e836a8b1f 0xe541cd817d0721 0x914121825882fb 0xe561f282fe848b) (w 0xb4204dc09b05fd 0x8741aa45918406 0x5d40eb421d86b2 0x16561f481f68b27))) (q (q (w 0x110611b852b0881 0x81415f45978616 0x166e106858a8b33 0xc022cec29f0599) (w 0x5c40cf459f8452 0xc4418782008b43 0xf141ea8124861f 0x11242138380824b)) (q (w 0xe060b781a48623 0xf16226828b0b31 0x74a1eac2510401 0x16141c3444d82e2) (w 0x99410d857a8b0b 0x168e15584e68b33 0x162a2d2c2330a59 0x1140e945a7841e)))) (q (q (q (w 0x162e104858a8b53 0x9922d1c2b30b45 0x14ac27345ab8416 0x5541d6452b8472) (w 0x18c06045ad82a2 0x16c612585388b5f 0x16ce15080a30605 0x9922dac2c704c9)) (q (w 0x18c26745b7846a 0x15261258548899f 0x16e619b812106c9 0x13a22ddc2a10135) (w 0x10c2b64227844e 0x89c1a945bd8096 0x94e1298200844f 0xafa1a9c28b0581))) (q (q (w 0x5d40e945bf8516 0xb122e1c0990b83 0xdd22e2c2f107fe 0xf322e3c39301ea) (w 0xb4206ec0dd012a 0x6dc23545c985c6 0x11406f80c68b97 0x173e09581d68b9b)) (q (w 0x125a2e8c33d06dd 0x23c1d444978a46 0xc5418982008ba7 0x134e11a84d28bab) (w 0x175e0ea818103ad 0x14d22ecc12b03a9 0xe840a545358566 0xc413443a18292))))))) (q (q (q (q (q (q (w 0xff61fe85188bb7 0xffe17b83ff057d 0xdbc1b6824d0475 0xe408c80108a33) (w 0xcf409c4011806e 0x4fc00d411986d6 0x2fa00dc0ad015e 0x802045c08b063a)) (q (w 0x3cc1c940af8416 0x4fe20c834a8273 0x150410082b305fd 0xace16982cd0436) (w 0x3322a0c18103d1 0xab41ea45dd8b52 0xc0e10c83030602 0x44408480f10259))) (q (q (w 0x10b413440f18742 0x4b626382688213 0x84a1eac0730a21 0xa6c1c6442d853a) (w 0x144608381a2898f 0x10da2b7c0310add 0x1cc238443781b6 0x9ac18182668bbf)) (q (w 0x83610682008607 0x15b22f0c1610325 0x4b61078439025a 0xb1e15582c709d9) (w 0x164221cc14106e9 0x1140cf456d85aa 0xe2a2f1c1a30b23 0xc6425d45e5808e)))) (q (q (q (w 0x17a604e80cc8bcf 0xb6c0fb83eb0a45 0x9341b743eb836e 0x81412d424d86da) (w 0x9ce139837a84b7 0x9341b6843903a9 0x48c1d483d68873 0xf3604f83cc8247)) (q (w 0x13ea1ebc12701ed 0x17a22f5c389055e 0x12c06345e980ce 0x17be01880ca8bdb) (w 0x103a2f8c21d0421 0x32a2f9c1a50092 0x38c1e645f580ce 0x17e619e83588bef))) (q (q (w 0x5122fdc18503a1 0xd622fec1170226 0x5fc2fd45ff8406 0x180607180ca8bf7) (w 0x143a12cc22d04b1 0xa7c1094603812a 0x143e04e850e8c0b 0x5bc0d2814303ad)) (q (w 0xa5614a82008c0f 0xdba28cc12b0a31 0xa04100436f8256 0xd6c1bc427f84fe) (w 0x1826006808086f3 0x522305c22d05e9 0x3dc08183550236 0x8e413341298252))))) (q (q (q (q (w 0x9f401782668c1b 0x79407a81e68c1f 0x79e14585c483cb 0x11aa2e2c2db08d9) (w 0x88c1af446b85b6 0x17ce03885f28c23 0x522309c22d0981 0x132208dc11b022a)) (q (w 0x21230ac1fb047e 0xb8429a408580a6 0xd4e18c83528a6b 0x16ba279c31d09e5) (w 0xc6c1e245af8642 0x108e0fd8422878b 0x16fa1ffc31907fd 0xc640f345bf8632))) (q (q (w 0x41dc802883cf 0xc6617d823e8053 0xee615783930711 0x12fa1a5c3390695) (w 0x103a30bc4b1040a 0x5cc0d24619812a 0x185410a461b80e2 0xd5410e835e8c2b)) (q (w 0x18761ad84be843b 0x3f230fc06d018d 0x1c4065462187a2 0x13de01584f68c47) (w 0x18961b6824d06e9 0x178a2f8c5f106b1 0x1c40d24627820e 0x18ae11683648c53)))) (q (q (q (w 0x124a316c1710bd5 0xd6c1cb446b88d6 0xb4c10d85388927 0x10c0d24539859a) (w 0x10c0eb462f820e 0x189409e836c8c63 0xf0e1e18620827b 0x652310c107033d)) (q (w 0x17f407b463382c2 0xfe412e45fd8bf6 0xc4234463589ba 0xbec2a684710642) (w 0x14ec238832108d2 0xc86238832108d2 0x99616582f904c9 0x80419082090a86))) (q (q (w 0x14e2165c30b0612 0xbe612585490bbe 0x11cc18e853b08d1 0x177c29943218596) (w 0x15542f3832105f2 0xb2c239831d08d2 0xa7428f42cb8652 0xb2c237831f08e2)) (q (w 0xbe42ef82cc85f3 0xc2c23884690a86 0x11bc28f831f0646 0xc7424142cb8596) (w 0xa6c15942f98636 0xc8603181968567 0x11c60b985e50341 0x3a28fc0450bc9)))))) (q (q (q (q (q (w 0x10f2112c2250066 0x5c41c5443d835e 0x153602685708a73 0xdb43128141077d) (w 0x164428841418256 0x15c608386288aab 0x164604c816903a5 0x41c10e811f0aa9)) (q (w 0x2407f411f89fa 0x87227ec4f9032a 0x142208dc3550236 0x3221aac52d0472) (w 0x1c41c045558056 0x2341cf45df820e 0x9ce0ab8272811b 0x108a2f2c01f0291))) (q (q (w 0xc2c2d2462584ea 0x18a602f839e8b4b 0xe9231bc3c70749 0xfa40f84639811a) (w 0x18ee154839083e3 0xe0a2f5c5eb0341 0xa9c1c8463d8672 0xd921c8c3970736)) (q (w 0x18fe19c8447083a 0x58a320c1010bc5 0x4dc0f4416387b6 0x24a1edc1d303ae) (w 0x522000c0010776 0x534049c01f01f2 0x190e0a981f68777 0x2322c1a90749)))) (q (q (q (w 0x172a000c025004e 0x6bc22b45cb835e 0x12cc03184948c8f 0x22e1d9808a8967) (w 0xf8a324c0190159 0x78407b464b82c2 0x1242327c1e30c9b 0xa2c1c14651835e)) (q (w 0xa241f8465382c2 0x4d609a80f68cab 0x12ec25284f30919 0x129404884ba8caf) (w 0x89c2cd84e88cb3 0xd6c2714227841e 0x158e03485628b37 0xc62207c09f081d))) (q (q (w 0x7842c843198496 0x96e18f825a8b23 0x18d212cc31b04b1 0xcf41c346358636) (w 0x182e18d860a8cb7 0x138a24fc5c5093d 0x81425c45c58c3a 0x11d225cc2c306a6)) (q (w 0x16a225ac4b505b6 0x1d428545a98086 0x38601580e08cbb 0x132a32fc04d0349) (w 0x3401b4417882e 0x12be10284ae8997 0x12f231ec28b0c79 0xd4e1a982c3095e))))) (q (q (q (q (w 0x15fa257c1b50c85 0x12c1c644bd809a 0xce4315457f8092 0x198600682148c87) (w 0x32a331c2d50599 0xc8c254466581be 0x11da17cc2f9090e 0x5c4082466787d6)) (q (w 0x52c08b83d6820b 0xc7424646698292 0xc6c25d431d8976 0xc8c258431b8962) (w 0xa542984323891a 0x153c17e42958a66 0x14ce11982948a63 0x84c29983270a59))) (q (q (w 0x141c03a829d0cba 0x27c2c34533863a 0xfae1f5846e8a9f 0x15ba216c0770859) (w 0x19ae2998587813e 0x12dc18f83eb0955 0x38c072845d02ae 0x19ac299840f019e)) (q (w 0xfae299866b085a 0xcc42f7440f8a02 0x1dc2b7804b059a 0xfac18d840f0a66) (w 0x14042c3850687d7 0x12dc18f84b0881f 0x135a207c40f063f 0x16dc274834300ea)))) (q (q (q (w 0x83c2d382e10a86 0x149a216c40f07d6 0x10b4191445d853a 0x1dc2a3865c89af) (w 0xc6c26b840f013e 0xcb432e442d885a 0xbe617c8509085a 0x10b413a85430b4d)) (q (w 0x14b2196c3eb05f2 0xfac1a184e904be 0x10b417c83df04f2 0x97e19683df06aa) (w 0x10b419285a707d5 0xc9428183de864b 0x97e12f82f9085a 0x140c14b852905fd))) (q (q (w 0x97c19683df0a0a 0x17ca12fc42d05f2 0x97c216832f020e 0x17b412f42f987d6) (w 0xc94199842c864b 0x97c03b82f9059a 0x8cc2a1425f881e 0xbe42da82fc85f3)) (q (w 0xa7429e42fd8646 0x141217ec50705fa 0x9d42a185310522 0xc74283832305fa) (w 0x60e15081828523 0xf9c0c142fd867e 0x99410482008307 0xc8c184830b064e)))))))) (q (q (q (q (q (q (q (w 0xca414842658522 0x99618e850704ca 0xf52148c0d908a1 0xc7618d82650662) (w 0x99416680c505fd 0xc7419a80c5853a 0x17b42c4429d8a96 0xa7418d406f80de)) (q (w 0xb6c237429d863e 0xc8e2a78200863b 0xc9606b80db08a5 0xb24286809d01e1) (w 0x99412f80310bb6 0x994039859c81e3 0xfa2196c3310593 0xce421b85db082e))) (q (q (w 0xd6c261847708ca 0xcbe2608265097e 0xcc40d785a7065a 0x126c14e80e301ca) (w 0x151a196c25f04ca 0x3c413280730b7a 0x992164c29d0592 0x6bc197435580de)) (q (w 0x99a197c25f0936 0xf7e13280c90632 0xd541ef802d065d 0x89c1968265066a) (w 0xcb61648343053a 0xe6a148c29108cd 0x3c4196432f8c3a 0xa741648343044e)))) (q (q (q (w 0xa56039829481e3 0xb26132853b046a 0x3c214ac29504c9 0xc8a078c29d0592) (w 0xa74132854b0b4a 0x3c607884b70bce 0x12dc10482c90865 0xc6c2f380f103f6)) (q (w 0xa7419580c4853b 0x9941ea80f105c2 0xb2618f80c5853a 0x119425f81570ccd) (w 0x99407280e3019e 0x99410585da85c3 0xb84191c2c901e2 0x992170c0c5096e))) (q (q (w 0xcae170829d079a 0xa7407881fd05f9 0x8e429742fd8646 0xb2414e826505fa) (w 0xb421b846485fb 0x160421d83df07da 0xb6c1918341065e 0x3c40fd8265096e)) (q (w 0xbf417080c50592 0xb2c12f85cb053a 0xb404f8394805b 0xcac170829d04ca) (w 0x27e10684c4805b 0xb2062c27308c5 0xb8c03740f18652 0x836199802c80df))))) (q (q (q (q (w 0xc6c01682750529 0x99212fc5e7096e 0xc7c106825f07aa 0xb42a78504841b) (w 0x3c412f8265041a 0x3c602285ce805b 0xa42106c14d028d 0x182c25d425f864a)) (q (w 0x114a132c4c10962 0x11ea13ac0d501a2 0x9ca148c48701a2 0x1ac040427386b6) (w 0x6cc1d2429580a2 0xb42e58410853b 0x11fc068848c8593 0xb86068847e8597))) (q (q (w 0x7540e9816b07ad 0xbf603a81a482d7 0x115218dc0990899 0xbca18fc47901b2) (w 0x9d418f42f3805a 0x30601680c084eb 0x2fa15fc02d057d 0xb406140bf805a)) (q (w 0xbd601682f48187 0xb0a178c02d05e1 0xb416242c3805a 0xb0601682c0858b) (w 0x97217bc02d05ed 0xb4270425d805a 0xc8e01683ee863f 0xeda192c02d0ae9)))) (q (q (q (w 0xb42724329805a 0xcb6016839c8657 0x111a197c02d0891 0xb426e4333805a) (w 0xe6e016844a86ab 0x91205ec02d0179 0xb41884245805a 0xe7601683e28623)) (q (w 0x110a1dbc02d0879 0xb431f43d5805a 0x72601681c887af 0x17121efc02d0c95) (w 0xb42cd43e3805a 0xfae01684b887cf 0xd4a1f7c02d09c5 0xb426f4353805a))) (q (q (w 0x22e0458354805b 0x32a207c4030585 0x69c313441180e6 0x15f2216c1f3082f) (w 0xecc1aa416582ca 0x20221bc0c30867 0x10c0654225844a 0x10f602880808877)) (q (w 0x9a20f8c32903e1 0xbc0a5836d0ac2 0x86c2ad44438256 0x5bc31842218442) (w 0x426084826a888f 0xbca224c0470479 0xa2c17b444b8516 0x119e194859488c7)))))) (q (q (q (q (q (w 0xe6a23cc28b0589 0x16c160447b8762 0x55c1db42c185b6 0x13162b2832c8973) (w 0xe6a18ac3150c91 0x8cc05744d7883e 0x2be13d826704d2 0x64c1d3c17b074d)) (q (w 0x5441f683e103e6 0x64e233832d02aa 0xbda26ec3f906a9 0x138614584df845a) (w 0x124624a84910932 0x121c24484e10915 0x9bc1fa44898906 0x103c1aa448b84e2))) (q (q (w 0xa7224cc205081f 0x7d40f9814f02a6 0x9a410d85b0829f 0x344206415384ce) (w 0x11c19f855e8437 0xa7609585a1020e 0x147c26181e70975 0x21425b8057030e)) (q (w 0xc3400682090102 0xb9c19a83050baa 0x8a407b8053062a 0xbc13482030c1e) (w 0x7401b41e784fa 0x13a104c24b001a 0x62a18ac08302fe 0x79418a8079008a)))) (q (q (q (w 0x133410a865b0886 0xdc0178269047e 0xae407b801d00f3 0x152c2a48201056e) (w 0x92c0a9820906ea 0x79c13e802f0c1e 0x62e201835482a7 0x5b426141e5857e)) (q (w 0xa14145804f02db 0xdc03e807b03ca 0x134412780f70522 0xb5417182e7096e) (w 0x13fc0f38153066a 0xbc13482030c1e 0x135c1b2404f84fa 0xb9c2fd808280f7))) (q (q (w 0x15aa03ec4d30256 0x13041c5838d0b72 0xffc20f828b0986 0xb5417184b70736) (w 0x12c03e8319066a 0x10c07b8049007e 0x183c1148291014a 0x21c01782690406)) (q (w 0xb9c19a415384fa 0x79e17d823303cb 0x16fc16184b3090d 0x12c1c584c30316) (w 0x1fc0c081890ac6 0x12dc00c80370162 0xb5419382e305ce 0x79c01782690406))))) (q (q (q (q (w 0x14e029827d0c1e 0x2a605484cb0ba9 0x54c07b8053066a 0x9f402785f503ce) (w 0x1f2027c02f0c1e 0x2a40528043007e 0x183c19a831901ee 0x126a029c27d005e)) (q (w 0x3dc2b1807d876e 0xb9c127803700fe 0xbc3078053006f 0x183a029c04f04fa) (w 0x13c13e802f006e 0xadc15c8078806f 0x82418b801d0a92 0x119a00ec24b005e))) (q (q (w 0x340428079834e 0x3dc1ba801d0baa 0x14c01b83350496 0x564027827d0c1e) (w 0x152a00ec14d02b6 0xb9c19a830d0412 0x7201bc27d0466 0xbc0ac80370bea)) (q (w 0x76c077401d8c1e 0x77431c80be806f 0xf0402f81a90356 0xcb418f846707aa) (w 0x71c0ed83a4809f 0x1912029c0bb0c52 0x14c05e8323011a 0x14e19683b502be)))) (q (q (q (w 0x7740d58025004e 0xfa40fa81f7009e 0x39c304404f8652 0x2160a6814880ff) (w 0x11e2052c13f065d 0x10cc27940a9840a 0x44c28d80f6827f 0x56608385f082a7)) (q (w 0x13fa0afc05d0585 0x12320c0c0310876 0x92413441a9863e 0x54c0d241e784d6) (w 0x4dc0b8851f08e2 0x14e4025844d0aa6 0x18b419b80a48413 0x111407c84ab06b6))) (q (q (w 0x111a052c1710336 0x2940d08215853a 0xb6c1cc40a582e2 0x120c1c784a701a6) (w 0x764038820900ea 0x3dc0dd846f0b52 0x16a40c28447026e 0x2942a885a1034e)) (q (w 0x154c09b8152814b 0x61c21480f682a7 0x68410481a50226 0x2fc246418582e2) (w 0x9260f983e9077a 0x92406782250669 0x13ec15a8185003e 0x15e4043809d007e))))))) (q (q (q (q (q (q (w 0x6f40d381d902a6 0x6840898209030e 0x3dc1e48171034a 0x6840898209030e) (w 0x85401fc171034a 0x6c06781a88227 0x7fc334802f003e 0x44c0cd85790726)) (q (w 0x1c401e818907b6 0x15c2d482090086 0xf60b880a5007e 0x6840d281530899) (w 0x6e42b1403f82e2 0x76076801c814b 0x1202089c12b0871 0xeec1904153835e))) (q (q (w 0x6a60a685e4830b 0x6f6264825304cd 0x992104c38f0655 0x11b210ac48d0cb2) (w 0x24424e4225836e 0x137a125c4830952 0x5d41c6424f8122 0x184c25d4253853e)) (q (w 0x5e60bc816284cb 0x1152133c1af091d 0x55c1ea426b82ae 0xad628984a48523) (w 0x111215bc205057d 0xcdc1a0838302ba 0x4bc09242b986fa 0x5e0e381c5002e)))) (q (q (q (w 0x125a092c1750b9d 0xce42c1412f88d6 0x3440fb41c5840a 0xbee06a845e857f) (w 0x906120824706c5 0x115406982e708a1 0xc5e0b9862e862b 0xb3218cc33d0afd)) (q (w 0x802149c29305be 0x972110c5a30442 0x62c162425d87f2 0xba413c83348317) (w 0xa64187809a84f3 0xaae155808085bf 0x1572174c2fb090d 0xbee23b848d0cb2))) (q (q (w 0xfa155c2b10555 0xc9e2af804b008e 0xcae2e785410bb1 0x13121b2c2b50989) (w 0x6142d74375834e 0xfb41e083e103ee 0xe4e0ab8464830b 0x15521ccc0df0c31)) (q (w 0x38c30f40e581ca 0x9ce139845881c7 0xdca07fc00b01fd 0x10c2244247848e) (w 0xef60d8819686e7 0x11120afc2db02bd 0x6bc262417f82fe 0xffe0ec83d48793))))) (q (q (q (q (w 0xc8a09dc13b0bf9 0x70605e84c50382 0x514310813b03a1 0x137412c413b820e) (w 0xe5c0f7837a84b3 0x10ce0ab8450872f 0x4221cc5f90985 0x4613b81e70032)) (q (w 0x11ca0f3c4c70985 0xb0c162828b05b6 0xb0e02c847684ef 0x130a1c6c38d0985) (w 0x1814261443b8b26 0xabc28e85c08887 0x5d60ba857f0712 0x9ae0a9826b08cd))) (q (q (w 0x9c41bd81ef07dd 0xb64194842506ba 0x9c606a846083df 0x11421aec47b06f5) (w 0x11a21c4c45501a6 0xe261c480db01aa 0x130a14dc29b0985 0xe1c261416782ce)) (q (w 0xe2e1c584c2870f 0xd0a19ec33d0985 0xe14261434386fa 0xa5e14b84c2870b) (w 0x130a150c2a10985 0x5c4261429f853e 0x5ce0b984c282e3 0x130a1a0c37d0681)))) (q (q (q (w 0x163c26143ef8ab2 0x115626a84c28893 0x130a227c44f0985 0xdac26142af855e) (w 0x11a62c284c286d7 0x130a238c5b30985 0x46426144798b76 0x11ee2e084c28233)) (q (w 0x130a240c62d0985 0x168426143b98772 0x121e2ab84c28907 0x130a159c2b30985) (w 0x174426144978a3e 0x131e2f584c2894f 0x130a1a9c37d06a5 0x170c26144c98afe))) (q (q (w 0x134627584c28997 0x130a18dc31b0985 0x27c261416b82d6 0x134e2a984c2813f) (w 0x130a14ec29d0985 0xdf4244444d889a 0xf601e84c286fb 0x130a01fc03f0985)) (q (w 0x94c2614105820a 0xc6618c84c284a7 0x130a092c1250985 0xc5c26142938526) (w 0xc9e19384c2862f 0x130a0c1c1830985 0x5d426144898c36 0x143c19882cc82eb)))))) (q (q (q (q (q (w 0x7641e4433180e6 0x33c198804d03a6 0x126a198c09d0a1e 0xcc403980cd0c0e) (w 0x33c3014073813a 0x130e17185448663 0xd2a26ac1610645 0x8241c5434b86b6)) (q (w 0x135e01380c28413 0x40c0ad802b0291 0x12c024838a89bb 0x2ac13f833489bf) (w 0xd40f240ab80aa 0x79600685d50032 0x6417380ab0101 0xe1e14283868157))) (q (q (w 0xb7a11bc23709a1 0x167a13fc27f0502 0x4841064281861a 0xc3423c41c98392) (w 0x132402282b285bf 0xaa4188447983ce 0x10841a142898512 0xefc0a185dc8553)) (q (w 0x6bc0f94311813a 0x138e04e85d689c3 0x13961a180310235 0x7641ee83e909c1) (w 0x3e424d85dd032e 0x33c2f485cb09ca 0x33407880570302 0x3c62ef8031013a)))) (q (q (q (w 0x2742e785cd0655 0xcae07885f10686 0x40c0a184e301ed 0x17a42e5432b8656) (w 0x32406784c507bb 0x3260ec8147039a 0x3240a683dd03e1 0xc4421040c983b2)) (q (w 0x103e2ff840e87bb 0x5742b385ff04ed 0x172c207846b0646 0x17a425b832f0802) (w 0x1242200c3dd0686 0x21c05080cf076e 0xccc20380cd0196 0x28402b84008143))) (q (q (w 0x5240a683dd096e 0xcac07880c90622 0x41c15481588143 0x326078832b0142) (w 0x392065c0570ae5 0x9f42bb40f1812a 0xaa60d3819e82b3 0xef2188c51d0715)) (q (w 0xa8411e432b80ba 0xa8c21f828e8717 0x9c10284990316 0xa3e18f80bd0026) (w 0x302151c33d023d 0xfb41e081f70352 0x169c16e84ec8353 0x50c134420f841e))))) (q (q (q (q (w 0x11a411d85c706da 0x18440fd81fd0232 0x10e422a811506be 0x4f40a34115867a) (w 0x934253823b04c6 0x80209ec33d022a 0x842105c20b046a 0x7ec11ac449053e)) (q (w 0x45419e820b0a6e 0x5b4094420b86d6 0x7fc157853704c6 0x45419e836b0416) (w 0x7fc08c4129827a 0x5b609e812906ce 0x4560b682350229 0x4a41b381fb0231))) (q (q (w 0x50c0de4119827a 0x4a41b38119022a 0x87208ac16d027a 0x5b408a84690272) (w 0x23c05f4115867a 0x19340b5408f804a 0x55c06a84668233 0x80c14282ce8253)) (q (w 0xcd209cc3490706 0x4c0bc413d861a 0xf3c2d781990642 0x12320b6c3c107c2) (w 0x35c206417981a6 0x4c12283f081af 0x8bc31a82f105ee 0x66614582d905ae)))) (q (q (q (w 0x3a414a811d0105 0x18320dec05105c6 0xcfc11084e704a2 0x10c0f384870886) (w 0x2aa024c04b0092 0x41c24440ab83ca 0x7ee06f860283cf 0xe20ffc1850659)) (q (w 0x9f400e803b03ca 0x3c10f85c883cb 0x134a007c295037a 0x1cc05041bd8132) (w 0x7cc0ab86468143 0xcb41f6820b87aa 0x87e14d82fe843b 0x202110c0d508c9))) (q (q (w 0x354232800d0082 0x8be17380cf0402 0x119401a804b0159 0xac419a82e101aa) (w 0x33c11782ad0556 0x7c201ac2e7091a 0x3dc0ec8137041a 0x2c40d3811d0066)) (q (w 0x20c0408335030e 0x15418982bb0156 0xb9c24680cf05c2 0xce2468221006a) (w 0xb8201ac2210919 0x80401a800d087a 0xcc173848d019e 0xd606984768067))))))))) (q (q (q (q (q (q (q (q (w 0xd32019c48d0066 0x48a02ac3e70ada 0x8b431583630262 0x3dc09b831a8103) (w 0x6f428a81b90376 0x2cc06982cb08ee 0xfe04e803e8107 0x120419f81710ae1)) (q (w 0x15c0d4832c815b 0xcfc0b88107088a 0x12040d380ad091a 0x7c12440ad894a) (w 0x17f40ec80870852 0x2cc09581d10b9e 0x2b40d384a502e2 0x1234038803e815b))) (q (q (w 0x2b625280ad007f 0x5c40d0829d088d 0xfa056c1bf015a 0x119a01fc0ad0106) (w 0x69c2904083829a 0xd3a056c1f3038e 0x4760b984c7066e 0x136c15b838f070d)) (q (w 0x4c61d183d08247 0x64405e413781fa 0x6c42374171873a 0x646182844a830f) (w 0x686102825d06a9 0xf9a0bfc17f0a21 0xc3c11b41b18362 0x6f612b82f68373)))) (q (q (q (w 0x5240a581170269 0x26e186809a822f 0xcc4067806f04bd 0xac067841080df) (w 0x7b426a406f80de 0x147424b413587be 0x5e60bc84768297 0xb34100804b0c91)) (q (w 0x71e0358051099a 0x71a0f6c2e500fd 0x33c0f685d505c6 0x3a0e3c05100d6) (w 0x1ac06781c705c6 0x1bc0bc806f0596 0x191c06a8152801f 0xb4416382d280d7))) (q (q (w 0x4640f1816a80df 0x54e07c81968233 0x1292041c1a70105 0x5e625d849b099e) (w 0xb5405a81910669 0x100c06785bf0316 0x12420c8c28b06aa 0x5340fa41c7879e)) (q (w 0x7d608b851083db 0x7d2106c63709f9 0x35a0bfc10702fe 0x7c0bf41f5836e) (w 0xecc05e80bf00ae 0x77401b417f86aa 0xe7c1d4814f095e 0x8c0bd8162806f))))) (q (q (q (q (w 0x131418f83230042 0x53e048817e8047 0x12920b1c15500a5 0x58c1db417b829e) (w 0x126a0b1c1dd0936 0x94013816307be 0x5ec2528091027e 0x4a20b1c4bb0962)) (q (w 0x1212117c459082e 0x47c017834306d2 0x53c0b1822f0c1e 0x614202414f8976) (w 0x12dc1458063058a 0xbc134820f0406 0x99c094845904fa 0x6160b1814f091e))) (q (q (w 0x83c25b84cf0935 0xcb409f83c1003e 0x53c0b18185045f 0x541cf414f8976) (w 0x62c061840b000e 0xae41448057060e 0xcb41e0811f066e 0xd541f982f70486)) (q (w 0x10ac048844b0516 0x12dc25280d10666 0x1e25d814f001e 0x18c25280910269) (w 0x135200ac00f096e 0x542508135835e 0x12dc003849b00c6 0x792003c14f001e)))) (q (q (q (w 0x11642368015805e 0x58e0bd84ba829f 0xc8c27e805f0261 0x13840a88155074e) (w 0xfb42478267076e 0xcb41e0808f07c2 0x5ee031849a8263 0xa941d583fb051a)) (q (w 0x9c260824f0c16 0x4c4048813f005a 0xfcc19683c1011e 0x58c25d84b106aa) (w 0xb60038345022a 0x1022098c0070229 0xbc10784b7074e 0xf840a8815508b2))) (q (q (w 0xcb41db84c50252 0xb4003848f04ce 0x58c016822f02c6 0x117c017812c830b) (w 0x70409480570966 0x6142508495035e 0x1112016c02d02c6 0x41c1d0412d80d2)) (q (w 0x6160b981a482c7 0x58c00f80c300ae 0xa8c19683c1020e 0x58e00384a50122) (w 0x58c23981730259 0x4b601680d3000e 0x122c10482bd04b1 0x93c1d58285054a)))))) (q (q (q (q (q (w 0x2cc2588215004a 0x574002835507e6 0x13040d783230642 0x1c2528091086e) (w 0xf8425b849b00c6 0x4b4098800f065a 0x8fa003c4bb005a 0x183c01781e50022)) (q (w 0x2cc16580cf0442 0x1e01680070262 0xc3423f808902fd 0x1c252852d000e) (w 0x51404185e28023 0x4408f810706d2 0xb6171850a8023 0x6bc26a80570586))) (q (q (w 0x4425280070936 0xc7c05380008107 0x99c0318365017a 0x4b6175849d091e) (w 0x4b424d80630269 0x1c0088083096e 0xcf418c83ee8023 0x4b60d781c08107)) (q (w 0x4404182a10891 0x140c2d54011800e 0x4411c852d0a96 0x8641ab4011800e) (w 0xc5419a82830446 0x11fc18680d5019e 0x442cb80b301a2 0x9fc19a4083800e)))) (q (q (q (w 0xd4008413185ce 0x4c61868130806b 0x11fc0678083006a 0x1c008859701a2) (w 0x1ac26a8458806b 0x172c26a40838936 0x18c04184a50262 0x12dc06780350936)) (q (w 0x2cc068847f01aa 0x1c008800f0b2e 0x34423f830d0a56 0x11fa01ac0070022) (w 0x1c00880d105be 0x105c2624011806a 0xd0c08f4035856a 0x77c0b8821a8107))) (q (q (w 0x4c619483e90112 0x4b2060c05f0181 0x44041413580c6 0xc2c29a809e8107) (w 0xad4216409f8612 0x51619483e9061a 0x7c2228057063d 0x21c17f83a1070a)) (q (w 0x514083817f023e 0x51600380830022 0x20c0b1c2df0595 0x20e0598007028a) (w 0xc7c05e80010939 0x126a000c0a709aa 0x51615a80a789c2 0x18c161802d096d))))) (q (q (q (q (w 0x126c0d7800100ae 0xbac19483e9028a 0x121a000c083000e 0x12dc02b82c305c6) (w 0x126c0d781350382 0x20c0038001094a 0xb601780ae8003 0x126a057c2f909a1)) (q (w 0x99c0ff41358106 0xd0c0008227096e 0x4b40088083026a 0x89c25b813500c6) (w 0x4b600880010686 0x27e2d3809f015d 0x8c00280130051 0x9540c9831f017a))) (q (q (w 0x18c0d781c100c6 0x4b409a809f096e 0x17c2000c001000e 0x1354252400581f2) (w 0x3c25b8063035e 0x58c00080830936 0x605980070002 0x12f407c81a700a9)) (q (w 0x68a003c2130cbe 0xd3407c83bb00f2 0xcbc20c806f0406 0xce409c4013803e) (w 0xa616186328047 0xde41bd8133048d 0xd6c0d981b503d6 0x195c009800680ab)))) (q (q (q (w 0x126c25b865d00ea 0x2cc23b802905b6 0x10641d783550766 0xb5425f84a5065e) (w 0x1fc2ea80b0800f 0x3ac03480510156 0xeec04680be8053 0xa424d85e101f6)) (q (w 0xb5423283a5000e 0x119c1f1812902aa 0xad40ed81dd00aa 0xecc194842503b2) (w 0x129419783af06aa 0x13ba003c361097e 0x126c00b847702ba 0x69c0d981b7036a))) (q (q (w 0x1c26283d509c2 0xed419483e906c2 0x1e2528001065a 0x2c0d781b50785) (w 0x5e25281dd03b6 0xa6120837106ed 0x16b4153821707e9 0x5c23383e30926)) (q (w 0x1294194843503b6 0x130419c85830696 0x5e1978419097e 0x6cc0da81510785) (w 0x5c26283d509c2 0xd2c2c1800b0052 0x187400384c10672 0x109420c841d097e))))))) (q (q (q (q (q (q (w 0xca4197833307d2 0x2ec14740078002 0x9e4100400b8342 0x3a400584b10466) (w 0x8a425b82c108ee 0xc0410f8285052e 0x12fc23f830d05fe 0x129404483550806)) (q (w 0x1c000865905d6 0x10c41c8400b810e 0x5440294017875a 0xa6027802502aa) (w 0xd32010c021006d 0x124c10281b501fa 0x13e0b3858c806f 0x84c08e82850379))) (q (q (w 0xcbc20c835507e6 0x15c25d813f0962 0x4fc00984bf017a 0x12fc05e80570976) (w 0x4003800b094a 0x76c31d860a8027 0xf44056833b006e 0xe8c07c84150862)) (q (w 0x941a685830756 0x12fc25d84b10c2e 0x7241ea4037831a 0x3b401b81e5056a) (w 0x12dc17d802108ca 0x7c00380b30026 0x129425d813f0006 0xecc194843507d2)))) (q (q (q (w 0xcbc20c835507e6 0x2f402b832d076a 0x12c2009c00b0002 0xa625d813f0052) (w 0xec00c800d0401 0x39c014827b0072 0x8423b84650526 0x1640a684b708fe)) (q (w 0x126c03e81790262 0xfa41d980570026 0xd5405e801f0006 0x1c25d813f0652) (w 0x84a006c4a50016 0x12415940138536 0x13c08b81a28033 0x16c1a6847701f2))) (q (q (w 0x106400984b70c2e 0x7c02b84bf065e 0x13d4330803a8027 0x119413e801d01da) (w 0x12dc02d84770042 0x7c00180130032 0xfa41d98057017e 0x12941948355017a)) (q (w 0x3400580070002 0xcfc0dc84d88027 0xa6c23c84870a7e 0x16423f84b708ee) (w 0x129424d813100c6 0x400980bd00ae 0x1e006800b000e 0x81405480610331))))) (q (q (q (q (w 0xfcc20183f9078a 0x425f400b86aa 0x3400584ba801b 0x12c4003800f096e) (w 0x9f42cc83348017 0x3c06780b30712 0x15ec13e84648027 0x3c067801304f2)) (q (w 0x118c182822901aa 0xfcc00784b70896 0x2c32c84bb06aa 0x15a2005c0070002) (w 0x9c012849905b2 0x12dc17b81a10172 0x7e40be4013801e 0xbcc17a82870456))) (q (q (w 0xd541f98329086a 0x661e5842f0826 0x4c0fc82ed056d 0xfe42098019048a) (w 0x8141aa83f30806 0x4a00cc00f096e 0x814305822d048a 0x12da009c00f096e)) (q (w 0xb1200ec00f03de 0x8610281a105de 0x244010814f0495 0x12dc06780b5016e) (w 0x2cc16580d301aa 0x3c1aa8403001a 0x6419d4021800e 0xd541f983f90026)))) (q (q (q (w 0xd6c25886170b06 0xcbc20c800f096e 0x1c005800d0042 0x5423b400b8002) (w 0x34c06a80cf08ca 0x2c00380b30596 0x9bc1cb400b8976 0xb14012865506fe)) (q (w 0x3c25b80c309ae 0xecc1948435084a 0x3600e83550806 0x12c417082810341) (w 0x404380b7097e 0x2c003800f096e 0x110402b80328027 0x7142c184c1001a))) (q (q (w 0xb8430b830d06b6 0x12dc05984bf0962 0x3c19784190016 0x360098001000e) (w 0x9b412d83bb06b9 0xcdc09182d5027a 0x185c30e8583069a 0x3416584bf0962)) (q (w 0x2c25b80cf0166 0x100c1fc8329086a 0x3c197841906aa 0xb9a006c001000e) (w 0x11dc13e81590846 0x11fc186800f08ca 0x34406a8001001a 0x6005800701a6)))))) (q (q (q (q (q (w 0x1e0d5815503ed 0xb0a005c0270181 0xc74291400d85c6 0x1272009c4ab030e) (w 0x5625184a10152 0x6625181b108d9 0x6200ec6530975 0x1940cc4019893e)) (q (w 0x127400a83c5040a 0xfcc20183f90942 0x3c25b401586aa 0x9604b83948043) (w 0x178423380f90109 0x602014c32d07c2 0x76c00b4037819e 0x131421a815502a2))) (q (q (w 0x5e0d78329076e 0x116201cc0010919 0xac014403b81e2 0xec30e8465002e) (w 0xedc2628157056a 0xff200bc039035e 0xa6102815f05b6 0x640b0832508ed)) (q (w 0x8400780cf079a 0x5a00cc039002e 0x12ea01bc039006e 0xd1c03284b10332) (w 0x5400e86330bc2 0xfcc1fc832d07c2 0x12fc197842706aa 0x8400c803707c6)))) (q (q (q (w 0x11da00ac1af002e 0x660d7835b0052 0x124c063838f09bd 0x64009401d80ce) (w 0x5c01080cf003a 0x10d400a81af0072 0x4e25f80370652 0x15c02e80e108d9)) (q (w 0x52422c80f9032e 0xf84233814d02ae 0xac22c4015865a 0x56233801502ae) (w 0x660d680590351 0x123200ec15708cd 0xf22008c0130022 0xa600881fb056a))) (q (q (w 0x440148015096d 0x9200ac18d04ce 0x832012c0df061a 0x17840ee81db021a) (w 0xcb41f084c508ce 0xd1400a81af02c2 0x25406540158026 0xa60b081af0646)) (q (w 0x32c04385130739 0xa40b081af0646 0x462528011002a 0x5623f80d908c9) (w 0x4c19e81830229 0x54c1d040118022 0x4e27b802b00ae 0xcac0af83c701fd))))) (q (q (q (q (w 0x1c23b84b7074a 0x77415a80dd03f6 0xfa41f0840303b6 0xca41968355098a) (w 0x6bc2468017068a 0xe2000c4a50002 0x4419683e10026 0x4606e8014800f)) (q (w 0x40d78039000e 0x119406d84768027 0x6bc0098007002b 0x4400a40018002) (w 0x33c1f2838c800f 0x4e000849a8023 0xd541f981c308c5 0xccc20e832f084e))) (q (q (w 0x185408440178516 0x1164112801c8053 0x11dc0fa847e803b 0x74332832d07da) (w 0xc4038860109ee 0x188a015c0130072 0x33c24d80390062 0x119a015c0010056)) (q (w 0x10ca018c3d500aa 0xad423f83d503ea 0x9419483e90bee 0x13da012c039094a) (w 0x4c012803780e2 0x55c22940258072 0x11dc00e846701ae 0x12c1cc81a701c6)))) (q (q (q (w 0x1dc10984f7097a 0xcb41f680390026 0x9cc251401d8056 0xc201dc02b093a) (w 0x662018c39b0762 0x2a41e2834d0012 0x55c22d845f040a 0x100c1fb83610062)) (q (w 0xe6c20d835507e6 0x8c410381368013 0xce41a580170b06 0x116c25684a9095e) (w 0xcb41f6802b0002 0x31200bc39b0836 0xd6c0048017038a 0xe6c20d83b10056))) (q (q (w 0x37423a400989ee 0x119c1ea81b708fa 0xec004846102ae 0x261cd83b109ee) (w 0x5e254831d06a5 0x5c10284b507d5 0x15c036801784ee 0x100c00e84b70012)) (q (w 0x4c015802506aa 0x69c22740098072 0x241cc82b5098a 0xd2004c0390026) (w 0xe400980090732 0x126c01b80388013 0x2401c80070002 0x11c2003c1bf0003)))))))) (q (q (q (q (q (q (q (w 0xdbc1a080010472 0x2004c0010472 0x7c1814013824a 0x126c1e785af010e) (w 0x7625b83d70452 0x40eb804d0479 0xf0400e84be804b 0x5a4000401d865a)) (q (w 0xc60f080008057 0x201ac12b0001 0x73c00040378146 0xee04e80008073) (w 0x2024c0990001 0x754000404f83a2 0x14e0e9800080a3 0x202ac1d70001))) (q (q (w 0x5bc0004059824e 0x1860e5800080b7 0x2032c1e30001 0xf640004067839a) (w 0x1b621d800080d3 0x2037c3bf0001 0x146400040758702 0x1e628d800080ef)) (q (w 0x203ec4830001 0x145c000407f8b22 0x22626580008107 0x2046c16b0001) (w 0x173c000409187b6 0x25e0898000812b 0x204cc64f0001 0x1174000409d889a)))) (q (q (q (w 0xf601e8000813f 0x2051c1050001 0x50400040ab84a6 0x2be1938000815b) (w 0x2058c1750001 0x11ec00040b38276 0x1ce0398000816f 0x2050c0a10001)) (q (w 0x46400040b98192 0x30629280008177 0x2061c00702d9 0x1c0404001807e) (w 0xfe1488456800f 0x13a040c33f0305 0x764028404f83b2 0xc7c031803e818b))) (q (q (w 0xeec2e980be807f 0x65427c83d300be 0xf841e081af09fa 0x130419c800680bf) (w 0x23c1cd841f097e 0x152a003c32d0782 0x30404f82f90b16 0x130400e848c813f)) (q (w 0x260048121013e 0x4440ec802f0439 0x29a004c00900de 0x761f4805303b2) (w 0xd411e8329009a 0x25c012404d8012 0x260048341009a 0x96184829705fd))))) (q (q (q (q (w 0x20201fc03f04d5 0x2b2004c0090026 0xca400e404d8682 0x7c2d7849a803b) (w 0xd541d984b70052 0x20600f808a80df 0x17c16a835b0045 0x126c1db81af07c6)) (q (w 0x11407b810b0982 0x1bc00e815d0056 0xcb402c848d0976 0xcbc213839b0836) (w 0x12fa011c009009a 0x12c425d84c10c86 0x1341cd841f0242 0x29a011c0090046))) (q (q (w 0xae19483e9018a 0xbc01f40238046 0x12dc014803f803e 0x8c05b81d90156) (w 0x260048035067e 0xc84061800b0ca1 0x16bc049806307c2 0x2405584b70936)) (q (w 0xcfc19683550766 0x2da004c023006a 0x1234004814d07fe 0x26011806d0046) (w 0x15c16184c3096d 0xecc04380bd079e 0x24246849b06aa 0x2e0bd80bc8013)))) (q (q (q (w 0xb2a009c04d0025 0x4c00480238092 0xcc023809a80bf 0xce00786250596) (w 0xd2c0c7812908c9 0x42401782710c7a 0x106c21382c50406 0xcbc031828b0806)) (q (w 0x123425d83550736 0xcc24d80210982 0x2c2019c00900be 0xcc031c05f067e) (w 0x12c40e284be8067 0x106c00480210982 0x18c02f80330736 0x12c405484be8013))) (q (q (w 0x12e422840338976 0x10d425b812f00ba 0x7640f9405d8652 0x4bc0ca815d00a6) (w 0x10d403485cb00ba 0xcb419483ed07c2 0x17600480e500e6 0x17602e803b0011)) (q (w 0x4202fc0690011 0x100c02f8373002e 0x11404a833f06aa 0x12dc27f80c700ae) (w 0x174067800900e6 0xf2004c0090076 0x460048255009a 0x2009c0370025)))))) (q (q (q (q (q (w 0x2400980770682 0xdd40ce40018022 0x26404d8101008e 0x2402d808303b2) (w 0x4e05280088023 0x131400981b708ed 0x16c04181d90122 0x1d2008c0110012)) (q (w 0x26404d8101008e 0x20c008848d05c2 0x190407b40118012 0xc403284c5034e) (w 0x4e004808303b2 0x12ec24680810051 0x69c02d809102ca 0x20c0ec847f098a))) (q (q (w 0x4c00480110002 0x67c0dd83888027 0x3dc0148101005e 0x15200bc00f00c2) (w 0x19400b804580b6 0x123417080830062 0x2400080110026 0x5e15484c48027)) (q (w 0x3bc04580270751 0x3dc04c817708fe 0xf54080810f02a2 0x1640478017098a) (w 0x12ec25883550766 0x99417b401783b2 0x84019828b016a 0x12c41aa83f30806)))) (q (q (q (w 0x2bc00b80278976 0x12340048053067e 0x16c00080130022 0x4600480450012) (w 0xecc05f80030179 0xdc008400386aa 0x12c33183e28027 0xbf42be81a70336)) (q (w 0x5e00880390012 0xbc0248275017d 0x21c0008029003e 0xc00340298022) (w 0x5c01484b1004e 0xd541d980130976 0x40088087091a 0x44000833f0992))) (q (q (w 0x123427880bc8003 0xcb41f681f3034e 0x40088087009e 0x12400840018012) (w 0x424680d108fe 0x1d2000c00900b6 0x2403880cd0286 0x2402d80550002)) (q (w 0x522000c0010076 0xb400d400383da 0xc3404d82990082 0x33c2d282cb0002) (w 0xba40c8848c800f 0xd64017820304c2 0x1fc07b81030236 0xb2c1a180590002))))) (q (q (q (q (w 0x12dc00e8095000e 0x2541a18001044e 0xfc1f68002800f 0xa841884003865a) (w 0xb741884009804a 0x422008c5a7053e 0x25401f800306a2 0x4425b80b103b2)) (q (w 0x1ac0f8400380a6 0x460a4808502b6 0xbc035839303e1 0xb2c05d81030022) (w 0x14c0ec80090006 0xc82001c001000e 0x424681af000a 0x254010800f0686))) (q (q (w 0x7424d832d07c2 0x99403d40058006 0x254090838b0982 0xb2c01883b9066e) (w 0x1400e84b100a6 0x1532001c0550006 0x102416184b705c6 0x123424d81af0646)) (q (w 0xc0ae832d07c2 0x12dc005848c8007 0xd0c0008227000b 0x1e0018087006a) (w 0x2f2004c0370005 0xb3424d848d001a 0xc04380430096 0x12dc0e3837c8017)))) (q (q (q (w 0xecc1f980090016 0xc043800706aa 0x1e0018023006a 0x123419680190935) (w 0xb4c1a882e308ee 0x1324021804b059a 0x1400380010006 0xb2a002c003010e)) (q (w 0x19c00380050112 0x6bc15f40058006 0x534024849b08fe 0x21c05f801f028e) (w 0xd541d980050006 0x16246832d07da 0xe00280230005 0xd0c01a805b0165))) (q (q (w 0x40018005823e 0x8440fe814a800f 0x27403c80f70146 0xf412a807d030a) (w 0x41c0b982fd00b2 0x1c0b980b3062e 0x142001c0010006 0x764164400780ca)) (q (w 0x16405080b701ba 0x52004c0030002 0x7a4001800901ba 0x28407b84dd016e) (w 0x26001800100b2 0x1a412f400b8056 0x1c00580cf0aaa 0x400480730172))))))) (q (w 0x1e004806d0006 0x82c0678497018d 0x624072832907d2 0x3d4050808d03b2) (w 0xc000800701e6 0x14003c0030076 0xc00381e70002 0x2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2457769 : (runProg 5 (evenMask 217) (s2457769,get4 s2457769 0) p2457769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h31 h32 h55 h59 h60 h61 h62 h67 h73 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u87 := (R (R (R Z4033 u23 23) u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u56 := (R (R (R Z4164 u62 62) u120 120) u126 126)
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3719,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z613,(R u112 Z2055 112),Z3964,Z613⟩,⟨(R u87 Z948 87),(R (R Z2326 u111 111) u125 125),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u82 Z1319 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z302,(R u98 Z1836 98),Z3813,Z302⟩,⟨Z660,(R u73 Z2109 73),Z4055,Z660⟩,⟨Z1023,(R u63 Z2401 63),Z1023,Z1023⟩,⟨(R (R Z1390 u95 95) u123 123),Z3318,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u34 Z1906 34),Z3875,(R u73 (R u65 Z441 65) 73)⟩,⟨(R Z749 u31 31),(R Z2193 u59 59),(R (R Z4161 u62 62) u126 126),(R Z749 u31 31)⟩,⟨(R u82 Z1120 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1453,Z3467,Z1453,Z1453⟩⟩,⟨⟨Z530,Z1991,Z3912,Z530⟩,⟨Z808,(R u112 Z2254 112),Z808,Z808⟩,⟨Z1248,Z2700,Z1248,Z1248⟩,⟨Z1532,Z3579,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1777,Z3739,(R u1 Z102 1)⟩,⟨Z621,Z2067,Z3976,Z621⟩,⟨(R (R Z967 u67 67) u81 81),(R u112 Z2356 112),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u82 Z1332 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z323 u23 23),Z1852,Z3830,(R Z323 u23 23)⟩,⟨Z706,(R u34 Z2134 34),Z4104,Z706⟩,⟨(R u87 Z1053 87),(R u128 (R u112 Z2475 112) 128),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u32 Z1395 32),Z3325,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u98 Z1932 98),Z3883,(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R Z774 u95 95) u111 111),Z2205,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2615 u55 55) u59 59),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3493,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u73 Z541 73),(R (R Z2009 u111 111) u119 119),Z3919,(R u73 Z541 73)⟩,⟨(R u112 Z816 112),(R u112 Z2267 112),(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u73 Z1267 73),Z2745,(R u73 Z1267 73),(R u73 Z1267 73)⟩,⟨(R (R Z1552 u96 96) u126 126),Z3614,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1794 u67 67) u97 97),Z3771,(R (R Z191 u66 66) u67 67)⟩,⟨Z634,Z2091,Z4038,Z634⟩,⟨(R u82 Z997 82),Z2364,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1344,(R (R Z2990 u50 50) u62 62),Z1344,Z1344⟩⟩,⟨⟨(R u87 Z346 87),Z1872,Z3849,(R u87 Z346 87)⟩,⟨Z723,(R u98 Z2152 98),(R (R Z4113 u62 62) u126 126),Z723⟩,⟨(R u18 Z1083 18),(R u128 (R u112 Z2480 112) 128),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u60 Z1404 60),Z3335,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨(R u73 Z486 73),(R u98 Z1942 98),Z3895,(R u73 Z486 73)⟩,⟨(R u32 Z780 32),(R (R Z2221 u111 111) u123 123),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2636,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3500,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u73 Z550 73),(R u56 Z2017 56),Z3929,(R u73 Z550 73)⟩,⟨(R u82 Z906 82),(R Z2297 u61 61),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1274,(R u56 Z2756 56),Z1274,Z1274⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3632,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨Z288,(R u98 Z1826 98),Z3787,Z288⟩,⟨(R u73 Z650 73),(R u73 Z2097 73),Z4045,(R u73 Z650 73)⟩,⟨(R u82 Z1008 82),(R u63 Z2394 63),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z403,Z1892,Z3861,Z403⟩,⟨Z729,(R u98 Z2161 98),Z4127,Z729⟩,⟨(R u82 Z1109 82),Z2499,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1423,Z3385,Z1423,Z1423⟩⟩,⟨⟨Z518,(R Z1979 u55 55),Z3902,Z518⟩,⟨(R u32 Z791 32),(R u60 Z2231 60),(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R u87 Z1211 87),(R (R Z2646 u119 119) u123 123),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1500,Z3559,Z1500,Z1500⟩⟩,⟨⟨Z599,(R u112 Z2042 112),Z3940,Z599⟩,⟨Z917,Z2307,Z917,Z917⟩,⟨(R u18 Z1290 18),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3686,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1746,Z3722,(R u1 Z99 1)⟩,⟨Z614,(R Z2060 u120 120),Z3969,Z614⟩,⟨(R u87 Z950 87),(R (R Z2328 u111 111) u125 125),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u82 Z1323 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z305,(R u98 Z1837 98),Z3823,Z305⟩,⟨(R u73 Z663 73),(R u34 Z2119 34),Z4059,(R u73 Z663 73)⟩,⟨(R (R Z1044 u17 17) u23 23),(R u63 Z2402 63),(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3319,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u34 Z1910 34),Z3880,(R u73 (R u65 Z443 65) 73)⟩,⟨(R Z750 u31 31),(R Z2195 u59 59),(R (R Z4166 u62 62) u126 126),(R Z750 u31 31)⟩,⟨(R u87 Z1167 87),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1464,Z3488,Z1464,Z1464⟩⟩,⟨⟨Z531,Z1997,Z3913,Z531⟩,⟨(R u112 Z810 112),(R u112 Z2256 112),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R (R Z1260 u9 9) u17 17),(R (R Z2721 u55 55) u61 61),(R (R Z1260 u9 9) u17 17),(R (R Z1260 u9 9) u17 17)⟩,⟨Z1534,Z3591,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1778,Z3742,(R u1 Z104 1)⟩,⟨Z622,Z2076,Z3978,Z622⟩,⟨Z970,(R u112 Z2357 112),Z970,Z970⟩,⟨Z1337,(R (R Z2961 u123 123) u125 125),Z1337,Z1337⟩⟩,⟨⟨(R u87 Z334 87),Z1854,Z3835,(R u87 Z334 87)⟩,⟨Z715,(R u98 Z2145 98),Z4108,Z715⟩,⟨(R u87 Z1064 87),(R u128 (R u112 Z2477 112) 128),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u32 Z1399 32),Z3327,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 Z1936 98),Z3884,(R u73 (R u65 Z450 65) 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2217 u111 111) u123 123),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2616 u55 55) u59 59),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1478,Z3495,Z1478,Z1478⟩⟩,⟨⟨(R u73 Z542 73),(R (R Z2010 u111 111) u119 119),Z3923,(R u73 Z542 73)⟩,⟨(R u112 Z818 112),Z2276,(R u112 Z818 112),(R u112 Z818 112)⟩,⟨Z1268,(R (R Z2747 u119 119) u125 125),Z1268,Z1268⟩,⟨(R u32 Z1617 32),Z3616,(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1795 u67 67) u97 97),Z3773,(R u1 Z205 1)⟩,⟨(R Z643 u9 9),Z2093,Z4039,(R Z643 u9 9)⟩,⟨(R u82 Z998 82),(R u112 Z2368 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R Z3017 u114 114) u124 124) u126 126),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z386,Z1880,Z3854,Z386⟩,⟨Z724,(R u98 Z2154 98),Z4114,Z724⟩,⟨(R u18 Z1094 18),(R u128 (R u112 Z2481 112) 128),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z3337,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩⟩,⟨⟨Z497,(R u98 Z1943 98),Z3896,Z497⟩,⟨(R u32 Z783 32),(R (R Z2222 u111 111) u123 123),(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u32 Z1199 32),(R (R Z2641 u119 119) u123 123),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3505,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u73 Z551 73),(R u56 Z2021 56),Z3930,(R u73 Z551 73)⟩,⟨(R u82 Z907 82),(R Z2299 u61 61),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u73 Z1277 73),(R (R Z2778 u50 50) u62 62),(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3639,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u98 Z1827 98),Z3789,(R (R Z296 u66 66) u69 69)⟩,⟨(R u73 Z651 73),Z2102,(R (R Z4049 u62 62) u126 126),(R u73 Z651 73)⟩,⟨(R u82 Z1009 82),(R u63 Z2396 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1375,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z1375,Z1375⟩⟩,⟨⟨Z404,(R (R Z1900 u69 69) u97 97),Z3864,Z404⟩,⟨Z735,Z2166,(R (R Z4132 u62 62) u126 126),Z735⟩,⟨(R u82 Z1113 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1428,Z3445,Z1428,Z1428⟩⟩,⟨⟨Z519,(R Z1983 u55 55),Z3906,Z519⟩,⟨(R u32 Z794 32),(R u60 Z2233 60),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u87 Z1214 87),(R u60 (R u56 Z2652 56) 60),(R u87 Z1214 87),(R u87 Z1214 87)⟩,⟨(R u32 Z1501 32),Z3560,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z600,Z2044,Z3951,Z600⟩,⟨Z937,Z2311,Z937,Z937⟩,⟨(R u18 Z1293 18),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u98 Z1735 98),Z3706,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1763,Z3724,(R u1 Z100 1)⟩,⟨Z617,Z2064,Z3970,Z617⟩,⟨Z952,Z2329,Z952,Z952⟩,⟨(R u82 Z1325 82),Z2958,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z315,(R u98 Z1838 98),Z3826,Z315⟩,⟨(R Z668 u69 69),(R u34 Z2122 34),(R (R Z4064 u62 62) u126 126),(R Z668 u69 69)⟩,⟨(R (R Z1046 u17 17) u23 23),(R u112 Z2472 112),(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3321,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u34 Z1916 34),Z3881,(R u73 (R u65 Z446 65) 73)⟩,⟨Z751,(R Z2196 u59 59),Z751,Z751⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2594,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3489,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z532,(R (R Z2005 u111 111) u119 119),(R (R Z3917 u62 62) u126 126),Z532⟩,⟨(R u112 Z812 112),Z2258,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨(R u73 Z1264 73),(R (R Z2726 u55 55) u61 61),(R u73 Z1264 73),(R u73 Z1264 73)⟩,⟨(R (R Z1549 u96 96) u126 126),Z3596,(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨Z185,Z1780,Z3756,Z185⟩,⟨Z632,(R (R Z2088 u9 9) u33 33),(R (R Z3980 u62 62) u126 126),Z632⟩,⟨(R u18 Z971 18),(R u112 Z2359 112),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1341,(R (R Z2964 u123 123) u125 125),Z1341,Z1341⟩⟩,⟨⟨Z335,Z1866,Z3837,Z335⟩,⟨Z719,(R u98 Z2148 98),Z4109,Z719⟩,⟨(R (R Z1074 u69 69) u81 81),(R u128 (R u112 Z2478 112) 128),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u32 Z1400 32),Z3328,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 Z1937 98),Z3885,(R u73 (R u65 Z452 65) 73)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2219 u111 111) u123 123),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1182,(R (R Z2619 u55 55) u59 59),Z1182,Z1182⟩,⟨Z1481,Z3496,Z1481,Z1481⟩⟩,⟨⟨Z544,Z2011,Z3924,Z544⟩,⟨(R u112 Z821 112),Z2281,(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R u73 Z1271 73),(R (R Z2748 u119 119) u125 125),(R u73 Z1271 73),(R u73 Z1271 73)⟩,⟨(R u32 Z1618 32),Z3619,(R u32 Z1618 32),(R u32 Z1618 32)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1796 u67 67) u97 97),Z3774,(R u1 Z207 1)⟩,⟨(R u73 Z645 73),(R u73 Z2094 73),Z4040,(R u73 Z645 73)⟩,⟨(R u82 Z1000 82),(R u112 Z2370 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z392,Z1881,Z3858,Z392⟩,⟨Z725,(R u98 Z2157 98),Z4118,Z725⟩,⟨(R u82 Z1103 82),(R u112 (R Z2483 u111 111) 112),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z3339,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩⟩,⟨⟨Z498,Z1958,Z3897,Z498⟩,⟨(R u32 Z785 32),Z2223,(R u32 Z785 32),(R u32 Z785 32)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2642 u119 119) u123 123),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3521,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u73 Z554 73),(R u112 Z2039 112),Z3934,(R u73 Z554 73)⟩,⟨(R u82 Z910 82),(R Z2300 u61 61),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u73 Z1280 73),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u73 Z1280 73),(R u73 Z1280 73)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3641,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u98 Z1828 98),Z3803,(R (R Z298 u66 66) u69 69)⟩,⟨(R u73 Z656 73),(R u73 Z2103 73),Z4053,(R u73 Z656 73)⟩,⟨(R u82 Z1010 82),(R u63 Z2398 63),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1388 u95 95),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1901 u69 69) u97 97),Z3866,(R u73 (R u65 Z434 65) 73)⟩,⟨(R Z747 u31 31),Z2172,Z4155,(R Z747 u31 31)⟩,⟨(R u82 Z1115 82),Z2525,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1446 u96 96) u124 124),Z3460,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z522,(R Z1984 u55 55),Z3907,Z522⟩,⟨Z804,(R u112 Z2250 112),Z804,Z804⟩,⟨Z1235,(R u60 (R u56 Z2664 56) 60),Z1235,Z1235⟩,⟨(R u32 Z1502 32),Z3572,(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩,⟨⟨Z606,(R u112 Z2046 112),Z3955,Z606⟩,⟨(R (R Z938 u17 17) u23 23),(R (R Z2323 u111 111) u125 125),(R (R Z938 u17 17) u23 23),(R (R Z938 u17 17) u23 23)⟩,⟨(R u18 Z1303 18),Z2912,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 Z1736 98),Z3716,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1766,Z3735,(R u1 Z101 1)⟩,⟨Z618,Z2065,Z3971,Z618⟩,⟨(R u87 Z961 87),(R (R Z2355 u48 48) u62 62),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u82 Z1329 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z318,(R u98 Z1839 98),Z3829,Z318⟩,⟨Z671,(R u34 Z2131 34),Z4103,Z671⟩,⟨(R u87 Z1051 87),(R u128 (R u112 Z2473 112) 128),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1394,Z3324,Z1394,Z1394⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u34 Z1917 34),Z3882,(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R Z773 u95 95) u111 111),Z2198,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2610,(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3491,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u73 Z539 73),(R (R Z2008 u111 111) u119 119),Z3918,(R u73 Z539 73)⟩,⟨Z814,(R u112 Z2262 112),Z814,Z814⟩,⟨Z1265,Z2736,Z1265,Z1265⟩,⟨(R (R Z1550 u96 96) u126 126),Z3613,(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1789,Z3763,(R (R Z190 u66 66) u67 67)⟩,⟨Z633,(R (R Z2089 u9 9) u33 33),Z4034,Z633⟩,⟨(R u18 Z981 18),Z2362,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1343,Z2965,Z1343,Z1343⟩⟩,⟨⟨(R u87 Z336 87),Z1867,Z3847,(R u87 Z336 87)⟩,⟨Z720,(R u98 Z2151 98),Z4111,Z720⟩,⟨(R u18 Z1077 18),(R u112 Z2479 112),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z3333,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩⟩,⟨⟨(R u73 Z455 73),(R u98 Z1938 98),Z3886,(R u73 Z455 73)⟩,⟨Z777,(R Z2220 u123 123),Z777,Z777⟩,⟨(R u32 Z1196 32),(R (R Z2620 u55 55) u59 59),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1490,Z3498,Z1490,Z1490⟩⟩,⟨⟨Z545,(R u56 Z2014 56),Z3928,Z545⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2294,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u73 Z1273 73),(R (R Z2752 u119 119) u125 125),(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨(R u32 Z1623 32),Z3620,(R u32 Z1623 32),(R u32 Z1623 32)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u34 Z1801 34),Z3784,(R u1 Z211 1)⟩,⟨Z648,Z2096,Z4044,Z648⟩,⟨(R u82 Z1007 82),(R Z2380 u126 126),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z401,Z1886,Z3860,Z401⟩,⟨Z726,(R u98 Z2160 98),(R (R Z4123 u62 62) u126 126),Z726⟩,⟨(R u82 Z1107 82),Z2488,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z3341,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩⟩,⟨⟨Z512,Z1971,Z3901,Z512⟩,⟨(R u32 Z789 32),(R u60 Z2226 60),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2645 u119 119) u123 123),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3524,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z557,Z2041,(R (R Z3939 u62 62) u126 126),Z557⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2302 u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1288,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1288,Z1288⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3684,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨Z300,(R u98 Z1829 98),Z3806,Z300⟩,⟨(R u73 Z657 73),(R u73 Z2106 73),Z4054,(R u73 Z657 73)⟩,⟨(R u82 Z1011 82),(R u63 Z2399 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3317,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1903 u69 69) u97 97),Z3868,(R u73 (R u65 Z437 65) 73)⟩,⟨(R Z748 u31 31),(R Z2191 u59 59),(R (R Z4157 u62 62) u126 126),(R Z748 u31 31)⟩,⟨(R u82 Z1119 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1447,Z3465,Z1447,Z1447⟩⟩,⟨⟨Z529,Z1985,Z3908,Z529⟩,⟨(R u112 Z807 112),Z2253,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨Z1236,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1236,Z1236⟩,⟨(R u32 Z1503 32),Z3575,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨Z611,(R u112 Z2052 112),(R (R Z3960 u62 62) u126 126),Z611⟩,⟨(R (R Z940 u17 17) u23 23),(R (R Z2325 u111 111) u125 125),(R (R Z940 u17 17) u23 23),(R (R Z940 u17 17) u23 23)⟩,⟨(R u82 Z1316 82),Z2920,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1739 98),Z3718,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2457769 ok2457769)
