import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2387277 : Store4 := (node (node (node (node (node (lf 90119) (lf 25841409253391) (lf 119311441649815) (lf 3277139)) (node (lf 113811198697611) (lf 1396146674501828630) (lf 15302680738) (lf 9663963152)) (node (lf 6107144219) (lf 1876169) (lf 13577380161132188794928) (lf 13825064995)) (node (lf 30239724216359) (lf 12322848423588720590862) (lf 3383707) (lf 136353804124246))) (node (node (lf 4764917767) (lf 7583703087) (lf 16711885015) (lf 3162467)) (node (lf 1812127763) (lf 3825541145) (lf 128108608413863) (lf 10200834072)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 2007157) (lf 16643981347)) (node (lf 8486285992611741450374) (lf 114912858284177) (lf 3309861) (lf 16643981413))) (node (node (lf 1812062219) (lf 1080961229026328720) (lf 12765570287955624935450) (lf 3539307)) (node (lf 30238650343447) (lf 172627352502298) (lf 108807751488355205353373736) (lf 10469269532)) (node (lf 2214846493) (lf 14564335817) (lf 136905641238713) (lf 12214550582)) (node (lf 15637881001) (lf 63228026216531) (lf 3424567) (lf 15637881001))) (node (node (lf 774704907479523466) (lf 4094107701) (lf 6376054815) (lf 3424633)) (node (lf 819738705199775878) (lf 8657543201) (lf 1630362445917274154) (lf 12214255646)) (node (lf 1368227) (lf 7315497035) (lf 1056863) (lf 117661569302606)) (node (lf 3020251149) (lf 14295916693) (lf 3547567) (lf 3020251149)))) (node (node (node (lf 1204359) (lf 1360112928808026126) (lf 118761685827734) (lf 3473751)) (node (lf 88520417992841) (lf 101167352135846) (lf 893029) (lf 113259361976336)) (node (lf 50029859659787) (lf 125358554317000) (lf 132507057660081) (lf 737315)) (node (lf 56628003266567) (lf 114363102478534) (lf 3490077) (lf 868442))) (node (node (lf 10134610055) (lf 3288670225) (lf 16711885013) (lf 3424615)) (node (lf 12013707411) (lf 136901614297257) (lf 1044962122311188646) (lf 10201096216)) (node (lf 18144022454287) (lf 127008023044231) (lf 16712114389) (lf 117659421818926)) (node (lf 3825541159) (lf 16174948557) (lf 3309863) (lf 15435972710))) (node (node (lf 5033517067) (lf 3691421747) (lf 1567303803253391388) (lf 3375473)) (node (lf 47830836371475) (lf 499765) (lf 136904835915977) (lf 117658213859356)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 136905573990584) (lf 12214681654)) (node (lf 3154485291) (lf 14363033811) (lf 3359035) (lf 3154485291))) (node (node (lf 25840603766799) (lf 12416622771) (lf 14832771233) (lf 3219847)) (node (lf 84628054252200188107210760) (lf 1441184869865881632) (lf 62129722712109) (lf 737310)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 1056881) (lf 126457662455886)) (node (lf 7315267629) (lf 16443482325) (lf 3260741) (lf 7315267629)))) (node (node (node (lf 1335443) (lf 96768768688294) (lf 48934106603545) (lf 3440987)) (node (lf 114909770817677) (lf 1515577) (lf 1941733) (lf 15369109520)) (node (lf 85232590831888008332066826) (lf 56630687899719) (lf 132506990543024) (lf 15435874339)) (node (lf 100617059377319) (lf 113813011087502) (lf 3440927) (lf 15435874405))) (node (node (lf 13355901063) (lf 97318524526737) (lf 14564270233) (lf 3228009)) (node (lf 14161436819) (lf 833265998702641304) (lf 66528037642343) (lf 10201374744)) (node (lf 52228882915343) (lf 5436416071) (lf 2039929) (lf 126455514972206)) (node (lf 7046832169) (lf 14027399313) (lf 3440943) (lf 16643981418))) (node (node (lf 10403045515) (lf 7717937171) (lf 14832738461) (lf 3424627)) (node (lf 47832447049751) (lf 12685058205) (lf 8855486620552901755048) (lf 126454307012636)) (node (lf 10805813401) (lf 50033081278475) (lf 2007277) (lf 13825065027)) (node (lf 7181000715) (lf 1744981) (lf 3506491) (lf 7181000715))) (node (node (lf 43432789794827) (lf 12685090997) (lf 14765719712) (lf 3408255)) (node (lf 7969822186296669536392) (lf 1441222253261226016) (lf 16175177901) (lf 868382)) (node (lf 1417385) (lf 15906513101) (lf 3227907) (lf 136353267253326)) (node (lf 12685025453) (lf 48934106587159) (lf 3211591) (lf 12685025453)))) (node (node (node (lf 1543626759) (lf 1450033) (lf 14564384981) (lf 3178845)) (node (lf 7674638247921714299016) (lf 8120639543) (lf 1612345848116297798) (lf 9664610320)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 1666395641519816786) (lf 16107044899)) (node (lf 127005875364007) (lf 132505178595533) (lf 3178789) (lf 16107044965))) (node (node (lf 756688309946753158) (lf 132503030833297) (lf 51133398278219) (lf 3391851)) (node (lf 954862087519248530) (lf 4094058523) (lf 66527500754985) (lf 131951596797976)) (node (lf 10551960965571011592206) (lf 14027399367) (lf 13872528070710125199416) (lf 136351119769646)) (node (lf 15637749927) (lf 1728595) (lf 3211569) (lf 15637749927))) (node (node (lf 13624369291) (lf 1482805) (lf 6376087639) (lf 3309941)) (node (lf 100615582834823) (lf 4094107681) (lf 59930564976683) (lf 136349911810076)) (node (lf 319523) (lf 13826097355) (lf 1941693) (lf 15435874371)) (node (lf 94569476931722) (lf 7852499029) (lf 3440961) (lf 94569476931722))) (node (node (lf 81605370723237347941498886) (lf 31339772796967) (lf 1859683) (lf 3539327)) (node (lf 17044376608787) (lf 811075) (lf 62129722695761) (lf 11677319203)) (node (lf 1876141) (lf 1695823) (lf 3449251) (lf 126458199326806)) (node (lf 1433647) (lf 12617996333166656897046) (lf 3457359) (lf 1433647))))) (node (node (node (node (lf 155655) (lf 1360113478899417126) (lf 118211661586583) (lf 3359063)) (node (lf 113811198697607) (lf 1396146674501730326) (lf 1876069) (lf 10939924496)) (node (lf 2080595987) (lf 1745101) (lf 13577380161131920359472) (lf 13825761358)) (node (lf 56628003282983) (lf 12322848423038629232654) (lf 3244303) (lf 827482))) (node (node (lf 4765048839) (lf 62125695688721) (lf 14564384921) (lf 3309923)) (node (lf 3422740499) (lf 8120639529) (lf 127558852821190) (lf 10939990040)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 66528306159701) (lf 16644333688)) (node (lf 8486322021408760414342) (lf 16174948559) (lf 3326245) (lf 16644874360))) (node (node (lf 2885804043) (lf 1080961229026295952) (lf 12765570287405265141786) (lf 3244397)) (node (lf 47830836387863) (lf 172627352436762) (lf 136905372803303) (lf 95667980976156)) (node (lf 18144022437905) (lf 15638077641) (lf 136904835801273) (lf 12214640694)) (node (lf 15637749897) (lf 50033618214931) (lf 3473719) (lf 15637749897))) (node (node (lf 1171471) (lf 7852204085) (lf 6375989279) (lf 3449251)) (node (lf 963853893275631750) (lf 3825606689) (lf 1630361895557480490) (lf 548894)) (node (lf 1400995) (lf 6241787981) (lf 25636634718) (lf 13825163342)) (node (lf 7315234859) (lf 14832836821) (lf 3178821) (lf 7315234859)))) (node (node (node (lf 1335431) (lf 97318524510375) (lf 118211594469526) (lf 3490135)) (node (lf 97317584773263) (lf 101167352135830) (lf 958565) (lf 117657408552976)) (node (lf 6107160603) (lf 1630279) (lf 132506789224625) (lf 1335386)) (node (lf 88858040197222780681601030) (lf 936862535504150670) (lf 3522845) (lf 16107044954))) (node (node (lf 11208351879) (lf 7583703081) (lf 14564368537) (lf 3457383)) (node (lf 14161191059) (lf 136901614297241) (lf 127558852591782) (lf 113259898847256)) (node (lf 18144022421519) (lf 963883583378350214) (lf 16712114357) (lf 11677679662)) (node (lf 7046766631) (lf 14027432081) (lf 3244331) (lf 136354877866086))) (node (node (lf 9597722763) (lf 7717953587) (lf 1810645) (lf 3457393)) (node (lf 47832446984211) (lf 499757) (lf 136904835915945) (lf 10469720092)) (node (lf 2214830097) (lf 1663051) (lf 1121530463204868280) (lf 131953610063926)) (node (lf 7181017131) (lf 117661972979858) (lf 3391803) (lf 7181017131))) (node (node (lf 43432789811215) (lf 12685058227) (lf 14564335777) (lf 3416479)) (node (lf 101715631349911) (lf 1441222253529727024) (lf 13429720636300764741676) (lf 827422)) (node (lf 1384611) (lf 14832738507) (lf 3162371) (lf 13825294414)) (node (lf 11879686315) (lf 16443416725) (lf 3293509) (lf 11879686315)))) (node (node (node (lf 89070240874630) (lf 96768768688270) (lf 66526426882121) (lf 3473755)) (node (lf 114910844559497) (lf 3825655861) (lf 2007269) (lf 126453501706256)) (node (lf 10470252690) (lf 56630687948871) (lf 132506722107568) (lf 15436374118)) (node (lf 127005338443943) (lf 1712209) (lf 3473695) (lf 15436914790))) (node (node (lf 13356032135) (lf 132503030849709) (lf 16711884953) (lf 3309929)) (node (lf 99516339658901) (lf 1116994424628740264) (lf 62129454243913) (lf 15369175064)) (node (lf 10551960966121102983190) (lf 5973286983) (lf 66528306077753) (lf 11677810734)) (node (lf 7046897705) (lf 132505178546321) (lf 3457327) (lf 16107061360))) (node (node (lf 11476787339) (lf 92487031301390908245950482) (lf 1810589) (lf 3539315)) (node (lf 47832446984199) (lf 12684992669) (lf 9150634525732254580904) (lf 10469851164)) (node (lf 10805813393) (lf 58829979607051) (lf 2007261) (lf 14362001475)) (node (lf 90068884478223274941366282) (lf 6241820755) (lf 3522875) (lf 90068884478223274941366282))) (node (node (lf 25840603750407) (lf 16443187381) (lf 14765654176) (lf 3441023)) (node (lf 7969822190145161576584) (lf 581699) (lf 132507057627309) (lf 16107044894)) (node (lf 1482921) (lf 14027432077) (lf 3293443) (lf 14362034262)) (node (lf 11879686285) (lf 48934106488855) (lf 3342667) (lf 11879686285)))) (node (node (node (lf 2617368583) (lf 3288719405) (lf 136903762043093) (lf 3244381)) (node (lf 7674638256168252850316) (lf 66524279136281) (lf 1612345848116297766) (lf 136349106503696)) (node (lf 85837127663781805736280084) (lf 98531217785703672605851654) (lf 1666395641519816754) (lf 16107462768)) (node (lf 127005338427527) (lf 114912858316945) (lf 3195173) (lf 16108003440))) (node (node (lf 900812294115631238) (lf 132503030800529) (lf 50033349713947) (lf 3441003)) (node (lf 1237015) (lf 4093992987) (lf 66528037642313) (lf 10201481240)) (node (lf 1318945) (lf 14564270279) (lf 13872528070710125068344) (lf 12214362166)) (node (lf 12416589993) (lf 50033618231379) (lf 3162419) (lf 12416589993))) (node (node (lf 13624500363) (lf 3825639475) (lf 6376087631) (lf 3342709)) (node (lf 118209782161559) (lf 8657543225) (lf 58830516477995) (lf 286750)) (node (lf 352291) (lf 13691871370) (lf 1810621) (lf 16107044931)) (node (lf 1417261) (lf 14564368595) (lf 3473729) (lf 1417261))) (node (node (lf 96216999387275) (lf 31339772796951) (lf 63229100089443) (lf 83572547584016)) (node (lf 17044376608779) (lf 11953940565911115726914) (lf 62129722695729) (lf 11678277678)) (node (lf 1876149) (lf 43435743043599) (lf 3482023) (lf 14362165334)) (node (lf 26941189349415) (lf 12617996333166656798742) (lf 3490127) (lf 26941189349415))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899417102) (lf 118761685926086) (lf 3408215)) (node (lf 783705509597364358) (lf 1396146124410372118) (lf 827491) (lf 95667175669776)) (node (lf 50029859659795) (lf 1876173) (lf 132507057856721) (lf 14362001443)) (node (lf 30239724199943) (lf 114912858267791) (lf 3375385) (lf 1876058))) (node (node (lf 9597689991) (lf 3288702993) (lf 136903762043081) (lf 3342691)) (node (lf 5570224147) (lf 8120639513) (lf 127558852821158) (lf 95667712540696)) (node (lf 8117414157133615890572) (lf 118211393151111) (lf 66528306159669) (lf 11677491246)) (node (lf 1384489) (lf 14027448465) (lf 3162407) (lf 15435907174))) (node (node (lf 5033287691) (lf 1080961228892078224) (lf 1810525) (lf 3342701)) (node (lf 47832447000599) (lf 172626681348122) (lf 132506789404873) (lf 100066027552796)) (node (lf 2214846489) (lf 15638143177) (lf 136905574121688) (lf 15369420854)) (node (lf 8560118009301034123400) (lf 102157552558725185994768402) (lf 3506487) (lf 8560118009301034123400))) (node (node (lf 17043571204107) (lf 4094074901) (lf 14832836817) (lf 3539321)) (node (lf 963870385950048390) (lf 8657510449) (lf 1941613) (lf 13825064990)) (node (lf 1466531) (lf 7315529805) (lf 8658034801) (lf 13825253454)) (node (lf 4094042157) (lf 16443449557) (lf 3195205) (lf 4094042157)))) (node (node (node (lf 1204363) (lf 97318524477583) (lf 1777753) (lf 3539287)) (node (lf 114909770817679) (lf 101167352037526) (lf 1876195) (lf 9664413712)) (node (lf 6107127827) (lf 47834058006599) (lf 132506990739664) (lf 1876003)) (node (lf 88859811084653856798556166) (lf 114363102478478) (lf 3359007) (lf 933978))) (node (node (lf 13355835527) (lf 7583703057) (lf 136903762026649) (lf 3506535)) (node (lf 12013723795) (lf 136901614280857) (lf 127008761233574) (lf 117657945423896)) (node (lf 17044242358287) (lf 1035941177416278150) (lf 16443416757) (lf 11677769774)) (node (lf 3825606697) (lf 132505178579089) (lf 3309867) (lf 16107044970))) (node (node (lf 11476770955) (lf 3691405331) (lf 14832803997) (lf 3482023)) (node (lf 30238650327047) (lf 499741) (lf 136905372803273) (lf 10469810204)) (node (lf 2214797329) (lf 50033081294923) (lf 136904768684216) (lf 12214747190)) (node (lf 3154468875) (lf 14228807826) (lf 3440955) (lf 3154468875))) (node (node (lf 43433863553039) (lf 12148170901) (lf 14765719760) (lf 3359103)) (node (lf 101715631349897) (lf 1441222253529727008) (lf 13429734148748914294828) (lf 1875998)) (node (lf 1417379) (lf 15906480331) (lf 3187075) (lf 131955220676686)) (node (lf 12684992683) (lf 1761367) (lf 3342661) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 96768768655502) (lf 48934106505241) (lf 3490139)) (node (lf 114910844690577) (lf 3825655849) (lf 1892455) (lf 9664544784)) (node (lf 10470252682) (lf 47834057990151) (lf 1085497268139327664) (lf 868387)) (node (lf 127005875314855) (lf 62127843434513) (lf 3490079) (lf 868453))) (node (node (lf 92918464454791) (lf 132503030849705) (lf 136903761928345) (lf 3342697)) (node (lf 117110136316053) (lf 1116994424494424216) (lf 62129454243881) (lf 126454038577176)) (node (lf 10551960966121102983182) (lf 7047028807) (lf 66527500640313) (lf 131953073193006)) (node (lf 11879653543) (lf 16174948497) (lf 3506479) (lf 136355548954736))) (node (node (lf 13624270987) (lf 100617462112403) (lf 14832803997) (lf 3178869)) (node (lf 100615582834835) (lf 103915929829532) (lf 9150666052578913616040) (lf 131951865233436)) (node (lf 10805780625) (lf 99740291179273090748661770) (lf 2007229) (lf 737347)) (node (lf 96218878664843) (lf 7852433491) (lf 3350935) (lf 96218878664843))) (node (node (lf 43432789794823) (lf 9002857885867424759956) (lf 14497218720) (lf 3473791)) (node (lf 7969822190145161560200) (lf 614467) (lf 1080994217999302828) (lf 933918)) (node (lf 1876137) (lf 15906611405) (lf 3326211) (lf 14362124374)) (node (lf 15906250925) (lf 47834326425623) (lf 3408207) (lf 15906250925)))) (node (node (node (lf 4764852231) (lf 3288719401) (lf 119311441764505) (lf 3318163)) (node (lf 1812111379) (lf 3825639449) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 85837127663781805736280076) (lf 118211393167559) (lf 1666395641519685682) (lf 933923)) (node (lf 127005875298439) (lf 14027448521) (lf 3227941) (lf 933989))) (node (node (lf 900812294652502150) (lf 797232803100295312) (lf 12765570287955625001034) (lf 3457387)) (node (lf 17044108140563) (lf 3422904347) (lf 66528037642281) (lf 136349643374616)) (node (lf 18144022470681) (lf 15638012103) (lf 13872528070709319761976) (lf 113261912113206)) (node (lf 11879653513) (lf 63227757764691) (lf 3359031) (lf 11879653513))) (node (node (lf 7453250302387237781643) (lf 4094074931) (lf 6376087583) (lf 3252619)) (node (lf 118209782145171) (lf 4094042145) (lf 1630362445917470794) (lf 1335326)) (node (lf 417827) (lf 1679437) (lf 16443613405) (lf 933955)) (node (lf 3288703019) (lf 14832804051) (lf 3506497) (lf 3288703019))) (node (node (lf 113809185431691) (lf 31339772698647) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 2080612379) (lf 1679561) (lf 13577380161132188991568) (lf 12214255651)) (node (lf 1026919682631073954) (lf 12322848423588720623686) (lf 3514795) (lf 131955757547606)) (node (lf 26941189349391) (lf 12617996332616565440534) (lf 3539279) (lf 26941189349391))))) (node (node (node (node (lf 1138823) (lf 1360113478899384334) (lf 118761685926038) (lf 3424599)) (node (lf 927820697673220230) (lf 101717107859607) (lf 860261) (lf 100065222246416)) (node (lf 2080595979) (lf 1876181) (lf 132507057856689) (lf 14362632278)) (node (lf 56628540203047) (lf 113813078204559) (lf 3162395) (lf 15435874394))) (node (node (lf 13355786375) (lf 7583703085) (lf 136903762043033) (lf 3359079)) (node (lf 5570256915) (lf 136901614297269) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 18144022454295) (lf 127007486173319) (lf 13724918087123332661300) (lf 113261375242286)) (node (lf 3288670247) (lf 132505178595473) (lf 3211559) (lf 131956831289446))) (node (node (lf 2885902347) (lf 1466419) (lf 51133398294557) (lf 3285391)) (node (lf 30238650327059) (lf 1548349) (lf 132506789404841) (lf 113260167282716)) (node (lf 2214846481) (lf 15638012041) (lf 136905574121656) (lf 126456051843126)) (node (lf 1400875) (lf 118211795902611) (lf 3522871) (lf 1400875))) (node (node (lf 17043571204103) (lf 7852236853) (lf 14832836769) (lf 3187075)) (node (lf 84628054252200188107210772) (lf 8657510433) (lf 62129722712141) (lf 14362001438)) (node (lf 1859747) (lf 7315628109) (lf 1056889) (lf 15369617486)) (node (lf 3288702989) (lf 14564368533) (lf 3227973) (lf 3288702989)))) (node (node (node (lf 1335435) (lf 792729753094504590) (lf 66526426882133) (lf 3391835)) (node (lf 97317584773261) (lf 100617260679318) (lf 1908965) (lf 9664503824)) (node (lf 6107127819) (lf 56630151028807) (lf 132506990739632) (lf 1876131)) (node (lf 88859811120682653817520134) (lf 114363102445710) (lf 3408159) (lf 16643981402))) (node (node (lf 11208417415) (lf 91882494582086001678942224) (lf 16711885001) (lf 3539303)) (node (lf 14161207443) (lf 136901614182553) (lf 1908841) (lf 10201284632)) (node (lf 52228882915351) (lf 1035945575462789254) (lf 1117027413064843444) (lf 15369355310)) (node (lf 3288670217) (lf 16174948553) (lf 3359023) (lf 933994))) (node (node (lf 13624254603) (lf 7717969971) (lf 1810637) (lf 3391859)) (node (lf 47830836371463) (lf 4094074909) (lf 136905372803241) (lf 15369207836)) (node (lf 88521223381137) (lf 58829979639883) (lf 1121530463204868280) (lf 136351656640566)) (node (lf 7181033515) (lf 14363025554) (lf 3473723) (lf 7181033515))) (node (node (lf 25840603750411) (lf 16443154611) (lf 120960776274080) (lf 3383707)) (node (lf 7969714099905612644488) (lf 1441222253529661472) (lf 16175177933) (lf 15435874334)) (node (lf 1482915) (lf 14832771277) (lf 3195139) (lf 13825359950)) (node (lf 15906218155) (lf 48934106587207) (lf 3162439) (lf 15906218155)))) (node (node (node (lf 1006706695) (lf 96218677297294) (lf 66526426882073) (lf 3539291)) (node (lf 7674566190327676371080) (lf 3825655833) (lf 57731273252903) (lf 131951059927056)) (node (lf 10403070090) (lf 56630687883271) (lf 64329148424243) (lf 1335402)) (node (lf 100617059360903) (lf 14027448525) (lf 3522847) (lf 1876074))) (node (node (lf 110511187435657) (lf 132503030849681) (lf 9150562459341049888920) (lf 3359083)) (node (lf 117110136348821) (lf 4094058539) (lf 66527500755017) (lf 10201415704)) (node (lf 10551960966121102950414) (lf 7047094345) (lf 13872528070710125199448) (lf 11677876270)) (node (lf 12416524455) (lf 8855378520966094717072) (lf 3522863) (lf 16643981426))) (node (node (lf 11476885643) (lf 98968060313746) (lf 14832738461) (lf 3277173)) (node (lf 118207768879251) (lf 4094107697) (lf 59930565173291) (lf 10469916700)) (node (lf 88521156264080) (lf 113813212455051) (lf 1941725) (lf 1876035)) (node (lf 95669055742114) (lf 6241853525) (lf 3375425) (lf 95669055742114))) (node (node (lf 43433863667727) (lf 1499191) (lf 120960776274080) (lf 3506559)) (node (lf 1269787) (lf 680003) (lf 1974385) (lf 16643981342)) (node (lf 1482925) (lf 8707854109071898132620) (lf 3350935) (lf 15369683030)) (node (lf 15906349229) (lf 12617996333166656897094) (lf 3440975) (lf 15906349229)))) (node (node (node (lf 2617434119) (lf 3288719377) (lf 14564384969) (lf 3514795)) (node (lf 3422724115) (lf 8120639541) (lf 1612345298024710182) (lf 10200793112)) (node (lf 8117288054694580748428) (lf 127007486189767) (lf 1666395090623021106) (lf 1335410)) (node (lf 6715398561535624495238) (lf 132505178595529) (lf 3260709) (lf 1876082))) (node (node (lf 1006739467) (lf 1080961229026328744) (lf 12765570287955625000986) (lf 3506539)) (node (lf 17044108140551) (lf 172627352502314) (lf 108807751456828358694338600) (lf 10469228572)) (node (lf 18144022470673) (lf 13490512009) (lf 136905641238745) (lf 117659958689846)) (node (lf 15637815465) (lf 63228026200147) (lf 3408183) (lf 15637815465))) (node (node (lf 95118293082253) (lf 3557187605) (lf 6376054863) (lf 3375481)) (node (lf 118209782145159) (lf 8657543217) (lf 1630362445917470762) (lf 11677319198)) (node (lf 811043) (lf 6241755211) (lf 134156258083004) (lf 16643981379)) (node (lf 4094009387) (lf 16443416787) (lf 3522881) (lf 4094009387))) (node (node (lf 113811198713999) (lf 1396146674501828646) (lf 126459139874978) (lf 9663922192)) (node (lf 50029859676187) (lf 1745097) (lf 13577380161132188991536) (lf 12215148598)) (node (lf 1368103) (lf 12322848423588720623630) (lf 3547567) (lf 14362230870)) (node (lf 26941189316623) (lf 119311441748119) (lf 3162451) (lf 26941189316623))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a12275c48909d5 0xc223dcc22d0442 0xce41c647bb8682 0x1ee428147bd8722) (w 0x1f0633786268f7f 0x175c2c6c66f0b19 0x16c633185b08f87 0x4ca3e2c66f0bad)) (q (w 0x15fc2ef47c78216 0xbc42be85dc8bbf 0x198c33045dd8b2a 0x16ba2ecc5d90cc3) (w 0x12c429b45af8cde 0x1f2e08587868f93 0x15f43e6c6770ac5 0x1f4609b87cf8b2a))) (q (q (w 0x16062c0866d0ac5 0x19bc32f47d38cbe 0x1f5e3e0865e8fab 0x16822e4c66f0b91) (w 0xbec0b485eb0c3a 0x1f6e3e9853a8fb3 0x127c3eec57b0c55 0x1f860db828a8fbf)) (q (w 0x16f23f1c7d30f91 0x6e426a47d58faa 0x1f9e014838e8fcb 0xe3c3f4c3690f75) (w 0x1fb633786488fd7 0x158c28187ef8cda 0xe8418447f18962 0x15fc2cb439b8736)))) (q (q (q (w 0x19e408581350743 0x61c10145978ac6 0x1fd611082f08fe7 0x1fde2b1857f0cf1) (w 0x1fe62d9864d0b25 0x1b2a3fdc2cd0da9 0xa2a3fec2ed059a 0x42c09a47ff8176)) (q (w 0x1fae3f583909003 0x8123dfc4b10f7d 0x201636f8803839e 0x16ea403c3a5071d) (w 0x5a412985990cce 0x16ee14c827e84a7 0x189a404c3570711 0x4d2313c4fd0fda))) (q (q (w 0x17242eb47ed8ff2 0x1fa61ed87e89017 0xbec30d865d0bcd 0x203e0cc84a4901b) (w 0x11d2408c4330a99 0x13342a248138746 0x19342fc48158612 0x20661d78474902f)) (q (w 0x16d440dc61f0bf5 0x15e62bc85c0903b 0x172a40fc4590dd1 0x208e2c788218cd6) (w 0xc22385c70b0025 0x11d4227844b073a 0xc8c1c4482588e2 0x19ce3398562904f))))) (q (q (q (q (w 0xc24227839708e5 0x20a641284310856 0xc223fbc7f70b8d 0x20b6227882b8896) (w 0x20be3c288290ec5 0x44a418c57b0b65 0xc22089c115001a 0x11843b04115872e)) (q (w 0x117c37348338dca 0x4a419c83308c6 0x16f2387c3090e1e 0x15f42e245bd8cde) (w 0x181e3318606906b 0x20e61fd88378b22 0xa1241dc5790b21 0x4a41ec595106a))) (q (q (w 0x193433a46ff8dfe 0x81c2b185b3107f 0x16de2bf85b69083 0x1e02421c6070bed) (w 0xa3a422c73f0532 0x15f42ca48478332 0x212621385488b2b 0x1cf2301c7c50c05)) (q (w 0x5f2425c7451052 0xbea383c7770e0e 0x15dc2d1484d8bc6 0x594147457782d2) (w 0x20842df45a382c2 0x21461d7882c909f 0x1814429c66b0c1d 0x1bb442886f290ab)))) (q (q (q (w 0x21662b386f690af 0x20b418483a908d9 0x15242a68529099a 0x21762b3878090b7) (w 0x164a42fc3810dc9 0x218e1c08861902e 0x21963be84c30ef1 0x1822433c4ef0a21)) (q (w 0x21ae24e88698fba 0x20b22d8c5b10b81 0x218c09b45c1898a 0x217a436c6df0e4e) (w 0x15f42c985fb026e 0x15f62d985b50af6 0xe3c1c480550109 0x16d641c81368b67))) (q (q (w 0x1b7a2fdc6630bed 0x1b9a42fc72708c6 0x11743b9481f903e 0x85a40fc81f08c2) (w 0xcbc02d886f8332 0x21c6040838f071a 0x21ce3d483c10f0d 0x158c17787c50cd9)) (q (w 0x1f1616686d08cdb 0x1e3a43ac2cd0dad 0x127243bc6f708ba 0x177409b48798962) (w 0x1bee37d80128bbb 0x4a2d1c5a30025 0x11ec37847038e06 0x2e243ec6f510f7)))))) (q (q (q (q (q (w 0xf1c20340b984da 0x68220ec41d04db 0xd0c26941a182c2 0x95a43fc5110a1e) (w 0x187c33b488184de 0x123c24985468cef 0xd041a285129107 0x221e2bd864a910b)) (q (w 0xbc231bc66f0c6d 0x198c328466f843e 0xe441b4835a8ca3 0x5dc1594889871e) (w 0x15fc329488b82e2 0x1d040c387868ca7 0x223e32f853c911b 0xbb2448c393071d))) (q (q (w 0x202c16048938bae 0x15aa44bc2ed112b 0x142cc88998cce 0x148c29d489b82d2) (w 0x193e335864e8a77 0x82244ec2190a21 0x15ac002489f839e 0xce4197456b8ada)) (q (w 0x7622b6c391071a 0xa6435e48a183d6 0x73c39c48a3852e 0x229e1cf8308914b) (w 0x174a454c1870411 0x123423f457f8afe 0x15ec2e1447f82ce 0x22ae14c82f08ba7)))) (q (q (q (w 0x14f2447c4b1111d 0x148428d48ad8962 0x192c2bd85da915f 0x176e427827e8af7) (w 0x18f2325c3e50a5d 0x22c62e7884f8c9a 0x22ce0f681f10425 0x18aa45ac1b50425)) (q (w 0x174e24f827f0ba6 0x138245bc24f0581 0x22c416148b9839e 0x18e633586389163) (w 0x142427a48bb8b7e 0x22f623d84e28a13 0x143245fc57f057d 0x199c2ff48c1898a))) (q (q (w 0x230e1d1846c8bff 0x1a5a462c2190429 0x884463c735043e 0x1ee446348c983f2) (w 0x22b62b088ac918f 0x102c203833b0659 0x2336139855e9197 0x682331c6630c51)) (q (w 0xc8c1c847e18fc2 0x23460ab8470919f 0x147a469c3e30611 0x912329c5c70ca6) (w 0x1fa420448d582ee 0x14440df84d28fd3 0xf9418448d78a1a 0x106420f830887cb))))) (q (q (q (q (w 0x236e192840a91b3 0xc222d8c5b10405 0x139444e48dd885e 0x237e123828e913b) (w 0x126a470c1710569 0xc223ebc8ad0fae 0x231428148e387ba 0x90c0b88240918b)) (q (w 0x90e0dd82b08483 0x1342472c4af0a99 0x239e2a285490382 0x452474c84f09c1) (w 0xe8c1c44115873a 0x1f863f0828e91d7 0x178a351c6a30025 0x178e17d80051132))) (q (q (w 0x926124824d1135 0x226620383dd08e1 0xc220b5c16b0025 0xdbc23848ed875e) (w 0xd0423848ef88ea 0xcec19548f188e6 0x15140e0854891e7 0x23de41b83f891eb)) (q (w 0x23e610c8213118d 0x23ee23080c30265 0x19c247ec66b0b1d 0x158c21e88ff90a6) (w 0xd341a885e29203 0xd0c19c84aa9207 0x23ec41182c2920b 0x1084203482381fa)))) (q (q (q (w 0xa0441d8136920f 0x11c40a983b69213 0x242e18182ff08da 0xaf627182bd0a3d) (w 0xf6013833f0079 0x183a486c4c30a25 0xeec2f1460f91fa 0x10ac18443bb8786)) (q (w 0x12bc28948fd8862 0xa94178853d0432 0x237621488dc921f 0x1102476c3a911d9) (w 0x184a488c34f01fe 0x138c21e863d0c9a 0x7540be463d869e 0x244e0cd81930026))) (q (q (w 0x102a48ac0fd0265 0x22d410b49178646 0xe3c01585b2916b 0x19c633885629233) (w 0xd542ba85d50be5 0xa9429e4355800a 0x1fdc14045f38d4a 0x20d641a860a8fef)) (q (w 0x19d42b1491b8502 0xe0c2fc864d0ceb 0x19363e781328bf3 0x4cc48ec83b0501) (w 0x248603587d0923f 0x248e1fc8837026d 0x34441cc8390265 0x65426384a4924b))))))) (q (q (q (q (q (q (w 0x24a60da81a0924f 0x19de2b186770c15 0x1f3c3e3492b87f6 0x19ae3358670925b) (w 0x18aa2f6c5ed05f5 0x12c424c8563107e 0x189c24c462b8e6a 0x20fe28285448c4f)) (q (w 0x24aa305c61f0c15 0xe4c1be492b81a2 0xb142bf8678925f 0x17842e349318ac6) (w 0x101401884068b8f 0xe3401683889267 0xa1249bc3a3126b 0xcb420249398b8e))) (q (q (w 0x24d4197493b9266 0x1084473493d8712 0x2506210846c927f 0xa24145802f0341) (w 0x251606881329287 0x251e1ba837108d9 0x158a4a4c83f08d9 0x55435247ef8fde)) (q (w 0x13fc29e87b9054a 0x12624a5c6490cbe 0x2bc145494d8962 0x12940db854c929f) (w 0x65425249518996 0xbea4aac4cb12a7 0xcc19545e78bce 0x12b24abc4a3094a)))) (q (q (q (w 0x1f942564959864e 0x19ac2e547e58946 0x1512335c2c30b97 0x42c162495b8986) (w 0x257e0dc84d092bb 0xbea4b0c10b0881 0x1fbc3df45eb8bd6 0x127c0d584c092c7)) (q (w 0x187c30a41ab8932 0x259606882808c2b 0x1cc2315c62b0e61 0x172c160496392c6) (w 0x17ee2fd86288b97 0x18a62b188ff087d 0x23fe23983e308e9 0xdf24b3c3a50f7d))) (q (q (w 0xc8c20249698626 0x25b6261850c92d7 0xbc24b7c06b0269 0x218c09a4971852e) (w 0x1ac342486380d6 0x259e1c9896692e7 0x95a054c0a90171 0x5840cf40b982ca)) (q (w 0x95e249852e833f 0x75a240c1670901 0x58c0ec41d782c6 0x68e0b081a283b3) (w 0x134227ac49109e9 0x123c26a44d1891e 0x134e24784d289ab 0x192a297c1651101))))) (q (q (q (q (w 0x58c450464b8926 0x74e0ad81d29103 0x12fa3e4c5650f91 0x121c26044bf890e) (w 0x149e24585268983 0x13b20c5c1590315 0xbdc1e244ed8912 0x63e0ac818e878b)) (q (w 0xc6a0c6c1590319 0xbcc18c431b85e6 0x11f60af847c8633 0x142220ec0d70839) (w 0x11743e345098922 0x94e0ae82528f8f 0x244a450c44d1215 0xbd41aa490b82c6))) (q (q (w 0x240e17a890286ab 0x218a1ddc2f70775 0x220c42d486388c6 0x217e42f886c90b7) (w 0x12436c1430f8d 0x15d400245738ae6 0x15be2b780048aeb 0x5a2002c5710009)) (q (w 0x166c0b445718b32 0x166e2ce81688b33 0x5a22cec59f02d1 0x179417d41698b42) (w 0xbee2f482fa8b3f 0x16222b1c6790ac5 0x17842c545898c3e 0x168633386208b17)))) (q (q (q (w 0x161a2f0c6670bdd 0x199c2d245878cce 0x15be334856e8b4b 0x167a2ccc6690b31) (w 0x1974318459f8cd2 0x1632e80048bcb 0x179a2cdc65d0b35 0x191c2ce45e78cba)) (q (w 0xbee32382fa8b3b 0x17aa2b9c61d0ae5 0x17542ba45e98c3a 0x5860b080128aeb) (w 0x4a0b7c16f0025 0x58c009416782ce 0x5960b2801282c7 0x4a0b6c16d0025))) (q (q (w 0x1c4c00945d58dba 0x17be38f80128bd7 0x4a30ec71b0025 0x1c5c009461f8e46) (w 0x4e34180128c43 0x5f2005c00b02f9 0x440be400f801e 0x121417c847c8023)) (q (w 0x11f6246848082fb 0x2512240c3710a11 0x15943df450988c2 0x191e00388708c63) (w 0x24aa32ec13d1045 0x21a424c466788c2 0x104c20785e88cd3 0xe4c1d586308cf3)))))) (q (q (q (q (q (w 0x103421185f28c63 0x1a0e18583888be7 0x110c1fe812d0705 0x19d44298607102e) (w 0x1ce236ec6710ce6 0xd3c4b447138ace 0x1c6e41082c08e2f 0xbb238fc45d0dbd)) (q (w 0xa941784723859a 0x12dc25c87d88f7f 0x2405787e0896f 0x208e2c085d68fc3) (w 0x142238dc71b0b1d 0x13bc46b487181fe 0x24ae43081349227 0x1541ad49458706))) (q (q (w 0x25d61c7838912d3 0xe4c1d287b90a01 0xc5418685e292ef 0x25ee10c82ee92f3) (w 0xe4c1da897306fd 0x25fe41182f092fb 0x18924c0c0af0795 0x54c23949838aea)) (q (w 0x261e22883ab130b 0x94a07bc0f70241 0x176429e4989835a 0x143410c84af05e2) (w 0x72c12945d98a22 0x4400586fa9317 0x24ac1bf46fb801e 0x2636085806b1257)))) (q (q (q (w 0x24ae03583951255 0x19b24c7c0ff11f5 0x1c7c39548c7918e 0x264607f86de8e3f) (w 0x208c1764993887e 0x2656307843e9047 0x20aa4cbc8170705 0xcbc1c7482b8e5e)) (q (w 0xd6c4ccc055000e 0xbc24cec93d1337 0xa9406183f90c06 0x1ee435286df082e) (w 0x180e09d815302a2 0xdec481841307ed 0x193409a80c9019e 0x110c3e6860b0b2a))) (q (q (w 0x247a4cfc67110a6 0xb1c336491f849e 0x268e07f86c29343 0x240a4d2c2470ffd) (w 0x14624d3c315061a 0x17a431949a98a42 0x30c0a189228c67 0x3fc4cf49ab882e)) (q (w 0x1cb40a886df0d86 0xfe24d6c13b0df2 0x5f24d7c6df0186 0x213c30449839306) (w 0xc4c23d83f709ba 0x26aa4d8c3c1069e 0x1f3c4b749ab80d6 0x1f3440d897c9367))))) (q (q (q (q (w 0x26d6166882292fb 0x1b7c06188f711f5 0x26de09d89b491ef 0x54c34289ab0dbd) (w 0x1a9415289b70d86 0x217a4dbc3c1135a 0x3fc361815312e6 0x1c9c09d86df0c9a)) (q (w 0x1014203830b0176 0x217e39389b70e52 0x25ce36182cd118d 0x1cd409d83c10c06) (w 0x1cc43f789668c07 0x1cd4301872912d6 0x11c442f88c3074a 0x110a301c46d0726))) (q (q (w 0x25f430a88a11346 0x1b7c399834f0f9a 0x180c1dc846d0e4e 0xc241e8882b0e72) (w 0x157a3f7c7370e5e 0xb1c324897709ca 0x11c409d88c70b02 0x230c39a846d074a)) (q (w 0xf4430183df0fde 0x1cdc39c872f0612 0x26ba301c72b1056 0x103433b87290782) (w 0x180c20c842b0d4a 0x1cac39b872f0612 0x1fbe4da86c28c07 0x1ca2301c71f0c05)))) (q (q (q (w 0x22843f7485f8782 0xa4441584710276 0xc2421485290a92 0x208a3f7c6030e5e) (w 0x1fbc41f855f058e 0x11b429485490522 0xc2421484710276 0x1fbe301882b0e5e)) (q (w 0x15ee178857b0a05 0x151414884af0f72 0xe9439a85290a92 0x11c409d87ef1186) (w 0x10a4415846d0726 0x1c7c301872f0612 0x1f823f7c8ef0c07 0x1efc35247e18162))) (q (q (w 0x1efe09d81510f72 0x54434289ab0d49 0x111c21f482b82a6 0x3fc338899f10a6) (w 0x259e0a987be918f 0x158c2ef87bf12e5 0x11b41d583a90e6a 0x180c3f7813b089e)) (q (w 0xb420547bf8e72 0x25ce257850c8fdf 0x1cc2480c34f1201 0xdf418587e50c62) (w 0x1f342c0881b0c92 0xe4c1d4834f0e6a 0x1cbc239873308fa 0x1c9c301844f0e72)))))))) (q (q (q (q (q (q (q (w 0x1cbc37d46318e56 0x25de0bf84a48df7 0x115622a84570611 0x101222bc5770c89) (w 0xf324bec30b0772 0x267e2048405015e 0x128a4d1c4c50945 0xce428649ab8642)) (q (w 0xd0c28749b5867a 0x86417849b78a22 0xd8c1af837c9373 0x26ee18584a286c7) (w 0x1022311c62302f9 0xd7c26e49bd8616 0x179432149bf86ce 0x190e2bb86348bcb))) (q (q (w 0x1292054c0a901e1 0x12624e0c4ad067a 0xca4204497392e6 0x270e2eb82f08653) (w 0x11ca415c82b0dbd 0x33c48149c591da 0x272618983f6938f 0x11c24e5c22702d1)) (q (w 0x180a4e6c9c50832 0x273e23683af0752 0x274617f8339133d 0x274e17f8321133d) (w 0x14724eac9d108e9 0x23c431849d78772 0x19c442989928c63 0x107c4ea49938782)))) (q (q (q (w 0x1b0c39589930e52 0x18c4222882d08a6 0x18c639b83790e5e 0xbc42f485251395) (w 0x12f425d853b0fb6 0x1c94396894b054a 0x19842c0813b0df2 0x14ee2b185df0ce6)) (q (w 0x1a1407f899512dd 0x55436184470dbe 0x10dc1e08151135a 0xc0c09d87390e52) (w 0x19842f944478c06 0x13bc28684af0ce6 0xbc2392c46b0e72 0x14ec15285f309f6))) (q (q (w 0x108c352840d0276 0x158c2ef86730cc2 0x1efc22387250e6a 0x1cdc301835d0e56) (w 0x1b7a223c6310e72 0xf0441586c3118e 0x1be439687290e56 0x18c409d87390e6e)) (q (w 0xec44e989628a77 0x273c23687350726 0x1ce4223853b083e 0x18544c88440888f) (w 0x1b0c222834f0f9a 0x1ccc223872b08a6 0x14ee14882ec888f 0x166e2cd85ab03a5))))) (q (q (q (q (w 0x12942518033033d 0xa3413480b88b57 0x133418445f3851e 0x109420d83088c63) (w 0x1c9626484a28df3 0xca23dfc4c91355 0xcec4ab482b81be 0x10b418448c78946)) (q (w 0xdbc3dd4435886a 0x26a42a2436f87c6 0x6dc143819e8f77 0x12a620484a9005e) (w 0x252e29582a70a8d 0x258e33986510a31 0x180a4c8c2a90a99 0x25024c9c2ff0606))) (q (q (w 0x1bea4cac36906d6 0x1ca24d4c2d105a6 0x26ae1858313133e 0x1ee24d6c39308d9) (w 0x26b4281846d0756 0x1924397882d0c06 0x130c26487350b02 0xdf24e5c447095e)) (q (w 0x240422289ad1376 0x1cdc3e6881b0782 0x1ccc395834f1396 0x24bc4a049bb88fa) (w 0x274c254882d0616 0x1f3440d89bb0e52 0x1ccc1a7847d0e5e 0x111c4e5854d0e56)))) (q (q (q (w 0x6ac2f284ec8953 0xcdc1b284f903c6 0xdf424c84dd09c6 0x19c440d86630c72) (w 0x11ec4d587cd0ce6 0xd3c4c984a90e62 0x111c298872d0e66 0x27220d5c7370e56)) (q (w 0x182c4d744a98782 0x10cc352840d0f9a 0x13e621087290782 0x1cac39b81ab088e) (w 0x111e33b84a88357 0x1a0a2f2c0c10265 0xc8c25146778696 0xe2419d893c8e5b))) (q (q (w 0xc2c23d8498925f 0x8bc2cc85b89357 0xc943f38408845f 0xbfc29488e68b73) (w 0x133c26181a08fcf 0x26ee2948308935f 0x226a4e4c22b0aed 0x9c07849cb8082)) (q (w 0x267a013c32f0062 0xe324e7c2ff063a 0x167c2f849d580a6 0x17c611389c88b3f) (w 0xe324e4c0d1026d 0xdac46949d98696 0x276e06e840691a7 0xe3a453c399114d)))))) (q (q (q (q (q (w 0x25a6191882712d2 0x238a4eec0d10f8d 0x1f4c29e48e386d6 0x6760ce89588fa7) (w 0x25aa4acc3db0799 0x277e1918409015e 0x278625183450fc9 0x278e26582af0a99)) (q (w 0x67a392c31f0e49 0xf041fc419f836a 0xc8c42f8442836b 0x217e1c6838f0696) (w 0x248a4f2c3c107ed 0x223a491c0c30782 0x11ec315488f8b02 0xe3c42f830b0e62))) (q (q (w 0x6ac3938993022a 0x3fc09a80630e5e 0x4ec4b386c30dbe 0x264c08a882d08e6) (w 0x1cd439781ab0e4e 0x18542b183a10bbe 0x13e627c87390f9a 0x18ae17e833b12e9)) (q (w 0x264c08a873309f2 0x1cac39781ab0e4e 0x91c14444f98e6e 0x14fc4d0855e90bf) (w 0x1444286813b0432 0x237441684ef08e6 0x1cbc4c98115085e 0x17624b3c1ab0e4e)))) (q (q (q (w 0x103421186a5054a 0x4ec3978993022a 0x7c412b855e9343 0x10dc0aa823d02ee) (w 0x144428681bf1342 0x180c41684ef08e6 0x1c9c3978993022a 0x18ac4b387390356)) (q (w 0x1c9c4c9811509f2 0x10fa27cc72f0356 0xf043e686150202 0x111439589cf0e52) (w 0x114c3618737105a 0x264c08a84f908da 0x6ae0d587270e5e 0x143427cc55d0a89))) (q (q (w 0x11b44168603899a 0x259e29585488e73 0xc224d0c52b0a9d 0x10bc41649e787d2) (w 0x1cd24f4c47508e6 0x27b60d589eb8ad2 0xc4c254847b0cd1 0x12bc26187310e66)) (q (w 0x13bc39487370a1a 0x1cbc20688dd0842 0x1c9c395872f0e72 0x19a64f681ab0e26) (w 0xea40d588dd0e25 0x263436f47318e5e 0xe4c3938733069e 0x11c409d83b50d0a))))) (q (q (q (q (w 0x1cc439788ed0896 0x19a639589ed0cd2 0x1a1618483750a19 0x26a4361810111ed) (w 0x14340df853f0abe 0x15a439a84ef0a22 0x1cdc23983c10276 0x20b41cb87290d4a)) (q (w 0x10bc46e84210866 0x19a439581ab0e5e 0x1a960d58713081a 0x20b42b486030e69) (w 0x6ac352846d0e5e 0x27aa301c1ab0e26 0x19a40d586030746 0x180e1cb88dc8357))) (q (q (w 0x1962334c2510ad5 0x14fc28646598ae6 0xd140df84d48d4b 0xbc05781608d87) (w 0x1c9e19284088e27 0x19b2395c4230811 0xa943a7472f859a 0x1cce0e382128e63)) (q (w 0x1cd610d821d0ae1 0xbb239cc45508d9 0x5a247bc2c9053a 0x1bfa4c6c21b043a) (w 0x1bfe3a28011001e 0x67e015820d033d 0x84a37fc00b0dfd 0x2041c849a98466)))) (q (q (q (w 0x22d40d1821693d7 0x854440821693db 0x16d606185b493df 0x26024f8c1930949) (w 0x21541fb498187b6 0x1d1437f48558886 0x27ce1d284728dff 0x8424fac1b90345)) (q (w 0x7c428849f78326 0x3fc22e813493f3 0x25ce3ee897293f7 0x152a030c1f300c1) (w 0x1c4c204454b8a42 0x22c427149fd880a 0x5c4119887e9163 0x2806285821293ff))) (q (q (w 0x592501c9590811 0x1fa41c74a05815a 0x77e0ef889a8fd3 0x85a503c1990519) (w 0x27b2504c16302c2 0xe3c1c6832300b6 0x236c1ed84089417 0x176c1604325864a)) (q (w 0x283619184ac8bb7 0x5cc0db80b90515 0x226a507c5f30342 0xc620c4c1890306) (w 0x14722cfc2f30b3e 0x16dc1014a118c9e 0x2856127827e9427 0x1234247872d0f25))))))) (q (q (q (q (q (q (w 0x25c61108970942f 0xc8c46787e9122d 0x1244286879a8fd3 0xcf420448cf891e) (w 0x9c41584917868a 0x26f250cc54911ea 0xb425649bd881a 0x5fc42f4a1b8056)) (q (w 0x16dc2bf8203057e 0x287623e84ac90bf 0x45250fc4c30949 0x28862388475089a) (w 0x27a2511c8d308e5 0x20b2512c8250c06 0xdac1ad4a27863e 0x28ae19e832e9453))) (q (q (w 0x146a516c33b065d 0x13342864a2f88f6 0x1b403b867e9463 0x1b9403486889467) (w 0xc4c1c04a339466 0x28de1ca8502946b 0xfe251cc0770fa1 0x3f43634a3b81a2)) (q (w 0x3f436a4a3d8dca 0x151a520c6f3147f 0x3444844a438376 0x22fe45f85629213) (w 0x1e7c007800b0bdd 0x58c0b082108bdf 0x2916008800f0016 0x1bb4005800f0ba9)))) (q (q (q (w 0xcaa523c6ed0022 0x6dc1084a499382 0x13c44ff4a4b8376 0x293e4768512949b) (w 0x184a528c34f06f9 0x265e21e830b132e 0x1d1a529c197051d 0xd341dd4a5588f6)) (q (w 0x24cc07043bb86a2 0x66c10a4a57880e 0x10cc238419b9436 0xeac1d8830894b3) (w 0xa4017821494b7 0x8d41198a4694bb 0x15241a2895e94bf 0x14c0ec495f8a8e))) (q (q (w 0x6dc0b88a4b042a 0x12c427f4a4b8376 0xfdc421837c94c3 0x298e261850e9087) (w 0x153a532c0630425 0x1434289855d0376 0x20b442b842f099e 0x11b22a7c4f70dda)) (q (w 0x14a447a485791da 0x153e2a786ed10ae 0x157a533c52b0a89 0x1bb4138882d1292) (w 0x299c2a484cd0a56 0x153e2a78a470a56 0xddc0e7834b1161 0x40411b808f0dbe))))) (q (q (q (q (w 0x144437486bf02ae 0x21f416382d1138a 0xea4277855f0de2 0x23742198429105a) (w 0x14fc52386ef0dda 0x153c26784cd0986 0x1b7e1388546811f 0x1bb4458c4ef11b9)) (q (w 0x153c376836f0a1a 0x15445214a69811e 0x23b2521c50d0a26 0x1bb40dd85470a52) (w 0x22c42874a439486 0x153c52386ed1486 0x1b7c2af4a43811e 0x290c45886df8a56))) (q (q (w 0x1bb42a7808f14d2 0x153e1a786e8811f 0xc22458c34f0881 0x17ec24c43b38766) (w 0x267c004832c9487 0xd1426a4a69879a 0x29b62a181c114d7 0x81a537c1cf09bd)) (q (w 0x13241844a71903a 0xe9403f838c94e7 0xcbc1b5897494eb 0xb4c2af4a77927a) (w 0x1f7c33a4a7988aa 0xd0c26a47df88f6 0x11c41a189e694f7 0x279e2a6847511de)))) (q (q (q (w 0x28061a18a0109a1 0x29f617f8303076d 0x175253fc26f0511 0xcf449d4a8181ba) (w 0x14c1084a83880a 0xa2405680b8950b 0x13d42af4a87851a 0x282a544c3030896)) (q (w 0x2a1410a4a0b8102 0xbf447e8818950b 0xe8c1da8a329517 0x6fc0dc8214951b) (w 0x28ac500838e951f 0xbf41ad87bc9523 0x179609e85e48f7b 0x1cf2549c8d908e9))) (q (q (w 0xd1c07a4a9580ee 0x120254bc4d3068a 0xffc4c0448183ea 0x258622e89609303) (w 0x28ea54cc39f1461 0x11640da4a3b88c2 0x29360bc8a4c836b 0x2442529c0df14a5)) (q (w 0x116c38b491188b6 0x25be231896e8e2f 0x20024e8c34113a1 0x116c254480188ba) (w 0x4f609e898e8953 0x2722315c3410c55 0xc1c3f3498f88c2 0x111e22d84468fcf)))))) (q (q (q (q (q (w 0x257a4e4c0071415 0x5e453c495f9106 0x1f8e2b287e29417 0x24aa31ec45b0c79) (w 0x116442a492b88c6 0x248e22e892290ab 0x12da0c4c1590311 0x11842da44b7890e)) (q (w 0x210e22f88428b6b 0x176236ec4630db9 0x159c48745d98ace 0x279622c89e4921f) (w 0x27fa212c425139d 0x15a44b849ff82f2 0x240622d890092e3 0x2a424d8c45f1361))) (q (q (w 0x7bc27a48b5916a 0x142c1807894f3 0x1e601487ee800b 0x293a2c1c1970be5) (w 0x11ec24d47ef846e 0x2a6e27387d89523 0x2a7601984a113e9 0x84454281ef03b1)) (q (w 0x2a86189849c953f 0x2a8e031817f0429 0x2a9605c80090341 0x2a9e24784910a1d) (w 0x1022554c3131085 0x64443f432d865a 0x6644af4aab8332 0x2ab63de832e92bf)))) (q (q (q (w 0xe34185834b10a9 0x2ac630389e4955f 0x2ace25289c109a9 0x12fa55ac5a70315) (w 0x2042ea44bf8c86 0x281414446438106 0x1ea425887b6956f 0x2aee0088a089573)) (q (w 0x2c00780110c3d 0x2924256461f8f46 0x2af61a784e29493 0x21a55fc3df080d) (w 0x2b0610a8a850052 0x1462561c0db0515 0x440b34ac58782 0x2b1e246800b001e))) (q (q (w 0x1dba564c01102c1 0x14e2565c699072a 0x8dc1094acd8962 0x2b46018828c959f) (w 0x1532529ca531501 0x1a7a540c3430682 0x88c33f4ad381b6 0x2b5e2cc8ab495ab)) (q (w 0xa2a56cc1bf1565 0x6641444adb81ba 0x2b7e18986e495bb 0x1a7a570c24f0501) (w 0x1a8a571c6af08ba 0x2c359800f0022 0x2c3104ae58d66 0x2b9e3cb8011001e))))) (q (q (q (q (w 0x58a2cbc06b0b2d 0x1c0a574c0110016 0x1d9c008800f0016 0x2bae12a82888e07) (w 0x2004576c0fd0d95 0x130c2d54aef826a 0x2bc623d87868b57 0x1432576c10b15d9)) (q (w 0x2bce2a2855f08ca 0x61c53788bb04fd 0x18ca45dc24f08f6 0x6c4260836107aa) (w 0x138c28f851b066a 0x22ec101849b093e 0x1f74418847b039e 0x16fc32785c3109e))) (q (q (w 0x18ce0c3824f04fe 0x22ee06880c10d59 0x84a57ac1cf0e91 0x2bde003802b03b2) (w 0x2be6080810b0d7d 0x2bee22d845d0dc9 0x22ec35380c30e7d 0x8143fc880095fb)) (q (w 0x2bfe00780128ff3 0x3c008800b0bd5 0x442f745eb8f26 0x81440e837e8bdf) (w 0x207603487f88f27 0x147a509ca130ac5 0xe9c28940a7814e 0x251623189449603)))) (q (q (q (w 0x2c0e18980770705 0x81c101804303bd 0x2c1e07e85e4960b 0xbb2584c22105dd) (w 0xa12585c297028a 0x3f42e5424d849a 0x1512586c6e71066 0x1e92587c493091e)) (q (w 0xe041bf8313069e 0x1d240c387a49623 0x1ed2589c2071006 0x8fa58ac5690ace) (w 0x25e04d8097037a 0x26e35a81450ddd 0x23820dec29912fd 0x2bf448f48e182ee))) (q (q (w 0x1a409a491f8e7e 0x73c40e497f8216 0x12ee25d85ec962f 0x2b66407819915b1) (w 0x80c102801b031d 0x2c6e00f818c9633 0x2a3e2528a8f1565 0x2c662b885a51631)) (q (w 0x137a4ecc06313b1 0x137a58ec2b709f6 0x2041094b1f909e 0x2c8e50d8a489643) (w 0x1522592c1070ad5 0xed42884b278866 0x8d411987069653 0x2b8409782c09657))))))))) (q (q (q (q (q (q (q (q (w 0x2cb61d28474825f 0x296a597c22d0d15 0x11d42388b31889a 0x1b24599c98711fa) (w 0x49c1764b358d16 0x16042e587f70bae 0x16f42e4812e966f 0x2cc4364412f849e)) (q (w 0x10cc23884750d16 0x1ab409d81470282 0x2cc63bb8b0b05da 0x4ec0a381411669) (w 0x2cd60a286ad0eee 0x1cca59cc22d146d 0x4d4161873380c6 0x11d259dc3a10afe))) (q (q (w 0x3342b54b3d94b6 0x2d061cb88fc967f 0x2d0e16882d30e0d 0x158a5a2c96f0ec1) (w 0xac4fa4b3b9676 0x2d1e08a846c93eb 0x1e025a2cb450d15 0x2d2e2b38b4994b2)) (q (w 0x15c25a6c3d50a4d 0x6f45a44b4f8b4a 0x54441488331696 0x2d2610c873f0eee) (w 0x1ddc41981511051 0x29660a88a589697 0x20025a8c5670f02 0x24c42ca81c714ca)))) (q (q (q (w 0x1dcc5a8810b0f9a 0x2d2439f877f049e 0x1df2532c6e71696 0x20a44618155165e) (w 0xbb417788450866 0x17242eb8777161a 0x93c37380fd0582 0x2c36166873f0efe)) (q (w 0x1a2c0aa83b508ed 0x10cc461876112de 0x159c2b487810efa 0xb042e88595161a) (w 0x299436482cd01fa 0x1cfc3bf824f0dce 0x2c36127877e94cb 0x1c6c5834b2f8e7e))) (q (q (w 0x14844eb471b81fa 0x2d26085877293af 0x1f1c3b9491f923e 0x1dfc57085c50b2a) (w 0x29943568afd052e 0x22522e2c6e70e7e 0x2684383489581fa 0x10cc1198235099a)) (q (w 0xa44422877d105a 0x86417782e90ad2 0xfc2b549a18eee 0x245409a80c7019a) (w 0x4740f3857101fa 0xb042e885890b2a 0xbbc17682950526 0x1cfc38287750ea6))))) (q (q (q (q (w 0x293a01fc0fd088a 0x20b422581e7899a 0x159c2b487810efa 0x1b2444a89a1007e) (w 0x207c373877708a6 0xb3422986c8807f 0xb3438d403f807e 0xfc35684530d92)) (q (w 0x1cfc59785c5103e 0xfe3738b350dce 0x16264e2842908e1 0x296a092c3e70249) (w 0xf9e23884730856 0x14322e2c24f0b95 0x1594566471b8aae 0x268641088b6912b))) (q (q (w 0x1302532c15508e9 0x130624d849f066a 0x144444283750611 0x23fc4e2847506eb) (w 0x2d460e7877a9697 0x15c4592c1031649 0x2cfe0638b3e96a7 0x11d245fc1cf117d)) (q (w 0x1134228811511ba 0x11d422888dc96ab 0x43c3b9445188e6 0x2d6629488a696af) (w 0x2d3628d8b4d0a3d 0x15dc2d0865b02fa 0x16c42dd45a18ae2 0x1cc03785728b63)))) (q (q (q (w 0x2d760e4820296b7 0xb1445481310dcd 0x20842b1877b039e 0x170c2df85c71062) (w 0x159c0c38b0d0b76 0x144c2e084728263 0x4ec3be868b076a 0xbb410c8221043e)) (q (w 0xafc2e485d705d6 0x1ddc597877b039e 0x211409887790ace 0x1cfc01f87290f02) (w 0x16fe1da89848263 0x88410f877d0d16 0x2d5c2b945b18b62 0x1d4c3fb89310142))) (q (q (w 0x2bf437345c18e0a 0x5a440f85c08b87 0x73c2d881850302 0x1b242298b2f0ef6) (w 0x4c416582cd0592 0x1c143ba88450ace 0x1e0401f87290e7e 0xdd61f183748263)) (q (w 0x1b9c41987cf0271 0x170659f85708b63 0xb12422c479115d 0x144a454c82116a2) (w 0x7242e048af8746 0x1d4c49885b1039a 0x1dc41987050eea 0x2cc22d8c7610dce)))))) (q (q (q (q (q (w 0x93c59b812f0bae 0x17062298a58825f 0x170457e881f0fed 0x1b9c09782cd0d92) (w 0x256a097c73f049e 0x1de443284a5108a 0x17340bf81870ca2 0x10cc5a488b70bb6)) (q (w 0x247a2e6c77d049e 0x11da419c6ad028a 0x114c0a88135151a 0xb8445486c90b1e) (w 0x10cc5a485cd059a 0x15842b4877d1066 0x1cfc12786e7025e 0xb3440f85ca825f))) (q (q (w 0x16c441481510d92 0x1cfc3bf824f0eee 0x5a2170c6e71692 0x31c1018b5b0392) (w 0x1654099813504fa 0x22dc2e785d11062 0x158417382db05ca 0xa5c3568b4905c2)) (q (w 0x1dfc09782950526 0x1c143ba87530dce 0x4c401f87290e7e 0x31e4168470807f) (w 0x4be15382a90e0d 0x144428984f30c61 0xb6e1d683b28263 0x2812170c1cf057d)))) (q (q (q (w 0x281c1448a8514ba 0x11ec28f42e58332 0x2a140ec821085cf 0xece163855e875b) (w 0x292c0cc847d1565 0xd142a444f3807e 0x16c64a5852b09a2 0x13b22e6c1c112a5)) (q (w 0xd84276445788ae 0x7142ef853a8c63 0x11e453780350c82 0x12ac27289050656) (w 0x143c2898b01094a 0x19b201ac4c7032a 0x60c22b41c58442 0x29bc271820306c2))) (q (q (w 0x19c433a86391062 0xb2c164877f08f6 0x13dc38287750cda 0x19142764457839e) (w 0x29bc271857706c2 0x22fc31c824b06c3 0x1dd43bf847b0ce2 0x8740e784f70e0a)) (q (w 0x1c1a22bc4570436 0x298c34584f1006a 0x252c3368219043e 0xd63bd803f0986) (w 0x138a276c65b1699 0x14ee23d86710c72 0x190613582710511 0x200239fc1551695))))) (q (q (q (q (w 0x54c228483380ee 0x1d84432c3a5108b 0x4d44bf80770d16 0x2cea454c7770216) (w 0x2ccc5a249058432 0x1b2435681511052 0x1ddc178872f054a 0x15b43b046ad8ace)) (q (w 0x71c29d834b069e 0x86410a8213032e 0x165440080630d5a 0x1e042b387790f9a) (w 0x247e01f877f0216 0x2b64283826f0abd 0xa441728289150e 0x66417782f1058e))) (q (q (w 0xe8c5244953901e 0x2a7c2798a1b0a22 0x254c10c82e5042a 0x11f40cc89c1105a) (w 0x1dec2c085d7123e 0x159c3b9803f0eee 0x1602279c6e70f02 0x2d6c4c6491f8ace)) (q (w 0x94440086ad12a7 0x1f3449885950496 0x159c38287750ea6 0x175c3bf810b039e) (w 0x13cc394877b123e 0x13ce3b986e70f02 0x2ec4f7800d0be5 0x1ab640087c700c6)))) (q (q (q (w 0x22a416182cd0d91 0x13c428747818216 0x12bc4a58b2b0e0e 0x6443bc847b0936) (w 0x1b9a48fc17f0332 0xfc3bf891f0d5a 0x1dcc3bd87c10b1a 0x17242c68780930b)) (q (w 0x261439486e7039e 0x1dec2c085690efa 0xbba2e4c4f30ee6 0xadc29d4781920a) (w 0x196c18c8b4d069e 0xcd42b885770bc2 0x11ec3ef849b096a 0x66448f87790efa))) (q (q (w 0x2004356801902fe 0x19341d0864f0cc6 0x1dd42b186710ce6 0x1dec3bf85310e0a) (w 0xb2c164810b007e 0x17242eb810b0f02 0xc663b986e709e6 0x14fc0ab8b430abd)) (q (w 0x14442868237046a 0x113c27783a9138a 0x1ddc46e84330852 0x20b450588d08d5b) (w 0x14444db8541076a 0x4bc59584f10a1e 0x1ab442d82a70556 0xfc279877d0eee))))))) (q (q (q (q (q (q (w 0x156c2668af28d5b 0x15a4356455b8aa6 0xd43bc43198632 0xbbc110877d08ae) (w 0x1f3c45440358ef6 0xd416686c90dce 0x175c18c87290ee6 0x26aa01ac4f30b92)) (q (w 0x14341c78779095e 0x1dc546876112da 0x1f742ca880100c6 0x42c16185cf0ba2) (w 0x1ca43b986e7039e 0x1dfc2b4877d0ef6 0x2374097885a88af 0x4be3bb84ef09e2))) (q (q (w 0x115a2adc55b1059 0xfc2b4877d025e 0x2a34422868a825f 0x1b2437387f9103a) (w 0x1df409782cd05be 0x1ca40e780350ad2 0x1dec3bb87730632 0xd3c45c403589e6)) (q (w 0xb7e0c88a86825f 0x138201ac81f0069 0x2374238431993b2 0xf9e0aa83e688af) (w 0xd4279cb350dcd 0x172610f88aa806b 0x1d2a2e7c30b0955 0xff22e8c6ff099e)))) (q (q (q (w 0x6aa345c2f305ee 0x18c0bf81ff042a 0x8a417841ff8432 0x34448e85088d5b) (w 0x1c1614985708d93 0x7de0fb81f114c5 0x19ba1a3c3470075 0x1b82394c5810bae)) (q (w 0x1cc43534777952a 0x5fc2e747319146 0x2bf4062869e8b9f 0x1dc09b478187da) (w 0x3c57447cf8186 0x14ac15685488ff3 0x21161af8354903b 0x17ba420c1871081))) (q (q (w 0xa6434345ef8f3e 0x58414448a98d36 0x28e451e864c9173 0x24160bf8aa091a3) (w 0xa3248ec195150d 0x81c178817f0522 0x2616261854c923f 0x26ae3b980d10e81)) (q (w 0x2766005801115fd 0x2c5a52cc5290a91 0x59445c4a95843e 0x229645287b082cb) (w 0x251245cc2cd0cf9 0x6f2550c2f305ea 0x71256cc5670442 0x12ac37741c58ad2))))) (q (q (q (q (w 0x127e189849e95d3 0x1dc2579c0430ae5 0x187257fc73d0532 0x2c06007800b0022) (w 0x2c3612783c10a3d 0x1e0c38487550fb1 0x43408785728fb3 0x43e0e7895c821b)) (q (w 0x10fa4aec4ef12d9 0x2c5e1e081b5024e 0x2cae08483530885 0x2a42597c1eb0ff1) (w 0x3fc4954b31830e 0x25fc34a492b869e 0x25fc3444b358de2 0x2b54379497f8dca))) (q (q (w 0x36c0548ac295ab 0x2b0e59a87888153 0x44007800b0e15 0x2c063cd8b00966b) (w 0x2cd259bc3130f4d 0xa9c4b34b358f0a 0x276634889d892cf 0x2cee3558a3d11f5)) (q (w 0x22c25a1c07713f5 0x1f1a5a2c1350c1e 0x12b25a4c1b5106e 0x1a325a5c2870806) (w 0x4dc09980690216 0x25fe4bf876296a3 0x285c4f089d30fc9 0x283a4f0c4950646)))) (q (q (q (w 0x283e3f085f30066 0x267a48ec1731239 0x2d5e191896b07be 0x2b225afc3230811) (w 0x1d8a564c00f0016 0xc8c3f54b618216 0x192c55f825696c7 0x14441b68974957f)) (q (w 0x28325b2c323104e 0x100447949199232 0xcc0d048f38062 0x250c5528a868343) (w 0x250e2678942954b 0x2d9e48a87c70d95 0x129245ec1cf1179 0x8120cac195037e))) (q (q (w 0xf8407847ed8fda 0x1a6c036877096d3 0x1e0613b878096d7 0x294251ac45f1469) (w 0x15a459c4a5188b6 0x2cae22e8b2a9673 0x1fd2581c45f1605 0x159453047f58ad2)) (q (w 0x21fe553887e94c3 0x242225fc487097d 0xbfc0f3490988c2 0x53e0a78b3283cf) (w 0x249222fc45f0f9d 0x4fc495446188c2 0x249622c8b108f9f 0x4c2124c15d0491)))))) (q (q (q (q (q (w 0x118c51c413182f2 0x17e622d85f89257 0x2c5a4d9c4631365 0xc04545445988b2) (w 0x22c622d88b09473 0x6f22e4c5670b91 0x2a9c1ba41bd8ace 0x116e22d859686eb)) (q (w 0xbcc3ae89e50ea5 0x1e40168a0285e7 0x165e530878a80f3 0x1bba501c1ef0ff1) (w 0x23fc21b4a8b95be 0x49423848ff88ea 0x4fc4fd4125889a 0x113621589c4827f))) (q (q (w 0xc4c3c349c588e2 0x2c461fd81b515bf 0x2c5e3e6859515dd 0x1d4a599c3951469) (w 0x4043c3468b8d16 0x66455947538da2 0x6e60dc83ac96db 0x167e24d80230b3d)) (q (w 0xb0216fc17305bd 0x236444c4b6f81fa 0x246244cc3ab14b6 0x63a48cc3230746) (w 0x166412985a70006 0x1224537418f82ba 0x9740d3818f090a 0x43c161820903ca)))) (q (q (q (w 0x18e441881cf1006 0x42c2c785931042 0x1e1c2cb878e831f 0x165e40286f08413) (w 0x1ba2402cb3b0dc9 0x253259dcaf915da 0x8841014b718616 0xa3c05885f296e7)) (q (w 0x2dde15286ba96eb 0x2bca5bcc92d0ec5 0x1dba579c1690032 0xf6c1964b7b8626) (w 0x147a196c3cd05fe 0x27521edc15d02be 0xf0417349d580b6 0xfec5bd87a885cf))) (q (q (w 0xcb44654b7b836a 0x1ab615186ac865b 0x235a489c9130611 0xe2417e830506da) (w 0xe644894b7d92ea 0x9ac2af4b7f8606 0x84205cc0b904de 0x253a137c2350322)) (q (w 0x8f4553494f8162 0x157a5c0c17502f2 0x22c43724b8385a2 0x118c3b14b858de2) (w 0x27ba231cafb0dd2 0x1aaa041c1970106 0x11743774197828a 0xf3446d4afb8f0e))))) (q (q (q (q (w 0x37c23183250012 0x11743c24325903e 0x2403c48db8dda 0x175422e870a80f3) (w 0x1e2c22e86f28bab 0x2e26152857a970f 0x1bc25c5c82d08d9 0x2c3a5c6c78908ba)) (q (w 0x5fc5424b8f8842 0x2e4e20f89ce9723 0x2e563c6845d0de9 0x2e5e3f381151715) (w 0xa2c0bf82910fad 0x26041e680b116ea 0x2c620c840d0962 0x202420580dd0ba9))) (q (q (w 0x1f5e231881f064a 0x1f0432f82a51159 0x4543eb830b129a 0x103446d846311b2) (w 0x2c42118ae30832 0x2bec5ca8b8d08f6 0x23e42bd40b1903e 0x158402a805b054a)) (q (w 0x4ec1d283930962 0x118c2368afb08e2 0x2b8c19280dd0baa 0x2e1c058840901b6) (w 0x1ee45c4457b903e 0x1754571857b13d6 0x158420480dd01b6 0xe941c984b1103e)))) (q (q (q (w 0x4ec192846308da 0x2bec5c380b108e2 0xa2c138800e8af7 0x2e42af81911166) (w 0xf7c5078b750baa 0x207c19283c70806 0x1f1c34647d791b6 0x55a111c22315aa)) (q (w 0x754007852d1706 0x264c54282130322 0x37406d85d50446 0x8643eb84070176) (w 0x13941d086490a06 0x2534313862f0f82 0x11ec2bd830b070a 0x2e5440f8561171a))) (q (q (w 0xe941c98afb0962 0xc94231846d022a 0x2c4238813b11b6 0x2e4c46d882d170e) (w 0x2e5a058c81f08c6 0x2e4c05888770842 0x2c640f846311b6 0x244a111c5530a89)) (q (w 0x10842bdc419083e 0x273c5c545d58746 0x207c05883a30baa 0x124428640b191b6) (w 0x2c42314627891e 0x27f40b38a0c8163 0x24620b3c32313be 0x6643ebcb650116)))))))) (q (q (q (q (q (q (q (w 0x11f43f289cd141a 0x59c210841f11a6 0x209c191838f00aa 0x2c424a8325142e) (w 0x118a192c463103e 0x1522404c3250746 0x22ce4b589e11696 0x23642048b5708fa)) (q (w 0x2c424a8a170646 0xc9423183971012 0x173448e40b1903e 0xdb40cf8510864b) (w 0x209c5068b6312d2 0x1b8422e87408b9b 0x202614c845d8162 0xbc47cc0eb01c1))) (q (q (w 0x277c50684090a92 0x118c058832316ae 0x2782017c81f0842 0x8422e6c47d0b9a) (w 0xd2c27181c71372 0x61c185871f0712 0x18dc24d894d02fe 0x199432f85df0f82)) (q (w 0x17545c388ad0962 0x20242e68afb08f6 0x11cc20684190276 0x207c058856108da) (w 0x11742318b9511b6 0x207c4a08877171a 0x1924462871e8163 0x174c3e0817f030e)))) (q (q (q (w 0x15841858385129a 0x2e1c258839308ba 0xa022b0c4630746 0x101405d83b90ca6) (w 0x117412785610812 0x207c1cb88d91012 0x2e3423d846311b6 0x207c4f08afb172a)) (q (w 0x2c41d1887708fa 0xbc5cb445d88c6 0xe5c46c882508ba 0x11f405883a3073a) (w 0xbe46d8463103e 0x20b2058c7810b85 0x207c017845d9726 0x20b2017c8db08c6))) (q (q (w 0x1c1ad4463863a 0x267c19e82228ac3 0x1a1c59c874a8b87 0x130c46345cd8e7a) (w 0x18de21184708ba7 0x1012329c83f0abd 0x1e6c18446658672 0xbe617c89828e3f)) (q (w 0x14422c0c02f0b01 0x50433e47c1953e 0x1ac3464809828e 0x2de4017892d0fa2) (w 0x42c21f481f805e 0x1f1c3078877805e 0x1ba40a086ca915b 0x236e0a2869c918b))))) (q (q (q (q (w 0x239a48cc4cf1321 0x50446d48e7961e 0x24761d88a6491b7 0x260637281470d11) (w 0x1e3a4c1c5670ee1 0xb3444949918ace 0x264e18588629127 0xbaa4dcc29f0ae1)) (q (w 0x73c31e49df8442 0x27f657c82c08c7b 0x19b2507c73105e1 0xbc411466d805e) (w 0x1a7c0a486be9047 0xbc5a24a1791b6 0x10241dc899695c7 0x24ea4cbc02f080e))) (q (q (w 0x25ba57dc3dd07c6 0xbc3394b45828e 0x6f601781bc8ce7 0x2d0e3688b430ddd) (w 0x2d2e35f814b0cfd 0x1bc2314c02f0c51 0x20245a5454f8a9e 0x4ec23a83b51013)) (q (w 0x24ec57d8a689697 0xa44123889695f7 0x225e0cc8a07051e 0x4da099c02f0265) (w 0xbc1fb4137805e 0x4d6017813487ef 0x110209cc02f0271 0xbc21f4441805e)))) (q (q (q (w 0x10f6017843c887f 0xff21fdc02f07f5 0xbc1fc43fd805e 0x110e017844287f3) (w 0xe021bfc02f06fd 0xbc1be4381805e 0xe0e017838286fb 0x1f422bec02f0af9)) (q (w 0xbc2ee47d1805e 0x245601789148bbb 0x1f6a3fbc02f0fed 0xbc2b147db805e) (w 0x19c601786708ac7 0x19d23e6c02f0f99 0xbc4984675805e 0x1936017864c9263))) (q (q (w 0x6aa1b1c02f06c5 0xbc3ef41ab805e 0x258e01789628fbf 0x1f8a397c02f0e5d) (w 0xbc2f247e3805e 0x1e4e01787928bcb 0x172a577c02f15dd 0xbc58345cb805e)) (q (w 0x22fe01788be960f 0x284a29dc02f0a75 0xbc4204a13805e 0x7fe01781fe9083) (w 0x2482335c02f0cd5 0xbc56c4921805e 0x71601781c495b3 0x2b0a2e2c02f0b89)))))) (q (q (q (q (q (w 0xbc3f64ac3805e 0x223e017888e8fdb 0x2c5a4bfc02f12fd 0xbc5884b17805e) (w 0x2d5e0178b669623 0x1f4a5a8c02f16a1 0xbc46847d3805e 0x1a2e017868a91a3)) (q (w 0x2dea394c02f0e51 0xbc3f84b67805e 0x20e601788388fe3 0x266a017c02f1259) (w 0xe8c288893d06da 0x2de63cf882c925b 0x22c56781cf0e6d 0x1aec37a81570cba))) (q (q (w 0x22042f782d10dae 0x1ebc2af82c703e2 0x133c29f892f1332 0x13bc286851112da) (w 0x250446e84330efe 0x1e7c5bc88c308e6 0x13e4461465d8746 0x19742178a31099a)) (q (w 0x6ec2f7465d8746 0x7d42a2854d0a56 0x10bc0f38a31099a 0x1e7c5c541e78f3e) (w 0x2dee06188389103 0x127414b81a91315 0x1f7417482c10586 0x183430485df0afe)))) (q (q (q (w 0x2e0e145874c9317 0x262c5b380bb018a 0x1b5c08088550786 0x17bc12c82d104d6) (w 0x157c18982c703e2 0x8643d4813b069e 0x12bc267853f0a86 0x25b44f4878d0f5e)) (q (w 0x13bc35d850d0a22 0x220420688dd0866 0x79c41689410efe 0x19743b7879d0f3e) (w 0x157c16885ee83cf 0x14a447a883f1416 0x23b421483af08aa 0x84c0d5498b8f3e))) (q (q (w 0x1dfa5c3c06300da 0x6ac5418211120a 0xba4221821f0772 0x17dc2ef88530cc6) (w 0x2e1c1bf85fd0bea 0xd3c2f7810103da 0x157c3c682c704e2 0x20fc257850b0522)) (q (w 0x1ebc2a288f50a92 0x14a44ad814b0f52 0xe4c32e876f105a 0x10a41da8699075e) (w 0x262c36b879f11da 0x182c1fd41e783ce 0x2bf405886e08bef 0x197648d83f88163))))) (q (q (q (q (w 0x23b2435c86b07ed 0xcc5684905891a 0x246e0e787f28067 0xe0a4c5cb0f11d9) (w 0x6aa521c3131486 0x90c28a4ad1842a 0x24f40038a288487 0x20dc1fe4a2994ee)) (q (w 0x1514266882c906f 0x1bbc484874694ef 0x31432e47798ef2 0xae01581a29213) (w 0x68e3a3824f0ef1 0x1de610889f50425 0x1dee1a789250ef5 0x1e2492c06b026d))) (q (q (w 0x9cc15840798052 0xd3c0e7879293eb 0x25761d4895c8f27 0xa4410c82e50355) (w 0xbbc58482ed1713 0xa9c53f85489717 0x2e4e0cc8a86971b 0x11d25cac07d071d)) (q (w 0x95456d4b9786ea 0x9b606e826c95b7 0x1c9a1b3c3670a01 0x1dc1c0472781be) (w 0x218643083809733 0x1a6248bc91709a1 0x3f409a4b9b845a 0x2e7e0dd82de973b)))) (q (q (q (w 0x2e86003800d01c5 0x77a5d1c1a90405 0x284023801f0352 0x4dc09a8207040a) (w 0x77e13083a10b6e 0x256a4fcc4f113f1 0x7d44864ba58a52 0x73c2754ba792da)) (q (w 0x12fe0d984be89d7 0xbba5d4cba31631 0x77e2ef82f103be 0x2f4073809d0265) (w 0x177c2db891e813b 0xa4c16482ea923f 0x7240e6857302d2 0x81c1028181030a))) (q (q (w 0x158a0e6c5df0b6e 0x2eb609c8bab8742 0x2ebe34c81470de9 0x1bd40a0814f0dad) (w 0x1bd25d7cbaf0f3e 0x2ebe5d786bb028a 0x1cda5d8c1cf1261 0x6642564bb3838a)) (q (w 0x2ede1e08628976b 0x110a581cb030355 0x23c37b4bb98782 0x183e30784429777) (w 0x55401b82ab01e5 0x2ec35c874b0d2e 0x4cc09e887112de 0x110c1a787ac806f))))))) (q (q (q (q (q (q (w 0x5541d5847681e7 0x1ae434b882d0e3e 0x1e6c09e896f006e 0x11de23e88c6806f) (w 0x2aea5dec2070355 0x249255dc00f0016 0x55a430c06b10c2 0xaac0ab4bbf855a)) (q (w 0xd5c2a983769783 0x230c313845c9787 0x15a430e445d8746 0x16e41c7838900aa) (w 0x4542028409015e 0x11b42318b15161e 0x117458a8b0f022a 0x28640bb8a8888c7))) (q (q (w 0x11f44598a198562 0x14a42a480eb11ea 0x1f9c5af8307104a 0x1176231845d162a) (w 0x8f2231c0b90515 0x108422e48b393f2 0x2f1e1068a1c978b 0x5dc4fc864b0abd)) (q (w 0x131c5e38bc9847a 0x2d8c27785110a1a 0x244c41683090646 0xe8c20c841f0c4e) (w 0x117622e8bc5162a 0x20b44da88c116f9 0x2c5446183a30c4e 0x2f2e2b387b6978b)))) (q (q (q (w 0x2c5446185571789 0x1c7e2b4871e978b 0x7625e6c5290a89 0x7b43fc4bcf93aa) (w 0x157c2a4827111ea 0x7b42af4bd194f2 0x15a43d94bd389e2 0x289e513897497ab)) (q (w 0x1fe615782ad0ff1 0x6aa5ebc3a30c4d 0x13344ce4bd98422 0x1444486851309de) (w 0x1504514855e97b7 0x2f6c26684c30a0e 0x2a6426684f897bb 0x2f145eb88c3105a))) (q (q (w 0x11b42a985489533 0x15a45804bdf978a 0x11d45df8bc497c3 0x2efe236845317be) (w 0x2efc58082af02ad 0x114c23a8bc50ad2 0x2c065ef8a9908da 0x113c2a2833d12e9)) (q (w 0x2efe416855308da 0x2f142368b0102f2 0x14a45e085489603 0x1c7c1838825178a) (w 0x2a64580839d072e 0x23d450c854897bf 0x93c5ea4a198a52 0x4ec2a482910d92))))) (q (q (q (q (w 0x14a43a58307104a 0x2f961a58bb897c7 0x2f7c3798a3f17c5 0xe741cb871f178a) (w 0x15a422e877d1602 0x20342244bc59532 0x6d41af8415101b 0x164442986070886)) (q (w 0x42c456886d0b1e 0x1ae40618bd50782 0x2f1408c81510de6 0x1d6c3cc86970f16) (w 0xf4422e85690efa 0x1c7c18388250276 0x2a64580839d072e 0x21b61e08bd4882b))) (q (q (w 0x1ec2456c42f1629 0x159c30f4a998ace 0x2c0631584148c3f 0x5b40b5816f0c3d) (w 0x5be2b386bc82d7 0xddc0a880610a21 0x20b4184843709de 0x1af42da86f680c3)) (q (w 0x34030842b0ace 0x23ac1858415081a 0x11cc09d838d00c6 0xe8c5eb8b01105a) (w 0x63a030c45d006a 0x200423085911562 0x2040d588590216 0xd454c806102d6)))) (q (q (q (w 0x125403184730276 0x24f41c6830b105a 0x26441d188eb126e 0x2c0420a840d08ba) (w 0x2574184406197ae 0x2f5c1d18429127a 0x18422e84151602 0x5ae1cb871e80c3)) (q (w 0xc2c03185b50de5 0x1ae409d8389071a 0xc144f485690efa 0x10a4219816b0e3e) (w 0x103422e8061162a 0x157a030cb01082a 0x143429f84cf1166 0x11741cc84ef17b6))) (q (q (w 0x2dfc4cd418f882a 0x117458a87a30746 0xdde2b380611602 0x2aec57280631245) (w 0x1034047815705a2 0x8cc11a80350276 0x11741bb841517b6 0x16d6168815688c3)) (q (w 0x14fc2af8461166a 0x63c2868233046a 0x117421981e717b6 0xdb44f48b0111a6) (w 0x1841bb841511ba 0x1bcc0618b48831f 0x1df43c586b917aa 0x11744f4813b031e)))))) (q (q (q (q (q (w 0x10542198569081a 0x63e2b488cf06ee 0x63c0b5c3a302d5 0xddc58084150852) (w 0xdde2b386d8831f 0x2154230c10b10b1 0xc2c5e580350782 0x264402a83a3071e)) (q (w 0xc0c214835b162a 0xd2c20a840d08ba 0x2f2428848b380c2 0x233e58a850d098e) (w 0xc2c444820d0959 0x2f2c1e0846110aa 0x1444467803508fa 0x23f4469836d06ae))) (q (q (w 0x264421b8bd70746 0x1054206845d162a 0x63c030834b1602 0xb4c0ab48cf9166) (w 0x5842af85b50022 0x128c256853f0996 0x11f421983871436 0x105446e835706da)) (q (w 0x586467818f00c2 0x1e2a1c3c5690da9 0x15a437944cb8ad2 0x21544cdc10b0b6b) (w 0x1fac18584cb0782 0x23744ae8bd502c2 0x1841a58415081a 0xd446788b3031e)))) (q (q (q (w 0x2f820b0c47308ba 0x5ec0ba81790c4e 0x2c040b5416182c2 0x189c38f416b9166) (w 0x5ac0b088d3089e 0x105458080611166 0x5862b486b880c3 0x1df20b5c0ff0995)) (q (w 0x248c5ea418f8ad2 0xc2c3f580630996 0x5840b5818f16f6 0x23744ae83870b6a) (w 0x11b420684210852 0x11cc0aa81530276 0x22c5b1441580c2 0xc0c2778511086e))) (q (q (w 0x2dec0b7443785fa 0x21b4265445d8616 0x23ec2c8860707f2 0x54c1c3816b0276) (w 0x16d40aa81610186 0x1034210818f00c2 0x21561d2806082d7 0x14444da808b071d)) (q (w 0xc140b589e89167 0x215445684290e3e 0x2c3c5df416b962a 0x215458a816b08da) (w 0x2cb4459882c82d7 0x2f5c42a80610aae 0x1c7e42a846d02d6 0x1be45168561125d))))) (q (q (q (q (w 0x2bb441c456192ea 0xc42f9808f0162 0x28b40d08b7f0012 0x26641c7835b0616) (w 0x8ec11c82370116 0x175401a892d125e 0xf9c38f862b081a 0x54c09d816b17ae)) (q (w 0x686030885508e6 0x25d401a846108b9 0x10dc4b488591322 0x11cc09d81a1082a) (w 0x2f5c42a806107ce 0x20b438f840d02d6 0x5ac5eb871f0c56 0x13944b9860880c3))) (q (q (w 0x11ec18989b10952 0xdfc2fd849a82d7 0x84c108806302fe 0x126c551837e8343) (w 0x18ec31f86631036 0x2a6220ac47b157a 0xd3c20a443791ba 0x18446e8982882b)) (q (w 0x10540e381a088bb 0x2f2a0d0c34f08f6 0x23743d5441583ce 0x23744c845fb8ace) (w 0xe4c21b84150342 0x18261d48aa708ba 0x1d3c35e824f1211 0x12b455585670e62)))) (q (q (q (w 0xd41e088430616 0x26441a788d911fa 0x10dc20a85fb0986 0x12bc22e860908fa) (w 0xe4c2068aa70a1e 0xc4c2fd46098752 0xf041a788c71086 0xd44c8841508fa)) (q (w 0x187c0bd88d9086e 0xe4c20680611306 0xf04554463b8752 0x2b9c59a85eb069e) (w 0xd448287030ba6 0x79c21084290dbe 0x142c11982350c76 0xe4c20680610c12))) (q (q (w 0x124446e446588ca 0x11da304c3a908ca 0x124446c850500c2 0x217223bc3a908ca) (w 0x11dc2fd84151362 0x10dc30488d91322 0x119424884e508ba 0xdfa232c3a9081a)) (q (w 0x1a6c5b5821f14e2 0x17ec256817f0ace 0xf04421830b0626 0x11f44c8834f10ba) (w 0x1064214845d086e 0xe4c2068061060e 0x11940d583b50752 0x11945c088ed082a)))))))))) (q (q (q (q (w 0x3143a74465876a 0x110a23bc5670d7a 0xd3c302885308c2 0x10541e0843708ba) (w 0xc1c4c8841910ba 0x4ba304c4290606 0x16dc4278203113a 0x73c22186170c26)) (q (w 0x5fc0cc81ab08c2 0x17ec23b830b095a 0x182425481b513ca 0xd3c20a847d0782) (w 0x117442e84371322 0xc0c20c84290856 0x4be232840d060e 0x73c42c80770fd9))) (q (q (w 0x4ec54c80611306 0x1194288821908e6 0x157c1398a7e886f 0x1a6a22ec1990c82) (w 0x112223bc687037a 0x108c30d81570232 0xf0419880350bce 0x205c221837f077e)) (q (w 0x25145718aa110a6 0x25bc035858f0b26 0x1e8442c813b069e 0x2a6403089830ace) (w 0x4bc460830906ba 0x86411b84770c4e 0x1194239813b0a22 0x6ac119861f08ba)))) (q (q (q (w 0x144428681bf086e 0x231a1dfc4651322 0x10de18488d9068a 0x113c2778461077d) (w 0x189c0978061086e 0x21721dfc99108ca 0xbf420f85fb02d6 0x11f44c883bf1226)) (q (w 0x119420686271532 0x1844c18415025e 0x5d40bc861e825f 0x237409743bf82f6) (w 0x1d1c14b82e8886f 0x1ffc5b3445d8d6a 0x18442ef860708ba 0x9ac3a984430c2e))) (q (q (w 0x1e94439834f05a2 0x1843b485eb0f0e 0x22dc3a4445d858e 0x4040bf857f0c82) (w 0x12a4369886b0c1a 0xc4c163816b0782 0x2ec145874088c3 0x182c17483fb052e)) (q (w 0x1264317862d0bbe 0x11843c486af08f6 0x9ac16882c70626 0x126c4348b6685d3) (w 0x1904145817f0176 0x26b84d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1582191371073917348503010435743750),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(19,569517707961641409315949715604),(21,1035927981128999055),(23,576510782230224918),(25,109413756493959),(26,1753174),(27,26127118536774072425607267284363070184481033003034),(30,109412682498185),(31,14362787926),(48,1695873),(60,14429577351),(65,932345739924816007),(71,136905372303390),(75,594274089419844137426158207116),(77,126454038577185),(78,708186330525489717430808944659),(83,13651108582381641228307),(84,534855084556336815274632355976),(88,117659959230487),(92,129757137494162),(99,125358822719648),(121,104580938338273995744993306),(123,8117414157133615824923),(134,14942272563556993163270),(135,11585037213480861949983),(137,1278107),(138,125358554357967),(146,959370085461631116),(151,136355616858241),(152,9187564032779745624237),(153,1288047087694594070),(154,1288047087694594062),(155,1288047087694561294),(156,1288046537603203086),(158,10551947485558790660121),(159,10551947454772330766350),(167,125354862911633),(176,131951596937240),(177,94018043199622),(178,828762946549137542),(179,8523368657784717525126),(180,14905419600110310195234),(181,4888575732296960671438803516973135),(182,95117554827398),(183,136349643448344),(190,194620672491619),(196,2089335797133173826439968242941962),(197,10846928735012546469894),(198,10847144907794660253702),(199,131955757686870),(202,1040455771018895529),(203,927825091356794911),(205,1040455770549117063),(206,1040455772629557383),(207,100067437764751),(208,3570137404017009263294285739589711),(209,569517102317757121980719693838),(213,1425454),(218,12618090910408166268950),(220,1049435481946030249),(222,66524144861216),(226,62126433886240),(230,71947061667895796197190565478015320078),(233,10994736874783114616842),(235,11678351531),(236,11544125578),(239,71947061667895795938931637699494535182),(243,16712081522),(251,1121528813870096557),(255,3288653839),(260,111230326070596805665177648),(273,136904768725208),(279,2271877479334687806636249575604240),(288,131953275027600),(289,596758434119136656263451410584),(292,247607957162471252242194317318),(294,1396146123604934675),(297,282280554095039643588122443794),(299,136355885252788),(309,2564866121908108331496972935914968002171961431),(310,972895731307700371),(311,1085468127255675049),(350,916185041101089603360561643547),(365,1085492868750647441),(367,101167352111273),(368,1414189110893363247),(370,1040432681274704047),(371,111829881547431942942285874),(372,180356611662490973780990040016708912243142390997975072),(377,1540348726412509251),(380,32040297801453765893636102),(381,14794739153262386675778),(396,109415461452963107158966287),(397,12027736546106405347334),(402,127008761110697),(404,1040450275608019079),(406,8486470661086043586694),(419,1049431081818857606),(426,262466865186225991416331452422),(432,492747478663925329136374149912835142254626),(433,1504253408134668358),(435,111225898279986644271079472),(439,125359158403281),(442,1085489020795486384),(443,136349911883804),(446,1504246261309063238),(447,1504246261309063182),(448,1504246261309030414),(449,1504245711217672206),(451,131951865372700),(461,1026937277300465809),(464,3547423),(470,96768768704678),(473,134156258082877),(477,2028466291749516073564784185065478),(479,16644874369),(482,12470404365078758055954),(493,203417369329699),(498,1103507267595632840),(499,125359090770065),(507,1540279456911474758),(508,1540279456911474710),(509,1540279456911376406),(510,1540278906820018198),(522,16174293106),(526,118211795427475),(530,136903627759817),(538,1121521666105114777),(539,1085492869086150785),(542,1558296054712647754),(543,1558296054712647706),(544,1558296054712582170),(545,1558295504352788506),(547,38689869442725882091987023),(550,8892357585203887341721),(552,1121521665500774557),(554,125359158263965),(555,1121521666306441376),(556,7018560508610361091499881717309471),(557,4722776353868592963601),(558,2564842981876146784253676217410776141775896608),(559,86441406191725022686732313),(561,8707854095876281778322),(562,132505715482753),(571,9150404794860177719312),(574,227),(575,1884387),(576,15906513073),(591,13208332681419566997542),(603,2454431560583041301546289728946210),(605,1010195646232350740450671951938),(607,297137347494716231541116469282),(608,891425031574052344718489354278),(613,16107184218),(616,1080992019110232232),(617,1117020816129196200),(618,1117024664621220008),(629,13429720619804533293099),(630,123324084731801904668377138),(633,14362001441),(634,131957301805228),(636,1121526614914212056),(644,10551929453568162258970),(659,1675405039931916340),(663,16443138194),(669,4722884455657577725994),(677,1121523865061097589),(679,5302214686),(685,1121528814205960413),(688,75264118800224598531629260),(689,3539072),(693,14351864145614343323654),(694,8486466158039661658246),(695,14499438098204019736582),(696,14315123789751604543522),(697,14942159955973048975366),(698,15089733908562725388294),(699,15089887040847405711394),(700,3449143),(701,74962293182703810020827344),(702,91583731254692983563534350),(703,3547451),(704,3383424),(705,824254949143756935),(707,3186971),(708,1121528813669023904),(709,3547421),(710,3383583),(714,3514655),(715,1360182748198977550),(716,14499591230488700059682),(717,2150183021712667094620374800023562),(718,14794739135668052885538),(719,487301631484064890391735115939970007236679),(720,503637843795665278203456558679590902759458),(721,824241204979908742),(722,3186983),(725,75264524642109965081100456),(727,3383599),(728,75264487744095128357609640),(729,7674777888649368436870),(730,16107184158),(731,3547439),(732,972895730972352647),(733,1396182408629731366),(734,3383607),(735,132505916383377),(736,16711393433),(737,9187473962986691526857),(738,576523978249003034),(739,3547447),(740,11806461172968749006865),(741,70372771119130),(742,111230030769542853118722102),(743,127558851551271),(744,75264229273503114548084790),(745,75264524642109967430238414),(746,8892366596801189044431),(748,72846488431799447536992288),(749,2213861520664204460058),(750,38687692479194765440761870),(751,3547457),(752,3187015),(753,2028448957264014187361744988487686),(754,10551785325185745502233),(755,14647165200672710262850),(756,14942313105852063088706),(757,1035926881885814886),(758,15052993570294320398402),(759,98967590600818),(760,15089945614031377539106),(761,100616455241874),(763,1932092624492609558),(764,4722776353871411855374),(767,3187027),(769,1121521666105155791),(771,3449175),(773,3514711),(775,1292583126337929242),(778,3514715),(782,1080944184179867760),(784,80273610948714),(785,222108463186019),(787,16175112400),(788,576511335945879578),(789,14564319433),(792,1639371844329496620),(793,19940752691209069401735408180477222959),(795,120960708771993),(796,3416427),(798,32342381650910976496230447),(800,103916131229862),(801,932341339932188702),(803,64685206127272410331078795),(805,136355885293748),(806,576478346570055702),(807,3416435),(808,3449203),(809,75264635367607107359219900),(812,13761568335255637671942),(814,26599578134316626766872598),(816,3449209),(817,3449191),(818,972895731106586825),(819,4722762847470307696671),(820,117572279005925255671791622),(821,70372771053594),(822,70372771102752),(823,11806492698715896414225),(824,3408000),(825,3440768),(826,3473536),(827,114363101438023),(828,122408203798455938494070850),(833,114363102478407),(834,72846340947973834312122568),(837,188030850195478),(849,684627416971264024),(850,9187582063123053093072),(854,11806492734449621663761),(865,1117024664621359281),(868,26296202859679909463449626),(878,316940156329556390618482655263),(892,1121521666105204940),(893,810743601982406702),(895,819754099772031030),(897,927840490828922958),(898,117269494108169190139822114),(899,963869287847886934),(901,80273610948698),(903,7822338331537795268742),(905,116009685147786),(907,100949254004974105169363023),(909,132506722214096),(913,1441222253261094941),(914,1121523315976560841),(915,972895730905047175),(916,576491541783379985),(917,118210788794518),(918,1044962122311327951),(919,70371965665309),(920,136351656902713),(921,96768767647759),(922,14315123789751940145186),(924,1026939476256555165),(927,8892357578604066054289),(937,126454307012635),(955,927841582420713487),(956,8597218666330316988586),(957,827013467372878199909706719246),(960,83568722632727),(969,32342123342444149682331662),(988,95667176218673),(989,111834825837855774541103186),(990,113812943519882),(991,1121523315976626377),(992,1085481871218172070),(993,2629919),(994,126454307012669),(995,1288079523354763286),(996,13872496542763753201752),(997,126450682552347),(998,3506304),(999,34156102417216046910119953),(1000,576478346570022926),(1001,576527279736946744),(1002,3088695),(1003,4888632711090444262899068058214543),(1004,27203930336646697224339496),(1005,576527280542253112),(1006,3481959),(1007,4722884455657577693222),(1008,1035943925054292115),(1009,544999334170386520),(1010,74962256293719262832951494),(1011,1121528264047395029),(1012,8523422700980246069390),(1013,8412692695292820635790),(1015,8892375604000107913361),(1016,4722911480553876881456),(1017,11142297321521979711530),(1018,1441214006924009504),(1019,576491542320398358),(1020,9187505471138766872729),(1021,131951865233469),(1022,11806618839090767265824),(1024,1288079523354763278),(1025,1360145914559586318),(1026,86445796863649464919375904),(1027,113812742217870),(1028,10470162465),(1029,2629947),(1030,30226576963107594317611036),(1031,1044962122311065775),(1032,136904768422041),(1033,132505648357536),(1034,75264635367611505405755596),(1035,3481935),(1036,132505648308384),(1037,3514703),(1038,136903694655641),(1039,7600707147085568532502),(1040,3416379),(1041,70372771168288),(1042,125358822776992),(1043,1040449725382910154),(1044,125358218412185),(1045,1040450275608289415),(1046,15302631624),(1047,87971198615630),(1048,3481903),(1049,10551947481161817915423),(1050,2810167),(1051,1292580927314640918),(1053,2547999),(1054,1292563332980850710),(1055,9187577559523492823249),(1056,4722830383871055749134),(1058,262471398731836522570574807046),(1059,1040432131183337622),(1060,1121530462063755417),(1061,819743103379947574),(1062,14315123807345938333762),(1063,3481963),(1064,132506453778641),(1065,3416411),(1067,1085492869287575764),(1068,16644055070),(1069,136905372663992),(1070,136353804197974),(1071,130873009199294453656182826),(1072,24181431293125797785813009),(1073,24181431293125797785845777),(1074,1121521665433641105),(1075,132505111470256),(1078,1080934835176530003),(1079,1040432130981970062),(1080,86441553801710807428620317),(1081,126450683011155),(1082,10469916733),(1083,1558296054712647711),(1084,13208413754460270542886),(1085,63228831621150),(1086,6913024030),(1087,9150670557827942449320),(1088,118761216082034),(1089,16711983288),(1090,132505715417264),(1091,3481969),(1092,113812742193290),(1093,136351858475181),(1094,1035927975893524519),(1095,4722911480553876947000),(1096,113812742193233),(1097,1855553418979180573),(1098,13872496542763753201720),(1099,571983612963129092403357810714),(1100,8412683686441143943313),(1101,2028404384168011861222355525255174),(1103,1360145914492403726),(1104,1080982672120594589),(1105,136349642858551),(1106,136351119769643),(1107,1085492868750647503),(1108,1116992772810154000),(1109,11806492734450561318944),(1111,132506722099376),(1112,12765628834750780792858),(1114,576949579437753854169768378502),(1115,1414193508939915290),(1116,85771571142672),(1117,963853886832238615),(1118,13355960682153647882287),(1119,576519580202450991),(1121,132505916866767),(1122,10469720097),(1124,131951059410991),(1125,8486470663288824971398),(1126,1062970470956474549),(1128,62265435670790992851886102),(1129,1026942225639629000),(1130,1080963428250878096),(1131,74962293209726508034818248),(1132,125358889951436),(1133,85772107784223),(1134,136904500256972),(1135,100616455241779),(1136,136351858401432),(1137,1026942225236975816),(1138,136903694680169),(1139,9187577558973267247304),(1140,1914089222441615402),(1141,132505044336838),(1142,132506453704913),(1143,14497194144),(1144,14765596832),(1145,119310837670039),(1146,136905573990569),(1147,1441222253059768345),(1148,6826115050925536198790),(1149,10551929440923711389721),(1150,125358889861273),(1151,9150548945242827260056),(1152,4722848418613416312911),(1153,2028466290842674116885172300431366),(1155,136903627784342),(1157,69823878608786598065922194),(1158,1121528813870252208),(1159,931027632500442595834974175257),(1160,104576031414278396255133725),(1162,1288047087694618646),(1163,8855486620552029077654),(1164,1121528812863414441),(1165,11142315362309238030383),(1166,118760745934993),(1167,1072111387911986396603986739214),(1168,4722722284834474082321),(1170,10551893412126692392977),(1171,1085494518957400233),(1172,1035925232752582790),(1173,4722722293080878473238),(1175,8486479672687237652682),(1176,70372099964954),(1177,118761685926023),(1178,114363102478471),(1179,132505044336775),(1180,1950088878576943126),(1181,8486475169637500305608),(1182,8486466158589753508040),(1183,75264635363109006095343816),(1184,136903963369680),(1185,616566985941969825737838313646),(1186,23879015370781403396653070),(1187,15906570445),(1188,9187577559523492856024),(1189,136904768413877),(1190,13208413754460270772294),(1191,116010826260627),(1192,1121523315976634537),(1193,2028404384168196360188290884845583),(1194,1121523315976364201),(1195,8560329705974331457736),(1196,14564352146),(1197,1121530463808970968),(1198,136905372786893),(1199,75264635363083714307678375),(1200,1558296054712582175),(1201,576524531696156754),(1202,11437373169657520209951),(1203,136903694672053),(1205,1040450275608510671),(1206,1121528814205984976),(1207,10551893412126692425745),(1208,11806425144171730042905),(1210,114363102494918),(1211,127558852821031),(1212,16617114724944771795730637837180223498),(1213,1441249196128043040),(1214,118761684885575),(1215,10552465430855173922848),(1216,113259361976353),(1217,136353267327054),(1218,1121528813870317752),(1219,13758603409),(1220,2312442300053332916468614301057042),(1221,1121528812863652049),(1222,14905419600110645796898),(1223,10551929453568162258958),(1224,16644055130),(1225,60147011360681559798792209),(1226,136903627743435),(1227,534855082268526168386226962446),(1228,69521130771167260804972683),(1229,131950053122075),(1230,8486466158589753524424),(1231,118761685942470),(1232,1878064270559076378),(1233,1085494518957547718),(1234,101167351095319),(1235,2028466291749552967052931537059858),(1236,1085463729074946190),(1237,963870381855465495),(1238,14765719633),(1239,9187564044322335940742),(1241,4722722284834474115089),(1242,132506990485703),(1243,132506990485680),(1244,117270269065076169429549090),(1245,1121531012692148424),(1246,118207567044679),(1247,1630361895557636173),(1248,127008761258150),(1249,1855553418979311648),(1250,1085492869287116953),(1251,136128068501605072126751667825461470355474),(1252,7933036814229268979851),(1253,16616688715104353167133541411229655046),(1254,1085492869287567520),(1255,118761685901513),(1256,14430118089),(1257,127008090284233),(1258,114363102224523),(1259,1666466566462398514),(1260,810742502202146832),(1261,972895731106373779),(1262,10551947485560401297439),(1263,11806492730052850417711),(1264,9150666051479267893455),(1265,1121523315305160857),(1266,12618090910408166268998),(1267,9187582055974885064864),(1268,136904500183200),(1269,932356186829086859),(1270,8486322025257252274310),(1271,96218408665226),(1272,1044962122311000233),(1273,120960171901073),(1274,1103483625746530456),(1275,1040428282691272873),(1276,132505111339181),(1277,10551947455322220896270),(1278,1414216051008700466),(1279,9150670557827942441133),(1280,70428415436174596618125454),(1281,1067478468093370536),(1282,98416425255046),(1283,1040432681274695830),(1284,788210208669253766),(1285,1099008064873668765),(1286,1040455773166624934),(1287,96723215973969597569564704),(1288,1878064824006098994),(1289,576487143736950822),(1290,1396179110161997862),(1291,10470228001),(1292,9187559531379477102744),(1294,15503769766),(1295,1121528813870399654),(1296,1026939476189118621),(1297,8412692693093528961184),(1298,136904500175008),(1299,8523422704278848528588),(1300,8486497687085747134664),(1301,1049465171377447046),(1302,1035947225669755014),(1303,13651113095330943262770),(1304,1121528814205796553),(1305,113259361722383),(1306,12322888959833724805134),(1307,111225898279992691517685777),(1308,132504641339545),(1309,12617969311018801094687),(1310,113260167282715),(1311,1080949679992332315),(1312,131951865233435),(1313,31435871780660140250316814),(1314,8412526042313250930856),(1315,98967590600734),(1316,8523413693231168536710),(1317,12416573609),(1318,1117025214175502509),(1319,1085495068847669424),(1320,12322906976431257542726),(1321,64986515114354246910296094),(1322,8486321992267675230262),(1323,7969961829223346929810),(1324,136903694917816),(1325,125358554357905),(1326,96768768532615),(1327,1085466478122491934),(1328,13577348635934797389872),(1329,1121528814205984944),(1330,118761215697041),(1331,136904768684213),(1332,69521204589671502350762184),(1333,1117024664621359272),(1334,131957033476281),(1335,1630362445917470767),(1337,9187528014429429596364),(1338,113813010899089),(1339,9187577559522888884440),(1340,131957301805227),(1341,1117024664621293736),(1342,1080981022584717456),(1344,136903225057464),(1345,8597218685024632193230),(1346,96768768655499),(1347,101167352152230),(1348,1099010264769462444),(1349,1035941169831927838),(1350,132505177284623),(1351,74962256293718159898493070),(1352,13208386729564038815782),(1353,1026938926500774048),(1354,3948013085180605751313),(1355,614088687900872197106937569428),(1356,16644055146),(1357,153825742750172195952898288667683769876514),(1358,128106460790951),(1359,130303940485286),(1362,8486331036855224877224),(1363,16175112368),(1365,614091105974070521880817033383),(1366,69521130766659259036942470),(1367,4219253764885110406635521900691482),(1369,9150666051479267508390),(1370,14462490573459618586630),(1371,6789226069126523469958),(1372,1117019159076413545),(1373,8412526041763293757582),(1374,13355924648408021327914),(1375,1117027412192166038),(1376,7600851288121161212048),(1377,1288108665379086368),(1378,13651113095330339184727),(1379,124806650757288),(1380,1026919682631073959),(1381,927820695726858321),(1382,113643749955257346237980728),(1383,1085463728873414798),(1384,96768164479022),(1385,968374535332282392),(1386,1080943078694838302),(1387,2028374673607142817089751238328326),(1388,544997681010171936),(1389,968375087236817043),(1390,1040432681274720431),(1391,1035877398157582407),(1392,1396179110161997846),(1393,264946977058585738679398121486),(1395,98967590600810),(1396,1044943976342011934),(1397,828762948898177171),(1398,10469236763),(1399,1288115257482665998),(1400,1035891143395270746),(1401,16616688715104353277841031299877453839),(1402,100059182391339),(1403,792729753228730503),(1404,10469728283),(1405,8486497688185728516296),(1406,963870386016215063),(1407,1117005969499996217),(1409,100951725868677782689103903),(1410,3367548648892260790728930442054176270729756678),(1411,1288059732078338073),(1412,11806492730052850343968),(1413,11806492700915456532505),(1414,13651108582384393183287),(1415,16711983320),(1416,103371643597287042329468950),(1417,11142869348493644128270),(1418,16644964481),(1419,702631912761712654),(1420,411078048925814595148352666896638757109794),(1421,10847144907794660253719),(1422,896302744545095595916033155121),(1423,1914089222441812010),(1424,932341891634380939),(1425,8523413693231168536719),(1426,14351864145615215878150),(1427,136905573728409),(1428,132506990280849),(1429,12765628834200420605963),(1430,118761148645521),(1431,1026919682966642856),(1432,108203104088588605979025455),(1433,100949475365900790123339790),(1434,98967590600794),(1435,8855473044873370263623),(1436,1657386792259280913),(1437,1277979),(1438,1026939476524662929),(1439,117570471175457090184601610),(1440,1026940026079535257),(1441,708171221461708926612297605152),(1442,1288072926217846801),(1443,1026941675816779983),(1444,34759975017706602023346198),(1445,132505647939617),(1446,112443752355270242096021554),(1447,10884029392041627942946),(1448,10552186154348875866134),(1449,2028404384168011861222356397809670),(1450,9187505490932324892829),(1451,1288115257482666006),(1452,9187582063122516156623),(1453,122406174417886809864421391),(1454,1360113478899441702),(1455,1040450275608486038),(1456,113254932406299),(1457,69823878775441777262977166),(1458,8892371093253386789040),(1459,103371644007116257754800150),(1460,65289853522526062416937096),(1462,74962256293718160435437736),(1463,1414163271698866205),(1464,13208765039629923311714),(1465,1360149213027319846),(1466,116010759012502),(1467,83571004817465),(1468,14832697458),(1470,9150670554527931424966),(1471,74962293182703809349656776),(1473,828760198038306870),(1474,12766074691113890070554),(1475,792726998207307791),(1476,1040432123062132782),(1477,96722588789161495926112288),(1478,1121515066753458342),(1479,16711983319),(1480,96768768434215),(1481,1040432681274736815),(1482,936862535235281035),(1483,1085489020191244448),(1484,12322785372643577421855),(1485,79172488536113),(1486,1288047087694618638),(1487,100617193644201),(1488,117657945956491),(1489,11142090152090762821673),(1490,1121528813870317781),(1491,1121528813870252205),(1492,411078048925822023393198867443441444667426),(1493,2351232),(1494,576477796478664718),(1495,933921),(1496,576519579531337754),(1497,783689014909042720),(1498,1040455772025577647),(1499,4722884447410435317786),(1500,12765664862997775466522),(1501,132502694854686),(1502,1360182748199043086),(1504,9187311815254539993232),(1505,74055414251461363564118155),(1507,1040440377453437071),(1510,136904768684245),(1511,114363102232747),(1512,616567892894579966335822430379),(1513,1099010814994915499),(1514,16107184242),(1515,16175112399),(1516,96768433111086),(1517,9187564033879257505968),(1518,616566985941897781339550613689),(1522,12766061192959392145434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387277,get4 s2387277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31414b824f0cb9 0xf0423d826b0e7a 0xba43b1876b0d56 0x5ac59a426b80c2) (w 0x1174135870315ce 0x14fc2a1855f13f2 0x4ec10c84af037e 0x13bc4f485110a1a)) (q (w 0x11f421b85d3089e 0x10842198627006a 0x10340308415025e 0x110c4cd812f88ca) (w 0x10341fc860510a6 0x63c1a78bd50782 0x5ae0978b150842 0x63c0b580c30b69))) (q (q (w 0x2c5421981610842 0x51422f416b825e 0x4bc0b584ca84d7 0x1842b4876c82d7) (w 0x5ac2b487ac85d3 0x11c2097c12f05d2 0xdfa0b5c45302a6 0x181c40b83f90776)) (q (w 0x16442c98315061a 0x1056035813710c2 0x41430d8449087d 0xdfc1a689030bce) (w 0x15121a6c853102e 0xeec07944378aa2 0x267c0c78315061a 0xc2c429881706fe)))) (q (q (q (w 0x27ec431858f0b26 0x29f41c38a3f00d6 0xf9c0a885b50d2e 0x1e6c3cc871900c2) (w 0x4ec23683930ad2 0xeee265812f08e2 0x164c1f784110699 0x46449284150b1e)) (q (w 0x16d40ab80c300d6 0xe4c3cc875b0e32 0x4bc238813b08da 0xc541dd81610996) (w 0xc362b48697061a 0x4f42c7885301e5 0x16d41c38a3f10da 0x4bc2b4830d02d6))) (q (q (w 0x3ce1dd81610996 0x21b406188370279 0x4bc0b585b5070e 0x16d40618860827b) (w 0x15a4079813d0d2e 0x11c409d846d0726 0xeec0b084cb025e 0x16d4085886281e7)) (q (w 0x132c238813b0726 0x4bc23685690d2e 0x20ac02e861c827b 0x28641ac8bd104da) (w 0x296c29487e70226 0x5ac048808d0756 0x11b43cd8b1500c2 0x267a02ec12f08e2))))) (q (q (q (q (w 0x17453e813d0616 0x1841dd80f30efa 0x176097846d0ad2 0x1eb2046c541150d) (w 0xdc2c788531222 0x63c2da8a3f0282 0x112c2228b15025e 0x114c1c384cb0ad2)) (q (w 0x20b422585c300ba 0x2c542b4879b00ba 0x15741214037825e 0x246541854480bb) (w 0x206406340f392b6 0x215c2a0805c818f 0x4bc587885b11da 0xf2202ec5290a56))) (q (q (w 0x4f6294811394d2 0x23b20b0c8ed0a19 0x1a320c7c96d0926 0x206c38b8a35170e) (w 0x11ec18984990c5a 0xdfc1a78a988487 0x27ec186c593102e 0x1ac063813b1322)) (q (w 0x11b41c983bf10b2 0x54436c8037025e 0x31c0aa85670d36 0xc560978037077e) (w 0x264407f8ae31531 0x1b640358315088a 0x5440aa85670d36 0xefc063813b10b2)))) (q (q (q (w 0x1b6218ac12f006e 0x1dc571856701fe 0x2a6419e87ef0356 0x20b44c88157133e) (w 0x2164222844b08a6 0xdc1df80c70276 0x200218ac315025e 0xe4c09d8859061a)) (q (w 0x4bc23683bf018e 0x1a6a1a6c037062a 0xd344c843598ace 0x11b41da835900d6) (w 0x4bc01b8859062a 0x5bc0a88376862b 0x4ec09b89fb0186 0xe4c4c8830d02df))) (q (q (w 0xdc1df80c710b2 0xc3618a885d025e 0x214c54c891106ed 0x114c4c8816f0b1e) (w 0x2164186846d088a 0x4bc01b83bf018e 0x14420b7c31510ba 0xed411b846d0aae)) (q (w 0x1dc03581ab06b2 0xdc097885902de 0x2f345e98a0082df 0xc240b88529174a) (w 0xea429886ed1776 0x1ac34a430d875e 0xed454681ab061a 0x58218ac06308da)))))) (q (q (q (q (q (w 0x20b426685450aba 0x6820b0c44b161e 0x151434984af0a16 0x1a344768529174a) (w 0x6ac186806b0d22 0xc541c983b5151a 0x4bc0f3816108da 0x586031816f006e)) (q (w 0x28c20d0c4f90a29 0x11f44a8430d89f2 0xd362948856862b 0x23d42a682af00b9) (w 0xdc0b78919099e 0x114c5a5405d825e 0x4ec01b812f08e2 0x11ec1e0863c855f))) (q (q (w 0xa444cb81a3006a 0x6ac2a680eb0556 0x114c11c823302ae 0x215c0d08ba7088a) (w 0xbfc26683af1032 0x79c1578161025e 0xd3c01b817902de 0x6ac45e8b428343)) (q (w 0x15240ab82ab0ef2 0x7dc0f881ed0a8a 0x79c157855505a6 0xdc1da847102de) (w 0x17d431c85fd0742 0x4bc236839306fe 0x157a0d1c161069e 0x5bc09781a3069a)))) (q (q (q (w 0x20b401b84f102f2 0x5ba0d0c1790342 0xdc0bc84f10ab6 0x163c4d087488347) (w 0x2c9c07f89fb0556 0x55c37886d3058e 0x14a41da8a0b0abe 0x68c42b846d05fe)) (q (w 0x5e427881a1018e 0x79c1578161025e 0x216a07fc03702de 0x157c57381a184e2) (w 0x2b9a0d1c8570a52 0x68a1a6c50514ce 0x68e236834d161e 0x262c3cb8a310611))) (q (q (w 0xd360d1844f0896 0xd34248855d1029 0x68e0d1844b089e 0x215c222810b15c5) (w 0x112c4a4434d8922 0x4bc01b816f0a52 0x3fc04781a3069a 0x5bc0b0805d055e)) (q (w 0x1eea1a6c12f006e 0xe0c25785f50c9e 0xd3c23d83131486 0x183c40043598782) (w 0x2e940c743778216 0x3cc01a418f92b6 0x14ac1bb83b90782 0x68c1a7818f0bd6))))) (q (q (q (q (w 0x3fc047806103ce 0xd340b0805d055e 0xd36097803702de 0xddc01a897d1289) (w 0xd341ac834f0216 0xabc07f808f0346 0x58401b81e700ba 0xdfa07fc12f02de)) (q (w 0x111440b846d0726 0xd3c09a8ae30b26 0x11b40d0865282c3 0x14ac53b81a18a56) (w 0xdc07f878502de 0x11a451841a3825e 0x13c43c280c7105a 0x5bc02e81a3166a))) (q (q (w 0xd3607f812f006e 0x1dcc57689930811 0x1e241218b2701d6 0x2f4c257850b02ae) (w 0x14a45e6868d1416 0x215c1c983b5075e 0x63c3c3834d08da 0x31c0d18b3509e2)) (q (w 0x79c07f87850dd2 0xdc0b7805d055e 0x18cc0d54037825e 0x1d443b2873d0ef2) (w 0x2f4c1488bc10ed2 0x142c381885b1416 0x15a42b38bcd099e 0xed41d781a1018e)))) (q (q (q (w 0x2e94294876b08da 0x79c097876710ae 0xdc17480611306 0x11b442b8529107e) (w 0xba403087671306 0xc3202ec12f006e 0x17441684cd08d2 0x260c3b3812f018e)) (q (w 0xde01b82e900c2 0xc5438184f1031d 0x1c3a02ec95b0a56 0x3c00584ef0e4a) (w 0x2e9c4b68ac70022 0x124c295805d114e 0x1764ad8ba5062a 0x1432030c5811385))) (q (q (w 0x19dc26e40ff886e 0x19c433186390932 0x17ac2f7847b0ce6 0xdc27284f115ce) (w 0x4be07f84cf095e 0xbc40b7c13b1049 0x61c2e881650522 0x19cc2eb86630936)) (q (w 0x12bc01b86fb0b02 0x11ec005800f0022 0x51c04741a18bde 0x126c28d827905e2) (w 0x19cc2eb86630ca2 0x14840b285d10b02 0x11ec25780370a92 0x4400586210bde))))))) (q (q (q (q (q (q (w 0x13dc31384cf001e 0xa440b780608347 0x68411b80130346 0x3c00585eb0c42) (w 0x189c27b80370022 0x144410c80ff099e 0x20b42af400b825e 0xc22007c4cd0a82)) (q (w 0x15220b7c5291786 0x14440f9816f001e 0x4bc00589f902da 0x3e31380ff099a) (w 0x2a1c3f089db17b9 0x1820b7c5111252 0x101c05580ef0276 0xa441588bdd01ae))) (q (q (w 0xdc2888219099e 0x1334267803b10b6 0x8e4119800f02de 0x144400589f901fe) (w 0x28a4461400b825e 0x2c2dc80ff099a 0x3e2ab88c28017 0x285c055c03700c1)) (q (w 0x14442af821908aa 0x9c4148881d001e 0x1334005852b0a92 0x1f42005c62701fe) (w 0xf041fe400f806e 0x3be148806081af 0x2a07fc063001d 0xdc411400b80ba)))) (q (q (q (w 0x5be01b8580825f 0x2d62005c3a30015 0xdc17641a18926 0x79e00388888347) (w 0x1b1c0a485811125 0xa441558a0b0d56 0x13c42a28549099a 0x7ce48c89670e06)) (q (w 0x7cc294855310ad 0x7ce0058767006e 0x14841dc80f30ec1 0x194428d851f161a) (w 0x1dbc127847b0ce6 0x1cf43b4876b0ec6 0xdc02e800b03e6 0x140c2c0864880bb))) (q (q (w 0x255c19c84a281e7 0x105c06183f88473 0xabe01b89308487 0x214c174c0370ce1) (w 0xd3632782e8861b 0x1fda1acc0370f99 0xea61278387806e 0x121ddc14511f5)) (q (w 0x4240828317045a 0xff409b87f505e2 0x1606181450776 0x258a18bc60b07f9) (w 0x182c1ac43bf806e 0x10460a086c68793 0xdfa20ac22100c1 0x284433844378ef6))))) (q (q (q (q (w 0x117603b8138887f 0x110c09c837b07f9 0x2ec50381aa86f7 0x118601b866c87fb) (w 0x1442232c8170ce9 0x23a433a4469874e 0x28e422a89c48953 0x4cc2ca83588997)) (q (w 0x13e62eb87f4899f 0x15322a9c4c70a25 0x19d22aac54513ea 0x7fc141455b909e) (w 0x84c01582108abb 0x163e01b88408057 0x20b42c8c4311239 0x15a420a459387ce))) (q (q (w 0x170e2578b388b6b 0x8542898385094d 0x112c2628a4e894f 0x54426544c5905a) (w 0x9e613c84c08997 0x4d2254c34f0951 0xdc2b145d19756 0x179e1a784428ba7)) (q (w 0x1cf43a485f58782 0x17d437a45fb8e82 0x17d637286e90de2 0x1ff22fec36b0711) (w 0x72c44d4605806e 0x4d416180430032 0x20843e685950c9a 0x197c48742c38ce2)))) (q (q (q (w 0xb3433546098bae 0xb34230460d8202 0x11ca309c14b0c23 0x17dc3e6437586ea) (w 0xdc33946178626 0x794132889a8c37 0x27407381af002e 0x5e09b80e905e2)) (q (w 0xbb411282291371 0xcec469409d85de 0x2bea073c38d071e 0xe2074c9410842) (w 0x6dc044802501da 0x15341a484ab071e 0x10bc264831f08ea 0xe60a08722804b))) (q (q (w 0x22636a81410de5 0x187200bc01705d9 0x146a076c0dd01be 0x51c3e841af869a) (w 0x156c27141e5806e 0xfec4d586e8844b 0x10c4511426593ca 0x2584365433b874a)) (q (w 0x231430243498d7e 0xcee19d8b2c869b 0x263a255c1410db1 0x138e3a686f5175e) (w 0x158a2adc10b0f15 0xdc11246059272 0x187e01b88be8c3b 0x18860b884f110fd)))))) (q (q (q (q (q (w 0x2b82316c24f1261 0x105c06283fb106a 0x18ce01b8a128c5f 0x4d231dcbab1001) (w 0xa4c14a82cb16a6 0x18433683a1019a 0x18f601b85630fa2 0x1aec3db84351309)) (q (w 0x1e7c14882970532 0xb0416485708c7f 0x1c12329c12d167e 0x194c32687f7164a) (w 0xdc2b1857f0492 0xa5403880750493 0xbbc178863d0596 0x194e01b85810bae))) (q (q (w 0x6b413f82b705d9 0x1eda32ec037034e 0x304017467794c2 0x1bee0a888f08dbf) (w 0x1c0e229815108e5 0x38a1c1c0770705 0x19fa382c421164e 0x1d82387c6f3146e)) (q (w 0x1dbc3b5876905ce 0xdc30b471f8ec6 0x261c0a984568e4b 0xc4c06b445788aa) (w 0x45430187e68ea3 0x1eee51787888ef7 0x17dc1ac47e18f1a 0x14741e087e08bef)))) (q (q (q (w 0x2ebc5d987b28a3b 0x1fb61ef83cc8fc3 0x29623f7c9590a92 0x1c142a447fd8852) (w 0x1bbc43e81ae8e0b 0x198433941af8dea 0xe943b383088fff 0x2c3c59e48158762)) (q (w 0x20761ca83809033 0x204219bc337097d 0x3141fd44bf8556 0x204646e854c87f7) (w 0xeb2415c4011459 0xe3a0c8ca450322 0x20d61c8836986d2 0x2094239862b1059))) (q (q (w 0x172a412c3a30c4e 0x1b9241bc64d134a 0x221442b4197832e 0x1be400548398612) (w 0x1244501483f86f2 0x210e5ca85b29083 0x2052012c39d0049 0x15a458443ab8756)) (q (w 0x21562148bcc902b 0x1ab242cc1551051 0x189c46b45678ace 0x21764cc893c8d5b) (w 0x18ba2cdc15b0b35 0x1c421462f8536 0x1fc62b287f09087 0x992430c5691715))))) (q (q (q (q (w 0x78c275426587da 0x4f629f813c89d7 0x20aa431c03705dd 0x1594447482b8062) (w 0x16c615385b090d3 0x1dca435c2990dc1 0x10de21b838115be 0x21ca3b9c0c30d5d)) (q (w 0x147621f864f0a3a 0x206c519843712fd 0x3740b644378b2a 0x3043a0486d81be) (w 0x6fc4fb48738d5e 0x2d84372487d93e2 0x179e08585e690ff 0x21a08bc051022d))) (q (q (w 0x1bda442c009001a 0xa643da488f90d6 0x2b3437b48938e96 0x1bcc44787ff0dde) (w 0x1bcc116867e8fff 0x116e01b845a9137 0x227637980770ed9 0x45e02581170245)) (q (w 0x27521fbc31307ed 0xdc31648ad8746 0x147c12388469167 0x1db223fc47908fe) (w 0x34437748bd966e 0xdbc34248bf8e8e 0x31435a468587c6 0x23061fb83f90e8e)))) (q (q (q (w 0x166a00bc041002d 0xb0415f804703ba 0x1a7c15286f6918f 0x1afc16689fc919f) (w 0x724165885e91af 0xec422b48e98436 0xcec53a43b188a2 0x296c1da88a08677)) (q (w 0x5ac47883e49143 0xe9445043e588a6 0x22864c38a9311b2 0x157a47dc3c90369) (w 0x226c33646a58d4a 0x2426376882c920b 0x202450b84331659 0xaac593490f8276))) (q (q (w 0x19fc59c86f29227 0x248e0a086ce923b 0x248c37649259212 0xd0c28584d09247) (w 0x13d64a384f49253 0x9c4122845705a9 0x6fc24785410abe 0x123c52d824484e3)) (q (w 0x9c43fe846d037e 0x1324261848f105a 0x1d04329876284e3 0x1c243aa87830dd2) (w 0x18ec03588b885ab 0x1d22264c0370b8a 0x1d2c36286870f9e 0x18ec03586988f9f)))))))) (q (q (q (q (q (q (q (w 0x1f3c01b8af90992 0xdc39786be8993 0x132439786c68f9f 0xb5601b82d50f9e) (w 0x12fc1558b931251 0x5dc10c815705aa 0x254120813b02e2 0x153414880aa8993)) (q (w 0x203a397c2191252 0x5c43978199011a 0x5dc181825708fa 0x1fb452b408d8482) (w 0x85c016832b110a 0x194c3b6402d895a 0x1a2c3cc87190de6 0x221c30385cd0a06))) (q (q (w 0x267c05886750ce6 0x12bc494802d153a 0x13240a8808d0aaa 0x11f40f581710432) (w 0x95c17e813b0726 0xdc1cb81770606 0x157c23880950482 0xb60f881f508da)) (q (w 0x23637887930dd1 0x5c41a189bb14f5 0xdc507432b82f2 0x1f3c05d87c68687) (w 0x4ec1a1815101e2 0x1ba44d58b5681e3 0xe841a180f102a2 0xdc15985630bbe)))) (q (q (q (w 0x1f944b583270076 0x5e40b881770432 0xf7c17f813b08fa 0xb4195885507d6) (w 0x11c404a8a7d0abe 0xee0f881f508da 0x2bbc03181e713d9 0x283c09d8151004e)) (q (w 0x9e01b813b0ffe 0x1014499838513d9 0x158c2ef83a1004e 0x5dc10c80370566) (w 0xbfc29081eb02e2 0xcac42a83eb07be 0x25453e855f005a 0x7c40fa846d08e2))) (q (q (w 0x11c404a82410076 0x22ac3d8402788da 0x54416a403b8e92 0x95c08a88110562) (w 0x5c40bb8219004e 0x11c404a813b02f2 0x157c236802d0656 0x2042013c1f103ea)) (q (w 0x5e40bb825701de 0x2a6c3d840ef806e 0x12d425987210ebe 0x140c28084870962) (w 0x1b540a886b881e3 0x1a5c3da8613054a 0x15dc27384ba83cf 0x1d6438887a50f56))))) (q (q (q (q (w 0x140407884870366 0x19b413081e70a06 0x215433a88870156 0x90440780ef07a2) (w 0xb41958027006e 0x11f42af81db0432 0x11c404a813b0726 0x9e0f881f508da)) (q (w 0xd62016caa5141d 0x6ac09d893b086e 0x28cc2be820681df 0xc2c0bf8abf0176) (w 0x3bc25184a512ae 0xe8c1ef88550356 0x215c2858233075e 0x5e40bb8219004e))) (q (q (w 0x4ec1c9847d0abe 0x7d42368471012a 0xdc480402783e2 0x112c0bc8a7281df) (w 0x28f20f3c027089e 0x111401b8bb712ea 0x3bc013844f08a6 0x79c416833d1252)) (q (w 0x5e40138171088a 0xdc5db40ef8782 0x3bc369810103d7 0x3be013844508a6) (w 0x126418989750ec5 0x12bc01b86750fba 0x20b419e8929089e 0x1e1c23d817902e2)))) (q (q (q (w 0x9c077878903ce 0x7d601b867481df 0x2b2c1188b030de9 0xd3c0fa88170e2e) (w 0x9063c687b306f2 0x113c12089750edd 0x3bc3d487af004e 0x20b419e84cd1252)) (q (w 0x5e4013817103ce 0x79e4cf877e81df 0xcf4077899f0069 0x9c2258179105a) (w 0x2aa077c0270446 0x20b419c84750276 0x238444580db0812 0x9c10c829102f2))) (q (q (w 0x2a416a424181de 0xb2054c13b02ae 0x86405482310b26 0x273c120845302e2) (w 0x267c19e871b067e 0x177c4e884750276 0x5e441689d30ac6 0x9c22580ef006e)) (q (w 0xd3c1bf402782ee 0x2a601b89b2805b 0x8c622986cf1059 0x1b1a120c9090282) (w 0xf042f342b1859a 0xc9e20b860885ab 0xbea195c1cf0cd5 0xa5c35742fb86ba)))))) (q (q (q (q (q (w 0xebe0a38686867f 0x1a621f5c1470d19 0x35a21bc7b31672 0x35e37486f51516) (w 0x232434b814703bd 0x1c643cc875b006e 0x132601b89048977 0x1e2c3d682e70f4d)) (q (w 0x1a7a2bec77d0f66 0x59a2e6c6f7082e 0x16e4413838f00aa 0x167e2cf84988b73) (w 0x52c35e85930d35 0x2622309c7a30292 0xbbc0f0809f04be 0x177c08e811b05da))) (q (q (w 0x31430b409f8b16 0x476152869c8237 0xa5439a8b5d0ae1 0x32c12641e18526) (w 0x6cc0d4849a849b 0x97e52a87488367 0x2322232c03708c9 0xd1a2c5c3a50746)) (q (w 0x51c37941c38386 0xebc37043478d2e 0x19ec34884ca875f 0x1b3e0a281470d17) (w 0x110a397caab0429 0x1a40ef47598216 0x1d7437a86990ebf 0x1d7e10f875e8efb)))) (q (q (q (w 0xca3c9c2a510d1 0x2b143ba47cf8522 0x122c24287830f3a 0xfae1f586e88eeb) (w 0x11445aa860308e1 0x147628e86708fff 0x1bbc37482e70de1 0x1a5c03486f28ce3)) (q (w 0x1af40a286f690ab 0x20e00380829117 0xeea455c75f0ac5 0x23dc39a86f3164a) (w 0x1ae43ad87990e32 0x16542ef82210eb7 0xdc1ac856300c2 0x19b245cc1ab002a))) (q (q (w 0x158c2ef81c50eb6 0x67623e819c8eb7 0x14bc15580d90515 0xa2e00482ab164e) (w 0x514061840d1691 0x1bb458787850f3e 0x242c149018d66 0x24160a983b08b07)) (q (w 0x19342ca8aed16a2 0x1dea494c03706b2 0xa4018838f0746 0xa2c01a8901033a) (w 0x2e41488942925b 0x86427782f10a1a 0x2f6c21788dd11a6 0xde449b83a30016))))) (q (q (q (q (w 0xd4480819d006e 0x2e6041828b0012 0x2374469836d08c5 0xd22231c009085e) (w 0x118c236844508a6 0xa4416689350696 0x2e445c875b0ef6 0x158c2ca86150bbe)) (q (w 0x67401b801506b2 0x6ac14580351202 0x285a00ac92d0106 0x240400a813b0ffe) (w 0x1c9a00ac28b006a 0x2df200ac0150842 0x249444c40b9914e 0x4ec2c8847508e2))) (q (q (w 0x36c50b84231012 0x4ec23a419d942e 0x202442c8a168517 0x1821a4c6c71246) (w 0x5cc46a4463845a 0x1ffe06d8a068eb7 0x70625281c11565 0x158a06cc0d90b05)) (q (w 0x2d042384899923e 0x8b434a48b988e6 0x2b245638a1e91a7 0x1996332893a91ab) (w 0x292400480310be5 0x1de2004c47d143a 0x1c520f6c1ed03ee 0x24060ad815f157a)))) (q (q (q (w 0x4dc09980671649 0x22860a988a0923f 0x118e01b814708c5 0x140c1e983351019) (w 0x221c52888b10886 0x1f3433a881b0c2a 0x19d44438367069e 0xcd63e686151162)) (q (w 0xf94092805f1511 0x114c239898714b6 0xdcc07b833480bf 0x17c34c83b7045a) (w 0x1e343cf879d0eba 0xdc3d9811906f2 0x114c239839311e2 0x164c5bb87b681ef))) (q (q (w 0xbb411686990762 0x1e7c07b82c705de 0x158c2ef8baf0f66 0x1ac01640f7806e) (w 0x54c37a86991596 0xdc3e6881b01ee 0x3de3d983790f1a 0x2d4a08cc1531735)) (q (w 0x30c30b412591ee 0x1f444278318866b 0x1b7c37a43198cea 0xdce2ef85d286cf) (w 0x1cdc10d82cb0cd9 0xa8403043d3806e 0xdc39443e5843a 0xdd61ba88128c2f))))))) (q (q (q (q (q (q (w 0x208a36fcb9708e5 0x15ac39a829d059e 0x1dfc45086d701f6 0x77c09a80bd017e) (w 0x1e7c03b892b04d6 0x1bd43af86990742 0x158c38e875d0f3a 0x1cdc35d8baf006e)) (q (w 0xa3405d892881f7 0x1edc00a8513135e 0xa44152874d0432 0xbb458587e10cda) (w 0x1dbc1d285df0f3e 0x1bd43af869901f6 0x158c38e875d0f3a 0x1cdc35d8baf006e))) (q (q (w 0x3e448286d684d7 0x15c42b580bd0c9a 0x77c1e9806f00e6 0xa9414e82d70f6e) (w 0x1d7c34c83e50f3e 0x1c743ae879d0dea 0x1aec5d780370ac6 0xc6207cc26b0e6e)) (q (w 0x21d2167c7d103fa 0xb3c061877f1142 0x1ecc10c846909ca 0x9ac07c841500c2) (w 0x1a6407d876f074a 0x1ebc2b186f50ebe 0x1d7438e86bb175e 0xdc39b879f0f3a)))) (q (q (q (w 0x1a641da873e81f3 0x864110821f0f66 0x3ee07c87370f3e 0x1e7438e85930ef9) (w 0x3e401b87370f3e 0x2ebc01b856301f6 0x142415c828081f3 0x3445d783a10b8e)) (q (w 0x129a07dc6f50e9a 0x64e2638193046a 0x9ae03187d10de9 0x1bd2141c29b0505) (w 0xb3e3c6802d00d6 0x9d2176c41707f5 0x4d437a4319855a 0x39c23a43d380c6))) (q (q (w 0x1154296855e81cf 0x1bd21cfc39f114e 0x94c05183fb8266 0x1d344a587b70ace) (w 0xc62129c6990f3a 0x1edc35d852b0166 0x94a18cc299052e 0x17bc18c82370a0e)) (q (w 0x91c07c82350466 0x14ac0a88a9684a7 0x3e456e80b304ea 0x133422a855e8167) (w 0x1aec15287b70a56 0x1d34148879f0166 0x25bc37a40b38632 0x2cc286839f0ede))))) (q (q (q (q (w 0xb2c43a806104a6 0x8cc11a86990bde 0x3e43cf8219046e 0x158c2ef87cd0b2a) (w 0x94e12e8247058e 0x2e0a059c1730165 0xa4412380bb04f6 0x1f342ca83fb04bb)) (q (w 0x2a0c38b877e84eb 0x14fc09e805d0f52 0x14e43db84c30342 0x157c290878d04ea) (w 0x12bc22a83930f5e 0x1e7c28789b70a22 0x19cc33087cd1036 0x9d61d1838c827b))) (q (q (w 0x1e34254876f07a6 0x16541a587af09ca 0x13943d784e10f9a 0xb1c1298875027a) (w 0x19d442789310cd6 0x6e60b881b8827b 0x4f2129c17f0759 0x974326413d806e)) (q (w 0x1bd401b893100c2 0x2ae4281425d8432 0xe943bd8699045a 0xdc33543198726) (w 0x1e7c08c805e873f 0x8b434c887509ee 0xf4e163856900c2 0xdee1e180c906f5)))) (q (q (q (w 0x2222134c269108d 0x128a1e1c39100b6 0x1ffc35d43fb870a 0x3e414c82a50e9a) (w 0x10844c244158522 0x18414884150f6e 0x8643bf8baf006e 0x3bc2408270882b)) (q (w 0x27845e38421071e 0x105e23e83230e5a 0x274c27a827109a9 0x10843614271804e) (w 0x6f43db427184e2 0x1d6a234cbaf0842 0x11c423685ef012a 0xc844168469004e))) (q (q (w 0x9c440784a30e9a 0x40412e81c710fa 0x105c3b780f70dae 0x105423e87af0f1a) (w 0x3e45d7879f0432 0x1194528425d8efe 0xd9a20ac9ad04e3 0x108435d87b70aca)) (q (w 0xc8441684150846 0x128c3a6876f0616 0x2ebc3cf880f0e5a 0x1ecc3bf878d08fa) (w 0x29aa190c0f90f5e 0x23e43fe43678842 0x1024202899f015e 0x1dbc20a830b176a)))))) (q (q (q (q (q (w 0x1e3423e819b0f5e 0x274c416847109aa 0x9740dc83670f3e 0x10563bf832101f2) (w 0x59c590805b13d5 0x6e41b384150646 0x11f40cd877f0642 0x1b5a0b3c25d01f2)) (q (w 0x242c09e82d10202 0x2ebc07c879f038e 0x2e1c1bb86f4827b 0x2bc3f6855f027a) (w 0x102420285050772 0x11f45d784a3095a 0x1ebc461876f069e 0xed434c877f0f1a))) (q (q (w 0x1e7c12e84c508da 0xc2c138413d82ce 0x11b43b78393027a 0x13143c687af1186) (w 0x4f60b3879f04ba 0x4f446c846b10cd 0x1e7c0b384c5139a 0xf4a09ec25d0efe)) (q (w 0x3e417288610522 0x27743c64167975e 0x175c1d081670e9a 0x4f45d785810ac6) (w 0x25743db4167806e 0x1fda12ec2990c7e 0xdc32688230572 0x2ebc068825d0643)))) (q (q (q (w 0x9760b387b3027a 0x8543e083850011 0x9743a68199095a 0xfb407c81670f66) (w 0x6f20b3c47d027a 0x138c06882990aba 0xe8409e8baf0e9a 0x97601b85630b8e)) (q (w 0x38a0b3c1670de9 0xcc056887502a2 0x66414484ad140e 0x11f409e83ed01f2) (w 0x2ebc03082910cda 0xce01b81670432 0x1aec056c15110e9 0x184019874d052e))) (q (q (w 0x59c10c8baf0cda 0x287c47f4033806e 0x289455940e38746 0x4f41f6879f01c6) (w 0x27040b381950066 0x38e07c847d0332 0x2ebc52487cf00c1 0x59c10c813d07da)) (q (w 0x11f40cc84ad006e 0x20a4071413d81f2 0x38e09e80330f3e 0x1aec593843313cd) (w 0x97414882970f6e 0xcc071874d00c2 0x59c10c80370dea 0x11c2019cbaf0f3e))))) (q (q (q (q (w 0x1aec2198b79015a 0x1edc3368061052e 0x2b65d781bd006e 0x2d9a071c11b0edd) (w 0x1dfc3c686bb018a 0xe8c47689cd0856 0x11c420680330f3e 0x2ae439887d28237)) (q (w 0xcc214842b0f6e 0x2b209ec40d006e 0x296c056c699045a 0x11c408d87b3027a) (w 0x182c13b879f105a 0x1eca08dc0370f9a 0x2c1c35d40ad815a 0x54c0aa86f50dae))) (q (q (w 0x1bd209ec5630742 0x59e5d7876f1242 0x1aec0b380c10de9 0x1ac4fd878c82cf) (w 0x132c36b86f5032b 0x2b41d1876f02ce 0xe8408d813d0d32 0x2ebc3cf80370ac6)) (q (w 0x1a645d78194815b 0x54435d411b8dae 0x2ebc490811b0182 0xe8437a8699006e) (w 0x11ca08dc0370ac6 0x10cc35d413d96f2 0x1840de82970f6e 0x1dba0b3c037175e)))) (q (q (q (w 0xf9c211811b127a 0x13841a5813d0f3e 0x9dc0198779038e 0x19d442787af0a26) (w 0x59c10c851109ca 0x3e401b8b7908da 0x24f4071411b815a 0x18243db84210efe)) (q (w 0x13841a5811b0d76 0x14443bc84e5038e 0x10340b382190a26 0x19d44278b7908da) (w 0x1ea45d780370b02 0x2b43d782770066 0x2b444040e381f2 0x4dc14b80168237))) (q (q (w 0x1bd435d80c10bca 0x46434c86d702aa 0x175c2c283a1045a 0xdc2c0856302ce) (w 0x46c2068b7908e6 0x2ebc3ce875d0e3a 0x5e07187b3015a 0xa5c056c3d31045)) (q (w 0x5c5d785910d76 0x21d422986fa81c7 0x19b403082970d76 0x2ebc0718699045a) (w 0x27243de40e3802e 0x24443bf80630ede 0x11143c68871027e 0x164442b86990dea))))))))) (q (q (q (q (q (q (q (q (w 0x1ebc13b8baf11fa 0xbfc47680f905fa 0x21d441141198f3e 0x1b5c08c86bb052e) (w 0x18542b183a1175e 0x5c07187b30f9a 0x107c07d877e8233 0x1bd423682971616)) (q (w 0x46426584530d76 0x16042eb856304ee 0xbfc07187b311da 0x79a00bc79f002e) (w 0xcc3d4878d0e2e 0x5e01b801681c7 0x2cc2af82550a5d 0x17bc163887508a6))) (q (q (w 0x8d4119897b00c2 0x2ebc288850d0432 0x3e41d185810bae 0x2ce00b874d006e) (w 0x20c46188d91459 0x13bc1d1855712ea 0x23f430486ba81f7 0x4665d7879f081a)) (q (w 0xcc3cf80fb0165 0x2ce00b874d01f2 0x23f43db87930d75 0xcc3d4879f11ba) (w 0x8b433b40fb881a 0x29d449786990842 0x155c23680fb06da 0x160432480f909ca)))) (q (q (q (w 0xcc3d480b30f66 0x20dc37a411b806e 0x157c38182c715f2 0xa94290878d0d76) (w 0x1edc43487c90522 0x1ea42c0865f175e 0x103408d80370066 0x1d3405987b308da)) (q (w 0x30c135411b802e 0xcbc35d88890dea 0x54219877f0c8e 0x3ec17e811b1282) (w 0x3e401b8baf08da 0x2cc3d980170e9a 0x28ac11140f98066 0x46e00a842512ea))) (q (q (w 0x40430684db0881 0x1ebc4ba830b129a 0x19cc33187cd0c2a 0x1b5c22280370f52) (w 0x3ec08d87b70f1a 0x113c22980b30f66 0x1d3407c879f105a 0xb0207cc033002e)) (q (w 0x21d4080860d013e 0x158c2bf8baf0f3a 0x5e36b8017006e 0x1604324831901f1) (w 0xcc3cf80b30f66 0x3dc43a409f806e 0xdc3d78baf0cda 0x2ce27b809f0ede))))) (q (q (q (q (w 0x1a6452d84290fcd 0xcc3cf80b3045a 0xa9405640b389ee 0x2ae421b85930d76) (w 0x1e7c27b80b30f6e 0xdc2c08649175e 0x2ce019809f0ede 0x1ecc1da82cf0d31)) (q (w 0x1ebc3e6881b0166 0xe4c04f876f006e 0xdc5d780ac8167 0x10dc2c986ba815b) (w 0x1ea43cf84b1054a 0x13dc04f876f0066 0x1dfc38b878c81ef 0x1ea404f876f0842))) (q (q (w 0x38a07cc7af0066 0x11b42a6882d067a 0x1edc3fe87af01f2 0x1e7c056829101ee) (w 0x206c2c086490166 0x27c3b780370f9a 0x1114229801681c7 0x3e400bc46d0f1a)) (q (w 0xdc3e6881b0166 0xbf427786ac81f3 0x46c08c80168237 0x38c3d980f90f6e) (w 0xcc01b85810166 0x5e059801681c7 0x3a43bf83350de9 0x164c17e87b70d76)))) (q (q (q (w 0x2b456580fb01ee 0x160432480b30f3e 0x1ea404f876f006e 0x5c20680e30066) (w 0x25ec29f83b2813f 0x237427785110a1a 0x175c0598baf0f3e 0x1ecc00b80370b02)) (q (w 0x46c08c40ad813e 0xdc2c080b30f6e 0x27c3d980170066 0x27a423380ac8067) (w 0x2cc3cf80170066 0xce01b87d2802f 0x7640b680d511c1 0x2b60858138813f))) (q (q (w 0x19d43ee86831299 0x1acc35581150aca 0x2ce21086bd0832 0x2f6206ac6b316fd) (w 0xcc4078821903f6 0x13740e381e302fe 0x167c112849b129a 0xd2c32487dd109e)) (q (w 0x160433a85250a46 0x159425887e30166 0x5c23d80d50d72 0x10341f686b10d6a) (w 0xd7421086bd083e 0x1adc35986ab11b2 0x6ac01b88988167 0x83406e82190276)))))) (q (q (q (q (q (w 0x1a8c5b289cd033e 0x11f403c89e1141a 0x18c1b583570842 0x454059882716c6) (w 0x1acc46c86ab0832 0x2ce1c1869e80f3 0x19d4185881714a1 0x13dc2b283950fca)) (q (w 0xb1c290855e81ab 0x12bc177853701c7 0x1444286813b0432 0x3a647684ef139a) (w 0xb3401c88970e61 0x1a7457c8a170d3e 0x19ec05989870356 0x1f9406a830b11e6))) (q (q (w 0x197c40d80e90d72 0x158c2c087cd0bbe 0x106446c840d08fa 0xd3c1bc84210d7a) (w 0x20b435b80790d5e 0x2ce01b841f0d66 0x137a06ac8a10cf5 0x17b42bb84e90396)) (q (w 0x148c427894d061e 0x19d433182630366 0x11ec33987d30fc6 0x1ae42b284b1002e) (w 0x103435886a90d42 0x1adc35988d906ba 0x1af405986b500f2 0x2cc2bd40798842)))) (q (q (q (w 0x106403c88ed0842 0x87c33d40798d66 0xe8c19185b88167 0x267c19e871a81d3) (w 0x1e442b88ed105a 0x42c0b040f18d66 0x31c09d86af0d6e 0x19ec34f806b0d66)) (q (w 0x230c355846d076a 0x3c603c80f10896 0x3de45080fd0d39 0xbbc116867b106e) (w 0xdc07886b90d66 0x114c4d640f98d3e 0xb3416b869d0a06 0xdc07886b900f2))) (q (q (w 0x19ec07b85c481f7 0xbbc07c822d0d4e 0xa442a684af01f6 0x3c435c80790d66) (w 0x160432485d70d3e 0x8b406a40f7806e 0x1acc01c80610d3a 0x1a7c01b80f10d72)) (q (w 0x247c3af83fc80c3 0x15c435a88a10cf6 0xb3416584b10d3a 0xa7c15180f901f6) (w 0xa4407b86bd0e62 0x1ac435486a100c2 0x1a7c07886b90d66 0xe842c086490bae))))) (q (q (q (q (w 0x11c2030c0370ac6 0x4ec50b80d588a6 0x18600b807900c2 0x1e6343806b0e79) (w 0x3c634d806b0ee1 0x28e4063882d0899 0x3e6060806081ef 0x2e207dc3a306e9)) (q (w 0x2e626982ff067a 0x4663748af91709 0x2b209ec0d1007d 0x3e445d40ad80ee) (w 0x4fe0358b3281f3 0xad20b0c5c70ba5 0x53c445416781b6 0x2aa0cac7a30956))) (q (q (w 0x79e44781e39136 0x19b20fdc44f144d 0x88e01b87fb0112 0x89651c890907cd) (w 0x97601b80770ba1 0x277a135c1470d25 0xdc07942b5806e 0xb3e01b892081e7)) (q (w 0xbbe33f81450cf5 0xbbc0a681470d3d 0x4241a8844285df 0x416082837a8213) (w 0x231a18cc9a706fd 0xcd60d6824f0526 0x18b412782010c09 0xdc1784201806e)))) (q (q (q (w 0xbae01b82ea85e3 0x14e219ec0370a79 0xdc280434f806e 0xd9e01b84fc86a3) (w 0x140a1b5c03709fd 0xdc2ee436d806e 0xdde01b866686eb 0x1f6a1bdc0370db9)) (q (w 0xdc2234383806e 0xf4e01b88f68767 0x172a1fec0370fbd 0xdc2fc4415806e) (w 0x107e01b853a882f 0x1712214c0370cdd 0xdc58b442b806e 0x110601b88d0886f))) (q (q (w 0x18a2017c037005d 0xdc40f4447806e 0x77e01b81de8897 0xe20e6c0370399) (w 0xdc1614039806e 0x113601b87228587 0x1204ec0370139 0xdc2544005806e)) (q (w 0x11a601b8bac88cf 0x1c3a235c037106d 0xdc21f4481806e 0x126e01b860c887f) (w 0x18ea253c0371761 0xdc01d44a9806e 0xf9601b83e48077 0xcaa255c0371155))))))) (q (q (q (q (q (q (w 0xdc28e432b806e 0xde01b8124898b 0x2dca092c7b91779 0x131e3c58789039e) (w 0x2852266c2cd025d 0x1cc4055416182c2 0x138e233873c89ab 0x2c7a004c1990011)) (q (w 0x1dac27ac1f508f6 0x2bc426f44fd8ed2 0x13940fa884f08ce 0x13940e384fd038e) (w 0x21044b380b089ff 0x15442a488f50ff2 0x7bc24887890ea2 0x271c1bd4501806a))) (q (q (w 0x1bc4209840f0192 0x1d4420685010f62 0xc4c3c483b30782 0x182c38a8795006a) (w 0x4840ce437b86b2 0xbc459813b0e92 0x155c05d86f10216 0xdec3c4832d0ab2)) (q (w 0x1c0068057009a 0x13f427f87a503b2 0x1360f781c709ca 0x2db202bc1c71165) (w 0x10044208507171a 0x2ed419282150be6 0x3423e8199101e 0x4860f781d700a6)))) (q (q (q (w 0x42c09080570e91 0x15a090c04d0de2 0x48400487490216 0x1bc40f781d7009a) (w 0x16dc2e940098f12 0x7bc00481d880af 0x2a7c28384a48013 0x67614c8a148243)) (q (w 0x174c3c787410b8e 0x582233c46706f7 0x119e233873d15fe 0x5fc00481c709ca) (w 0x75c23e81210332 0x8e227ec04d03de 0x130c486895b0df2 0x13bc090820b09fa))) (q (q (w 0x75c026847d0922 0x2502105c55103de 0x82c53c83710aae 0x3442a786e489fb) (w 0x1d0227fc24f050a 0x213c27084ff09c6 0xd42e981f50b8e 0x13940bf819909fa)) (q (w 0x75c004804d038e 0x250452444e183de 0x1c026847d09c2 0x82c53c83710aae) (w 0x5fc0cc846689c3 0x139410584e1151e 0x24026847d038e 0x7640f781d700a6))))) (q (q (q (q (w 0x102401a400983de 0x14e1dc85e6809b 0x26aa004c009002d 0x7620ebc0bb108e) (w 0x82e00481ef115a 0x82c53c8371179d 0x10fa0f7c1ef0012 0x15fc12582e104ce)) (q (w 0x20f409c420b8ba6 0x93c14c838686e3 0x5c3c7874108cf 0xfbc202803489c3) (w 0x1f64151833d081a 0x1eec28f85230772 0x2a1c1448259048e 0xc2c3c4801708f6))) (q (q (w 0x2ac206828a84b3 0xe4c12c8291067a 0x2a441b6833102fe 0x12c427484e7129a) (w 0x2db43c3820908f6 0x1e2423e8219173e 0x7d43ee88870f16 0x186c33082e90c9e)) (q (w 0x84212cc0170f1e 0x29741438a85013e 0x5fc5428ab6813f 0xb943c384b11522) (w 0x1e2412c8a5d013e 0x1e3c0fa87dd0f16 0x27e05d84e1002e 0x10423d80a70311)))) (q (q (q (w 0x91c55984a70f0e 0x2a1c14482c902e6 0x1d5423e88e910be 0x5fc174864f0f06) (w 0x13841108205098e 0x6ac0e7878b0176 0x174c2db8789013e 0x148c3ec40a7802e)) (q (w 0x2254273894d0662 0xb2423d87f10306 0xad43c382090596 0x5fc05382910382) (w 0x27c0d584c70442 0x177c3c5878908fa 0x1f7444385d30b6e 0x1e3c30d866103ea))) (q (q (w 0x237c270409f802e 0xd41f783f30a3e 0x2534206830b0812 0x7043c3847b10d2) (w 0x1f743c5878908fa 0x1e3c174864f03ea 0x29e148809f002e 0x1e1c0c1c4b11521)) (q (w 0x1d0426381ab16da 0x29c0bf81b7142a 0x1e2c3c4847d0522 0x1f742e985c70b6e) (w 0x29e00b878f03ea 0x5fc0cc84c70355 0x6dc0ce8740836f 0x1e240bf81830f0e)))))) (q (q (q (q (q (w 0x174c2e385b70f16 0x5c3c781f50fba 0x674146837a833b 0x70600b80a7013e) (w 0x10341f8830b0099 0x11ec434894d0a3e 0x272c0e6404d802e 0xb8405082cb0442)) (q (w 0xd3c0d58525094e 0x69425781bf0372 0x1343c38ab3094a 0x93c0e0801f04fa) (w 0x674146874109c2 0x193c330809f014e 0xba430d857f0fba 0x11f43c785d303ea))) (q (q (w 0x1e0c3848755002e 0x1ba2026c78b0f12 0x8843fa82050252 0x1ba204fc5b70bbe) (w 0x27c25340a7825a 0x166204fc5d3039e 0x71c2d382bf0592 0xeb4108818d03b6)) (q (w 0x1e0c3848219034e 0x5c2e9857f049e 0x4b60d5817f092a 0x1ba459d870310e5) (w 0x221c1b6839304ee 0x149a0cec78b03ea 0xf5413380a50cb2 0x135c0e8851b0a3e)))) (q (q (q (w 0xdac0ce88b30856 0x1294257809f025a 0x2854140817f003e 0x1e24384875508fa) (w 0x93c02685310f16 0x7d444385d30b8e 0x27e00b82e90c9e 0x147c5a680a50cb1)) (q (w 0xd4419b836a825b 0x34c2ff83c4833b 0xf5405281a58caa 0x146c28f8b4d025a) (w 0x72c130819d09ae 0x93c459842b03a2 0xba432781f5110e 0x4b41ea81a48383))) (q (q (w 0x135c28d851f169a 0x93c0e881cb033a 0xba432781f5110e 0x1ba2050c1c10142) (w 0x1c243aa82d90c7a 0x29c05082bf0f06 0x1e2438487550382 0x174c2bf824f0a62)) (q (w 0x28600b8293092a 0xafc0e88b3f0dd1 0x6b411382d70ae2 0x1c243aa82930142) (w 0x15fc12787890f06 0x1ba2050c0170ba6 0xdac2748571164a 0x1e0c384875503fe))))) (q (q (q (q (w 0x200a053c1f5110e 0xb8413080a70442 0x15fc2db8185094e 0x174c2e382850352) (w 0x71c16b82be814f 0x22ca096c2190422 0xb6400d863d0222 0x426b82bf059a)) (q (w 0x196c0c68b4d0006 0x15c42bb85870b4a 0xa4c096836b09d2 0x129425780a70356) (w 0x284142817f0352 0x1d5423e8495013e 0x1e2c3c487830e12 0x171c127804d0a62))) (q (q (w 0x7d444385d30afe 0x600b82e90c9e 0x6ac001c1bf0371 0x12bc1a28b3109a2) (w 0x1343c485470a92 0x1eec29081f50fba 0x193c12780010f0e 0xd204fc01705d2)) (q (w 0x12bc48b849907ea 0x102c01a40a18176 0x2ec1dc830b07ea 0x1be417d8600814f) (w 0x12cc1328035078a 0x151420680a70932 0x2940d58a4b0142 0xa4450a8281111a)))) (q (q (q (w 0x147c29083d5013e 0x43c3847b0f76 0x171c30587dd0c9e 0x174c1ac81f505d2) (w 0x1e1400b8277049e 0x1e2c3c487830eaa 0x17c42764001809a 0x1a3204fc2f107a6)) (q (w 0x5240a686cb0762 0x1abc04f80a18276 0x14842a382910556 0x1e0c38487850f76) (w 0x1e2400b847b0a62 0x1abc3c280a0813f 0xbc458e812e8143 0x282052c1f5109e))) (q (q (w 0xef42f440a7897e 0x2044210835d006a 0xb7c59a81db02d2 0x5fc1df84c70356) (w 0x15342a38a870a42 0x92c05380a50522 0x12d4259894b013e 0x1c243aa8785095e)) (q (w 0x1d04026878b0f06 0x175c3c4847b0002 0x193c2e985b702de 0x16c204fc01705d2) (w 0x69c56b40a582e6 0x76c1e982f10b6a 0xaac59a86af0142 0x29454382910552)))))))) (q (q (q (q (q (q (w 0x2a4424c817f0046 0x7d42eb87dd013e 0x5c24a816f08f6 0x1e2c3c487830e12) (w 0x27e0008741009a 0x6ac54f8a0b0d95 0x4bc2da8219059a 0x12944e085410156)) (q (w 0xa9c59a82910f16 0x11f404f8787064a 0x43a082ab0142 0x13e40d540a7809a) (w 0x29c0db81990b5e 0x1e2c14882ab0142 0x1e1c0008741009a 0x15c0db40a1813e))) (q (q (w 0x27c3c380010e82 0x10042fb803480af 0xc2c05d8b8d081a 0x15c256828d150e) (w 0x1d0404f87870142 0x623e804d0002 0x279202bc36f0abd 0x11f4256830b0792)) (q (w 0x401a8017081a 0xd1400184d0813f 0x1314127825e8007 0x14842958a87077e) (w 0x2302050c0170782 0xd6430583c10866 0x18c44840a7881a 0x1c7c1108b1301e6)))) (q (q (q (w 0x97c127857d014e 0x174c2db861b0ca2 0xd6430589e50616 0xd420680170002) (w 0x13a41a98188814f 0x92c5488a6f083e 0x1d2c3a38af504a2 0x29c586851f0e92)) (q (w 0x7d442786630782 0x41ac860b05e6 0x186c3288775081a 0x5cc5438017006a) (w 0xd1400184d10356 0x27c0508547095e 0x19c2001c0350002 0x186c328824f1476))) (q (q (w 0x5c1e083590c16 0x178a04fc035081a 0x21dc59589bf07b2 0xc441df82510dc2) (w 0x1bf43a3825f05ce 0x186c32886150e92 0x279401081f5109e 0xd6430583c107f2)) (q (w 0x182c179809f002e 0x1dd4206800106b2 0x27e01a861b0ca2 0x91c35a80c30ce1) (w 0x28600b80bb051e 0xecc35b80050ce1 0x147c0af80a108f6 0xfe405d828f048e))))) (q (q (q (q (w 0x91c2be80170782 0x2ec04f82ab051e 0x19442ef82f307f2 0x186c2e985950c16) (w 0xd41e0840d06b2 0x29b425282910002 0x108400b847d0006 0x1612784a68007)) (q (w 0x1843988149025d 0x1b1416684210846 0x1a9c2c98686813f 0x2863a281490296) (w 0x10545dc80490cd1 0xb34080849b013a 0xd6430a816f0bae 0x10cc2c9874f0d0e))) (q (q (w 0x1d1439d86fd0e86 0x27940da80210142 0xfc20683590c16 0x2c4362809f0e82) (w 0x10341ac860b036a 0x8604f8741007e 0x1e430183690715 0x17dc007830b00c6)) (q (w 0x115c46e86e1081a 0xfc010842f0e8a 0x2bf434381430842 0x1d14210842f08ae) (w 0x27e35380210dc2 0xd6430581b50e81 0x1b84206803f15fa 0x97c5b8874a8143)))) (q (q (q (w 0xe5c2ea838f0e8e 0x198c031807916c6 0x50c3a0861b0952 0x236420c88a10d0e) (w 0x1a9c04f874f0142 0x27e37080210e8a 0xe4c40d802d0e81 0xd64425874900f2)) (q (w 0x5442c988b90e06 0x1d143708453013e 0x52436240218042 0x27e10c8802805b) (w 0x1a9a050c7450b25 0x5a016c0a1005a 0xb4050c16b0042 0x84461402d875e))) (q (q (w 0x8b4229874b002e 0xb40b785d70686 0xdb2053c0a10d0e 0x1924088c29111ca) (w 0x8b40b784d50156 0x11b434381510726 0x1d2c229816b08e2 0x1d02096c021005a)) (q (w 0xdfc1c0830f1206 0xd6405f80bd1036 0x1cf403c83d1001e 0x11b446188570726) (w 0x1d1437e874308a6 0x1a9c05086e1005a 0x4b43a3802102a2 0x12a2096c02101aa)))))) (q (w 0x1d04050802d00f2 0x44405540a18dc2 0x11c40a8822d014e 0x1d2c22a816f0c92) (w 0xe941d1839d0d0e 0x8401687450726 0x1118142 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966170),(1,136905305563302),(2,517972784711065626),(4,15906488491),(5,1121528812863610958),(7,17594266599438),(8,1026919682631073939),(9,657604719695413264),(10,136903090692231),(11,114),(16,119309226369078),(18,136904701501641),(19,118761685655725),(21,8486322025807343861928),(22,12214255649),(23,50029926801430),(25,66527433523256),(26,1753174),(27,435578046347496529336510875421162837581830),(28,175925618794525),(29,11807033199944372977696),(30,109412682498185),(31,14362787926),(38,16644964442),(41,12766097217358364532767),(43,9003074082841210527932),(46,136905372663886),(47,8855464079460456964241),(48,14429650968),(60,7600878292668978028559),(65,113811735830663),(68,131951865233441),(70,2951834862555523956750),(71,136905372303390),(72,75264635318065312367788238),(75,594274089419844137426158207116),(77,126454038577185),(78,960738189015586722443776229393),(79,1360184401425981454),(80,113261912760374),(82,1121528264047124661),(83,9150517405748898758710),(84,355801964828901393),(85,3758489632),(86,10551947481161817907222),(88,117659959230487),(89,684626311486234648),(92,74962293196215709152698536),(99,132506453737632),(106,14496825501),(107,12618608887587164897302),(108,100617059246215),(113,129757136986173),(115,8412710707492306550926),(116,1085494518286573775),(118,8855405529915917942896),(119,136903694622893),(120,9150512881256066441231),(121,62129386946608),(123,132506453278873),(124,83566574952471),(125,132505044123808),(127,78617229123606),(130,856757880895007686586643243027),(132,12765556771658379026443),(134,14942272563556993163270),(135,11585037213480861949983),(136,941352388215595062),(137,8486475167988299972808),(138,125358554357967),(139,66497856761722834556936331),(140,1558358731237589022),(141,1117025214175772877),(142,702645112874147868),(144,8892398123648451731622),(146,11142617126028152455182),(150,1035927980390375478),(151,4026990624),(152,9187564032779745624237),(153,1288047087694594070),(154,1288047087694594062),(155,1288047087694561294),(156,1288046537603203086),(158,963870379506655255),(159,100949475365900790123454481),(167,125354862911633),(176,63225677144102),(177,94018043199622),(178,828762946549137542),(179,74961333749325252397432983),(180,14905419600110310195234),(181,14496800913),(182,95117554827398),(183,413),(190,194620672491619),(193,108203325485551235583762470),(196,2089335797133173826439968242941962),(197,10846928735012546469894),(198,10847144907794660253702),(199,1121528814205984984),(200,8412539555311223431340),(201,8892371099300633370793),(202,1116972430234230815),(203,113259898847265),(205,1040455770549117063),(207,100067437764751),(208,1121531013564604623),(209,175925887434784),(213,1425454),(215,126451622232094),(217,1612345298024603689),(222,66524144861216),(225,128102769434758),(226,62126433886240),(233,10994736874783114616842),(235,69823362090945329506803735),(236,11544125578),(239,8782530966338077492384473463119886),(240,960732748074441547984805347362),(241,1080943079164477470),(242,17043906764814),(243,9150666024535728586782),(245,517964540790104090),(246,616566985941785177053134708909),(247,1941675),(249,1121528812863414350),(250,424),(251,1121528813870096557),(253,1040456873080914127),(255,3288653839),(256,4242998860772970512399),(261,517972786523054127),(273,131951865233456),(274,8892357552214243418142),(279,2271877479334687806636249575604240),(280,14832697372),(284,8560329705974331482318),(288,14832697377),(289,12618117929806504124441),(292,136123914014982089956113005037780050460678),(294,1396163716931960851),(297,96768768704551),(299,136355885252788),(302,355810211233259546),(303,1035927977571672118),(308,8523229028602338467990),(309,1035907085977788447),(310,972895731307700371),(311,1085468127255675049),(312,481935193277063238),(314,132505044336782),(316,59822521210098784730594229708680224808),(321,11437526291493953937430),(343,3355787290),(344,113260167282749),(346,1441214007192518703),(350,916185041101089603360561643547),(353,145657469730896576173971670838614411132946),(359,355801964828868625),(362,104576326629737570555781151),(365,1085492868750647441),(367,101167352111273),(371,111829881547431942942285874),(372,416),(373,175925887434800),(374,12618117929805699014681),(375,10201727009),(376,175925618933792),(380,32040297801453765893636102),(390,347),(394,136904701575337),(395,1932092074401251350),(396,454633859402235799525011484646539853447182),(397,12027736546106405347334),(400,252231817850249238),(402,127008761110697),(403,124528251687765581783891993),(404,1040450275608019079),(405,58827899002906),(406,8486470661086043586694),(410,6368961373795883989432396157427758),(413,8412647638952427331729),(414,1693419987324829752),(415,83568923975735),(419,131951059927073),(420,85767141728284),(422,175932330164280),(423,1693419988130267192),(426,262466865186225991416331452422),(428,428),(432,492747478663925329136374149912835142254626),(433,1504253408134668358),(435,1657386792527921232),(437,1657386792527921200),(438,1657386792259289136),(439,125359158403281),(440,16624574865262352122691598),(441,321),(442,2066251526631850164238),(443,396364600662482975),(446,1504246261309063238),(448,1504246261309030414),(449,66528238829624),(451,30790016974870),(461,1026937277300465809),(463,4026875930),(464,3547423),(468,63225677144086),(469,116562259484750),(470,96768768704678),(472,1121521662279524497),(473,4243215057748501389391),(477,1288077324264357913),(479,63779392733266),(481,113812742430862),(493,203417369329699),(498,25841274978329),(499,125359090770065),(501,9664413729),(507,12618036865563303231567),(509,8560329705973995921551),(510,517972787932479526),(520,927827290380050463),(522,4026941466),(523,409871001766641678),(526,118211795427475),(527,517972787932512298),(530,136903627759817),(532,1441182670238515217),(533,63225945579546),(538,1121521666105114777),(539,85764054704142),(542,1558296054712647754),(543,63779392602162),(544,7600761145750876053526),(545,1558295504352788506),(547,50583642456090),(549,927820690223259670),(550,175925618802717),(552,1121521665500774557),(554,125359158263965),(556,7018560508610361091499881717309471),(557,409870998947749905),(558,10551893420373029634070),(559,86441406191725022686732313),(560,4026925088),(561,62126165319697),(562,335),(563,66528171450390),(564,17044175241230),(565,6789226010844420366362),(571,9150404794860177719312),(574,227),(575,111834013960417611940257874),(576,111230030490276790905733150),(589,6107250717),(591,13208332681419566997542),(595,58827227914266),(596,50029926801422),(597,30225580672271335360290833),(603,2454431560583041301546289728946210),(605,130875075059018910893596686),(608,891425031574052344718489354278),(612,1080943079432912926),(613,132506453254297),(614,3758358557),(615,17594266632214),(617,1117020816129196200),(618,1116992773346951200),(629,1639370192847233067),(633,14362001441),(634,517973337956999210),(644,10551929453568162258970),(659,1675405039931916340),(677,1121523865061097589),(679,5302214686),(681,1085494517749383337),(682,9187523502580377649304),(685,131948911779867),(688,75264118800224598531629260),(693,14351864145614343323654),(694,8486466158039661658246),(695,14499438098204019736582),(696,14315123789751604543522),(697,14942159955973048975366),(698,15089733908562725388294),(699,15089887040847405711394),(700,3449143),(703,3547451),(705,100617059221639),(708,1121528813669023904),(709,114912857038895),(710,3383583),(711,463901001410535438),(712,13490135185),(713,15302074513),(714,3514655),(715,1360182748198977550),(716,14499591230488700059682),(717,262473513392659557448776220682),(718,14794739135668052885538),(720,503637843795665278203456558679590902759458),(721,824241204979908742),(722,3186983),(725,75264524642109965081100456),(729,7674777888649368436870),(730,62126165450784),(731,3547439),(733,1396182408629731366),(734,3383607),(735,132505916383377),(736,16711393433),(737,1657452763560927249),(739,3547447),(740,11806461172968749006865),(742,1116976276444995614),(743,127558851551271),(745,432),(748,72846488431799447536992288),(749,2213861520664204460058),(751,3547457),(752,3187015),(753,2028448957264014187361744988487686),(755,12765628834200420999199),(757,1035926881885814886),(760,15089945614031377539106),(761,100616455241874),(762,1558358726606569498),(765,104579684274942151886290970),(766,995409880751382726),(771,3449175),(773,3514711),(775,1292583126337929242),(776,3221487645),(777,136347495178269),(778,3514715),(779,30789479956497),(781,420),(782,58830449360938),(783,58827899027503),(784,1117025214175510701),(785,222108463186019),(787,16175112400),(789,14564319433),(791,4464630027628312977433),(792,1639371844329496620),(793,26391433527334),(795,120960708771993),(796,3416427),(800,103916131229862),(801,932341339932188702),(803,64685206127272410331078795),(805,136355885293748),(807,3416435),(808,3449203),(809,247611886577231386005752512543),(814,96725502798220954324770848),(817,3449191),(818,8486475169637500330190),(824,13651626505687120887838),(828,122408203798455938494070850),(833,114363102478407),(834,8892375604000712237256),(837,1085453831522942992),(849,684627416971264024),(850,75264524664624667032158396),(854,9150670557827942711496),(868,26296202859679909463449626),(871,1085453831523016735),(879,132505111232672),(895,819754099772031030),(897,13959930009),(898,9187577528181639495814),(899,963869287847886934),(901,80273610948698),(905,116009685147786),(909,132506722214096),(911,13651626560120932646962),(914,463919145969901590),(915,972895730905047175),(917,118210788794518),(918,1044962122311327951),(919,614091105974070521880817033358),(920,136351656902713),(921,96768767647759),(924,1026939476256555165),(936,103367400792108542871592982),(937,126454307012635),(940,1558295504352788511),(941,131953543487632),(953,684596627222290455),(954,24832032869),(955,927841582420713487),(957,9187559539077065351375),(960,83568722632727),(991,1121523315976626377),(992,1085481871218172070),(993,2629919),(994,126454307012669),(995,1288079523354763286),(997,126450682552347),(1002,3088695),(1003,4888632711090444262899068058214543),(1006,3481959),(1009,544999334170386520),(1011,1121528264047395029),(1012,8523422700980246069390),(1013,8412692695292820635790),(1015,136903359135890),(1016,544997684231667760),(1017,11142297321521979711530),(1018,1441214006924009504),(1021,131951865233469),(1022,16711852216),(1024,1288079523354763278),(1025,1360145914559586318),(1026,86445796863649464919375904),(1027,113812742217870),(1028,10470162465),(1029,2629947),(1031,1044962122311065775),(1033,132505648357536),(1034,1441214007192444960),(1035,3481935),(1036,1121515068699443345),(1037,3514703),(1038,12322933991431280402446),(1040,3416379),(1042,16174932128),(1044,125358218412185),(1045,126458401448087),(1046,15302631624),(1047,87971198615630),(1048,3481903),(1049,10551947481161817915423),(1050,113813212414094),(1052,8892357585203552157872),(1053,2547999),(1055,9187564041576308662476),(1056,130304208887976),(1057,936862535235518603),(1058,262471398731836522570574807046),(1060,1121530462063755417),(1062,14315123807345938333762),(1063,3481963),(1064,132506453778641),(1065,3416411),(1066,1080943082922696719),(1067,1085492869287575764),(1068,125358218354833),(1069,136905372663992),(1070,8486466158589753491595),(1072,11806956639300933353504),(1073,175925887369248),(1074,1121521665433641105),(1076,544997684231733304),(1077,100063678767134),(1078,968374536809668746),(1079,1040432130981970062),(1081,819738701105192983),(1083,1558296054712647711),(1084,13208413754460270542886),(1085,63228831621150),(1087,13825064987),(1089,16711983288),(1090,113259563843727),(1091,3481969),(1092,113812742193290),(1095,136351656124446),(1097,1117024661197946937),(1098,13872496542763753201720),(1101,131951059410974),(1102,1080977167783157775),(1103,1360145914492403726),(1104,125358755258513),(1105,136349642858551),(1106,136351119769643),(1107,1085492868750647503),(1108,1116992772810154000),(1111,132506722099376),(1113,63225609928730),(1114,576949579437753854169768378502),(1115,1414193508939915290),(1116,1026941675212374169),(1118,8855473096552094556231),(1119,1035927976699158551),(1121,132505916866767),(1122,10469720097),(1124,131951059410991),(1125,8486470663288824971398),(1126,1062970470956474549),(1127,136349642858526),(1129,79172421369905),(1130,75264524642111064458494120),(1131,1414216051008618526),(1133,85772107784223),(1134,136904500256972),(1137,1026942225236975816),(1139,9187577558973267247304),(1141,132505044336838),(1142,132506453704913),(1143,14497194144),(1149,517963990832963606),(1150,125358889861273),(1152,199017712181283),(1153,2028466290842674116885172300431366),(1155,136903627784342),(1156,14832697374),(1158,1121528813870252208),(1159,136903090470945),(1161,136905573720217),(1162,1288047087694618646),(1164,1121528812863414441),(1165,11142315362309238030383),(1166,13577884581332616077342),(1167,963203791195251657568768147473),(1171,1085494518957400233),(1183,75264635363109006095343816),(1184,136903963369680),(1189,136904768413877),(1190,13208413754460270772294),(1191,116010826260627),(1193,2028404384168196360188290884845583),(1194,1121523315976364201),(1197,1121530463808970968),(1198,136905372786893),(1199,75264635363083714307678375),(1202,11437373169657520209951),(1203,136903694672053),(1205,1040450275608510671),(1207,10551893412126692425745),(1208,11806425144171730042905),(1210,114363102494918),(1211,127558852821031),(1212,16617114724944771795730637837180223498),(1216,113259361976353),(1218,1121528813870317752),(1219,13758603409),(1222,14905419600110645796898),(1223,10551929453568162258958),(1226,136903627743435),(1230,8486466158589753524424),(1233,1085494518957547718),(1236,1085463729074946190),(1242,132506990485703),(1246,118207567044679),(1248,127008761258150),(1258,114363102224523),(1259,1666466566462398514),(1260,810742502202146832),(1262,10551947485560401297439),(1264,9150666051479267893455),(1265,1121523315305160857),(1266,12618090910408166268998),(1268,136904500183200),(1269,932356186829086859),(1271,96218408665226),(1273,120960171901073),(1279,9150670557827942441133),(1282,98416425255046),(1283,1040432681274695830),(1284,788210208669253766),(1285,1099008064873668765),(1286,1040455773166624934),(1290,1396179110161997862),(1291,10470228001),(1295,1121528813870399654),(1296,1026939476189118621),(1302,1035947225669755014),(1305,113259361722383),(1312,131951865233435),(1315,98967590600734),(1316,8523413693231168536710),(1318,1117025214175502509),(1321,64986515114354246910296094),(1325,125358554357905),(1327,1085466478122491934),(1328,13577348635934797389872),(1329,1121528814205984944),(1330,118761215697041),(1338,113813010899089),(1344,136903225057464),(1345,8597218685024632193230),(1346,96768768655499),(1347,101167352152230),(1349,1035941169831927838),(1350,132505177284623),(1352,13208386729564038815782),(1354,3948013085180605751313),(1362,8486331036855224877224),(1363,16175112368),(1365,614091105974070521880817033383),(1366,69521130766659259036942470),(1367,4219253764885110406635521900691482),(1370,14462490573459618586630),(1373,8412526041763293757582),(1374,13355924648408021327914),(1376,7600851288121161212048),(1377,1288108665379086368),(1380,1026919682631073959),(1383,1085463728873414798),(1384,96768164479022),(1385,968374535332282392),(1386,1080943078694838302),(1388,544997681010171936),(1389,968375087236817043),(1392,1396179110161997846),(1396,1044943976342011934),(1397,828762948898177171),(1398,10469236763),(1399,1288115257482665998),(1401,16616688715104353277841031299877453839),(1402,100059182391339),(1403,792729753228730503),(1404,10469728283),(1407,1117005969499996217),(1410,3367548648892260790728930442054176270729756678),(1414,13651108582384393183287),(1416,103371643597287042329468950),(1420,411078048925814595148352666896638757109794),(1421,10847144907794660253719),(1424,932341891634380939),(1425,8523413693231168536719),(1426,14351864145615215878150),(1428,132506990280849),(1431,1026919682966642856),(1432,108203104088588605979025455),(1436,1657386792259280913),(1437,1277979),(1439,117570471175457090184601610),(1442,1288072926217846801),(1443,1026941675816779983),(1446,112443752355270242096021554),(1447,10884029392041627942946),(1448,10552186154348875866134),(1450,9187505490932324892829),(1451,1288115257482666006),(1453,122406174417886809864421391),(1455,1040450275608486038),(1458,8892371093253386789040),(1460,65289853522526062416937096),(1462,74962256293718160435437736),(1463,1414163271698866205),(1465,1360149213027319846),(1466,116010759012502),(1470,9150670554527931424966),(1476,1040432123062132782),(1478,1121515066753458342),(1479,16711983319),(1480,96768768434215),(1484,12322785372643577421855),(1486,1288047087694618638),(1487,100617193644201),(1488,117657945956491),(1489,11142090152090762821673),(1490,1121528813870317781),(1491,1121528813870252205),(1492,411078048925822023393198867443441444667426),(1498,1040455772025577647),(1500,12765664862997775466522),(1501,132502694854686),(1515,16175112399),(1517,9187564033879257505968),(1522,12766061192959392145434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387277 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce40a88025014d 0x4b4010874508ea 0x5c050c0a10222 0x2c605882ce814f) (w 0x1b62088c1510c6d 0x93c21f412d8c26 0x4ec0bc80c68287 0xd0438d855e818f)) (q (w 0x13c450582d3068a 0x1c6a0a5c1770c96 0xf8c2278309068a 0xca0a6c17906de) (w 0x157c0f8850f095e 0x192c0a5812d029a 0x13c40bb80c7081a 0x4b6118855e818f))) (q (q (w 0x4ec0bc80f71145 0x21444f440c7818e 0x5e4063813b0b12 0x23b43528856818f) (w 0x5e4229855f0a52 0x16aa0a6c2d309e2 0x6760b88a630466 0x268a0a5c14d0295)) (q (w 0x5e422a41a5936a 0x696278847d034a 0x6d620380bb08cd 0x157c29083c10285) (w 0x50e27882d3034a 0x1a343b180b10dd1 0x50c0b588c30996 0x31c0bc827707da)))) (q (q (q (w 0xfa058c1a50296 0x52c13b80b1036a 0x5340bb825707be 0x13c416981a50abe) (w 0x2ec01786f68163 0xf0421f4143880e 0x1e3c1278143007e 0x148412b83df0162)) (q (w 0x5dc13b81a50abe 0x53416984f1018e 0x246c3d540b18296 0x177c2db803b037a) (w 0x18840d582190ba6 0x31c13b80b1149a 0x101a01dc017029a 0xea400b40b196d2))) (q (q (w 0xca40e180b08287 0x2c405d81428163 0x1884288850f11da 0x5e421180271652) (w 0x9dc0bb82b309e2 0x2cec002414382e2 0x31c2e983a11586 0x52e0d580170076)) (q (w 0x5fc0b0414d82aa 0x144423e83a31492 0x13c411989ff0336 0x5340a1801708fa) (w 0x2cec06884ce8287 0x2ec5c88370829b 0x1074058806b02da 0x66c07488ed15fe))))) (q (q (q (q (w 0x52c31085110a1e 0x53401f8423004e 0x554454888f1676 0xec06384f102f2) (w 0x5c40bb82b308fa 0x5c13b8143049e 0x2c626686c6804f 0x3a613b821909a9)) (q (w 0xc2c1c081ff09a9 0x7d440b817f095a 0x9dc398847d142a 0x50e1c985d30b8e) (w 0x14440a183a30161 0x31c27880e90c42 0x2c639880170076 0x2c2013c277004e))) (q (q (w 0x5e407b40b184ee 0x2c82013c0b1004e 0xb3421540b183aa 0xec3c486d30202) (w 0x2af436540c7802e 0x1d4c15f847b059a 0x7d4459857f109e 0x15a074c24f0ba6)) (q (w 0x71c074805d0a7e 0x5e40b8802b03da 0x11f4013819d0076 0x14440638277002e) (w 0x2cc2015c4f10a1e 0x1430d87530cc6 0x143c257802b0356 0x11f4013819d0076)))) (q (q (q (w 0x31c13b84f1002e 0x1d4c0c386328057 0x8cc0d58005039e 0x67401d802b0432) (w 0x13c400b847d004e 0x2d32013c0c704ee 0x15dc32b863504f2 0xae14982950b3a)) (q (w 0xee1408b1b04fd 0x297c57586411199 0x2ed409083850a22 0x15e23e86430332) (w 0x142c2ec840d08d9 0x31e10684a510d6 0xb4459d886b0bb5 0x5fc296855f058e))) (q (q (w 0x31c28883ad114e 0x291c00b824f0dda 0x1b840138bbb0326 0x3a628283fa818f) (w 0x3a44ba84a10a25 0x11f42778121033e 0x3de09d882481d3 0x11f402b80e9018e)) (q (w 0x31e100846880af 0x902074c453142d 0x3a640480e90b22 0x4061de83d9077d) (w 0x26144ad827311a9 0x15520a1c2350466 0xa640d1414b862a 0x58618b8358829b)))))) (q (q (q (q (q (w 0xc0416382cd0259 0x2762096c4910926 0x86410f8515076a 0x123c0bc817502f6) (w 0x5b6110879b0922 0x68a0b8c58d0f8d 0x30c0b885d7025a 0x1acc1488707028a)) (q (w 0x124c4898883171e 0x5e40ba8a470f0a 0xa44552417182f6 0x175c0fc816d05d6) (w 0x5ec0ba812d02de 0x64e1c9836682ef 0x12dc475899d0f36 0x72c26c81010ece))) (q (q (w 0xcbc3cb847b0bce 0xd7c0bb81ab01b2 0x90c5dc86b30696 0x181c42988870496) (w 0x7d420a839f03d6 0xc14180861b05d2 0x4b42f587570e1a 0x5e438383c10216)) (q (w 0x1e143cf817502f6 0x5e40b887a3148e 0x189a06cc17b02ea 0x1d9c5a289d9076a) (w 0x5e40bd817517ae 0x2a1c0b3828e82ef 0x1e6c3cb818302fe 0x165430d866302ee)))) (q (q (q (w 0x5c20a824706b2 0x5d409685eb0f46 0x1e14085817902f6 0x5e406c8171148e) (w 0x8f206cc17b02ea 0x5d42868aa7076a 0x59e248848f02f2 0x120c34881470955)) (q (w 0x2e620b8c7570e1a 0xeac03b82070b9e 0x5b4183839302e2 0x1234247880f0356) (w 0x1dc4bb820682e3 0xf20bbc48f091a 0x8fc04b809902aa 0xd6a01ec17902ea))) (q (q (w 0xe344ec803d009e 0x5fc103806300d2 0x5dc3b384a50946 0x7d4418881702e2) (w 0x203c0d5816d02ce 0xc142468a4701b2 0x5e40bd8175091e 0x4b4085842a807b)) (q (w 0x5c3c2803d0e8a 0xa44235403d8dda 0x2661488a86812f 0x164a06cc0df0b05) (w 0x2bc1e740df807a 0x59e1d28a64825b 0x111422384531675 0x4541dc846d0dd2))))) (q (q (q (q (w 0x5b601e812d07fe 0x2ac1488705119d 0x11b41d282ef1136 0x5b41ef83dd1186) (w 0x4b41ff872701b6 0x514007412d815e 0xe44031807d0d46 0xffc39380af0176)) (q (w 0xf408a416d81b6 0x3a0bac38902e3 0x5de031812d0176 0x5e609d811f1011) (w 0x5b4028804b02ee 0x5d41ee83e1025a 0xa4410c837482eb 0xbbc0bbc1650422))) (q (q (w 0x5d43898163010a 0x1c9c05780bb00c6 0x4b40b680db07fe 0x5d6034800e82db) (w 0x183a0b6c16d0721 0x1a345a8817b8216 0xbbc1dc81750696 0x2ec09680db02da)) (q (w 0x5ee0bd87c682eb 0xf8408a419b8d1a 0x10f457684450246 0xc3401e83b90886) (w 0xa8403380368247 0xe8417881370266 0x1abc16585d30bbe 0x48c3aa87090f06)))) (q (q (q (w 0x1182033c2ef058e 0xe3c027806705de 0x16410982190336 0xffc3938a0900b6) (w 0xbbc0ba81ab015e 0x4b40b6834b01b6 0x212033c0bb0772 0x154389816302ee)) (q (w 0x2ec177806700c6 0xffc393812d015e 0x3b202ac16d01b6 0x28241d381ab0b6a) (w 0xffc3938291071e 0x1a8c0a280ff015e 0x1c9c09680af0176 0x19e02a80db07fe))) (q (q (w 0x15602a807d100d 0x1540b2406780ce 0x2bc1ff872700ce 0x144025817880ab) (w 0x13c02c811e8097 0x2bc02a83ce809f 0x13e0a8804e80a3 0xd418583b902c1)) (q (w 0x14602884030176 0xe942c5806908ed 0x1c1ad839080ab 0x14407280290062) (w 0xc605783cb0606 0xc8202cc17b0e81 0x1640bd878f0532 0x19e1e1821680b3))))))) (q (q (q (q (q (q (w 0x1fc32181e50025 0x2bc05d80630052 0x4e01884031112 0xa407081670109) (w 0x14405780131112 0x4e018840307fe 0x6ac0f38055001d 0x16d2014c3a3074a)) (q (w 0xa202ac6f3111e 0x4541ee84710276 0x100c05d8843007a 0xc41ff80510026) (w 0x4c20188428053 0x3ac238407d8062 0x1f408a83dd0fde 0x38401883ff0052))) (q (q (w 0x2bc0288013000e 0x13c1c84029807a 0x79a025c04b1012 0x11c4075884900b2) (w 0x238c1f083df0096 0xe741d281150746 0x2044f5838f0696 0x4c00380e10052)) (q (w 0x14401883ff0806 0xf405783b90176 0x4e01e8828800f 0x23b2014c03d1059) (w 0xf43f54031807a 0x13e01e893e8097 0x23f2028c03d11b9 0xf40084059807a)))) (q (q (q (w 0x1f601e89e88023 0x1ce2042c03d0869 0xf422a40af807a 0x39601e87e881c3) (w 0x2aaa075c03d14b5 0xf45aa40ed807a 0x45601e83e681ff 0x53a08fc03d08a1)) (q (w 0xf416d4123807a 0x53e01e8aba825b 0x132a0b1c03d0ac1 0xf442c4167807a) (w 0x5d601e8b2e82db 0x21920bbc03d0735 0xf40c84179807a 0x64601e8ac882f7))) (q (q (w 0x20fa0cdc03d0ef5 0xf4342419d807a 0x6d601e83b0834b 0x22820dbc03d0675) (w 0xf407341b9807a 0x6fe01e88d481cf 0x1cba0e0c03d168d 0xf445c41c3807a)) (q (w 0x17e01e805e839b 0x2e20edc03d1071 0xf411240b9807a 0x7b601e81fa83cb) (w 0x50a0f8c03d1441 0x314141403d807a 0xe43e18914818b 0xe020a1c14101a2))))) (q (q (q (q (w 0x12bc57441fb8632 0xcc0bf830b092e 0x1a7c14d80c505da 0xd6430585d30b8e) (w 0x31629886e70b9a 0x1e4b5800716bd 0xc3417b82f50eb1 0x26d435641ff8dc6)) (q (w 0x82621080068403 0x1d520f6c1ed08d9 0xb345b741ff83fe 0x89603183748423) (w 0xc8c00384190095 0x1aac1dd87608097 0x1da45a286928463 0xc8c1bb803e846b))) (q (q (w 0x524226423d8616 0x1041b185e28293 0x240c20b843d0886 0x7fc1e08413081e) (w 0x57c24f8710847f 0x25c097424182b2 0x90e0ff8978812f 0x4ca123caeb150d)) (q (w 0xd1a099c2811076 0x109c4f042578246 0x11945cc4259800e 0x9ce3fd812e84cb) (w 0x165413cc1fd1739 0x1bcc1ac8223073e 0x9f604487fb0daa 0x7740d68af31739)))) (q (q (q (w 0x9cc11185950496 0xd642678415073e 0x1b5437987990e32 0x29040ff80890ff6) (w 0x9ce0a286b88447 0x20c444f89530c65 0x9ca13fc1ff03ea 0x11ec3d6425784ae)) (q (w 0xa0621880e084e7 0x182c1be843907ed 0x1e9c45e83591036 0x206c0fd42838eda) (w 0x7320fdc39306b2 0x116c34b42818502 0x54414081f0850f 0x156c127813283e3))) (q (q (w 0xa260ff86788503 0x15d2145c1ff0ae5 0x7fc426428d83fe 0xa860ff856a851f) (w 0x622159c1ff0add 0x7fc582418983fe 0xb4e0ff8b5a859f 0x2c9216dc1ff167d)) (q (w 0x7fc08642e183fe 0x77e0ff81de821b 0x922161c1ff0585 0x7fc329424983fe) (w 0xbb60ff84aa85cb 0x247a01bc1ff006d 0x175c0d141ff83fe 0xbd657b83ac85e7)))))) (q (q (q (q (q (w 0x45a0cdc3a30335 0xaec102400d801a 0x16dc09a8863022f 0xd642e985950bbe) (w 0xbde36788088577 0xe7a122cb9f0489 0x6dc50b42fb81fa 0x22a20dbc13b1012)) (q (w 0x177c23081a3045a 0x26f443c43018ba6 0x1b4102430390d2 0x1f740fa406d843e) (w 0x77c2e943059522 0x39e0738472860f 0x19ea06bc0d70dcd 0x290413e43098186))) (q (q (w 0xafc02382c084fb 0x1bcc12b8088808f 0x105413d84ce8113 0x1f74328802a84af) (w 0x186c055847b0596 0x1eb40de846103ea 0xa0213dc7190f32 0xd2160c2970182)) (q (w 0xa0436480bb01ca 0x166a186c55b049e 0x1974124430f8086 0x12a42eb85c703a2) (w 0xc460b785d31166 0x1c643cc87a704f6 0xc4417243178f5a 0x1e6418b82590eda)))) (q (q (q (w 0x96623e87ad0e32 0x1e2c12c82cb025d 0xa0406682c10d72 0x93c2ad86c9006a) (w 0xa06150857084b3 0x15fc57082d9057d 0x93c30d85d30af2 0xc4622281ea8583)) (q (w 0x30614d80c10265 0x302099c269140d 0x202c0a640c1849e 0x8ec2a94269916e) (w 0xa7413381a28477 0x69c11741a38a4e 0x6f42dd82c90596 0x9740d54267829a))) (q (q (w 0xa764f781aa8537 0x85410b81bb02e9 0x8560dc8a168377 0x85210bcb3b0855) (w 0x23bc1db421581be 0x10ac16c83a8862f 0x108c09d80d48633 0x85610a82ef1012)) (q (w 0xca617781f11011 0x6aa198c07f0355 0x8841834337846e 0xa3c2f0831a860f) (w 0x6c00e83fc851f 0xcee12782848637 0x6aa1a0c1ad1745 0xb2c5d443438466))))) (q (q (q (q (w 0xd4610c83ac868b 0x1bbc37283b30dd1 0x26a40d5435d8dce 0x63414585a886c7) (w 0xcd616b833486cf 0xc945b6436995c2 0xcf43ea8a14864b 0x34419d433d895e)) (q (w 0x1e2c14386f28677 0x49c188846e850f 0x4ec4f28161081a 0xc461e083590c16) (w 0x17ea070c0e108dd 0xa640a1436f8a12 0x50e3a086cb0f1e 0xea1b8c1bb140d))) (q (q (w 0x4cc1b8403b969e 0xa940a441338332 0x2ec03181328293 0xd642ca84cf026a) (w 0x101a1bbc10b06e3 0x14e010874900a6 0x3e21bdc1b90069 0x3c63a780f101be)) (q (w 0x84413381670d99 0xd4029824f01f2 0xde427b890106de 0x18c099806b0216) (w 0x4cc07881ab0176 0x18e42ca85c70356 0x2ec031882110a6 0xd642e9825d0bae)))) (q (q (q (w 0x5bc01784a905d2 0x1162029c10b06f2 0x214c3058445081a 0xba41ac847308ea) (w 0x85427982f7076a 0x14e00b80530276 0x1b1406f87310071 0x38c1a740f180f2)) (q (w 0x1abc25782a5025e 0x59c229880f0242 0xdc40cc8aed08fa 0x21ca071c16f0cbe) (w 0xa641c3834d02ce 0x174c2ef8741049e 0xed40a986de84cf 0x77c21b868d0432))) (q (q (w 0x38c0d5807705da 0x38e2e987830e12 0x23140a281670d5d 0x77c071826683bf) (w 0x14e029878f002e 0x2112071c8850be5 0x7ac0648bb907b6 0x1cc07280350782)) (q (w 0x193c05d806300de 0xba401784a90c2a 0x2aa037c10b06b2 0xb4c0b4898d0546) (w 0xcac128824b0596 0x12a40d5857f021e 0x1dc43b583710ba6 0x14c3b2870110fe)))))))) (q (q (q (q (q (q (q (w 0xe8c3eb804a83bf 0x2ee41a5827484cf 0xba4254885300c6 0x20940858267006a) (w 0x77e23e81df06ee 0xb2c0d381d10491 0x6f44598a15019a 0x2bfc01784a904d2)) (q (w 0x21fc3b8876b0e7a 0x174c2e387650e02 0x14440cf84ac819b 0x8f44ba838f09de) (w 0xe8c0f6840d0042 0x14c0ef847d019a 0x27bc28589d4819b 0x67e0cc886f0386))) (q (q (w 0x25d20e1caaf071d 0x33400b41d18bfa 0x86411289ee819b 0x2d920efc7c10c8e) (w 0x1a3410183a70432 0x174c17681cf0b6e 0x28345da817f0356 0x1c24191847d0f12)) (q (w 0x75c0ef42038f06 0x91c008829104aa 0x2043e0870b0466 0x4844e0819f070a) (w 0x11f44938bb5101e 0x4610181990106 0xe9c193816d0d5d 0x6ac0b782ed0d1a)))) (q (q (q (w 0x1c2410180350022 0x3343b1878f0f06 0x5fc19e401180a6 0x1c506872d081a) (w 0x59c19386ae800f 0x50c4b285bd0746 0x1d8c23e8007006a 0x93c3c7829900a6)) (q (w 0x5c06680110e82 0x65c0b38410800f 0x1e003805301ee 0x4608583770535) (w 0x10c11582db0ae1 0x12a401782cb0592 0x93c20a82af05ca 0x1e84390874f0f6a))) (q (q (w 0x8ac12440538216 0x17e0a9805e819b 0x28cc06f81b90461 0x218415883710356) (w 0x174c25485950bbe 0x443b6810b06b2 0x224c12c4011800e 0x3de00380110e96)) (q (w 0x1a3c0de82cb0199 0x1e603c83010d02 0x37c07c80a101e1 0x177c038807500f2) (w 0x2a42e984a9005e 0x44085805301ee 0x114c0884053800e 0x1b2415886ab006a))))) (q (q (q (q (w 0x2bfc12782690182 0x42c02987710e7a 0x46003804d0022 0x129c0e7815d1751) (w 0x1bc14f82cb0eea 0x1fd440a80e50442 0x193c03180bb0356 0xbc1b885df0b6e)) (q (w 0x12542e982e90952 0xbe085827706f2 0x14e229815313e5 0xdc40d5827d10aa) (w 0x1b62037c10b0952 0xb1c166869b00be 0x177c0d5886100d2 0xbc2e984a906e2))) (q (q (w 0x1c008806f0216 0x12a2017c007009a 0x1d2c449830d00c6 0x1be0178011000e) (w 0xd44ee80a10d89 0xe8403182cd0096 0x1e62e984a90602 0x12c1c68be50069)) (q (w 0xd64254861500c6 0x1e41d280a18216 0x1be017801100de 0x1aba03cc4630f15) (w 0x18bc0a980c1905e 0x201c01a830b0286 0x1e4346807f0096 0x1d0414c8ad90356)))) (q (q (q (w 0xbc037878f0f16 0x46003801106f2 0xbe00880070111 0x40405d824302c1) (w 0x13cc192847908fe 0x404224404b842a 0xa3430c862502fa 0x2b4067806f8542)) (q (w 0x179c084804b0356 0xe8424a8981020a 0x193c1ed860b0ba6 0x1854221835f05d2) (w 0x13cc0f583c106b2 0xa82025c10b042a 0x4e430c801d008a 0x2ec224825102c2))) (q (q (w 0x11e423f81010a3e 0xf6c2e983a1064a 0xd6430a844306be 0x1e608581eb0782) (w 0xccc00e840f051d 0x11740b088fb0272 0x110c1af85d30742 0x7ac1e083590c2a)) (q (w 0x200c024806e803b 0x4ac06780c9040a 0x1e40d58221003a 0xf6c1af804b032a) (w 0x185432784430eea 0xd6417481eb0b6e 0xf040a080070ba6 0x854279802f0216)))))) (q (q (q (q (q (w 0x1aba017c4950022 0x12e46283eb0246 0xbe0088145005e 0x13cc068810b0631) (w 0x119c3c7406f842a 0xbc01680d100de 0xbe008821509e6 0x200c102804906a9)) (q (w 0x7409580cf0192 0x1e41af81ab0442 0x16dc30a864f0886 0x174c1ac82e903d6) (w 0x13cc1e08141092a 0x5b435c401d842a 0x1a0c188406f868e 0xd2c00e869b074a))) (q (q (w 0x193c221877507b6 0xde41ac82e90c2a 0x42c10a84f30782 0x51c0a2802f00de) (w 0x382003c0070022 0x70c1c7840d063e 0x6ac19483a500fe 0x3441a4810b018e)) (q (w 0x4ec1e08007005a 0x4410a814109e6 0xde4060802f06f2 0x4409d8145005e) (w 0x4609981aa800f 0xdaa003c007002d 0x2ea200ec4870912 0x37c4c0402f839e)))) (q (q (q (w 0x38c099406f832e 0x28cc15d40798332 0x74c14585ac80ff 0x30619281aa815b) (w 0xb2c164822b0075 0x1c403a8248818f 0xb9400782270456 0x1c606f867c801f)) (q (w 0x2dd203acbb50355 0x31c0a640c98806 0x3360e582be818f 0x664070c24702c9) (w 0xb3412b803881c7 0x3960b785d701fa 0x3c60ac8b730e31 0x4dc22081b91465))) (q (q (w 0xb0a07bc3590b2a 0xbba080c25b0146 0x42609d81f113e6 0xc0a088c2cd05f5) (w 0x2dd44a7817f0522 0x48606c88cb065a 0xba033c0670355 0xbe3d287910e22)) (q (w 0x6f414c8ad9018d 0x1e443888747049e 0x15e40b785d70f4e 0xb842b840c78c36) (w 0x92c0c4827e8267 0xcac30f81070206 0x1c843d081ab114a 0x18c430e41398f62))))) (q (q (q (q (w 0x196c5a682b709be 0xb2416585770c8a 0x1e3a0a1c61b0ca2 0x94412582c30216) (w 0x194439087a10a36 0x7a426f41478c36 0x94c260415d8396 0x15dc09c8635149a)) (q (w 0x8640a3826302ba 0x1e840d9814308c2 0x1ec423d84f70e42 0x4e630d86630f56) (w 0x6c40b0c1a70609 0x11ec09780ab0286 0xba431c813902cb 0x1c843d084f70f62))) (q (q (w 0xa2a09cc0070f56 0x4d430e8019008a 0x94415c82b7099e 0x15dc0b4865b169a) (w 0xd642ca82c90596 0x1e3a022c61b0ca2 0x68c28b83d910ee 0x37c32d86bd169a)) (q (w 0x8b4131869b0be2 0x6cc0228461028e 0x5bc2eb87210f42 0x194433183590c2a) (w 0x1120a3c47b0c36 0x51c09780ab0456 0x4e43da87b108f6 0x1c3d087210f56)))) (q (q (q (w 0x1b440b386b48273 0xa2c0328134828f 0x7fc05f80bd006e 0xde0b48571045e) (w 0x2bba032c0f915c1 0x1c9205ec16700d6 0x12640c58535003e 0x7e23d831307fa)) (q (w 0x20c4618a2d16f9 0x169c00f86ab0746 0x1a9c2cc8453006a 0x1ac4350869d00c2) (w 0x51c30d86630d6e 0x7ac01a40bf83f2 0x7443658aed063a 0x16446184450052))) (q (q (w 0x2f436383a30236 0x59c02cc0df0cfa 0xd642ca80bf017b 0x54c41240bf800e) (w 0x46e34e86ab0cf6 0x1a408d870300e1 0x6ac15d8077151a 0xa9415182d7017e)) (q (w 0xb2c16482cd0532 0xdc25c816080d3 0x1b4436086cd0d3a 0x3404340bf8da6) (w 0x144c4578213076a 0xbfc05b84d303de 0x13bc0b9845303b6 0xeb4043c0ed001b))))))) (q (q (q (q (q (q (w 0x2fc053817b05ea 0x5bc2eb84f700ca 0x186c2bc83590b2a 0x29340fc80ab0432) (w 0x2de1ac8595017a 0x2f623d81cf06c1 0x1b4c36886c10d9a 0x1a0434780bc817f)) (q (w 0x114c2df86950d26 0x6ac10f821d017e 0xb2c03480ab016e 0x4e416382cd0592) (w 0x1c174863909ee 0x84412882c280d3 0x1adc35886a101fa 0xa7c2e9857f023a))) (q (q (w 0x2de09782a3054a 0x1661ac859500b1 0x16408887331739 0x16610c83590b2a) (w 0x86c05f82790221 0x13dc05b80590356 0xa7c23083590b2a 0x21a02cc12f0546)) (q (w 0x5ec17a83ad05a2 0x29c10c8007149a 0x6ac10f868a810f 0x16422985bf010e) (w 0x4bc230814d054a 0xba42eb863900d2 0x16609c800702de 0x1a63fd846300e1)))) (q (q (q (w 0x1654088830f1739 0x13940c9408786b2 0x1b541168070816f 0x6412880ac80e3) (w 0x56c0fe81dd0086 0x44448a8b9d0422 0x174c2bf83590b2a 0xa2429087e28087)) (q (w 0x114c27284e70abe 0x474530803502d2 0x18435886a10d6a 0x62a056c6b70d72) (w 0x8c33e85a705da 0x60c06f8599129a 0x1b4c36086cd08f6 0x186c33187fb0f8a))) (q (q (w 0xa8c16b80ad0532 0x5bc32482c7054a 0x7c40858234817b 0x7aa05fc78701be) (w 0x156c3c581f10506 0x46c258836c8237 0x10342118035017e 0x54438184710726)) (q (w 0xb5c05680bd08a6 0x5bc32482a50546 0xb3416383590b2a 0x2ad2056c2cb0592) (w 0x166424c80238046 0x1fd4115818308f6 0x1b4c36086cd0962 0xda05ec7fb0f8a))))) (q (q (q (q (w 0x17c46486970452 0xde38c87990d72 0x157a08ec05f0d25 0x1034290846d016e) (w 0x4742588869112a 0x2f4229803708c6 0x197c32485d700ca 0x15e41ac859502de)) (q (w 0xb34163861b0cc6 0x2b405582cb0592 0x21a408d8034806f 0xe4c05f840d0846) (w 0x114c0a8870308e2 0xb34056803700d2 0x253201bc3590b2a 0x57411085990046))) (q (q (w 0x1a8435a847b0306 0x8e35b86b90d62 0xb0c0bf81830f21 0x9440d5820f0446) (w 0xcac0ad81c700c6 0x4445ce82110086 0xd642ca807101fa 0x174c2bf861b0cc6)) (q (w 0x86409782a3053e 0x42c235404388c2 0x8c02180a7009a 0xa4414f82a50546) (w 0xdc0978461029a 0x5bc2eb80590272 0xba431c861b0cc6 0x92c1614023800e)))) (q (q (q (w 0xde26784150146 0xc82011c023002d 0x20c0d5404381a2 0x1d44067823e809b) (w 0x16541d98313020a 0xd6430a860b1036 0x2c4420680d480b3 0x4ec0938aed10fe)) (q (w 0x8541ac860b09e6 0xf5c09581fa80cb 0x1d4408283b30622 0x1e3c3b8831303d6) (w 0x165427987210f56 0x1dd41ac86150c16 0x1a610a861b0ca2 0x9ac36881230135))) (q (q (w 0x1c600380230282 0x90403880590095 0x1dd4331814509e6 0x1a410a861b0ca2) (w 0x1bc003802300ca 0x42c02540598046 0x236a032c023028a 0x111409d81cd0212)) (q (w 0x12c10a84f303d6 0x8c0a2805900ca 0xb8c1b64023802e 0x11cc206839310d2) (w 0x12c409d845301aa 0x8dc4a585aa8097 0x2e9c486823b037e 0x106c5d240598986)))))) (q (q (q (q (q (w 0x130c02c812d0472 0x1a34138868880b3 0x19241b6822d11a6 0x11f4407406582de) (w 0x2c8c0dd8a8680d3 0x1be4b3819908fa 0x2ec436835106e9 0xa44031807b080e)) (q (w 0x2a1c0dd84ad0192 0xbc2038c19908fa 0x2b6a041c2950456 0x324256409b854e) (w 0x2b615482de8147 0x1bfa02cc47d00b1 0x15541568a6309e2 0x8418a8985007a))) (q (q (w 0x574015403d8986 0x92205bc47b02ca 0x71408380730596 0x175c0418005060e) (w 0x2dc13d407382de 0x6a40ac8366816f 0x93c5708103050a 0x2fe0948116817b)) (q (w 0x32606982f91619 0x33e586810d0c45 0x92c105843b0589 0x165a081c5d30afe) (w 0x4160d58ad51466 0x6aa08bc1990355 0x2040d5411b841a 0x1ee03d81aa8103)))) (q (q (q (w 0x16ca08ec1d50355 0x191c0d5412783f2 0x4ae52681aa8253 0x6aa096ca750355) (w 0x190c0d54135950a 0x3b607681aa8273 0x6aa0a0cacf0355 0x257c0d5414590de)) (q (w 0x58645a81aa82bb 0x6aa0b9c80f0355 0x294c0d5418385ea 0x64e13781aa8317) (w 0x6aa0a7c14f0355 0x7e4092417b82f6 0x15e02b81aa824b 0x6aa058c0b10355))) (q (q (w 0x9140d54195875a 0x6660db81aa832f 0x6aa0cfc1bb0355 0x1c40d5406980d2) (w 0x3600681aa80e3 0x6aa03cc0790355 0x1bc0d540ad815a 0x48609081aa80df)) (q (w 0x6aa0d1cac10355 0x3640d540e381c6 0xf601e81aa81b3 0x13ca082c1f90209) (w 0x5ac35f41ab842a 0x21a40f182cd081a 0x11c20b5c6f3025e 0x35609d80d501d2))))) (q (q (q (q (w 0x15342a489d71505 0x56c06982ce81d3 0x61c3f98285049a 0x16820dbc2b70363) (w 0x93c16581b10e22 0x71404185b504c2 0x16dc0b785d70442 0x186c32885d30b8e)) (q (w 0x122c242851a8363 0x70e0c38a148377 0x285416481810b41 0x70c388824f0596) (w 0x37c3c041c7856a 0x171c0218ae103c6 0x56409940438ba6 0x263c19d85090036))) (q (q (w 0x1afc2e0869e8267 0xb2c16681330397 0xa5c149833508c2 0x15fc2e383a10086) (w 0x194412781bb0ba6 0x10e02182950c36 0x1441778987142d 0x3a20e6c0d50866)) (q (w 0x6415040e98842 0x61c2c7824d050a 0x56c0e485a10ae2 0xa541498047057e) (w 0x6ac11081c705b2 0x152a00cc24f0376 0xee424e843f095e 0x2ec20484070616)))) (q (q (q (w 0x198c2e985c7050a 0xfc0e4c4270c36 0x54e0a981b483a3 0x3fe09d80ff0211) (w 0x1fcc1308295036d 0x171c2db84610156 0x56401d41098ba6 0x285416582c9034e)) (q (w 0x174c2e3812f0156 0x93c30d86510376 0x166416580468077 0x28540c685a70566) (w 0x34c06584bd0a4a 0xcc1c188210b8e 0x93c17485d3070e 0xcc20680d48067))) (q (q (w 0x1b6c13b886b0356 0x61414240338dd6 0x8841b540d581a6 0x69e014846c831b) (w 0x26144f182ad037d 0x3fc0cc4085810a 0x195423d8b4c8333 0xb8408380bd0526)) (q (w 0xe84068850912ca 0x194412785d30b8e 0x109c19f41b78c36 0xdc09788e70216) (w 0x11ec28d80450a42 0x194412781bb0a62 0x5bc2eb80830c36 0x31e06387aa8217))))))))) (q (q (q (q (q (q (q (q (w 0x198c38c80b70f4d 0x93c0dd82e90c72 0x70205bc61b0ca2 0x10c01f84210fce) (w 0x10e13b86f10046 0x1b4c469812301f1 0x1dac07282e5001e 0x9cc3d340f98de2)) (q (w 0x1ad40f886d08247 0xec377829701ca 0x3c074813c8383 0x1bbc3b480c70522) (w 0x57c091847b0076 0x194412781bb04ee 0xc6c0db40e98c36 0x48e2e983a1131e))) (q (q (w 0x148401f8425009d 0x1b4a027c51b05ce 0x1bc402180e508a6 0x1ba402988d68087) (w 0x39613b802303ce 0x48c01f84250215 0x1ba405b853104ee 0x394298804f0e12)) (q (w 0x9dc0e0804308f6 0x186c32885d30afe 0x10840484043849e 0x1c5407c87ac809f) (w 0x1bdc447816a8123 0x3a072c2770046 0x1c7c33880d10482 0x6ec3318277007e)))) (q (q (q (w 0x3e30d8651049e 0x31e13b80e5018d 0x14c4027800f016d 0x146c1dc8521018e) (w 0x6ec04880e90a3e 0x10c30d8651049e 0x10e163805e801f 0x5bc2eb814d0ded)) (q (w 0x19c40e68022809f 0x186c32881ab049e 0xa440e8400f801e 0x71c35b81b1030e) (w 0x175c13b87ad0f4a 0x93c0dd85c702de 0x174c30d800f0ca2 0x2b644b887b10a62))) (q (q (w 0x3c0b785d70f5a 0x246c16b8a1480bf 0x246127861f030e 0x5a40c2810d0001) (w 0x2443d3808316e6 0x187c07882c90596 0x6ec02f81cf000a 0x16dc0b785d7049e)) (q (w 0x186c32885d30b8e 0xa640e1405f801e 0x175c3d687a50032 0x174c2bf85c702de) (w 0x17c007861b0ca2 0x24445f82c08033 0x17c0d58019039e 0x174c2e385b704ee))))) (q (q (q (q (w 0x6c05e400f801e 0x3444c78509020e 0x1c44740198676 0x6e24a803b04ee) (w 0x7b400c84330d3d 0x9dc1048171007e 0x1943fd405f892a 0xee420282170616)) (q (w 0xe4c29084af087e 0x153423880df02a2 0x184014846d0a92 0x93c23e87bf0842) (w 0x15342e1867e80c3 0x1a7c372843301be 0x18401f80190de6 0x5bc324827700be))) (q (q (w 0xa5c2e985c70742 0xec148801b0ffa 0x1bda01dc00f092a 0x73404480070066) (w 0xce01d800f092a 0x12406584db0191 0x185445983191772 0xf041ed8b0d06b2)) (q (w 0xee30d86510356 0x2003c00700a9 0x1263d686f3021e 0x72a02ac15b01e1) (w 0xb3416585a100e6 0x1fd40e289710526 0x14c40b785d70106 0x186c328824f0376)))) (q (q (q (w 0x15fc24a824f0092 0x15413b800f000e 0x1e01985d30b6e 0xb2c06581810501) (w 0x1041608b730592 0x1e24067803a8083 0xee0d5861b0ca2 0x1430f80411005)) (q (w 0x16dc110803b039e 0x35430d86510376 0x6ac2e985c7049e 0xb7405f86f28077) (w 0xec3d680050c3e 0x3c24a8055049e 0x1c01985d30b6e 0x2a0418b4005802e))) (q (q (w 0x5fc10c8194800f 0xce2dd81bd001f 0x1eac23d802b02c9 0xb2c01987b10e42) (w 0x8c01384f7009e 0x18e433185d30b8e 0x186c32881bb05d2 0x6e00d8005049e)) (q (w 0x3142bf816711ad 0x6c10a86e90ba6 0x93c00280230dee 0x114c2df401b802e) (w 0xee33f86bf0067 0xea020c5c9089a 0x1ba4372849b00da 0x16dc020813b104a)))))) (q (q (q (q (q (w 0x73c0b785d30bae 0x9dc44786f70de2 0x6e00d80050046 0x2aa015c0cd0055) (w 0x171c0138a15001e 0xaa007c0050ba6 0x174c2bf847b0286 0x6ec17486390cc6)) (q (w 0xa5430d8651049e 0xa8416b80468057 0xfc069824d0212 0x1c5435b81e10392) (w 0x9dc0c38091050a 0x174c2bf85c70b6e 0x186c328824f0376 0x1f1201dc2970522))) (q (q (w 0x61c09786930066 0x1450a800f0852 0x174c2e3816f0bae 0x106210885a801f) (w 0xac165836908c1 0x34400c813302b2 0x15fc2e383a10676 0x194412781bb0ba6)) (q (w 0x23c14a82930c36 0x13dc13b8041007e 0x3c1488005004e 0x187a00cc01b0a62) (w 0xec3d28147059a 0x93c00782970032 0x3e00b801b000a 0x257402880850295)))) (q (q (q (w 0x9c13b800f0986 0x6a002c01b000a 0x4c2002c005039a 0xcdc36f400f8686) (w 0x59c4044019876a 0x11f406086e08037 0xda013c023000a 0xaf45dc402b8366)) (q (w 0x186c32883590c2a 0xee1e082e90c72 0x5ea01fc1b30089 0x10b407a40478162) (w 0xaac05a8093012a 0x2e840ba819702ee 0xa74568811d13aa 0x28340568011028a))) (q (q (w 0x21a008c11708fa 0x4bc0ee822b04b6 0xb340888461082a 0x13ec24c404981fa) (w 0x201c1a5830b09ba 0x8b4343812d0662 0xba430886630c72 0x1b143a3847b0c36)) (q (w 0x1d2c3a48017014e 0x7c435f404f800a 0x13240f182cd119e 0x5fc18580670662) (w 0x11ec3318a910932 0x1bbc379861b0962 0x17e01186f70de2 0x1441ad80ef008d))))) (q (q (q (q (w 0xbf44ca832e808f 0x53c1c7838d008e 0x2b402680a50336 0x10940cd81a6808f) (w 0x14840ae40618842 0x11ec1488519048e 0x1bc437781e30272 0xf0430d84a90ca2)) (q (w 0x18c0008061006a 0x13c02f80470662 0x13e5568888808f 0x2022023c047002d) (w 0x39a02fc6f30096 0x192402f83a50662 0x8c37b86ef02de 0x11e023813b0332))) (q (q (w 0x1bf4230822b006d 0x3f400b80050e86 0x1b14166874b0dc2 0xde0028749014e) (w 0x17e09b88010ee5 0xdc032c47d0181 0x55c23a406d808e 0x38c1558543015e)) (q (w 0x5cc1988081070a 0x13423e801100ea 0x11c0368025006e 0xb40cc80648023) (w 0x4602380050022 0x14012c02100b9 0x441bc80170046 0x80201bc0050dc2)))) (q (q (q (w 0xe3c1a584dd09ca 0x6ba023c3a304ea 0xbc427a82b70a66 0x126410c84e510c6) (w 0x2e418588af0a1a 0x4ac0ec819316fa 0x5bc2eb83a30dee 0x11c040861b0cc6)) (q (w 0x1bbc23d82e90c72 0x8c00880370de2 0x5844a58190808f 0x28b402d806706c6) (w 0x44026856d009e 0xd5c04d85a2809f 0x3c1c6882b029e 0x67420d8399106a))) (q (q (w 0x3e0268011009e 0x143408d854301c1 0x3c5ed885d09de 0x18ac1d1806102c6) (w 0x4402683790016 0x3e01b8047015a 0x5a023cb9d0d39 0xa402b400f801e)) (q (w 0x8c08b89c10022 0x11f414e800f006e 0xa60078037022e 0xa409a850b0251) (w 0x11f40b98a0d1382 0xdc00781170022 0xa423e8a1e8053 0xdc00781170022))))))) (q (q (q (q (q (q (w 0xa61d180e6801f 0x11cc17784311211 0x441d180191026 0x664011800f0276) (w 0x14370400f801e 0x1c0c35f40118046 0x1fc430888cf0726 0x1bdc37782210b6a)) (q (w 0x3c00cc0230de6 0x12c0098a16806f 0x4ec37986f70dde 0x8c01b816f0c92) (w 0xc9c1bd867e806f 0x59c467869f0c2e 0x12e0b780230dee 0x1a7c10f816d0cfd))) (q (q (w 0x1afc166814910c6 0x1bdc00783a30096 0x12e011816f0bae 0x18c04f404d806e) (w 0x8c378802901f6 0x174c2db813b006e 0x13aa014c04d001e 0x14cc0c680f306ca)) (q (w 0x1894322817d0a36 0x194458c8577056e 0xb2c15186490b6e 0x5bc2e9861b0592) (w 0xde11081c50b6a 0x16d42db82c90689 0x13611085d3038a 0x1bac36d84950de6)))) (q (q (q (w 0x3c02586f1039e 0xa601180050052 0x4c1778053142d 0xd02009c0290276) (w 0x7142da80450b6e 0x1d0c37e825f0ba6 0x14c400b8749005a 0x3c57a874b0026)) (q (w 0x12540264029800a 0x1bf457a80290097 0x1d2c370802d0e86 0x92014c00f000a) (w 0x14009801706f2 0x3fc48740258052 0x2b0c0bc86d28053 0x112027c013001e))) (q (q (w 0x16dc0e7847b0682 0x154017804f0ba6 0xb3416482cb0eea 0x16d432785950b6e) (w 0xba41ac85d3038a 0x4c298800500c2 0x2017c00f0442 0xa443fe81710142)) (q (w 0x3c009802f0b6a 0x1a5c0bc827c8003 0x4c3d6878b152a 0x600b8001001e) (w 0x193c0c482510a3d 0x13a41a981030782 0x107c01a82e90c66 0x1bbc030887b09ea))))) (q (q (q (q (w 0x1bcc11086eb0026 0x1ba400786f1039e 0x1b6c025402f8002 0x1bcc002802f0dd6) (w 0x400786f1039e 0x5fc5434001802e 0x4c0148000805f 0x7dc0d0855e8003)) (q (w 0x25540c884f1174e 0x18ac0d2847d143e 0x130c1bc800b1296 0x20d404581268053) (w 0x1845ed8051145a 0xe8c1bc800b104a 0x4c01280150002 0x4c0128029001e))) (q (q (w 0x28140c540018002 0x45c06c80a3080e 0xd7406f85cc8017 0x7d43ee8121006a) (w 0x12c459c867f0022 0x5bc32486e50dee 0x8c37980010dde 0x5240dc86be801f)) (q (w 0x3c05d80d715a6 0x19243058b390cfe 0x5bc1ac84b10bae 0x1bbc37b86e50de6) (w 0x3e00880230002 0xb343ee847b0055 0x175c02480fd0072 0x1d1c0b786c503ea)))) (q (q (q (w 0x1bf43a186e1014e 0x1243694011800a 0xff422987950de2 0xc2c19c817f1282) (w 0x10245ba83c70226 0x3642108907065a 0x4e000800f0022 0x11142298b570231)) (q (w 0x1f9c1e686651282 0x185400980bb01ba 0x442e983590742 0x4e00784210002) (w 0x25c34981b90f89 0x1f2c00087690152 0x4e00880130dde 0x118c23d803f08c1))) (q (q (w 0x1d94344876b045a 0x560fa87dd0e02 0xff40528291005d 0x437881e31516) (w 0xb3406f869c804b 0x2d5c59d80c3012e 0xa62e983a102a6 0x1ba40a98af90be9)) (q (w 0x185401a80110052 0x3c000801306b2 0x1a3416a86948057 0x14c40008015027e) (w 0xd6430a81f5102e 0xd4008802b004a 0x8d200ac00f0026 0x5437787cb0052)))))) (q (q (q (q (q (w 0x4c01a85d30742 0x4600780010022 0xa1c04b81530ff5 0x1d2c379876d0ab6) (w 0x3c00080050022 0x1734434400f802e 0x452008c6f7119e 0x4600885911212)) (q (w 0x1fa009c019001d 0x5600780011192 0x9f412e82b10389 0x400a81531676) (w 0x207200ac00f0026 0x19fc2408125092e 0xb3435f81531466 0x1b943798221038a))) (q (q (w 0x20c440b80150dde 0x400981f5110e 0x1ff4075400f801e 0x4e2da829100fa) (w 0x40200ac027001d 0x133c20a812f0456 0x12407e82cd0c22 0x1d2c05386e10d8a)) (q (w 0x6600286fd0e86 0x1c4005807b033d 0x11f45c6806f150e 0x3c08b80010006) (w 0x1d6c04c80aa8007 0x403c81a30432 0xc0078019022e 0x1bd2001c0150032)))) (q (q (q (w 0x125402681cf006e 0x1437b86eb0db6 0x1bcc001800f0046 0x55434e400b8046) (w 0x81c51981530026 0x20c400083e50352 0x4e2da822103ea 0xadc00985a1002d)) (q (w 0xb2416682cb039e 0x1540e2801d009a 0x3c24a80050442 0x7d441888870a62) (w 0xc005861b0ca2 0x9f40a984ba801f 0x42e986f3113a 0xe001800b001e))) (q (q (w 0x2e22f8077008d 0x8c37780110355 0x192448e400f8006 0x4372816f001e) (w 0x8c37b86ef0962 0x233c02182ea801f 0xc0b785d7142e 0x9c11080df0046)) (q (w 0x4140344011801e 0x7d40798831095e 0x4444d867f072a 0xb400086e5001e) (w 0x1bcc01180050006 0xfa440c400f8046 0x285c2198913022a 0xaac0034011836a))))) (q (q (q (q (w 0x2024177811f0866 0xb4007813b0002 0x4ec00880050006 0x14001802d001e) (w 0xa003c1670007 0x34076400f8066 0x18840c1819502f6 0x2ac0978219058e)) (q (w 0x1b840018007119e 0x185a006c023000a 0x340b38011919e 0x8c007867f0006) (w 0x8640d18078801b 0x1b8408b800105e2 0x1c4678373000a 0x36011800d001e))) (q (q (w 0x19fc00680070021 0x792003c023001e 0xc2c395400d82aa 0x5fc01a83fd01b6) (w 0x4ac3788195003e 0x7d43ee86ef0dca 0x169423082190546 0x1b84006867f013a)) (q (w 0x1bac37b8003000a 0x233c36d816f0bae 0xb340118001025e 0x2e24230400f802e) (w 0x1afc00782cd025e 0x1401186e1000e 0x87c006867e801f 0x8c166800308c2)))) (q (q (q (w 0x1afc166812f119e 0x1e011800f000e 0x8c001800d0035 0xcc50b400d800e) (w 0x1c001800d05de 0x96c4b7822e800f 0x10541d081dd035a 0x174c088812f08c2)) (q (w 0x1cf436280fd059a 0x400286fd0e86 0x216a006c00309ee 0x59c006800f8556) (w 0x4600384330006 0x1cf436280fd04b9 0xc0b38001000a 0x1c0088433001e))) (q (q (w 0x29c006400f8006 0x7cc001400d800a 0x114c4a040118842 0x112c05d832c8027) (w 0x4c018826d01b2 0x1084001800102a6 0xcdc4208b28802b 0xb3433e814112ce)) (q (w 0x2bbc04b896f00c6 0x24642e983a115da 0x3400880150006 0x8c2006c0070842) (w 0x174c1d0800110fe 0x66184844a802b 0x50419b80091651 0x17c031806b0032)))))))) (q (q (q (q (w 0x174c1d08001002a 0x340078003006a 0x1cf441988728013 0x4a006c001000a) (w 0x1dc1328aef0726 0x1654007800d0022 0x2ec204830b06b2 0x1084004800101ee)) (q (w 0x54c059400d800e 0x1dc005845f0576 0x1a22005c3590b2a 0x1d9440282ed02a6) (w 0xd642ca800b0e02 0x3401a80070002 0x592004c00f0012 0x13dc02086f10522))) (q (q (w 0xc37586db0a62 0x2417486390dde 0x1ba2005c017000e 0x1bc443d854f0076) (w 0x1bbc00b80010dca 0x26004800b006a 0x130c00280690079 0xa44179400b8006)) (q (w 0xb345ce89850b1a 0x29c3bb86c50042 0x2c0018001000a 0x63c27881be800b) (w 0x252c4ae80511232 0x1c00480050986 0x232002c0170006 0x19fc5198393043e)))) (w 0xc0478059174e 0x2400580010dca 0x1437a8005000e 0x7039a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h29 h31 h32 h55 h59 h61 h79 h95 h96 h97 h112 h123 h125 h126
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2387277 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1141,Z2205,Z3703⟩,⟨Z342,(R (R Z1364 u31 31) u59 59),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3898⟩,⟨(R u29 Z628 29),(R u98 Z1737 98),(R Z2883 u55 55),Z3993⟩,⟨Z922,(R Z1983 u55 55),Z3341,Z4122⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1191 32),(R u112 Z2255 112),Z3765⟩,⟨(R u1 Z417 1),(R u32 Z1411 32),Z2630,Z3920⟩,⟨Z721,Z1780,Z2965,Z4013⟩,⟨Z966,Z2044,Z3495,Z4149⟩⟩,⟨⟨(R u1 Z205 1),(R Z1232 u96 96),(R Z2300 u61 61),Z3809⟩,⟨Z518,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2673,Z3941⟩,⟨(R u32 Z780 32),(R u98 Z1836 98),Z3112,(R Z4040 u109 109)⟩,⟨(R u82 Z1011 82),Z2076,Z3575,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1299 18),(R u63 Z2401 63),Z3860⟩,⟨(R Z559 u79 79),(R u32 Z1622 32),(R (R Z2724 u55 55) u61 61),(R Z3964 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),(R u63 Z3235 63),Z4103⟩,⟨(R u18 Z1082 18),(R u98 Z2152 98),Z3620,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1155 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3721⟩,⟨Z384,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3906⟩,⟨Z633,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2901,(R Z3997 u109 109)⟩,⟨Z936,(R (R Z2005 u111 111) u119 119),Z3456,(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1199 32),(R u112 Z2261 112),Z3787⟩,⟨(R u65 Z440 65),Z1429,(R Z2644 u123 123),Z3926⟩,⟨Z726,Z1792,(R u126 Z3003 126),Z4023⟩,⟨(R u18 Z972 18),(R u112 Z2051 112),Z3505,(R Z4155 u121 121)⟩⟩,⟨⟨(R u1 Z213 1),(R u29 Z1236 29),(R (R Z2355 u48 48) u62 62),Z3826⟩,⟨Z525,(R u32 (R u29 Z1501 29) 32),Z2681,Z3950⟩,⟨(R u32 Z789 32),Z1850,(R (R Z3120 u123 123) u128 128),(R Z4045 u117 117)⟩,⟨(R u29 Z1025 29),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3589,(R u29 Z1025 29)⟩⟩,⟨⟨Z308,(R u82 Z1316 82),(R u112 Z2476 112),Z3868⟩,⟨Z590,(R u32 (R Z1627 u31 31) 32),Z2757,(R (R Z3971 u79 79) u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),(R u63 (R u32 Z3273 32) 63),Z4108⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),Z3637,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1177 u95 95) u119 119),Z2227,Z3737⟩,⟨Z394,Z1394,(R u98 (R u82 Z2586 82) 98),Z3911⟩,⟨Z640,Z1754,(R (R Z2909 u119 119) u128 128),Z4005⟩,⟨Z948,(R (R Z2010 u111 111) u119 119),Z3463,Z4141⟩⟩,⟨⟨(R u65 Z129 65),Z1211,(R u112 Z2267 112),Z3795⟩,⟨(R u65 Z452 65),(R Z1441 u96 96),Z2652,Z3932⟩,⟨Z739,(R u34 Z1800 34),Z3071,Z4028⟩,⟨(R u18 Z983 18),(R u112 Z2055 112),Z3539,(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),(R u29 Z1254 29),(R u112 Z2370 112),Z3837⟩,⟨Z531,(R u126 Z1545 126),Z2696,Z3955⟩,⟨(R u112 Z816 112),Z1867,(R u126 (R u125 Z3208 125) 126),Z4079⟩,⟨(R u29 Z1043 29),Z2117,Z3595,(R u29 Z1043 29)⟩⟩,⟨⟨Z315,(R u82 Z1325 82),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3882⟩,⟨Z615,(R u32 (R Z1631 u31 31) 32),(R u126 Z2794 126),(R (R Z3976 u79 79) u117 117)⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z3321,Z4112⟩,⟨(R u82 Z1113 82),Z2174,Z3644,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1182,(R u112 Z2250 112),Z3742⟩,⟨Z402,(R u32 Z1401 32),(R (R Z2615 u55 55) u59 59),(R Z3915 u121 121)⟩,⟨Z671,Z1768,(R (R Z2933 u59 59) u61 61),Z4009⟩,⟨Z961,Z2040,Z3488,Z4145⟩⟩,⟨⟨(R Z188 u66 66),Z1224,Z2281,Z3803⟩,⟨(R Z510 u66 66),(R u29 Z1453 29),Z2656,Z3936⟩,⟨(R Z750 u31 31),(R u98 Z1826 98),(R Z3093 u59 59),Z4032⟩,⟨(R u82 Z1000 82),Z2064,Z3546,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1288,(R u63 Z2394 63),Z3848⟩,⟨Z546,(R u32 Z1618 32),Z2710,Z3959⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1899 u97 97) u109 109) u117 117),(R u126 (R u125 Z3212 125) 126),Z4091⟩,⟨(R (R Z1074 u93 93) u117 117),(R u34 Z2134 34),Z3616,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨Z323,Z1343,Z2488,Z3886⟩,⟨Z619,(R u34 (R u1 Z1669 1) 34),Z2871,Z3981⟩,⟨(R u82 Z912 82),Z1958,Z3333,Z4118⟩,⟨Z1129,(R Z2193 u59 59),Z3684,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1151 u31 31) u55 55),Z2211,Z3716⟩,⟨Z345,(R (R Z1366 u31 31) u59 59),Z2541,Z3899⟩,⟨(R u29 Z630 29),(R u98 Z1739 98),(R Z2884 u55 55),Z3994⟩,⟨Z924,(R Z1984 u55 55),Z3385,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z104 1),Z1192,(R u112 Z2256 112),Z3773⟩,⟨(R u1 Z420 1),(R u32 Z1412 32),(R (R Z2641 u119 119) u123 123),Z3921⟩,⟨Z722,Z1789,Z2968,Z4014⟩,⟨Z967,(R u112 Z2045 112),Z3496,Z4150⟩⟩,⟨⟨(R u1 Z206 1),(R Z1233 u96 96),(R Z2302 u61 61),Z3813⟩,⟨Z519,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2678,Z3943⟩,⟨Z782,(R u98 Z1837 98),Z3117,Z4042⟩,⟨(R u82 Z1012 82),Z2077,Z3577,(R u82 Z1012 82)⟩⟩,⟨⟨Z300,(R u18 Z1303 18),(R u63 Z2402 63),Z3861⟩,⟨(R Z560 u79 79),(R u32 Z1623 32),(R (R Z2726 u55 55) u61 61),(R Z3967 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4104 u109 109)⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3632,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1156,(R (R Z2222 u111 111) u123 123),Z3722⟩,⟨Z387,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3907⟩,⟨(R u29 Z634 29),Z1746,Z2904,(R Z3998 u109 109)⟩,⟨Z938,(R Z2006 u111 111),Z3458,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1200 32),(R u112 Z2262 112),Z3789⟩,⟨(R u65 Z441 65),Z1430,(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨Z729,(R Z1794 u97 97),(R u126 Z3004 126),(R Z4024 u109 109)⟩,⟨(R u18 Z974 18),(R u112 Z2052 112),Z3521,Z4156⟩⟩,⟨⟨(R u65 Z221 65),(R u29 Z1242 29),(R u126 (R u112 Z2367 112) 126),Z3829⟩,⟨Z528,(R u32 (R u29 Z1502 29) 32),Z2682,(R Z3951 u109 109)⟩,⟨(R u32 Z791 32),Z1852,(R Z3121 u123 123),Z4046⟩,⟨(R u29 Z1032 29),(R (R Z2112 u97 97) u109 109),Z3591,(R u29 Z1032 29)⟩⟩,⟨⟨Z309,(R u82 Z1319 82),(R u112 Z2479 112),Z3875⟩,⟨Z597,(R u32 (R Z1628 u31 31) 32),(R Z2778 u62 62),(R Z3973 u79 79)⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z3317,(R Z4109 u117 117)⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),Z3639,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1179 u95 95) u119 119),Z2231,Z3738⟩,⟨Z398,(R u32 Z1395 32),(R u98 (R u82 Z2587 82) 98),Z3912⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z1763,(R (R Z2910 u119 119) u128 128),Z4006⟩,⟨Z950,Z2011,Z3464,Z4142⟩⟩,⟨⟨(R u65 Z130 65),Z1212,(R u112 Z2268 112),Z3799⟩,⟨Z497,(R Z1442 u96 96),Z2653,Z3933⟩,⟨(R Z747 u31 31),(R u34 Z1801 34),Z3086,(R Z4029 u117 117)⟩,⟨(R u18 Z985 18),Z2056,Z3540,(R Z4162 u121 121)⟩⟩,⟨⟨(R u65 Z232 65),Z1259,(R u126 (R u112 Z2371 112) 126),Z3841⟩,⟨Z532,(R u126 Z1546 126),Z2697,(R Z3956 u117 117)⟩,⟨(R u112 Z818 112),Z1872,(R u126 (R u125 Z3209 125) 126),Z4081⟩,⟨Z1046,(R u34 Z2122 34),Z3596,Z1046⟩⟩,⟨⟨Z317,(R u82 Z1329 82),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3883⟩,⟨Z616,(R u34 (R u1 Z1663 1) 34),Z2795,(R Z3977 u79 79)⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3325,(R Z4114 u109 109)⟩,⟨(R u82 Z1114 82),Z2179,Z3670,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1184 32),Z2252,Z3745⟩,⟨Z403,Z1404,(R (R Z2616 u55 55) u59 59),Z3916⟩,⟨Z694,Z1769,(R (R Z2934 u59 59) u61 61),Z4010⟩,⟨Z962,Z2041,Z3489,Z4146⟩⟩,⟨⟨(R Z190 u66 66),Z1227,Z2294,Z3805⟩,⟨Z512,(R u29 Z1455 29),Z2664,(R Z3937 u121 121)⟩,⟨Z777,(R u98 Z1827 98),(R Z3094 u59 59),Z4036⟩,⟨(R u82 Z1007 82),Z2065,Z3553,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1290 18),(R u63 Z2396 63),Z3849⟩,⟨Z548,(R u32 Z1619 32),Z2719,(R Z3961 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1903 u97 97) u109 109) u117 117),(R u126 (R u125 Z3213 125) 126),Z4095⟩,⟨Z1076,(R u98 Z2145 98),Z3617,Z1076⟩⟩,⟨⟨Z329,Z1344,Z2499,Z3895⟩,⟨Z620,(R u34 (R Z1729 u2 2) 34),Z2872,Z3982⟩,⟨(R u82 Z914 82),Z1971,Z3335,(R Z4119 u117 117)⟩,⟨Z1130,(R Z2195 u59 59),Z3686,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1153 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3718⟩,⟨(R Z347 u79 79),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨Z631,(R u98 Z1740 98),Z2897,Z3995⟩,⟨Z934,Z1991,Z3432,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1196 32),Z2257,Z3774⟩,⟨(R u1 Z421 1),(R u32 Z1413 32),(R (R Z2642 u119 119) u123 123),Z3922⟩,⟨Z723,Z1790,Z2969,Z4020⟩,⟨Z970,(R u112 Z2046 112),Z3498,(R Z4153 u117 117)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1234 u96 96),Z2329,Z3817⟩,⟨Z522,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2679,Z3944⟩,⟨(R u32 Z783 32),(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),Z4043⟩,⟨Z1021,Z2086,Z3578,Z1021⟩⟩,⟨⟨Z302,(R u18 Z1305 18),(R u112 Z2472 112),Z3864⟩,⟨(R Z564 u79 79),(R u32 Z1624 32),Z2753,(R Z3969 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),(R u63 Z3269 63),Z4106⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3633,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1161,Z2223,Z3724⟩,⟨Z388,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),(R Z3908 u109 109)⟩,⟨(R u29 Z637 29),Z1751,(R (R Z2906 u119 119) u128 128),Z4002⟩,⟨Z940,(R (R Z2008 u111 111) u119 119),Z3460,(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1202 32),Z2265,Z3791⟩,⟨(R u65 Z446 65),Z1436,(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨Z735,(R Z1795 u97 97),(R u126 Z3010 126),Z4026⟩,⟨(R u18 Z981 18),Z2053,Z3524,(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z226 65),(R u29 Z1247 29),(R u112 Z2368 112),Z3830⟩,⟨Z529,(R u32 (R u29 Z1503 29) 32),Z2690,Z3953⟩,⟨(R u32 Z794 32),Z1854,(R (R Z3122 u123 123) u128 128),(R Z4047 u121 121)⟩,⟨(R u29 Z1037 29),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3593,(R u29 Z1037 29)⟩⟩,⟨⟨Z310,(R u82 Z1322 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3880⟩,⟨Z608,(R u32 (R Z1629 u31 31) 32),(R Z2779 u62 62),(R Z3974 u79 79)⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z3318,Z4110⟩,⟨(R u82 Z1107 82),Z2170,Z3641,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1180 u95 95) u119 119),Z2232,Z3739⟩,⟨Z399,(R u32 Z1399 32),Z2594,(R Z3913 u117 117)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1764,(R Z2911 u128 128),(R Z4007 u117 117)⟩,⟨Z952,Z2021,Z3465,(R Z4143 u117 117)⟩⟩,⟨⟨Z173,Z1215,Z2269,Z3800⟩,⟨Z501,(R Z1446 u96 96),Z2654,Z3934⟩,⟨(R Z748 u31 31),(R u34 Z1802 34),Z3091,Z4030⟩,⟨(R u82 Z997 82),(R u112 Z2057 112),Z3542,Z4163⟩⟩,⟨⟨(R u65 Z233 65),Z1264,(R u126 Z2374 126),Z3842⟩,⟨Z541,(R (R Z1547 u93 93) u96 96),Z2699,Z3957⟩,⟨(R u112 Z821 112),Z1875,(R u126 (R u125 Z3210 125) 126),(R Z4083 u109 109)⟩,⟨Z1052,(R u34 Z2125 34),Z3613,Z1052⟩⟩,⟨⟨Z318,Z1337,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3884⟩,⟨Z617,(R u34 (R u1 Z1666 1) 34),(R Z2802 u117 117),(R (R Z3978 u79 79) u121 121)⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3327,Z4116⟩,⟨(R u82 Z1115 82),Z2185,Z3682,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1187 32),Z2253,Z3756⟩,⟨(R u1 Z411 1),(R u32 Z1406 32),(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨Z695,Z1777,(R (R Z2935 u59 59) u61 61),(R Z4011 u121 121)⟩,⟨Z963,(R u112 Z2042 112),Z3491,(R Z4147 u121 121)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1229 u96 96),(R Z2297 u61 61),Z3806⟩,⟨Z513,(R u29 Z1464 29),Z2665,Z3938⟩,⟨Z778,(R u98 Z1828 98),(R Z3096 u59 59),Z4038⟩,⟨(R u82 Z1008 82),Z2067,Z3572,(R u82 Z1008 82)⟩⟩,⟨⟨Z244,(R u18 Z1293 18),(R u63 Z2398 63),Z3854⟩,⟨Z554,(R u32 Z1620 32),(R (R Z2721 u55 55) u61 61),(R Z3962 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,(R u126 Z3220 126),(R Z4097 u121 121)⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),Z3618,(R u18 Z1077 18)⟩⟩,⟨⟨Z330,Z1349,Z2511,Z3896⟩,⟨(R u29 Z621 29),(R u98 Z1735 98),(R Z2880 u55 55),Z3983⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1979 u55 55),Z3337,Z4120⟩,⟨Z1132,(R Z2196 u59 59),Z3688,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1154 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3719⟩,⟨(R Z348 u79 79),Z1375,(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨(R u29 Z632 29),(R u98 Z1742 98),Z2898,Z3996⟩,⟨Z935,Z1997,Z3441,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1197 32),Z2259,Z3784⟩,⟨(R u1 Z424 1),Z1424,(R Z2643 u119 119),Z3923⟩,⟨Z725,Z1791,(R Z2991 u62 62),Z4022⟩,⟨(R u18 Z971 18),Z2047,Z3500,Z4154⟩⟩,⟨⟨(R u1 Z211 1),Z1235,Z2336,Z3823⟩,⟨Z524,Z1500,Z2680,Z3949⟩,⟨(R u32 Z785 32),(R u98 Z1841 98),(R (R Z3119 u123 123) u128 128),Z4044⟩,⟨Z1023,Z2094,Z3579,Z1023⟩⟩,⟨⟨Z305,(R u18 Z1306 18),(R u112 Z2474 112),Z3866⟩,⟨Z588,(R u32 Z1625 32),Z2756,(R Z3970 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),(R u63 (R u32 Z3271 32) 63),Z4107⟩,⟨(R u18 Z1088 18),(R u98 Z2158 98),Z3635,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1176 u95 95),Z2226,Z3735⟩,⟨Z393,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3910⟩,⟨(R u29 Z638 29),Z1752,(R (R Z2907 u119 119) u128 128),Z4004⟩,⟨Z941,(R (R Z2009 u111 111) u119 119),Z3462,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1205,(R u112 Z2266 112),Z3792⟩,⟨(R u65 Z447 65),Z1440,Z2647,(R Z3930 u109 109)⟩,⟨Z737,(R Z1796 u97 97),(R Z3015 u121 121),Z4027⟩,⟨(R u18 Z982 18),(R u112 Z2054 112),Z3536,(R (R Z4159 u117 117) u121 121)⟩⟩,⟨⟨(R u65 Z227 65),(R u29 Z1248 29),(R u126 (R u112 Z2369 112) 126),Z3835⟩,⟨Z530,(R u32 Z1512 32),Z2691,Z3954⟩,⟨Z814,Z1866,(R Z3123 u128 128),Z4048⟩,⟨(R u29 Z1038 29),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3594,(R u29 Z1038 29)⟩⟩,⟨⟨Z314,(R u82 Z1323 82),(R u112 (R Z2483 u111 111) 112),Z3881⟩,⟨Z613,(R u32 (R Z1630 u31 31) 32),(R u126 Z2793 126),(R Z3975 u79 79)⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),Z3319,(R Z4111 u121 121)⟩,⟨(R u82 Z1109 82),Z2172,Z3642,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1181 u95 95) u119 119),Z2233,Z3741⟩,⟨Z401,(R u32 Z1400 32),Z2604,Z3914⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z1766,Z2922,(R Z4008 u117 117)⟩,⟨Z960,(R u112 Z2039 112),Z3467,(R Z4144 u117 117)⟩⟩,⟨⟨Z185,Z1218,Z2273,Z3801⟩,⟨Z504,(R u29 Z1452 29),Z2655,(R Z3935 u117 117)⟩,⟨(R Z749 u31 31),(R u34 Z1811 34),(R Z3092 u59 59),(R Z4031 u121 121)⟩,⟨(R u82 Z998 82),Z2060,Z3543,(R Z4165 u121 121)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1286 u93 93) u121 121),(R u126 Z2375 126),Z3847⟩,⟨Z542,(R u32 Z1617 32),Z2707,(R Z3958 u121 121)⟩,⟨(R (R Z824 u79 79) u96 96),Z1882,(R u126 (R u125 Z3211 125) 126),Z4088⟩,⟨(R (R Z1071 u93 93) u117 117),(R u34 Z2128 34),Z3614,(R (R Z1071 u93 93) u117 117)⟩⟩,⟨⟨Z320,Z1341,(R (R u112 Z2487 112) u128 128),Z3885⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2859,(R Z3979 u79 79)⟩,⟨(R u82 Z910 82),Z1955,Z3328,Z4117⟩,⟨(R u82 Z1120 82),(R Z2191 u59 59),Z3683,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1190 32),(R u112 Z2254 112),Z3763⟩,⟨(R u1 Z414 1),(R u32 Z1407 32),(R (R Z2620 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨Z719,Z1778,(R (R Z2938 u59 59) u61 61),(R Z4012 u121 121)⟩,⟨Z964,Z2043,Z3493,(R Z4148 u121 121)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1230 u96 96),(R Z2299 u61 61),Z3808⟩,⟨Z517,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2671,(R Z3940 u79 79)⟩,⟨Z779,(R u98 Z1829 98),Z3111,Z4039⟩,⟨(R u82 Z1009 82),Z2070,Z3574,(R u82 Z1009 82)⟩⟩,⟨⟨Z287,(R u18 Z1296 18),(R u63 Z2399 63),Z3858⟩,⟨Z558,(R u32 Z1621 32),(R (R Z2722 u55 55) u61 61),(R Z3963 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R (R u126 Z3229 126) u128 128),Z4099⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3619,(R u18 Z1081 18)⟩⟩,⟨⟨Z336,(R (R Z1363 u31 31) u59 59),(R (R Z2538 u97 97) u121 121),(R Z3897 u79 79)⟩,⟨Z622,(R u98 Z1736 98),(R Z2881 u55 55),Z3984⟩,⟨Z917,(R Z1982 u55 55),Z3339,(R Z4121 u121 121)⟩,⟨Z1135,Z2200,Z3697,Z1135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
