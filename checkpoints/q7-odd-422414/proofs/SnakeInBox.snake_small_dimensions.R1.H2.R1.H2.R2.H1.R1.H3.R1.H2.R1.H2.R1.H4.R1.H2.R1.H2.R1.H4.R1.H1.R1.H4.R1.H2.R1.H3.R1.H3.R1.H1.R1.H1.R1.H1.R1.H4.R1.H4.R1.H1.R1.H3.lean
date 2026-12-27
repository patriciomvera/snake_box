import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16643981347) (lf 90119) (lf 90119)) (lf 3020251149) (lf 114912858300615) (lf 136905641320629)) (node (node (lf 96216999387275) (lf 14630559834) (lf 96216999387275) (lf 96216999387275)) (lf 102816485367955) (lf 1761367) (lf 3211559)) (node (lf 14429905031) (lf 12685107379) (lf 1802456) (lf 3539291)) (node (lf 1482921) (lf 113812943986823) (lf 1630362445917470762) (lf 9664225296))) (node (node (node (lf 9597689991) (lf 12214362166) (lf 9597689991) (lf 9597689991)) (lf 26941189316623) (lf 132505178595533) (lf 136905574121656)) (node (node (lf 26940249612303) (lf 16644874360) (lf 26940249612303) (lf 26940249612303)) (lf 16443154611) (lf 48934106505241) (lf 3309875)) (node (lf 50031738707979) (lf 499741) (lf 893029) (lf 3457387)) (node (lf 100617059377319) (lf 14027399367) (lf 7584194605) (lf 102264782405656))) (node (node (node (lf 1138699) (lf 15369453626) (lf 1138699) (lf 1138699)) (lf 3288719405) (lf 63228026200147) (lf 208914994790460)) (node (lf 5570256915) (lf 12282388647) (lf 52233044189267) (lf 3408193)) (node (lf 51129505521691) (lf 3825606689) (lf 127558852821158) (lf 3539315)) (node (lf 12416524455) (lf 120410416455883) (lf 1657386792259289136) (lf 102265050841116))) (node (node (node (lf 9887797121270329483274) (lf 117661569302606) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030833297) (lf 1744981) (lf 3383707)) (node (lf 117108525703317) (lf 136901614297257) (lf 6241869853) (lf 3440975)) (node (lf 2214797329) (lf 1876169) (lf 132506789404873) (lf 3473789)) (node (lf 90067113590792198824411146) (lf 14027432139) (lf 1666395090623021106) (lf 12483584058)))) (node (node (node (node (lf 9518817198302440800262) (lf 11677491246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234829) (lf 936862535504150670) (lf 1117027413064843444)) (node (node (lf 11745239183) (lf 131956025983066) (lf 11745239183) (lf 11745239183)) (lf 8929043885775664726162) (lf 12617996333166656897094) (lf 3162411)) (node (lf 10330573028833030774792) (lf 12550758555) (lf 1859683) (lf 3162467)) (node (lf 1876149) (lf 127007486173319) (lf 15906726059) (lf 9664503824))) (node (node (node (lf 1171591) (lf 12214640694) (lf 1171591) (lf 1171591)) (lf 11142112670088899641358) (lf 14027448465) (lf 1990891)) (node (node (lf 114908697059465) (lf 136354877866086) (lf 114908697059465) (lf 114908697059465)) (lf 16443220149) (lf 16711885015) (lf 3424567)) (node (lf 12550643867) (lf 103916332548252) (lf 1941733) (lf 3285391)) (node (lf 127005875364007) (lf 14564335817) (lf 132507057873069) (lf 119856968712216))) (node (node (node (lf 2885902347) (lf 133053390143546) (lf 2885902347) (lf 2885902347)) (lf 7583703087) (lf 63228026183699) (lf 25636356158)) (node (lf 14161191059) (lf 66524279136309) (lf 12765570287955625000986) (lf 3522881)) (node (lf 121508719730837) (lf 1441185969645944864) (lf 127008761233574) (lf 3375481)) (node (lf 11879653513) (lf 129207314800843) (lf 132506990739632) (lf 119857237147676))) (node (node (node (lf 95118293049483) (lf 128656685744206) (lf 95118293049483) (lf 95118293049483)) (lf 1466419) (lf 6241853525) (lf 3424537)) (node (lf 12282175635) (lf 833265998702641304) (lf 14832853197) (lf 3162451)) (node (lf 417827) (lf 125358554317000) (lf 136905372803273) (lf 3408255)) (node (lf 96218878664843) (lf 14832771277) (lf 16309313715) (lf 14630469667)))) (node (node (node (node (lf 1204363) (lf 11677769774) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 1712209) (lf 1693419988130267224)) (node (node (lf 13892706443) (lf 15436914790) (lf 13892706443) (lf 13892706443)) (lf 3557187605) (lf 14564384979) (lf 3408175)) (node (lf 14563877001) (lf 4094124077) (lf 106994141370980030466244642) (lf 3408231)) (node (lf 25841275035655) (lf 1035945575462789254) (lf 129207851638955) (lf 131951059927056))) (node (node (node (lf 1630343) (lf 131953610063926) (lf 1630343) (lf 1630343)) (lf 97318524477583) (lf 16174948553) (lf 1925307)) (node (node (lf 936828446616682632) (lf 133057014022256) (lf 936828446616682632) (lf 936828446616682632)) (lf 31339772796967) (lf 14564368537) (lf 3359035)) (node (lf 12550627475) (lf 516151) (lf 1612345848116297798) (lf 3457393)) (node (lf 8486285992611741450374) (lf 14564270217) (lf 1080994217999302828) (lf 128653061865496))) (node (node (node (lf 10403029131) (lf 14630469699) (lf 10403029131) (lf 10403029131)) (lf 3288670225) (lf 133605092925651) (lf 3293443)) (node (lf 12013756563) (lf 66524279136297) (lf 14832853203) (lf 3227973)) (node (lf 990895282651873420) (lf 614467) (lf 62129454243881) (lf 3473785)) (node (lf 1400875) (lf 981897982156300426) (lf 1990771) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 119861129461846) (lf 1171471) (lf 1171471)) (lf 32439284424723) (lf 14832804051) (lf 3391773)) (node (lf 12282175623) (lf 1531963) (lf 995415378645057692) (lf 3424599)) (node (lf 1466531) (lf 43435608825863) (lf 9150634525732254580904) (lf 3539327)) (node (lf 129205167055019) (lf 14832738445) (lf 66528306159701) (lf 15435874339)))) (node (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 44535523123217) (lf 136905641238745)) (node (node (lf 113811198697607) (lf 16108003440) (lf 113811198697607) (lf 113811198697607)) (lf 7852171285) (lf 1777753) (lf 3522863)) (node (lf 32437539397643) (lf 4094124077) (lf 1089999767986790562) (lf 3342697)) (node (lf 56628540203047) (lf 7047028807) (lf 62129722712141) (lf 10200834072))) (node (node (node (lf 40133852274697) (lf 113262180548666) (lf 40133852274697) (lf 40133852274697)) (lf 96768768688270) (lf 8855378520966094717072) (lf 7852630077)) (node (lf 936845489248239752) (lf 1396149973103861798) (lf 16711884953) (lf 3506491)) (node (lf 14698373275) (lf 4228309039) (lf 128108608643271) (lf 3391859)) (node (lf 7046766631) (lf 58829979639883) (lf 62129454063665) (lf 10469269532))) (node (node (node (lf 11476885643) (lf 15704342595) (lf 11476885643) (lf 11476885643)) (lf 132503030849709) (lf 133605092909203) (lf 3449251)) (node (lf 10182981059645284720658) (lf 3825541145) (lf 990912328639266970) (lf 3244363)) (node (lf 1261710) (lf 630857) (lf 66528037642281) (lf 3375485)) (node (lf 32438747488267) (lf 6241755211) (lf 63228563054643) (lf 11678277678))) (node (node (node (lf 43433863553039) (lf 128657222615126) (lf 43433863553039) (lf 43433863553039)) (lf 92484965266054652776169490) (lf 16443449557) (lf 3227941)) (node (lf 14429905043) (lf 11584834534455804051498) (lf 1576312102422495310) (lf 3391835)) (node (lf 1384611) (lf 98530627489893313900199942) (lf 59930565173291) (lf 10939924496)) (node (lf 8633913990596238000266) (lf 12322848423588720623686) (lf 8121131093) (lf 16107044899))))) (node (node (node (node (node (lf 548871) (lf 16644333688) (lf 548871) (lf 548871)) (lf 7315234859) (lf 114912858300559) (lf 134706483601589)) (node (node (lf 113809185431691) (lf 15369715802) (lf 113809185431691) (lf 113809185431691)) (lf 102816619585683) (lf 52232775721043) (lf 3260711)) (node (lf 963870386017157254) (lf 12685107371) (lf 1802448) (lf 3318163)) (node (lf 1876137) (lf 127008023060679) (lf 1630362445917274154) (lf 113259361976336))) (node (node (node (lf 1122439) (lf 113261912113206) (lf 1122439) (lf 1122439)) (lf 25841409253391) (lf 14027448521) (lf 136905573990584)) (node (node (lf 44532435656719) (lf 128658296356966) (lf 44532435656719) (lf 44532435656719)) (lf 12685090997) (lf 66526426882073) (lf 3326259)) (node (lf 10404224881745549475850) (lf 103916399665309) (lf 958565) (lf 3506539)) (node (lf 127005338443943) (lf 14564270279) (lf 62129722466349) (lf 10201096216))) (node (node (node (lf 2885787659) (lf 126456320278586) (lf 2885787659) (lf 2885787659)) (lf 3288719401) (lf 63228026216531) (lf 208914994659388)) (node (lf 5570453523) (lf 101167352135846) (lf 52233044189211) (lf 3440961)) (node (lf 85837127663781805736280084) (lf 11806195463340117327904) (lf 1044962122311188646) (lf 3309941)) (node (lf 11342766217) (lf 129206509478091) (lf 132507057856689) (lf 10469531676))) (node (node (node (lf 86321394720907) (lf 119860592590926) (lf 86321394720907) (lf 86321394720907)) (lf 132503030800529) (lf 5973385299) (lf 3326221)) (node (lf 954848893111279762) (lf 136901614297241) (lf 6241820701) (lf 3457359)) (node (lf 1297054836503805968) (lf 1745101) (lf 132506789404841) (lf 3539325)) (node (lf 90068884478223274941366282) (lf 14832738507) (lf 16443662563) (lf 13825761358)))) (node (node (node (node (lf 1138823) (lf 113261375242286) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 114363102478478) (lf 2039929)) (node (node (lf 13892722831) (lf 133055537627226) (lf 13892722831) (lf 13892722831)) (lf 8929061900174174208146) (lf 1540282755513507922) (lf 3244331)) (node (lf 12416393365) (lf 846779546229620890) (lf 63229100089443) (lf 3309923)) (node (lf 1026919682631073954) (lf 127008023044231) (lf 130307900137643) (lf 15369109520))) (node (node (node (lf 11208351879) (lf 15369420854) (lf 11208351879) (lf 11208351879)) (lf 11142112669538808283150) (lf 132505178595473) (lf 1990875)) (node (node (lf 114910844559503) (lf 131957099724906) (lf 114910844559503) (lf 114910844559503)) (lf 16443154581) (lf 14564384921) (lf 3473719)) (node (lf 14698127515) (lf 103916332482716) (lf 2007269) (lf 3375473)) (node (lf 127005338427527) (lf 15638077641) (lf 132507057627309) (lf 10201374744))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 62125695688721) (lf 102157552558725185994768402) (lf 3162371)) (node (lf 1269907) (lf 3825655849) (lf 12765570287955624935450) (lf 3547567)) (node (lf 846763051944411276) (lf 1441185969377509408) (lf 1908841) (lf 3408249)) (node (lf 15637815465) (lf 120410416439435) (lf 132506990543024) (lf 15369207836))) (node (node (node (lf 112710479093899) (lf 131955220676686) (lf 112710479093899) (lf 112710479093899)) (lf 32439284441139) (lf 7852499029) (lf 3490073)) (node (lf 1253511) (lf 1116994424628740248) (lf 14832853149) (lf 3342675)) (node (lf 811043) (lf 1630279) (lf 136905372803241) (lf 3441023)) (node (lf 129204361732267) (lf 15906513101) (lf 1099011914909499570) (lf 14631067738)))) (node (node (node (node (lf 1335435) (lf 15369355310) (lf 1335435) (lf 1335435)) (lf 11879686285) (lf 62127843434573) (lf 1693419988130267192)) (node (node (lf 113811198697611) (lf 15704342629) (lf 113811198697611) (lf 113811198697611)) (lf 7852171315) (lf 14564384967) (lf 3440943)) (node (lf 972878684850651272) (lf 4094124061) (lf 133606435250403) (lf 3424615)) (node (lf 56628003282983) (lf 1646665) (lf 1062978719843958954) (lf 133050571571216))) (node (node (node (lf 13356032135) (lf 133053121708086) (lf 13356032135) (lf 13356032135)) (lf 96218744414351) (lf 14027399313) (lf 1794235)) (node (node (lf 7674638247921714299016) (lf 136355548954736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11437260579666835947558) (lf 136903762026649) (lf 3391803)) (node (lf 14698111123) (lf 516143) (lf 1612345848116297766) (lf 3482023)) (node (lf 8486322021408760414342) (lf 15638012041) (lf 1974385) (lf 131951596797976))) (node (node (node (lf 10403045515) (lf 827459) (lf 10403045515) (lf 10403045515)) (lf 7583703081) (lf 133605361361107) (lf 3326211)) (node (lf 15944596496403) (lf 66524279136281) (lf 14832853195) (lf 3293509)) (node (lf 8117414155484147122316) (lf 680003) (lf 66527500755017) (lf 3539321)) (node (lf 32438747504683) (lf 1053955576194228362) (lf 64329148555347) (lf 133051376877596))) (node (node (node (lf 43431850270731) (lf 14362124374) (lf 43431850270731) (lf 43431850270731)) (lf 63225878470707) (lf 16443416787) (lf 3522845)) (node (lf 14429905049) (lf 33539064487963) (lf 6376087639) (lf 3473751)) (node (lf 1859747) (lf 56630687948871) (lf 9150666052578913616040) (lf 83572547584016)) (node (lf 129204361715851) (lf 1695823) (lf 66528306159669) (lf 15436374118)))) (node (node (node (node (lf 2617368583) (lf 133052584837166) (lf 2617368583) (lf 2617368583)) (lf 1433647) (lf 62127843434513) (lf 136905641107641)) (node (node (lf 13892968591) (lf 16241279077) (lf 13892968591) (lf 13892968591)) (lf 12416622771) (lf 66526426882133) (lf 3162419)) (node (lf 50029725442059) (lf 4094124061) (lf 1876069) (lf 3359083)) (node (lf 56628003266567) (lf 5973352521) (lf 7315742797) (lf 10939990040))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 96768768655502) (lf 1728595) (lf 7852499005)) (node (lf 1204243) (lf 1396149973036711974) (lf 136903761928345) (lf 3522875)) (node (lf 8043618171440365453450) (lf 4094107697) (lf 128108608413863) (lf 3424627)) (node (lf 3825606697) (lf 50033081278475) (lf 1657386792527921232) (lf 10940022812))) (node (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (lf 97318524493969) (lf 981902380739747986) (lf 3482023)) (node (lf 86321931657363) (lf 8120639529) (lf 1810525) (lf 3342667)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 108807751456828358694338600) (lf 3391869)) (node (lf 58827831894059) (lf 6241787981) (lf 1666395641519816786) (lf 12214255651))) (node (node (node (lf 43433863536651) (lf 131955757547606) (lf 43433863536651) (lf 43433863536651)) (lf 92487031301390908245950482) (lf 14564368533) (lf 3309861)) (node (lf 1499271) (lf 11584834534455804051482) (lf 14832836817) (lf 3440987)) (node (lf 1417379) (lf 98531217821732469624815622) (lf 59930564976683) (lf 95667175669776)) (node (lf 1417261) (lf 12322848423588720623630) (lf 8121131061) (lf 16107462768))))) (node (node (node (node (node (lf 548875) (lf 100067235512366) (lf 548875) (lf 548875)) (lf 4094042157) (lf 114912858267791) (lf 1117027414004498644)) (node (node (lf 9731956871) (lf 126458467762266) (lf 9731956871) (lf 9731956871)) (lf 133603213631667) (lf 52232775721031) (lf 3309863)) (node (lf 1253401) (lf 12685107355) (lf 1769680) (lf 3342687)) (node (lf 1482925) (lf 127008023109831) (lf 1630361895557480490) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 11142112670088899674150) (lf 132505178595529) (lf 136904768684216)) (node (node (lf 44533509398537) (lf 131956831289446) (lf 44533509398537) (lf 44533509398537)) (lf 16443187381) (lf 14564384981) (lf 3359031)) (node (lf 10537361555) (lf 103916399599773) (lf 1876195) (lf 3539307)) (node (lf 127005875314855) (lf 15638012103) (lf 110016382146554406048989228) (lf 113259898847256))) (node (node (node (lf 1812062219) (lf 128655343566906) (lf 1812062219) (lf 1812062219)) (lf 62125695688745) (lf 50033618214931) (lf 208914457788476)) (node (lf 1220755) (lf 1515577) (lf 51133398278219) (lf 3473729)) (node (lf 85837127663781805736280076) (lf 1441185969646010416) (lf 1044962122311188646) (lf 3342709)) (node (lf 15637749927) (lf 113813212455051) (lf 132506789224625) (lf 113260167282716))) (node (node (node (lf 95117487743115) (lf 15369617486) (lf 95117487743115) (lf 95117487743115)) (lf 797232803100295312) (lf 6241820755) (lf 3227925)) (node (lf 954862087250813074) (lf 136901614280857) (lf 6241755165) (lf 3490127)) (node (lf 319523) (lf 1876173) (lf 136904835915977) (lf 3359103)) (node (lf 90068884532266470469812234) (lf 15906480331) (lf 16443662547) (lf 14362001443)))) (node (node (node (node (lf 1204359) (lf 117659421818926) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 114363102445710) (lf 66528306077753)) (node (node (lf 113811198713999) (lf 136354072559706) (lf 113811198713999) (lf 113811198713999)) (lf 1482805) (lf 1540282755513507910) (lf 3309867)) (node (lf 14563877013) (lf 1548349) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 1368103) (lf 963883583378350214) (lf 15772442827) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 97318524510375) (lf 16174948557) (lf 1990843)) (node (node (lf 114910844559501) (lf 133056611369066) (lf 114910844559501) (lf 114910844559501)) (lf 9002857885867424759956) (lf 136903762043081) (lf 3506487)) (node (lf 102814874558611) (lf 103915929829532) (lf 1892455) (lf 3408241)) (node (lf 127005875298439) (lf 14027399305) (lf 1080994218402152620) (lf 15369175064))) (node (node (node (lf 5033517067) (lf 13825065027) (lf 5033517067) (lf 5033517067)) (lf 3288702993) (lf 102158438002440724053245970) (lf 3187075)) (node (lf 1466515) (lf 3825655833) (lf 12765561280206010400794) (lf 3178821)) (node (lf 990878240020267148) (lf 1441184869865881632) (lf 66528037642343) (lf 3424633)) (node (lf 15637881001) (lf 129206509461643) (lf 132506722107568) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 133054732320846) (lf 95118293082253) (lf 95118293082253)) (lf 63225610018867) (lf 7852433429) (lf 3244315)) (node (lf 1499289) (lf 1116994424628641944) (lf 14832803997) (lf 3359063)) (node (lf 1368227) (lf 47834058006599) (lf 132506789159081) (lf 3473791)) (node (lf 102815948431499) (lf 14027432077) (lf 2007157) (lf 1876003)))) (node (node (node (node (lf 1335443) (lf 126455514972206) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 44535523155985) (lf 1693419988130136120)) (node (node (lf 11745222791) (lf 15705350250) (lf 11745222791) (lf 11745222791)) (lf 4094107701) (lf 14430134471) (lf 3457327)) (node (lf 1269787) (lf 499771) (lf 1053968771944571042) (lf 3457383)) (node (lf 56628540153895) (lf 5436416071) (lf 1941613) (lf 136349106503696))) (node (node (node (lf 13745036271623) (lf 136351656640566) (lf 13745036271623) (lf 13745036271623)) (lf 792729753094504590) (lf 132505178546321) (lf 133056612221114)) (node (node (lf 936845489248256140) (lf 136355683172466) (lf 936845489248256140) (lf 936845489248256140)) (lf 11437260579666835947558) (lf 16711885001) (lf 3440955)) (node (lf 12550627467) (lf 4228341815) (lf 1612345848116068390) (lf 3539313)) (node (lf 8486322024707295297670) (lf 1663051) (lf 62129722695761) (lf 133051108442136))) (node (node (node (lf 11476787339) (lf 1876035) (lf 11476787339) (lf 11476787339)) (lf 7583703057) (lf 120410819158163) (lf 3350935)) (node (lf 29139004497941) (lf 3825639449) (lf 14832853147) (lf 3342661)) (node (lf 990895282651824268) (lf 811075) (lf 66527500754985) (lf 3187075)) (node (lf 58827026571307) (lf 1053962173263995018) (lf 64329148555315) (lf 136349911810076))) (node (node (node (lf 25839664226311) (lf 15369683030) (lf 25839664226311) (lf 25839664226311)) (lf 63225610002451) (lf 14295916693) (lf 3293473)) (node (lf 1499283) (lf 33539064422427) (lf 6376087631) (lf 3490135)) (node (lf 434217) (lf 47834057990151) (lf 1925227) (lf 85771570872336)) (node (lf 8633913991695816810658) (lf 52232238784587) (lf 7852679253) (lf 15704342563)))) (node (node (node (node (lf 4764852231) (lf 136351119769646) (lf 4764852231) (lf 4764852231)) (lf 26941189349415) (lf 62127843418129) (lf 136904835801273)) (node (node (lf 7600842263877932630150) (lf 16242221170) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12685058227) (lf 48934106603545) (lf 3195187)) (node (lf 50031738724379) (lf 499765) (lf 827491) (lf 3391851)) (node (lf 88858040197222780681601030) (lf 7047094345) (lf 7315742765) (lf 95667712540696))) (node (node (node (lf 900812294115631238) (lf 119859250413626) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218677297294) (lf 50033618231379) (lf 7315628093)) (node (lf 3422724115) (lf 12416639155) (lf 9150562459341049888920) (lf 3350935)) (node (lf 1286173) (lf 4094107681) (lf 127008828350631) (lf 3473779)) (node (lf 7046897705) (lf 58829174300683) (lf 1657386792527921200) (lf 95667980976156))) (node (node (node (lf 13624500363) (lf 16241279043) (lf 13624500363) (lf 13624500363)) (lf 132503030849705) (lf 1089988771796639890) (lf 3514795)) (node (lf 99516339626131) (lf 8120639513) (lf 6241869909) (lf 3359055)) (node (lf 2214830105) (lf 1679561) (lf 108807751488355205353373736) (lf 3416479)) (node (lf 58827026554891) (lf 7315628109) (lf 1666395641519816754) (lf 12215148598))) (node (node (node (lf 43433863536647) (lf 133055269191766) (lf 43433863536647) (lf 43433863536647)) (lf 102816619602099) (lf 16443482325) (lf 3326245)) (node (lf 1761415) (lf 11584834534455803985946) (lf 14765719760) (lf 3473755)) (node (lf 1482915) (lf 118211393167559) (lf 58830516477995) (lf 100065222246416)) (node (lf 3288703019) (lf 12322848423588720590862) (lf 112434528969722038816768052) (lf 16241279011))))) (node (node (node (node (node (lf 548883) (lf 102266258800686) (lf 548883) (lf 548883)) (lf 7315365933) (lf 114363102478534) (lf 1103514964915290292)) (node (node (lf 96216999387271) (lf 128657491050586) (lf 96216999387271) (lf 96216999387271)) (lf 6863008549520194945170) (lf 52232641470535) (lf 3326247)) (node (lf 10330573028833030774804) (lf 12550824107) (lf 14765719760) (lf 3514795)) (node (lf 1876141) (lf 118211393151111) (lf 15906726091) (lf 119856431841296))) (node (node (node (lf 13355786375) (lf 119858981978166) (lf 13355786375) (lf 13355786375)) (lf 11142112670088899674126) (lf 16174948559) (lf 1121530463204868280)) (node (node (lf 114908697059469) (lf 133056342933606) (lf 114908697059469) (lf 114908697059469)) (lf 12685058197) (lf 14564384969) (lf 3408183)) (node (lf 10537361547) (lf 103916332548268) (lf 1908965) (lf 3244397)) (node (lf 100617059360903) (lf 13490512009) (lf 132507057873101) (lf 117657945423896))) (node (node (node (lf 2885804043) (lf 131953878499386) (lf 2885804043) (lf 2885804043)) (lf 3288719377) (lf 63227757748243) (lf 778303)) (node (lf 10403094675) (lf 3825655861) (lf 12765570287955625001034) (lf 3506497)) (node (lf 121506572230797) (lf 1441185969646010400) (lf 127558852591782) (lf 3252619)) (node (lf 12416589993) (lf 120410282221707) (lf 132506990739664) (lf 117658213859356))) (node (node (node (lf 112709673787531) (lf 126457662455886) (lf 112709673787531) (lf 112709673787531)) (lf 1080961228892078224) (lf 7852433491) (lf 3375385)) (node (lf 1253523) (lf 136901614182553) (lf 14832853205) (lf 3539279)) (node (lf 352291) (lf 1876181) (lf 136904835915945) (lf 3383707)) (node (lf 102816082665643) (lf 13758980237) (lf 16309313747) (lf 14362632278)))) (node (node (node (node (lf 1335431) (lf 119858445107246) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 113813011087502) (lf 66527500640313)) (node (node (lf 11745222795) (lf 15435874405) (lf 11745222795) (lf 11745222795)) (lf 3825639475) (lf 1540282755446358086) (lf 3359023)) (node (lf 12416393353) (lf 4094124085) (lf 106994141352965631956762658) (lf 3359079)) (node (lf 30239724216359) (lf 1035941177416278150) (lf 15772442795) (lf 128652524994576))) (node (node (node (lf 1368199) (lf 128655075131446) (lf 1368199) (lf 1368199)) (lf 97318524510351) (lf 14027432081) (lf 1925339)) (node (node (lf 792713258540826760) (lf 136355146301546) (lf 792713258540826760) (lf 792713258540826760)) (lf 1499191) (lf 16711885013) (lf 3522871)) (node (lf 102814874558603) (lf 516155) (lf 57731273252903) (lf 3441009)) (node (lf 6715398561535624495238) (lf 15638143177) (lf 1067481769849749676) (lf 126454038577176))) (node (node (node (lf 9597722763) (lf 14362001475) (lf 9597722763) (lf 9597722763)) (lf 7583703085) (lf 120410953392339) (lf 3227907)) (node (lf 1728659) (lf 8120639543) (lf 12765570287405265141786) (lf 3195205)) (node (lf 990895282651873428) (lf 581699) (lf 62129454243913) (lf 3449251)) (node (lf 15637749897) (lf 1053962173398221003) (lf 1085497268139327664) (lf 128653330300956))) (node (node (node (lf 918828891648401546) (lf 136353267253326) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878454323) (lf 14564368595) (lf 3326235)) (node (lf 1761433) (lf 1116994424494424216) (lf 14832738461) (lf 3408215)) (node (lf 1400995) (lf 56630151028807) (lf 8855486620552901755048) (lf 3506559)) (node (lf 102816082649227) (lf 15906611405) (lf 8121131123) (lf 1876131)))) (node (node (node (node (lf 89070240874630) (lf 128654538260526) (lf 89070240874630) (lf 89070240874630)) (lf 12684992653) (lf 62127843434569) (lf 1693419987324829752)) (node (node (lf 13892706439) (lf 16107044965) (lf 13892706439) (lf 13892706439)) (lf 7852204085) (lf 118761685926086) (lf 3506479)) (node (lf 50029725442067) (lf 4094124085) (lf 1089997568963535010) (lf 3506535)) (node (lf 30239724199943) (lf 5973286983) (lf 7584194667) (lf 85772107743256))) (node (node (node (lf 22541666230281) (lf 12482797626) (lf 22541666230281) (lf 22541666230281)) (lf 96768768688294) (lf 16174948497) (lf 7852630109)) (node (lf 936845489248256136) (lf 1396149973103861810) (lf 14564270233) (lf 3473723)) (node (lf 14698111115) (lf 4228341807) (lf 1612345298024710182) (lf 3359091)) (node (lf 3825541159) (lf 50033081294923) (lf 62129722695729) (lf 136349643374616))) (node (node (node (lf 13624270987) (lf 15435874371) (lf 13624270987) (lf 13624270987)) (lf 97318524526737) (lf 133605361377491) (lf 3416479)) (node (lf 46731190542357) (lf 8120639541) (lf 14698504347) (lf 3211591)) (node (lf 1269903) (lf 598083) (lf 66528037642313) (lf 3219847)) (node (lf 58827831877675) (lf 1679437) (lf 64329148424243) (lf 11677319203))) (node (node (node (lf 43431850270727) (lf 126458199326806) (lf 43431850270727) (lf 43431850270727)) (lf 63225878437907) (lf 14832836821) (lf 3178789)) (node (lf 1761427) (lf 32439015923739) (lf 6376054863) (lf 3359067)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 59930565173323) (lf 9663963152)) (node (lf 8633859947400709554314) (lf 43435743043599) (lf 7852679221) (lf 15704809578)))) (node (node (node (node (lf 4765048839) (lf 102266795671606) (lf 4765048839) (lf 4765048839)) (lf 26941189349391) (lf 14027448525) (lf 136905574121688)) (node (node (lf 1187857) (lf 16643981413) (lf 1187857) (lf 1187857)) (lf 12148170901) (lf 66526426882121) (lf 3277107)) (node (lf 50031738707987) (lf 499757) (lf 860261) (lf 3441003)) (node (lf 88859811120682653817520134) (lf 7047159881) (lf 7584194637) (lf 100065759117336))) (node (node (node (lf 900812294652502150) (lf 12483076154) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 63227757764691) (lf 208914994790492)) (node (lf 3422773267) (lf 12416639143) (lf 1794139) (lf 3375425)) (node (lf 33537319477275) (lf 4094042145) (lf 127558852821190) (lf 3506547)) (node (lf 11879653543) (lf 99740291179273090748661770) (lf 1657386792527724592) (lf 100066027552796))) (node (node (node (lf 7453250302387237781643) (lf 16643981379) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849681) (lf 1089990970819895442) (lf 3547567)) (node (lf 99516339658901) (lf 136901614297269) (lf 6241869901) (lf 3408207)) (node (lf 2214830097) (lf 1745097) (lf 136905372803303) (lf 3441021)) (node (lf 58827831861259) (lf 7315496973) (lf 1666395641519685682) (lf 12482723875))) (node (node (node (lf 9731956875) (lf 136353804124246) (lf 9731956875) (lf 9731956875)) (lf 133602945179827) (lf 14832803989) (lf 3162407)) (node (lf 1761463) (lf 11584834533905444192282) (lf 14765719760) (lf 3490139)) (node (lf 1417385) (lf 127007486189767) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 4094009387) (lf 12322848423038629232654) (lf 136905641320661) (lf 16241680498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dea22bc457092d 0x14c245bc2550492 0xda245cc34f06aa 0xe8420548bb8752) (w 0x22dc2e048bd881e 0x23063b3870e917f 0x1afa461c74f0d25 0x197c36448c58ece)) (q (w 0x231e3a7874c8d93 0x1d3c39748c98d86 0x9541a5472f8e9a 0x232e289853e8e9b) (w 0x2012466c7670d1d 0x1842467c3330662 0x1dbc32448d18a9a 0x192246ac65d11a7))) (q (q (w 0x1d2446bc6610eca 0x236e3b3874891b3 0x1d2246ec2dd0c29 0x153446885311182) (w 0x1ac63b386b091bf 0x5dc36987030cf5 0x236430a48e186b6 0x239632d871491c7)) (q (w 0x236446848e78a6e 0x23ae3a4861291d3 0x1a92347c8c50d1d 0x7142b948db91b6) (w 0x23be014840c91db 0x1034478c3e11175 0x23d63b3872a91e7 0xf141b448f78eca)))) (q (q (q (w 0x23ee0f8823c91f3 0xd2a47ec1990449 0x197c3b848ff8492 0xc4c3e849018c92) (w 0x241604d823a9207 0x241e1978331103d 0x22fa479c8f3081d 0x76c11348bf8a9a)) (q (w 0xccc19788069213 0x1a6e3aa869a9217 0x24360bb827b0cee 0x243e1d2853b0ae1) (w 0x1a3c488c3150689 0xcdc1248913844a 0x17341f585c8922b 0x9142ac85bc922f))) (q (q (w 0x2466012803e848b 0xa1a387c8f50e1d 0x1ac435f491b8536 0x19963a38664923b) (w 0x189248fc1a90a81 0x12dc28249218972 0x249621385049247 0x249e07680ef1049)) (q (w 0x562494c09b10c1 0x1f9c00b492b8136 0x201404d8822925b 0x1f740478016925f) (w 0x19843ac4931900a 0x24d619783489267 0x189a49bc7330dc5 0x10c428246278972))))) (q (q (q (q (w 0x1b9638386e49273 0x196435446978d2e 0x1d6c3ae86c09277 0x1bda49fc349127b) (w 0x197435c49418ece 0x1ae63ae86b28cbb 0x5a32ec65d0dfd 0x25043ac47eb8fd6)) (q (w 0x1f863f080169287 0xda24a2c125024e 0xe1420349478846 0x251e27489469293) (w 0x1aba3b5c76b0c91 0x26c43149019202 0x13dc438494b901e 0x244431494d89ea))) (q (q (w 0x196c34a494f8fd6 0x254e362822912a3 0xda24aac8cd0eb1 0x13cc4134957883e) (w 0x13cc4414959904a 0x1fbc00b495b90ea 0x5a4aec3690fdf 0x1f9c4388133026e)) (q (w 0x1a924afc4f509ee 0x232430a49618ece 0x25964b086be92c7 0x1d3c37849678572) (w 0x1bb63b386ec8de3 0x1f7400b49698e92 0x1a54399876c8fbb 0x25ae11486958c92)))) (q (q (q (w 0x8a434cc65f0d31 0x25be0f4823892db 0x25c641282cf10fd 0x62a4b9c75d0eb5) (w 0x2440ac4975838a 0x8e24bcc13512ef 0x1f9c0c5497b8136 0x1b341ad47e790ea)) (q (w 0x5dc32a867c92fb 0x19f604781588cab 0x1894295860112e9 0x202a4bac16d0c46) (w 0x1faa4bfc091011e 0x260609c81350262 0x260e1998331125d 0x4d409883310fb9))) (q (q (w 0xbec35c86a6930b 0x24cc36e49878576 0x26263b386dc9267 0x1bbc37cc75d0df1) (w 0x21ec2af88769317 0x263e47286f2931b 0x140a461c8c30d51 0x26c20f840b07c6)) (q (w 0x101c1f183689323 0x265620f89938a06 0x8f24cbc1a90a8d 0xe4402e89998352) (w 0x266e049840d0816 0x229c4cec4431109 0xd244628764933f 0x231619087658c92)))))) (q (q (q (q (q (w 0x268642183130f99 0x268e3e983131091 0x1ef24d2c1ef0479 0xc843e749a78642) (w 0x26ae2a685349353 0x5a387c70f0b81 0x1f8c00b47d98fb2 0x26b60f782388fc7)) (q (w 0x5b40d849af8126 0x17241d585708363 0x1c1c3b749b18b96 0x149c29586208edf) (w 0xea41d785cc9367 0x26de32d8730936b 0x26e629483eb0b61 0x1d244ddc7670e35))) (q (q (w 0x26fe1c4840c937b 0x270618d81db05f9 0xbae176818105d5 0xd2a176c2470695) (w 0x270e323824712a6 0xf5239dc74f0e75 0x103420789c587c2 0x1c6e47a871a938f)) (q (w 0x160239bc7670e6d 0x71c132471b8e36 0x272649e83468ecf 0x66444249cb8c86) (w 0x6644e149cd904e 0x274639b872a939f 0x1d224e9c7490c2d 0x14a42d749d58d62)))) (q (q (q (w 0x27664b9874a93af 0xbea4edc6130c7e 0x1d5432549dd923a 0x5dc004867713bf) (w 0x278e0ea81dd13c3 0x279641c808b0efd 0x1d224f3c75d0e71 0x1a9c15b49e98e6e)) (q (w 0x195e32387390cae 0x120c15b88db0c29 0x195e32386570bbe 0x8aa46dc23f0b95) (w 0x1d7438849eb83b6 0x1a3c1a447398e72 0x91c18a89ed844e 0x192c00449ef8c8e))) (q (q (w 0xe841c8464b8c9a 0x27c64b9872c8c9b 0x19024f9c0310819 0x17bc2ef49f58bda) (w 0x103c326840a93ef 0x7e24fcc3cb0c9b 0x1d7434849fb8416 0x1eda4ffc6b313fb)) (q (w 0xbf2500c2cd059e 0x28161a38a03923a 0x2072503c647062a 0x2012504c84b03b6) (w 0x10941b44a0b859e 0x197e32f86ba941b 0x14da35dc5ef0c85 0x149428b4a0f8332))))) (q (q (q (q (w 0x1ac43ac451782e6 0x9cc2f786569423 0x274e2a689d28caf 0x1b72509c54d0c2d) (w 0x196c36246dd91ea 0x9cc2f047318e62 0x16402a815891eb 0xd1c4b282b6942b)) (q (w 0x28663998720942f 0x83610682110471 0xbea50dc1bf0471 0x1d7438e4a1d84e6) (w 0x2886212840c943f 0x1c72511c65f05f1 0x16542e3471d93fa 0x1b343aa86e893fb))) (q (q (w 0x28961ad844b0dd3 0x251a513c54b0a61 0x1404282894789ce 0x28ae21384fc9453) (w 0x28b604b809b0fb1 0x1d32517c23f0475 0x91c3c8474d8c8e 0x86c1248a319032)) (q (w 0x28c645b8a309467 0x187a51ac5970c89 0x115426c4a378a96 0x28e6376872a88ab) (w 0x1c4a51dc5970b7d 0xe1420747138e9e 0x28fe029840a947b 0x13f2520c4e906d1)))) (q (q (q (w 0x11dc1b44a4389ce 0x291e04d840a948b 0x16f2524c37d080d 0x15e611285330af2) (w 0x171c2e581cb0ae1 0x129425383689497 0xae44618224949b 0x293e25a83689187)) (q (w 0xda2528c17f05dd 0xa943034a5388e2 0x290252ac61f0c4a 0x128c30a4a5789ce) (w 0x189252dc5ef14b3 0x297e1628a5d8a96 0x1cac34987150af1 0x1aac33086590cb6))) (q (q (w 0x153415c86a50d52 0x15e60cc864705a6 0x187c31181cd0add 0x15e612585788cb3) (w 0x160a32dc1f30479 0x108c4ab46a59432 0x89c4aa86448d53 0x1aae32381db0b2e)) (q (w 0x1c56214808b0811 0x101a4aac09b081d 0x13cc4964957884e 0x1e6c00b4a618fd6) (w 0x219427a88828f37 0x19843ac864494c7 0x244ef86cc8cc3 0xe401a86cd86b6))))))) (q (q (q (q (q (q (w 0x41c08480d701a6 0x9c44f0403982b6 0x1c3c29940d784d6 0x2232387c54d0332) (w 0x14024efc86f09ea 0x5e400b4a6588e2 0x1fac27a87e282f3 0x29a6218836894cf)) (q (w 0x29ae30f852b14a9 0x208a536c07f02b1 0x1ea2537c82709ea 0x1402538c7a509ea) (w 0x12f4539c50507d2 0x218253ac35d06c6 0x29de4a6886309e6 0x219253cc54b0c41))) (q (q (w 0x24b253dc87509ee 0x284a53ec7e309ee 0xea428049d593aa 0x13dc43c4a7f8a06) (w 0x13dc3c14a8190d2 0x13dc4064a838f0a 0x13dc4354a859016 0x13cc41e4a8790f6)) (q (w 0x4743e34a899076 0x13cc4424a8b90e2 0x13cc4074a8d90ee 0x13cc3d44a8f901a) (w 0x13843224a918f4e 0x13cc4444a938b2e 0x149428a4a9590f6 0x2a5e1d1838c8a2b)))) (q (q (q (w 0xd2a54cc3c9080d 0x145a4b2c2b712ca 0x17bc4714a9b8a7a 0x2a7e37c8768953b) (w 0x1b32550c649098e 0x151a551c3b70776 0xd1a552c3ab0742 0x258c1a34aa78642)) (q (w 0x16be1f785ae92c7 0x198626386610ded 0xfa37bc5970afd 0x1732013c027074e) (w 0x10f436643a78abe 0x12c41b44aa9888a 0x152c2e64aab896e 0xd2c30b8aad847e))) (q (q (w 0x12bc5274aaf85ba 0x29a62168a68949f 0x17342e382150b5d 0x1c8439986fc9563) (w 0xee4390c585098e 0x17242d583689567 0x8401f4ab5936a 0x8f255bc0b9016a)) (q (w 0x16c51f4a1b9436 0x2ae63b48648947f 0x1bfc2ed87070e7d 0x235646a86fe9577) (w 0xefc32986bd0db5 0x4ac0ac4abd8012 0x240648082b6957f 0x1ccc3b6c76d0c91))))) (q (q (q (q (w 0x158c2a046e38dc6 0x6fc0d84733834a 0x19243b786f49583 0x2b0e3ae8ab88edf) (w 0x2b1e31f8ac58eb6 0x1d6e3ad875d0ed1 0x1e7236ac6d506b5 0x24f4322476981e6)) (q (w 0x1bd638386f49593 0x1d6e324875b0c89 0x192417f865f0ee1 0x234439785ba85ff) (w 0x205440c854d0e5f 0x2b363648aa69597 0x1ef2357c6cb0d5d 0x10442dd4acf8636))) (q (q (w 0x2b4e018849695a3 0x2b56205802d080d 0x103a56bc31b05f5 0x109c56a4ad98062) (w 0x2b4c1c7849695b7 0x101c56a839095bb 0x2b86254865895bf 0x6c2571c4a909f9)) (q (w 0x13f2572c2c3005e 0x1962573c3ef07d6 0x2ba61b48a4f08e6 0x14c247bc8f70c91) (w 0x7043124aeb8a9a 0x1502576c5670a82 0x2bc62b38aef834a 0x18fa368c6d106b5)))) (q (q (q (w 0xe32579c5bb13e2 0x2bd629f85410066 0xe242a44af78a96 0x14fc476854895f3) (w 0x1ace56186b291db 0x157c30f4ac385fa 0x2bf61e18ade95f7 0x190a57fc9a70c85)) (q (w 0x10442814b018bda 0x141e20885069607 0xd1a369c6d306b5 0x1572582c2dd02ba) (w 0x2c1e29885370372 0xd6a584c4a915b9 0x12cc31146e98dd2 0x1bfe38386fe9617))) (q (q (w 0x2c3640a88e91031 0xbea587c4271495 0x129456e46b38d66 0xa144674b11950a) (w 0x3fc4674b139216 0x282c16e8768962b 0x192454f84c88ed3 0x141254fc11d1417)) (q (w 0xfe258bc50308ee 0x152c3084b1986e6 0x2c761c284969637 0x2a7a58fc55f0b8d) (w 0x14ca54fc8071216 0x1be42634b21831a 0x2c96166834a9647 0x145248cc1c31231)))))) (q (q (q (q (q (w 0x5c4145451582e6 0x6be0b681ae8517 0x18120dac16d0369 0x14ac30346058a56) (w 0x14660b985188c0f 0x7d2144c1710511 0x5bc0fc41f582de 0x7de0b781f683f3)) (q (w 0x243a0d9c16d0365 0x5c4143490f8a4e 0x18262958608850f 0x15ca2b7c5270add) (w 0x14a42d845738a4e 0x16b629485ac8b63 0x246a2b8c5270ae1 0x244516491b82e2))) (q (q (w 0x27ee0b789fa945b 0xdea0f1c16703c5 0xd441df437b869e 0x7960b381e4877f) (w 0x15722adc51f0ab5 0x148c2fe455d8a3e 0x9ee0b4827a8bfb 0x67213cc16904f1)) (q (w 0x14842d2419d82ca 0x112e1a9844a8b4b 0x782226c3530899 0x5940cf41e182ce) (w 0xde61a78378833f 0x1432287c16b0a1d 0x5ac288450d82d6 0x196e047865a8a23)))) (q (q (q (w 0x2432488c32f1221 0x13b4280490d82d2 0x2af61a88abc964f 0x278a4c3c335130d) (w 0xd4455149e382ce 0x2aa61a98aa89547 0x224cac35d1329 0x194c00446518ca2)) (q (w 0x2632780088ca7 0x5da327c67702ed 0x19ec0bb46778cf2 0xd6e367835a82ef) (w 0x192227cc70509f1 0x1d7433846498ee2 0x19a63a786688ce3 0x19ca335c7070cd5))) (q (q (w 0x1d5438446738d96 0x19ee3aa867e8cf3 0x1a7233fc7550d11 0x1d5c1ad46898eae) (w 0x263a3800886b7 0x1b4233bc7470ced 0x1ca4341469d8e8e 0x19d638186748d07)) (q (w 0x1b4a328c7030ca1 0x1af433146cb8e06 0x19be35e866e8cc7 0x1a8a343c6bd0d0d) (w 0x1af432946a38d7a 0x5b60b680168ca7 0x5a0bec17d002d 0x5bc00b417382e6))))) (q (q (q (q (w 0x5c60b8801682df 0x5a0bdc17b002d 0x1ffc00b46bd8fe6 0x1b463fd80168d9f) (w 0x5a369c7bb002d 0x1fdc00b47039006 0x5e3bc80168e0b 0x62a007c00f0315)) (q (w 0x540c540138026 0x62e1aa850e802b 0x1442286c3550a19 0x14740c5450f86aa) (w 0x143628e850c8317 0x1462287c51d0a1d 0x71448745118a4a 0x1c1e19b89c08a33))) (q (q (w 0x2652384c00b1335 0x126c365472986ca 0xdac2034747893e 0x1d561dc8b188e9f) (w 0x165c2dd47579016 0x18a440b854d0ebb 0x2064574881d0ee3 0x1eee37c86de8ef3)) (q (w 0x47418d8b130d65 0x1fce13484ed0f7a 0x1d5a3fbcb030ee1 0x17323fdc411084e) (w 0x275c10a817f0ae2 0x1fec401ca4b0fff 0x24dc4db87f71032 0x20743f98b130eda)))) (q (q (q (w 0x205c407881306d2 0x203454788070c52 0x47456b47f3902a 0x13f427687bd0fef) (w 0x2ae449b86b90ff6 0x12bc32c8b130eda 0x20544068a8f0fe6 0x205c407881306d2)) (q (w 0x1fce40382690c52 0x243e19a80ff1009 0x191440c8595161d 0xbec35887591526) (w 0x13b43de811d0636 0x205c280881309b6 0x246a4cac2690c52 0x243c4ca8623057a))) (q (q (w 0x1fcc2528add019a 0x17ac407881306d2 0x18a428a862d100e 0x2656316890a8fe7) (w 0x14023b4c7690c25 0xda43f9847908fa 0xcec30947f39026 0x25cc3a485bd0c82)) (q (w 0x1db455c88d7136e 0x26dc3fd87789337 0x18a440b876d126e 0x204c1b48451101a) (w 0x13f44ca8411102a 0x2a3c2378471101e 0x204c1b487f308a2 0x940d847798c56)))))))) (q (q (q (q (q (q (q (w 0x4c0078170804b 0x10b43b888188fe7 0x13bc28187718822 0x26dc35c87f70f7a) (w 0x2a3c4e0c76d1572 0x124c4c94ad7901e 0x270427a880b083e 0x29cc13483631026)) (q (w 0x18b4134880715ae 0x203c3bc85150bd6 0x264e40a89950c52 0x1ef24e0c313068d) (w 0x136c27784c9023a 0x26dc37f87710a06 0x10ec40e876d11a6 0x28b424a840c8ee3))) (q (q (w 0x2a3c4058459083e 0x18b4403877109ea 0x1de440a881d1326 0x1d5a3b8c995101e) (w 0x1d5e2818411083e 0x1ae43fb87bd09de 0x2a3c3b68ab9126e 0x201c53984a9101a)) (q (w 0x20542f5862d04d2 0x205c40787790a2a 0x264e3b889950c52 0x116a56bca730ef1) (w 0x2b5c2548ae9819e 0x1de41b187711326 0x264e1f785ca8ee3 0x202a1cdc39b11c1)))) (q (q (q (w 0x10b420f8b0d09ea 0x27664ec88d0961f 0x1ef440c831b1526 0x205440984ef1562) (w 0x2382589c817161e 0x140a2a9c5530aaa 0x15c44858b0f1626 0x18b430488070302)) (q (w 0xd8c40e8ad70932 0x17b4314880f0ef2 0xa408145558ee2 0x2b3e56786428c13) (w 0x24dc3ab84db09de 0x242c46b876d0eb2 0x2b5c254880d151e 0x20542aa862d100e))) (q (q (w 0x18a440b880f0ef2 0x1afa2aac7710bda 0x23dc2df475791ae 0x1de617a85828ee3) (w 0x25a630a89690915 0x155256bc3c115bd 0x4540ac45558c56 0x132c58cc0711627)) (q (w 0x234c49b86ff07f6 0x16fa594c3b90eda 0x15c1ea4b2b84aa 0x2cbe2068407165b) (w 0x2a3c598cb1d1015 0x8544eb4b3389ea 0x1db259ac5c70b9a 0x205c40c86f71432))))) (q (q (q (q (w 0x114c2288a8e966f 0x10a445b85be88a7 0xc7c32a4b398822 0x1be44ca8ab89677) (w 0x13b43de811d0996 0x2cf61dc880709b6 0x47432289430995 0x23b259fc31b09c2)) (q (w 0x14241fc8b4186d6 0x204c4698b370dca 0x2c0c5938a4f065e 0x20642cb8b3f0f7a) (w 0x202c59e83b9100e 0xda4316862b101e 0x18a440b85551026 0x2d0e2ff8afa966f))) (q (q (w 0x2d161ba836d0d99 0x49c0ac804f0299 0x3ec07a8172968f 0x133c26f8aa89693) (w 0x1cc0ac81150996 0x1dec1ba836d00e2 0x104421b83f907f6 0x1b943eb88110a06)) (q (w 0x265455c88d30df2 0x2cdc28084a5101a 0x205c40583b9167a 0x18b440983690c52) (w 0x2ae259bc62b101e 0x165c3228973065e 0x2cf640b831b1032 0x14e42f582690d65)))) (q (q (q (w 0x109c4ab8b35132a 0x11f426d83b5167a 0x1ef408e831b08e2 0x8fc49a4b3d89da) (w 0x165c49288189697 0x13b43de8b3d167e 0x140a59ec501102e 0x265446b872b1672)) (q (w 0x18a440b88190b2e 0x2d3621385029673 0x2cdc59e84771672 0x204c1b485550c52) (w 0x18ac407862d100e 0x13d42528b30966f 0x203c59b8453151e 0x204c1b485550c56))) (q (q (w 0x2cc647b85ba88a7 0x14244764b378a96 0xfe42bf8b3986d6 0x16fc39589891376) (w 0x2cf6208842f116e 0x1d6a5a7c3210c89 0x2d4626d84ef134e 0x2bda5a9c7570695)) (q (w 0xa9c0724af78a12 0xa9e0a68151018a 0x140a371c6e307f5 0x19025aac4ef085e) (w 0x6ec4864b5793e2 0xd2c464861696b3 0x171c11f854b16b7 0x3c3ec4b5d8b96)))))) (q (q (q (q (q (w 0x151a5afc013002a 0xdac5b0c54b031a 0x2d961b68aa896c7 0x1cc1b68aa90915) (w 0x1bd41fd83f9003a 0x202c46983b90dca 0x1044217841f0ef6 0x205c1eb87d71022)) (q (w 0x3409d47d78932 0x2d9e0eb88e09023 0x20643adc5970eb5 0x15ec17e4b69902e) (w 0xc6c55c8b510d72 0x1ef408e84ef0f7a 0x23542654b5189de 0x47426d8b5116d7))) (q (q (w 0x205c22984ef0f7a 0x265431688070c52 0x165c1dc8b3c96a3 0x10b420f88191016) (w 0x205c22985551026 0x2cf65a885030c52 0x29cc25487d71019 0x114c3168b3d1216)) (q (w 0x157c55847d78c52 0x56c12a834896a3 0x202c205808b0ef6 0x19143b186c90772) (w 0x165c59f831b0b2e 0x1e743de8b511032 0x12e426d83e309de 0x205c4098a730a06)))) (q (q (q (w 0x201c59e890b0fae 0x114c2aa86290c5a 0x1dc62cb87708ef7 0x203a3ebc1bf0585) (w 0x28b23bdc77b0c56 0x107c1c2840d01ee 0x203c54784f51016 0x1554229877b0c56)) (q (w 0x15562578b4288a7 0xff23bdc9730c85 0x131a59ec07706ee 0x110c3fd8b6d8f76) (w 0x109c40583b909ea 0x2dbe4a184c88ff7 0xee431f893307f1 0xdac24749338b2e))) (q (q (w 0x110c2ed850911da 0x2ccc4074b719026 0x165c1dc86609667 0x131c37f871696e7) (w 0x2dd61dc83730a62 0x172a5bbc757068d 0x8fc3228b798b2a 0x1d6448588d696f7)) (q (w 0x18c4403831b0c86 0x15345798597102e 0x2df640c85ef102a 0x205c2888b411265) (w 0x206c40e85ef1026 0x2dbc32149339032 0x2dc25a0c31b023a 0x18fc3ac86ed0e6e))))) (q (q (q (q (w 0x201c31888170b2e 0x20742f784431682 0x243c46b4b6f9032 0x201c18d86430eb2) (w 0x202c499863116e3 0x2df45b7880d163a 0x20742f784db0822 0x201a5b7c4531036)) (q (w 0x165c40b8b7f8c62 0x2e06321863f0636 0x184a5b7cb6f0a09 0x15343ce880505a6) (w 0x2ccc40a80ef01fe 0x1d7c4638b6f151e 0x11dc26d88191702 0x203c27687bd08e2))) (q (q (w 0x206c40e85ef09ce 0x2dbe409836908a6 0x1cec2ca875f0c7d 0x142c3fd85db1496) (w 0x2d044038631102e 0x20742f788130886 0x2e0640a84531036 0x2cd42d7817f0ae1)) (q (w 0x249456e4b839496 0x11dc26d8b81101a 0x203c27687bd08e2 0x2dbc409836909ce) (w 0x1d6419086429703 0x202c1dc84c71282 0x17bc4068443084e 0x2e16229881b09b6)))) (q (q (q (w 0x131c2ed85770c7d 0x250439b857792e6 0x2e1e2f787490e96 0x18c440b8b850a09) (w 0x20342218b41100e 0x13b43de847709b6 0x20742f784e7101e 0x204c1b484531036)) (q (w 0x243c4034b8596de 0x2dc62f78b70921f 0x136c2088b151651 0x2e2649b83fe9653) (w 0x2c5446b87490ed1 0x205c5948b350a96 0x2c744058b710c62 0x11dc26d8b81170a))) (q (q (w 0x203c27687bd08e2 0x206c40e85ef09ce 0x2dbc409836908a6 0x28b42c3840a8ed3) (w 0x109c07b8a4b1706 0x1da45478b331622 0x139c238847716de 0x2a7a3b4c81306d2)) (q (w 0x25cc5a74b298886 0x136c20885bb0e5a 0x1b241a64b4f8b2e 0x2d3c2824b6f8ec6) (w 0x20645948631102e 0x1032594c7bd09b6 0x2d3e02b800b0722 0x202c56f8b8187aa))))))) (q (q (q (q (q (q (w 0x205c28587fb16ea 0x2bec40a8a9f0c62 0x136c40684431652 0x139c40784ed0f7a) (w 0x187c2a584531036 0xda423b847d0ed2 0x175c26447fb9026 0x1be454fc6430fee)) (q (w 0x235c55c87590d72 0x201c485811d0636 0x16ec36e83f89653 0x2e1620885049707) (w 0x205c2cb83b91706 0x2c744058b290c62 0x206c40988190cb2 0x187c2a587bd08a6))) (q (q (w 0x190a594c49706d6 0x24945844b838bae 0x136c3fd8b2915f6 0x139c40784ed08e2) (w 0xda423b847d0ed2 0x249432c47fb9026 0x1da43fd8b331622 0x11dc273847108fa)) (q (w 0x1f623b4c81306d2 0x28b23fdc0fb01ea 0x2052588c15901ea 0x165c5654b2995ea) (w 0x152c5944acb8bde 0x2cce015816c9653 0x25a25c5c2dd1539 0xdb4551496985a6)))) (q (q (q (w 0x17b42ed4b8d86ea 0x176c57b8610971f 0x2b2e565881895ef 0x142c46889bd0ded) (w 0x13845b849bd8bde 0x1da42804b718c62 0x2d062708b409723 0x20345c9c4430915)) (q (w 0xb742f78614972b 0x20745ca86ed0e92 0x1294258879d0932 0x206c40983691722) (w 0x167c4704b9588a6 0xb744714b978b42 0x114c40d85ef1216 0x4cc3ec4b99903a))) (q (q (w 0x18cc5cc47d9826e 0x1e7424c8b95101e 0x204c1b48b910962 0x2e664b98640972b) (w 0x2e6e16e831512c5 0x10041c487d909b1 0x205c2888acb11da 0x2a3c542862f084e)) (q (w 0x1264252846f0822 0x114c40d85010a06 0x20743b4881306d2 0x157c57a4769972a) (w 0xb142f686228fb3 0xc543b24acb8c86 0x138408e8a9e972b 0x2e7639885c0953f))))) (q (q (q (q (w 0x12bc5c84b9f8696 0x2e4640983690ed2 0x2a4a5d0c4af0a01 0x24fe3238321127e) (w 0x2e42549cb9d0691 0x25cc57f4b9d94e6 0x2aee55d84c695ff 0x3925d1c10d0299)) (q (w 0x31e0aa8151018e 0x2aec308850b1651 0x205c28883b9170e 0x110c5a088070c62) (w 0x206c2f7880b101a 0x13bc3de8b151577 0x12644078b9109b6 0x2ca640e8453173a))) (q (q (w 0x2aec5be8b711265 0x207440d880b09c2 0x2dc60948ba29267 0x4a44874b7d9216) (w 0x1ef45be8a75054e 0x10441f6842d1266 0xd8c2298b290a06 0x2e7424c880f1722)) (q (w 0x24ce5c5879c921f 0x110c57b4b298956 0x1cec24c8b0f101a 0x206c5c8876b118e) (w 0xee45504af788a6 0x13bc55d87bc9543 0x2e4457b850309b6 0x114c40d85ef0932)))) (q (q (q (w 0x114c40d881d1652 0x2e74407890f0932 0xd6c36b837a921f 0x2aee4098b5e86f7) (w 0x18fa226c6e90899 0x33c22f46e98b2e 0x1c9c2d24af7892e 0x1c9e2a589fc8b4b)) (q (w 0x171a4fec5110a7d 0x206a587c3a50742 0xf941e94b5f8c52 0x2e1e18a864096fb) (w 0xf761ee83d90afd 0x203a5c5c6550e31 0x1043254ba58c5e 0x2ea62f786e8974f))) (q (q (w 0x2eae2a483a50a81 0x24ca5d6c6bf0695 0x29a427e8499096e 0x24ce1af881d1026) (w 0x190a5d7ca690a05 0x25cc2ef84c905e6 0x1dac55c873b0df2 0xd8c5d742f389b6)) (q (w 0x165c5c34bb19026 0x13ac5674b879032 0xebc59a4acf89b6 0x1da421884fd1767) (w 0x17bc5c3862f1762 0x2ae44b9881d1036 0x25cc567862f102e 0x207440d85ef1572)))))) (q (q (q (q (q (w 0x243c1798a7e8ed3 0x17bc3b4880f0886 0x203440e83f31036 0xb6c48842f3900e) (w 0x18ac179476984a6 0x2e1e31482f2959f 0x29a41ae8bb30a09 0xbcc229835f1026)) (q (w 0x1de42654bb5970e 0x205c5b483b90b2e 0x2b3c4078807170e 0x206455c8a1f0df2) (w 0x136c53f4779976a 0xbce17984530ef2 0x2e423bcc5950b9d 0x110c5504acf9762))) (q (q (w 0x2b3c26d84e9101e 0x20345c88631102e 0x24cc40d4acf9036 0x13ac57f8ab89267) (w 0x17bc4998aff89b6 0xbcc567881d1036 0x2da631882f29267 0x110c55084db175d)) (q (w 0x2da440b8933101e 0x20344098acf06be 0x1222499c81b05e6 0x18b41794acf86e6) (w 0x18cc48749339266 0x205a5b4c2f307e6 0x136c5d48b878c62 0x25cc1798b6914fe)))) (q (q (q (w 0x206c49988191572 0x269c5824933903a 0x165c40b4b058f7a 0x22dc40a85bf1196) (w 0x10cc1d583a1117e 0xd1245fc4530822 0x17e45cb82db04a6 0x2da632286430bf6)) (q (w 0xbce179862d1265 0x24ce209859f0b75 0x2ebc5d8c4a50a01 0x2ca624c8b28976b) (w 0x13f4218842d1721 0xbcc5948500976f 0x2bfc594c81d1036 0x2bfe40e881b0bde))) (q (q (w 0x2ee61af83a115ed 0x243e48784a71271 0xe0e1af838315ed 0x243e17983f3121d) (w 0x190c40b831516fd 0x206455c89731752 0x2bfc59484db121e 0x243e40e881b0bde)) (q (w 0x206428288f7117d 0x114c253881d1272 0x2cd2179c2f3121e 0x176a45fc35d0ac2) (w 0x46c554490f8a1a 0x2ca632a874495ff 0x2dfe33b868b03c5 0x150429f8033035d))))) (q (q (q (q (w 0x2ef624c86229777 0x2bd25dfc56906d1 0xda25e0c53f0746 0x2952259c4bb0966) (w 0x157c57d84bb88fa 0x11dc1f488ba9787 0xd7c2b48a549177 0x2f1e2d385c6978b)) (q (w 0x2aea5e4c56514a9 0xc541a34abb838e 0x2f3618a89349797 0x29525d3cba712f9) (w 0x29525e7c35f0756 0x2f3c5c88363166e 0xbcc27e84111026 0x20645d288170b2e))) (q (q (w 0x19fc0f04b37976e 0x2f3c2824ba58c9e 0x203c59b84e91722 0x176a59bc81305e6) (w 0x14fa5dbc76b0e76 0x165c40a85bb0a96 0x123440c836b06e6 0x1264281841114d2)) (q (w 0x235c39584af1026 0x203440b88d30dea 0x144427482f30952 0x203c4098a4f0c5e) (w 0x188a59bc2f3166e 0xaa43034bd185be 0x2f56170862497a7 0xd8c5c84bd78ace)))) (q (q (q (w 0xdcc2474bd986be 0x204c5e48b9c97b7 0x20525e4c2f317b2 0x234c37a8bc917b6) (w 0x2f2659b881b0886 0x204c52a83a51739 0x20345ec84bf15ee 0x2e7659b82f31792)) (q (w 0x2f262b781810c0d 0x122a567c443159d 0x110c24c88d30dea 0x2e7417984a9101a) (w 0x2f1a59bcb371036 0x1dbc5674b9d94d2 0x2f1e3008bd0959f 0x2cda5e8c3a9117d))) (q (q (w 0x16a455d4bdb8c52 0x141255dc5c70b9a 0x2cdc22984b50756 0x2f6c40b4bdd85e6) (w 0x235c3ac863f0b2e 0x12d45ee861f0bda 0x2f6e1798b3708a6 0x18943008abb1669)) (q (w 0x206453485690c3e 0xd745ec881317b6 0xbcc59b8453096a 0x2f6e26d85009577) (w 0x2cdc22984b51576 0x19e432742f385e6 0xc6c54f4abb8a1e 0x2cde0458158953f))))))))) (q (q (q (q (q (q (q (q (w 0x14fa5eec5a706d1 0xe8c56f4bdf870a 0xe1c4774be1880e 0x23be2398368870f) (w 0x2f8e2b5855f0361 0x1952036c06d0295 0x1542054be584a6 0xd6e1ad86d697cf)) (q (w 0x243236bc24f17c9 0x1d0c2fe4be5851e 0xf8c52247438d96 0x2fa62a58546948b) (w 0x102a594cb290bf9 0xf942e34beb879a 0x2fbe1e1840697db 0x2922506c4211419))) (q (q (w 0xd7457e4a49884a 0x2fc60e385cc95fb 0xe144a48b2d0819 0x2fce02d8158965b) (w 0xf943ff4bf5881e 0x2fb65f68b348fff 0x2b7c3ffc7ff1495 0x2cbc1d28b3497ef)) (q (w 0x10941ae862b0c52 0x2fee1f18a5297f3 0x2f7a46cc8d90c2d 0xe742984bfd8abe) (w 0x30061398a1697ff 0x2c72601c08b0819 0xebc4764c05819e 0x1bd439f4c078a7e)))) (q (q (q (w 0x30262f685de8e7f 0x1892605c08b0815 0x6ba173c56705ce 0xb843104c0d837e) (w 0x110c2444c0f8ace 0x2c362f78b0c9823 0x125a609c5ef12c5 0x140a22cc37d08b2)) (q (w 0xbcc4058bd90d52 0x110c4b44c159026 0x235c4e94c178bde 0x201460b8b5e93a7) (w 0x12644078a2d01ea 0x2034555879d103a 0x13ac5978a4f149a 0x2e4428283a3081a))) (q (q (w 0x2f643548c1509de 0x2d7e40982f31016 0x262e263898b091d 0x2c323b7c76f1821) (w 0x12a41c2881d1496 0xbcc4058bd90d52 0x2032586c4991026 0xfbc1b58b0d0ede)) (q (w 0x1264278835d0e52 0x2f6435485050a06 0x203c40982f31016 0x197417e472996be) (w 0x2c3626984068edf 0x1aa42748b910746 0x204c179880b17b2 0x2f6435485030e52))))) (q (q (q (q (w 0x1ca640982f31016 0x1412586c37f1619 0x202c5ec86a90e52 0x2c12394c81305e6) (w 0x12dc40e879d0eae 0x1aa427884fd096a 0x204c179880b17b2 0x206c229835d16be)) (q (w 0x1ca440d862b0e52 0x1ca61d18b2e85e7 0xda2582c2690585 0x2db43aa4b5f88fa) (w 0xfbc2e34b6d8772 0x157c29f4c1586d2 0x306620f8a4e982f 0x181a60dc62b14a9))) (q (q (w 0x307e3108c1d88f2 0x30861d781cb0ae5 0x308e2fd85f9172d 0x5b2612c11d0991) (w 0x792613c02f019e 0x1f72614c64f0cfe 0xb7441a4c2b824a 0x30be02c816e985b)) (q (w 0x1912618c7571221 0x15645cb4c338636 0x49c6154c358aae 0x30de5648bcc9857) (w 0xd1a61cc7311475 0x190a61dc2d7063a 0x30f618e8347052e 0x30fe12082430c9d)))) (q (q (q (w 0x280e18a8a031799 0x310627784ed06d1 0x310e18782d5068d 0x20ac00a80130fb9) (w 0x311e2f785da988b 0x303601582311819 0x8ea622c00f1889 0x96411c4087810e)) (q (w 0x312e049840e9893 0x8f2626c46f08b5 0x2432627ca1b0366 0xcc11e4c518186) (w 0x290623b8a4098a7 0x27ee11d89fb0479 0x31562578b9d149d 0x56262bc1a30a81))) (q (q (w 0x26c2064c598252 0x2ba62378ae898b7 0x317609a81310fb9 0x53a622c82b1889) (w 0x7240134c5f825a 0x317a630c0b1016a 0x15345ad4c5f81ba 0xecc55b4b5b8492)) (q (w 0x6ca05cc0b9039e 0x68c11b4ab7838a 0x31961f78a4a98c7 0x5340a7821700dd) (w 0x319e08e8706842f 0x11dc5e88b510979 0x20c420d877c98d3 0x14142818c690112)))))) (q (q (q (q (q (w 0x20941b98411105a 0x3dc07383ff07f6 0x24bc49883b909ea 0x201441580710052) (w 0x284451a4c69905e 0x187a508c31b0e0e 0x2f2432c44bb8976 0x27442dd4bc994aa)) (q (w 0x1ce639c85da93a3 0x26c2635cc27092d 0x8f2636c17f04b2 0x1b243a64c6f831a) (w 0x14cc10e858098e3 0x26dc4728a190b7a 0x31d634c822698e7 0x285a639cc730ec1))) (q (q (w 0xc4c50bc647059a 0x285e1348a1698ef 0xd2a4b2c2cd12c9 0x3340b8496792ce) (w 0x6cc0bf81f898f3 0x313c02c89fb189e 0x25544e2840c98f7 0x8f402c89fa938b)) (q (w 0x31fe2ce864098fb 0x2f324b2c64712c9 0x1362640c2551872 0x5b411e4c8387a6) (w 0xb344b34c8582de 0x2fd60488bf4990f 0x14fc2a481c5035d 0x222421587869913)))) (q (q (q (w 0xbf2645c249048e 0x57c49a4c8d93fe 0x5843a64c8f8626 0x230e32388c29923) (w 0xbe24dfc097137d 0x160a4ffc22713fe 0xebc2a3471d8e3a 0x325612389649927)) (q (w 0x1e9c64bc0f70f35 0x326e1c285489933 0x2a9264ec13702b1 0x2b644964c9f831a) (w 0x56409b813309ae 0x2b661c28c8889af 0x64e0cd819313c1 0x1dfa0cdc50b0bb5))) (q (q (w 0x9cc2ef4ca18496 0x17b45ab85bc9947 0x2d5e31286230a96 0x22824b3c64712cd) (w 0xd6c1bc4ca59366 0x152c299435b869e 0x329e4f385de86f3 0x892387c24b0e1d)) (q (w 0x9cc15a4ca98d32 0x149c5ef88909957 0x9245924cad8a4a 0x32be3478224964b) (w 0x2782658c3c50815 0x1c42659c3550a3a 0x32d629b8585143e 0x188265bc1d1140d))))) (q (q (q (q (w 0xb42a4437986f2 0x191c4ff402d8056 0x91c18a834893ff 0x32ee07a892c9973) (w 0x10442df4cbd81f6 0x2c0088102997f 0x237625188dc9983 0x89417c818d1609)) (q (w 0x31e2582c6990cbe 0x1522661c2c301f6 0xe045104cc58a22 0x2cd41d2840c8703) (w 0x157c2a04a21884a 0x9ac18b82f8998f 0x191c6434317866a 0x13b43544cc982c2))) (q (q (w 0x1faa665c5010a0a 0x1ea4666c0e701d6 0x33462798cc9199f 0x56406589f30fd5) (w 0x1e1c045842914ee 0x33462798a7719a2 0x2dc20681cf004d 0x2a540458ccd0b9a)) (q (w 0x91c1248c8b0f0e 0x13cc53b8cd1047e 0x5640658a60804f 0x322e53b84050712) (w 0x27822c6c58d07a9 0x24440e981d9058e 0x1fa444086311512 0x18b454449e190a2)))) (q (q (q (w 0x2784443851103b6 0x25c4a782270176 0x191c2c6840f00e2 0x1b2434c8a77129a) (w 0x15242a585c10e6a 0x63c0cb8c8b0a8e 0x1e1c125841f0822 0x109c54a84f30852)) (q (w 0x6340cc8a8d14ee 0xb34667458d804e 0x27865228502929f 0x102c206837f0a0a) (w 0x333e2798ccc9917 0x1ab40ec866b0071 0x222c13982b713fe 0xc6c35588870c52))) (q (q (w 0x21443f488810c8e 0x2b3439a49ff8496 0x165c2a0854b0b7a 0x18c431688870a22) (w 0x2a5412589ff1512 0x2a4425e815b163e 0x13bc1f787c9199e 0x253c323836907ae)) (q (w 0x22c3c38071031a 0x9c0cc8a8d1916 0x12642798a7712b6 0x1634281847709b6) (w 0x253c1bf8c92929f 0x9c0cc8a8d031a 0x9e2c6850514ee 0x1636544862d1115))))))) (q (q (q (q (q (q (w 0x16324a7c26b04da 0xbc3f5458d84ea 0x9c4138cc301ea 0x2c7c5f0402789e6) (w 0x4ec04b815893ff 0x3d45304acd8fd6 0x222a645c0fb14c3 0x9cc5444c938bde)) (q (w 0x333e31486311116 0x22040ed858d13c5 0x18b4662458d90a2 0x280c3f58a890712) (w 0x1c40ac81150196 0x333c443858d044e 0x2a3435f88cd129e 0x65c0c7834b192a))) (q (q (w 0x33240b0818d0332 0x191c1238ccd1522 0x9c16284f314ee 0x10221c4cc8b12b2) (w 0xf8c1f8858d98c2 0x141428182eb149e 0x1e1c0458429199a 0x13cc53b895b0712)) (q (w 0x2f72013cc8b004e 0x253e2e58389936a 0x278e2808c190a05 0x193a5eec27318ed) (w 0x34c2df864b0b46 0x41c20e803501aa 0x193201ac0390212 0xe4201cc00b079a)))) (q (q (q (w 0x165c32040d5874a 0x168e6588a4e820f 0x1aa42e0847d146d 0x22344f185050822) (w 0x13cc4ad84990946 0x1b1c3a64a3794ee 0x220451b80350cd6 0x9c02088510fd2)) (q (w 0xd6125815b09e6 0x19ae60c847d0c45 0x56c01a8c710e69 0x19ae33586a8806b) (w 0x278c33585a30a09 0x168e53b809112b6 0xb142d182dd1119 0xd601384f3006a))) (q (q (w 0x102c23b83a311f1 0x109c20685050a06 0x26dc51b81088cd7 0xb6436186c50cd2) (w 0x5644c08a89191e 0xdc125815b0016 0x2443358a95006a 0x256c53b84f3004e)) (q (w 0x1e1c214858c806b 0x56402d8051006a 0x9c04884f3020a 0xe8c1c8403594ee) (w 0x29dc0488bf2806f 0xb142d1888c8b1b 0x24ec3ac82b70d76 0x9cc17d86b50d62))))) (q (q (q (q (w 0x284444386291116 0x26044ac8a890636 0x136c0ac80ed022a 0x2a5400586470a02) (w 0x107c55580910cd6 0x1634205895b14ee 0x24427980350f52 0x56201aca77004e)) (q (w 0xd43e4858d824e 0x13cc53b80270122 0x333c2f58634804f 0x14f418d898704d2) (w 0x2a2423e8471031a 0x14041c8823d0f92 0x164093813512b2 0x3ac0768aab17ea))) (q (q (w 0x252c0ac8115199a 0x107c0138a8f129a 0x108c4ad84f30d52 0x26641c8403594ee) (w 0x2c5fa80591982 0x275417e45a382b2 0x150c169830d151a 0x11ec610888d02aa)) (q (w 0x13b428089e30932 0x16445448acd00de 0x27140e881f103d6 0xc411e823b12aa) (w 0x322c3f58959005e 0x191c01a8a910b46 0x2a3c0ac80cb022a 0x10a44a680271296)))) (q (q (q (w 0x256c27986a9083e 0x29dc2138a950846 0x28fc01887ea806b 0x5640658035081a) (w 0x9c4a684f31296 0x34c0a1402794ee 0x142c2ee4035822e 0x16462b485c681a7)) (q (w 0x17022d1c37307f9 0x288c32446698836 0x1a32363c3150cd7 0x1b3a346c1e10ca2) (w 0x1d3644e8013001e 0x2104009800f0fc1 0x1f7419a87e091f3 0x1eee3dd83fa866b))) (q (q (w 0x3c0b7816d046d 0x14c599494b8026 0x23e24eac239046e 0x18b414448f9802a) (w 0x544a542898616 0x13845b78a349297 0x2752511c32102be 0xfac4eb4a3784b2)) (q (w 0x8f251fc5c90b9a 0x2540be4a898612 0x2540b74a8d811e 0x96411b823b03d2) (w 0x2cce5d5838c959b 0x2dbe0e381c1046d 0x2c8a610c36b0a91 0x116a591c6df0886)))))) (q (q (q (q (q (w 0x24c40ac4c7188e2 0xccc07680eb01ce 0x3ac62e4c778662 0x31dc198832f103e) (w 0x323e0d3823c98ef 0x62a63bc0ed18ed 0xfe2658c6550e1a 0xee41fd4cc58772)) (q (w 0x140c1f681549993 0x3fc4834ccf89de 0x56407e898499a3 0x2240478016930b) (w 0xcc43be4cd3812a 0x335e198882e99ab 0x24c25c4cb890df9 0x24c610d80950662))) (q (q (w 0x334407f80f7130a 0x33661988826930b 0x21b24c2c9851629 0x17bc3c94cdb8bde) (w 0x140453984f099bb 0x338631881f699bf 0x338e41283391019 0x339618580cd0511)) (q (w 0x20b2673c50b1059 0x2e242654ce986e6 0xedc5544b898c8e 0xfc40374ceb8776) (w 0x233c498815899db 0x33c619887be99df 0x233c62e802f1511 0x33ce24c85049513)))) (q (q (q (w 0x233c49883311511 0x149c57a493199de 0x4c40ac4a8986c2 0x2c8c6344cef9262) (w 0x209441388330772 0x86c3238b238662 0x233c677898301ee 0x18c43168cd70c66)) (q (w 0xfb42814c699262 0x31a426d814d042e 0x24c40988011018a 0x31a64678cef0112) (w 0x33d61ae835f09e1 0x335c66c84e11645 0x33c431886330c5a 0x3dc10d864718d2))) (q (q (w 0x233c67789831262 0x260e67a8a7e9263 0x136c591c4990a01 0x335e2088cf298d3) (w 0x33be01681ab0475 0x18c431685110a81 0x10bc219836899e3 0xa4017823a99e7)) (q (w 0x164c314851699ef 0xa541ed839a99f3 0x18fc2dd82050376 0x7e21cdc5bd0c82) (w 0x5fc5b7823b00aa 0x16f267dc1c70382 0x33fe1248cfd8a9a 0x34061af8a69117d))))) (q (q (q (q (w 0x1b8a681c55f0b91 0x8e2371c4f50772 0x29a427e4d0580e2 0x2ae450f85809a0f) (w 0xee42654d0983b6 0x140423e8cde9a17 0x1ce639c85309a1b 0x117c57b800d071d)) (q (w 0x117e2cb8b30871f 0x734598c3af0ae5 0x5d413d4d0f8c3a 0x194434286a1033e) (w 0xbe417e801b017e 0x23343588225044e 0x5d60ed83450d7e 0x1ac4113804505f9))) (q (q (w 0x5d435f8685919a 0x1a120bac1db068a 0x76c2c0468583b6 0xebc1d188ca8d43) (w 0x15040e5823a9a23 0x128c4b44d138346 0x1a6e34d864e92d3 0x236214808d0815)) (q (w 0xca619481850655 0x2b7c1c883e3165d 0x142c473876c8657 0x3456221898a91cf) (w 0x2dae19b811d16d5 0x345e42584a30f41 0x346641a84a30f3d 0x346e04d80890871)))) (q (q (q (w 0x1c0a68ec3ab0ae5 0x26c268fc79b0946 0x2d7a690c1870432 0x141453985010756) (w 0xd7c1b184389a47 0x2954693c4fd1a4b 0x4dc0b64a558976 0xa841614d298266)) (q (w 0x13a41e384d89a57 0x34b61e584d8878f 0xe9624b83a515b9 0xa2a697c055046d) (w 0xf2698c2c3019a 0x34bc11d4d33875a 0xd7455589389a5f 0x188423c83889a6b))) (q (q (w 0x17821c4c625147e 0x1cfe2218b930e7e 0x34de0e581c50475 0x288269cc0f71909) (w 0xf5445e4a2186ba 0x15ac51f4d3b86ba 0x26b604789ac9a7b 0x141269fc3311049)) (q (w 0x37c0894d41949a 0x35162538a409a87 0xfcc27b8a6f104a 0x3ac3ee4d479056) (w 0x12040134d4981ce 0x2ba62488ae8804f 0x16ba6a5c47d17a5 0x3fc65e45af8a52)))))))) (q (q (q (q (q (q (q (w 0x35260768d48997b 0x1fca62fc32318bd 0x10942c847f3802a 0x16462798b92884b) (w 0x2ee23aac4f50ea9 0xd845e24b938752 0x2f161978c429773 0x1132621c16b1965)) (q (w 0x148c3a1444d86a6 0x2b3e27a8ace8e87 0x32e2501c32f1405 0x59c3464cb38666) (w 0x2c961988b248d1b 0x32525eec15d17b9 0x149c6914c9582c2 0x348e0bf8d3c9973))) (q (q (w 0x2ad2559c4f51565 0xd7456b4ab5830e 0x2e5e2908b9695af 0x30d24c5c4f31315) (w 0x14846114c358a3e 0x27b619989ec9847 0x321a5cac32f1729 0xcbc3634c878662)) (q (w 0x64e0b281928d8f 0x2d6a2a9c51f0aa5 0x13dc5ba4b5b8666 0xcde19b8b0496eb) (w 0x31b2582c4f31821 0x13d45504c11830e 0x2db627b8b6c9543 0x288a4e2c09b1389)))) (q (q (q (w 0x13cc68a4a2384aa 0x23e642088f898db 0x272a68ac3c90119 0x142c2994d3d8642) (w 0x204600588109a9b 0x2ada2ccc59911c1 0x6726a7c0330a76 0x83c0fc4d51803e)) (q (w 0x275a6a9c2371a5e 0x340d84d5586ba 0x14a42e44d578516 0x35542b84d598a4e) (w 0x34ee69d83908ae3 0x1644ea4d55938a 0x163e2c785109ab7 0x15ce2a08bab0ae5))) (q (q (w 0x103c45e80ff0721 0x10e427e48bd80ba 0x35761af836308e2 0xe022adcb8b0ab5) (w 0x5b46614381812e 0x330c0d3816c9717 0x3d407d8c849abf 0x358e15486209ac3)) (q (w 0x22d26b2c31b0d75 0x22ba6b3c8a70a9a 0x32126b4c8a30a9a 0x543814d6b802a) (w 0x35b6450800f0026 0x3582599cb330a91 0x17bc43e4d6f8136 0x2ccc2e28a469ae3))))) (q (q (q (q (w 0xee42c24d738a82 0x180e30185ea9aeb 0xfa6bbc1eb046d 0x338418543b38766) (w 0x176a670c0110196 0x13bc5264d798886 0x35f62a686689af7 0x35fe45085ef1139)) (q (w 0x5438185ef0e99 0x36066bf800f0026 0x3c009801502e5 0x540b64d838a4a) (w 0x361e23986069b0b 0x36263c9841b10d9 0x22326c5c5ef1161 0x222a6c6c7d509c2))) (q (q (w 0x2e926c7c7d309c2 0x59c0268d9183fe 0x365607182ac9b27 0x11d623a84730559) (w 0x20926cbc5ef1069 0x11f45e44d199a32 0x36662a686129793 0x25cc6cdc3211469)) (q (w 0x25cc58086229b3b 0x28d44f88a3a9b3f 0x368612f823893e3 0x368e191827d0615) (w 0x14426d2c6d70da9 0x128c2c84da78c62 0xeac1d486249b53 0xa1413e86069b57)))) (q (q (q (w 0x29a42d585ca8c0f 0x368a6d6ca4f095e 0x32c1854da3825e 0x110c5ba4daf8506) (w 0x15c62b88a3e96eb 0x1aea6d8c1a90585 0xdcc2464ac5958a 0x30d424f86109b67)) (q (w 0x31cc3204db5972e 0x31ce2cb85ef0a9a 0x8ec4fd805d1ae5 0x6a4599809b1332) (w 0xada6b9c51101f6 0x24464b4db784e6 0x129c5228ad50816 0x13ec3d68a711522))) (q (q (w 0x1cd40cc896c992f 0x3d412585bd0f3e 0x1e6c3b9854d0b2e 0x25c045879d0f66) (w 0x316c55883cb00e2 0x1eb43d78be1081a 0x1e9454c87b10c8e 0x2a4239ac7a709ee)) (q (w 0x251c45d8471163a 0x1e6a4b6c7ad0d52 0xf8c0488a4d180a 0x1eb41c28949081a) (w 0xda26dcc96d137e 0x2a4427384e9161a 0x25b63d6896d1b72 0xe8c1d787350f6d)))))) (q (q (q (q (q (w 0xda44b68505149e 0x1cd627487ad09ce 0x1eb439a84e91a81 0x2c3625485048e6b) (w 0x1cd639a8c970a09 0x57c19082551525 0x1e5c3db854d0c8e 0x13b43b98a9115c2)) (q (w 0x10a44a387b308fa 0x104421184270d52 0x1eb44b687af0e6a 0xc8450089ca8e6b) (w 0x1e7c3db85ef02be 0x191c26d80ff14aa 0x10c41d584eb0f2e 0x115c3da8cf30ee6))) (q (q (w 0x293427383690742 0x1e9c53887ad09d2 0x25b639a87a509ee 0x29561a4893d0d75) (w 0x1e9c526896d0a09 0x1e9453884f709d2 0x326239ac7ad0e6a 0x1e6a4b6c48101fa)) (q (w 0xd12549c0f501f6 0x1a3c1a2495392a6 0x3c0b7468f844e 0x3c3f14c97802a) (w 0x326643280150026 0x36e643381991045 0x2dd26ddc90b05e5 0x1c744844b758a16)))) (q (q (q (w 0x2eea38ec32f03b6 0x142c4424dbd8abe 0xcbc19c881e9b7f 0x6340e882369b83) (w 0x294e5298ad29b87 0x20ba6e2c07910d9 0x1ba6e3c81f03b6 0x53e0aa814f00a2)) (q (w 0x8e2655c32f1955 0x3726005802b03f2 0x33264178cc91045 0x1af26e5c013002d) (w 0x22440098015001e 0x1d3600a874c9b9b 0x1a5e113869707f5 0x22a2654cca90c91))) (q (q (w 0x115a6e7c8350332 0x1db26e8c3a10752 0xcbc3594dd3865e 0x375612483488d67) (w 0x375e19782710575 0x1d12651c4431945 0xa4c13d85fd0d46 0x188c65c862484f7)) (q (w 0x1e9c6ecc4b90d47 0xb1416689711bb7 0xeb4054803c9bbb 0x14ac293861e807b) (w 0xdcc1dc88a28153 0x228a6efc3fd07f6 0x8a4484882f0332 0x2b2656489109bc3))))) (q (q (q (q (w 0x20ca6f1c5970d41 0x2aaa6f2c82f0c52 0x12ac43a87c709de 0x2d4e1678b529bcf) (w 0x26b46f4c0f51abd 0x37b66978cc29bd7 0x36826f7c4790979 0x6145284df18112)) (q (w 0x37ce20d877094a3 0x14123b7c76f0995 0x29a44ab83690746 0x17ec55d4df590ea) (w 0xc7459d4abb8bde 0x37de093892c9677 0x37dc0ac4df981d6 0x37ee24c84fe9bef))) (q (q (w 0x1b5c3a24dfd89b6 0x79602381e49bff 0x37fe14b8dff0bf9 0x79611281e50451) (w 0x32c2700c5d11a61 0x32c632085ef0bf6 0x67a57cc1ab15f1 0x67e11282270036)) (q (w 0x24b2701c08918b1 0x18343204e05825a 0x18e42de460d8b7a 0x19ec0cf4e078c26) (w 0x1194512419f8c9e 0x1a6c13c4a258982 0x382604481588d37 0x15345758d510a65)))) (q (q (q (w 0x382e0f982389aa3 0x193c460867b1aa1 0x383650c85809aa3 0x2cca707c0930471) (w 0x2e64360402d805a 0x38460938a6c9733 0x102a613c3cb184d 0x23c6af4e138796)) (q (w 0x385e098892c9c2b 0x188270cc32f11ad 0x12e43114e1b8abe 0x169633b85a49c3b) (w 0x387e681820f147d 0x38862cb8e0d1ba5 0x388e3c284370b95 0x9643f34e258b2a))) (q (q (w 0xd7c6fa4e2784ba 0x14126fac42715be 0x13b46794e298852 0x1414716c5011c57) (w 0x38c65aa8aab1c5f 0x272c24c84db1455 0x38ce43e8d711826 0x313c00580331389)) (q (w 0x9543344e35847a 0x58407387a69c6f 0x2540478785125a 0x1644964e398112) (w 0x38f607587a69c77 0x38fe04780e71259 0x38ea6edc2cd1bb5 0x38ee065823919ee))))))) (q (q (q (q (q (q (w 0x26c720ca7711ad 0x8f40c682b89c87 0x235c5898a0703a2 0xcbc1a386bf12c2) (w 0x15ec2654e45862a 0x390c7224e478c8a 0x209419783470d7e 0x18ac4128ddd062a)) (q (w 0x1e9c6fc87c69c87 0x564065816102be 0x2c0c51d4df99c72 0x2b2436284db136e) (w 0x2b262cb83151222 0xab449681270651 0x18043d3810d01d6 0xb144b882cd16ae))) (q (q (w 0x21ec3f385971592 0x1e1412f825704b6 0x32c71d823f1bf2 0x21e47218e3902b2) (w 0x20ec18a88250c52 0xc541978c0096af 0x20946ee887d1c87 0xb3471e892c9bbb)) (q (w 0x24ec11e8db700b2 0xbec4c386b5031a 0x38e40ac81150196 0x2d5c43e82731bba) (w 0x20ec412832f062a 0x37762aa8a6896af 0xada56bc41f15ad 0x33cc2824e3d859a)))) (q (q (q (w 0x392620f8aaa9c8b 0x31e2580c4db1601 0x392e0758159011e 0x16435f8b4b0471) (w 0xa1c49686b1151a 0x3ac08a80d105f6 0x2d5c134832f1c96 0x40a068c83b062a)) (q (w 0x4540ac80cd012a 0xd1c35f86b105f6 0xcbc06887a7059a 0xc545ab8269104a) (w 0x29dc35940d19076 0x31e402d8137011a 0x9a40ac811501d6 0xa1c71e87a6850f))) (q (q (w 0x45417d86b51276 0x38e46fc81590f0a 0x9a4412832f01a2 0x34641d831516ae) (w 0xa1e35f8e191075 0x1d9255bc02b156d 0x19ec3274b57865e 0x38f6386850c8cf7)) (q (w 0x5624eec32f13b9 0x2e845d74e3f9c7e 0x39c0758df69743 0x38ee71d81589bef) (w 0x37e4725c7850112 0x23c092892c9c9b 0x37de0758df71c7e 0x2d5a71fc47b02a9))))) (q (q (q (q (w 0xcbc50e4e4f8626 0x140c2588cf2943b 0x394e3d38e518a02 0x1e1272ac2730d65) (w 0x11e455a4e5784be 0x340c70d83890c4a 0x21dc43a887b131a 0x39661248b94956b)) (q (w 0x15724fac59513e9 0x396e29985370732 0x141272ec2491221 0x1e1421b8b17129e) (w 0x8fc124824710f6 0x36dc43e494f90ea 0x1afc4b08629065e 0x25c44a78e5f9222))) (q (q (w 0x20ec41280d1101a 0x244e19789129cc3 0x26d4731c3ef06d1 0x399e2828e658b96) (w 0x1e1421b8b17175e 0x244c11f82471cd3 0x21d40cc891510f6 0x1a8248ac87903b6)) (q (w 0x193c385859d0316 0x9cc138864b0ca2 0x26ec34282f9062e 0x1afc0cb818f0d62) (w 0xc5419789111226 0x398c5d7468583b6 0x340421b85cb162e 0x924123887b0f0a)))) (q (q (q (w 0x245443b8685047e 0x213c4b88e6110f2 0x20943f2887510e6 0x245641d80d1101a) (w 0xcbc1128d9f0d21 0x3986314887c9b3f 0x20926dbc32f1b6d 0xb146ed4e5f9cbe)) (q (w 0x20944a78e5f1bb7 0x140426d8d9e9cbf 0xb1416687a70972 0x173a489c3151226) (w 0x12e41f783f10172 0x10dc2828503149e 0x924123887b0f0a 0x1a1205cc875047e))) (q (q (w 0x2e448981991bb6 0x245472f887903b6 0x20943f28873109e 0x34641d80d1101a) (w 0x28ac2e384991635 0x1aec32084db0b2a 0x1ad435888c70eb2 0x1a16213832f05f2)) (q (w 0x7640cb818f01ad 0x76c33546b583a6 0x293c49c466b865e 0x245652785049227) (w 0x2c6e27684ef0d52 0x13bc5274d9f93c6 0x14326edc5030a0a 0x10dc2824e5f8cf2)))))) (q (q (q (q (q (w 0x14342f985dc9cc7 0x892735c70b02ee 0x10dc2814e6d83a6 0x2d365a68a769cdf) (w 0x1732732c4771cc9 0x7445014e71884e 0x25cc72382fc9ce7 0x1afc36086b11282)) (q (w 0xb843f34e75865e 0x16ac5df4e7785be 0x173a5dfc5cb0b9a 0x17aa4fac62113ea) (w 0x18041608e7995d2 0x8e40f487e712ea 0x39ee0ed82f892eb 0xbf417c80bf17c9))) (q (q (w 0x18bc4384be5865e 0x39fe0d48dec9cfb 0x2bba740c50b0bc1 0x1ac45f241cd839a) (w 0x24d40ba86bf05b6 0x1732577c1db065e 0x2d5a21ac561086a 0x18bc54545618492)) (q (w 0x287c2c24b579076 0x396a741c50b1572 0x2492742c6550e32 0x38cc16e87a71556) (w 0x21d4213862915fa 0x3a1e41d8315065e 0xa7614e82a30585 0x385607a8e151c75)))) (q (q (q (w 0x1afc1a382c501a2 0xcbc5ca88d7047e 0x39fa744c83b062a 0x2f341a3823f058a) (w 0x2662745c315065e 0x34441d8b131ce6 0x2d3625f8b4c9ce7 0x25cc35d84db1cfa)) (q (w 0x21fc41d83150d82 0x1e9a73ec62910fa 0x3a361a382dd01da 0x20ec18a832f1cfa) (w 0x234273ec0d110fe 0x25cc46386bb18d2 0x3a34747c6c10d86 0x21f46b88e7d10f6))) (q (q (w 0x20ec18a832f0c52 0x21dc74480d110fe 0x109c5fc8bf69cfb 0x2fde43a862b14ee) (w 0x289429883970c21 0x9bc1ee859d0aa6 0x1aec32084650186 0x25cc463819b01a6)) (q (w 0x1b0c46089bb0e6e 0xe5e28586bf0d82 0x2fdc43e8d711d1a 0xcbc3f28873109e) (w 0x34443f883b062a 0x39f443c88771d12 0x26dc11f8cfc944b 0xd1c0e886c50472))))) (q (q (q (q (w 0x1e9c58982dd140e 0xcbc53b80ed0136 0x3a36068883b062a 0x1da43ac824f1aa1) (w 0xe5c3208c3b179a 0x18ac43e8d710a16 0x289443d85971d1a 0x213c43b8e7d10f2)) (q (w 0xabc19787e510e6 0x34443f883b062a 0x32f2512c80d1d12 0x354606881a90cb6) (w 0x2c4c4cc82dd196d 0x29dc076809b0f4e 0x21ea65bc0d11076 0x35c432085971ae6))) (q (q (w 0x354443c8cb70c56 0x289474586c112e6 0xc54068880d1d12 0x14ca512c87f1076) (w 0x2f940ed821d1576 0x16542a586410bde 0x1e1421b85cb0b9a 0x904389834710f6)) (q (w 0x8fc12482470486 0x1dac35f87590cbe 0x21dc46b8649172a 0xabc19787e510e6) (w 0x21fc41d831501a2 0x91c53687849577 0x1c44f68cb7997a 0x20ec18a80d11626)))) (q (q (q (w 0x91c7114d51822a 0x16542ce8aef047e 0xabc3f28873109e 0x2bbe41d831501a2) (w 0x28643ac8cb10d41 0x1adc35882430482 0xc5419782fd1406 0x1a865778d5103b6)) (q (w 0x21e40ed856110f6 0x1f9443985d10c52 0x14b443f883b062a 0x19022b0ca251576) (w 0x1d6411f82471c4a 0x396443d88d7172a 0xc5419785611ae2 0x1586512887f1076))) (q (q (w 0x165c5e6873119fd 0x21dc5fb887b0492 0x1584512887f1076 0x1a8235bc62910f2) (w 0x76c2e887e510e6 0x354450146a19076 0x1a8443d82491577 0x21e40ed86b70a5a)) (q (w 0x289443f883b0c52 0x18bc7438a768d43 0x3a3c5e646b790fe 0x21dc35b887b0492) (w 0x1584512883b062a 0x21fc3508d7110fa 0x295426d8b4c8d6f 0xcbc3178871129e)))))))))) (q (q (q (q (w 0x253e43e883b062a 0x140c2c9840111d9 0xbf428481d114fe 0x29dc26084c30bb6) (w 0x295426d887510e2 0x1cdc358832f10fe 0x25cc32085950d7e 0x18bc18a8bcd0d82)) (q (w 0x1adc4a7887b0492 0x21f42b08a251076 0x130643f86a11ae2 0x39a2261cb171ccd) (w 0x2f34659887b047e 0x213c285839718e6 0xc543f2887510e6 0x20c4f78784872f))) (q (q (w 0x24b41e5840b00e2 0xb0c3d381ad01d2 0x1a1416282dd04d2 0xc5419784271c66) (w 0x20e068887d1076 0x1a161978caf1799 0x257c599818d196e 0x18d4041886101f6)) (q (w 0xe5c43b81db0a22 0x21f46b884c110f2 0x21fc51285610d42 0x2f32041c0d11076) (w 0x21ec12485971732 0x35c426088790106 0xc5443f8a250d42 0x161c6fa40839076)))) (q (q (w 0xe5e2138afd0b96 0x1afc1a382c51c29 0xcbc31783971c82 0x3445ca823f062a) (w 0x3456643979076 0x18945158e77071a 0x31544cb84bb1772 0x21d41cb81a90abe)) (q (w 0xe5e31480d10106 0x2e5411f82551c95 0xe5e41d839710f6 0x29dc04d80391915) (w 0x130606883970c5e 0x13040d48a2f1ce5 0xe5c3178a770136 0x39781a2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(18,1035923583082487945),(19,14630510679),(22,8523413693231168536719),(26,703177750965524787600633831443),(27,1035947225669755014),(28,8671005660219421343883),(30,941344690694856838),(54,6936754980772325261457),(65,1117010367815008288),(67,792729752825897095),(70,113813010899089),(84,16711983320),(92,1121513960731189295),(99,66498742345067553988214924),(104,117660227911766),(105,13651113095330943262770),(106,1049465171377447046),(107,16616688732438838669006218255830958086),(131,1711431637659377724),(167,66498447197157976588845200),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(186,1271288134118283419544117591293863431802052642),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(197,194621209362531),(201,2089335797133173826439968242941962),(205,13651113095330943262802),(206,10846928735012546469894),(207,3367551376800435427685103380448792050972033058),(215,819750800968704134),(216,1035923583082487942),(217,1035927981128999046),(218,1035927981531652230),(230,1040455771153162409),(240,10994520702001000833034),(241,10994736874783114616842),(242,6126025544605040431963892701560870),(250,1053944579064430763),(251,1053937981860438154),(252,1053944578930204810),(262,103915594293390),(267,66498447057536491931697290),(290,13577348635934796931113),(316,11289668611578937106450),(317,36272091640008663909163026),(323,1445773140613120086),(324,56826413423925238221193362),(325,1089973376486105234),(334,103916131229862),(339,8117522241875204046988),(371,1121523315305160857),(373,136351858475160),(374,11806195461140489961489),(377,95663820357678),(383,3468267141473241481242),(395,1414162722278776874),(404,12685099164),(405,4746653366473757432139193024839814),(410,6863008530825745580095),(411,1072111691360620170398830813226),(429,247614002861602096447494873094),(444,108208048433037489554079782),(445,2069053393575331976329668780900358),(448,132505044328583),(449,8929264583050610270409),(451,118211460325511),(452,616566986089552809716092371116),(455,4908912642396202648349303235002568),(459,8670933587230072684576),(461,4237642502641024136902981601790237691821367330),(466,8597218685024632193230),(467,1121528813870252208),(473,1049431082355728518),(479,12175328513094859710474),(483,986403780873633931),(494,1630361895557636173),(530,1121528814205788361),(538,1085494517279621265),(549,12470404365078758055954),(550,282280555275775397087943393298),(553,133604085973038),(554,8117553797862142460051),(555,1094495120471548102),(556,8966090515553747280019),(559,4169446102999400841278),(570,7859263338288086687922),(601,1121521666105114777),(605,9187568547375831818456),(609,1085492869354619056),(619,986405980031008854),(636,1837520880809984078),(643,14765719633),(646,194620672491619),(647,194621209395299),(648,16242262243),(650,15705358563),(651,16242229475),(652,136355079839911),(681,2454431560583041301546289728946210),(682,1121529914053157077),(685,2434149150677748454006948261855266),(686,13282196226605859799080),(695,1080992019110232232),(696,614091106010991057464523587752),(697,9150666051479267508390),(699,69293514628531661270652851772896010322),(700,2454451368833296749082463522988049),(710,10537255051),(711,16242204843),(712,1540294300586934359),(716,153825742750172195952898288667683769876514),(721,100949106390486919353589774),(722,2271899778577775211286597128749090),(726,131957302050988),(727,130307833176236),(728,131957301805228),(766,13724918087124272185396),(769,8966135550450710519986),(770,136355885498580),(771,1103498469489172659),(772,963870386017157263),(774,940945655496914586780666634288),(787,1121530463204606105),(804,28991799358),(805,14351864145614343323654),(806,8486466158039661658246),(807,14315123789751604543522),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,36574249222369283047620663),(812,75264635363109006095352008),(813,129204361674891),(814,2842939),(815,3547451),(816,32644465531862044113453116),(817,3350797),(818,3252501),(820,13577312602188029493265),(821,3948026603128125538351),(823,3350811),(824,3416349),(825,3547421),(826,3318049),(827,14647165183078376472610),(828,3187043),(829,10884029392041627942946),(830,11745312907),(831,3186987),(833,3285287),(834,2176931999321183010848),(835,3350823),(836,3219763),(838,163425616307353245215308726278),(839,18740564065543567920414734),(842,20334755902),(843,1906744597028558015456429025345550),(844,3547439),(845,2028384577732141402395546015252498),(846,14647165200672710262850),(849,16711876792),(850,1914089222441615402),(852,125358554357967),(853,2292177233096428516290289721532430),(855,3547447),(856,3383611),(857,423371354281492506),(858,2028404386284037923464322595741730),(860,3416379),(861,1711434386572542012),(862,1035908187906162790),(867,51681006338090),(868,3547457),(869,14942313105852063088706),(870,2028448957264014187361744988487686),(871,1089951383434608754),(872,1080944184179867760),(873,702641815480746012),(874,15052993570294320398402),(875,15089945614031377539106),(878,3023183),(881,3948013103325701980174),(882,3514703),(884,1711431637659377756),(886,3383639),(888,3449175),(890,3514711),(891,1630365194696540234),(892,3416411),(895,3514715),(897,1116972981198831736),(898,1053922586415644778),(899,11585037195888474431514),(900,64685206127272410331078795),(903,299615645461936815731579936785),(905,3449191),(906,113813011087505),(909,1661887643309064234),(910,32644945066125572801159182),(912,264948790558054204299589271594),(915,132505110683753),(916,70730204205267426326708425),(919,299616552525281457371286798416),(920,3023169),(921,1085494518957400233),(922,121506236194840),(923,3383667),(924,35063091988392191936053318),(925,3449203),(927,34760233299147434503102514),(929,297140974714950986839901093940),(931,122408203798455938494070850),(934,8929251051358054056050),(935,114363102478407),(938,100949254004974105169363023),(939,21542715454),(941,4169446097501708337212),(942,1657386792460812368),(946,423372453860212768),(947,833263249520951440),(948,1441218408795824169),(949,28186492990),(950,28454928446),(951,1906774311216278323433512003518490),(952,4169446097500903030832),(956,1085495067505197165),(957,229255959773244),(973,684627416971264024),(989,12802463769505168965646),(1003,828762948696940713),(1004,75264524642109967228846280),(1006,819735405792378934),(1008,837749804301860922),(1009,927821796849270862),(1011,963869287847886934),(1013,981864992377716826),(1015,125903880405126),(1017,1026919683100868776),(1019,11584965139944509423645),(1021,100616992014382),(1023,614091105900292577526392905928),(1025,614091105900292577526392914120),(1032,981886983818403975),(1115,95667176218673),(1116,196819561537603),(1117,125359158403281),(1118,69520872404140442883547270),(1119,1085496168560591049),(1120,3383655),(1121,28714054498908069307957286),(1122,423372453054775325),(1123,3449209),(1124,3088705),(1125,1094503917638443206),(1126,3383599),(1127,12215238719),(1128,13872496542763753201752),(1129,28723363902),(1130,23287545918),(1131,27716730942),(1132,4464580491881910616120),(1133,132506990542897),(1134,1693419988130127897),(1135,36574286196931022469922886),(1136,2028448957264014187371642338213922),(1137,4464634535077439062072),(1138,3481959),(1139,34760565381074805980643366),(1140,36574286196931022201487422),(1141,1855549574715605048),(1142,74962256293719262832951494),(1143,1103507267192979656),(1144,1026940026280878283),(1145,8412692695292820635790),(1146,13651108582383788974135),(1147,24763940926),(1148,837768498281513018),(1149,1058448728514674830),(1150,91277699689437103546294314),(1151,11806425148020624842784),(1152,423372453591834674),(1153,1080949679992578107),(1154,113811266068646),(1155,12483739711),(1156,91277847263391892245962766),(1157,12483674175),(1158,282280554095039643588122443794),(1159,111838699131638170830815314),(1160,175925820325936),(1161,1121528813668892873),(1162,136904500183244),(1163,132506722082992),(1164,109962371203209),(1165,837771247731761298),(1166,2629947),(1167,1044962122311065775),(1168,136904768422041),(1169,13960290457),(1170,16175005903),(1171,10268360758),(1172,963866537121988686),(1173,13892968602),(1174,963850593868234838),(1175,819733752497750062),(1176,12550848575),(1177,1657386792259280973),(1178,1441184870067208224),(1179,3481935),(1180,16175005897),(1181,3449143),(1182,3121473),(1183,34156102435237043630243869),(1184,3383643),(1185,3121499),(1186,837755852756664378),(1187,1026942225773895887),(1188,1040449725382910154),(1189,8412526042313250930856),(1190,119861129502799),(1192,3481903),(1193,18740564065543567920381966),(1194,113813011087535),(1195,132505044336838),(1196,981902378725531702),(1197,125908712865887),(1198,7822338331537795268742),(1200,3383607),(1201,36574286084318489246892064),(1202,3505129099475332366361),(1203,3505133605823738855456),(1204,36574286111353832382849049),(1205,3468267135425726169102),(1206,118207701663768),(1207,792729753295634571),(1208,1117010367546572857),(1209,3416445),(1210,186346119816440083542518367503231674789393712565805142),(1211,13892796555),(1212,13893066891),(1213,113811266068650),(1214,14315123807345938333762),(1215,78624410157102),(1216,102814740168794),(1217,14631379100),(1218,1761343),(1219,2213875031463086571546),(1220,3383631),(1221,3394610784962907553862),(1222,9187528005075795230806),(1223,2941271),(1224,13893214383),(1225,1085489020191482032),(1226,16308879423),(1228,1040432130981970062),(1229,36574286196933771651694654),(1230,8486484121853924925523),(1231,8929260079443331440723),(1232,1035930179346415677),(1233,1089973374874959933),(1234,842269348726947979),(1235,95667981099054),(1236,128653330300989),(1237,13208413754460270542886),(1238,102816149790859),(1239,932347939015483531),(1240,74962293209726508034556072),(1241,16711983288),(1242,132505715417264),(1243,3481969),(1244,131957301846188),(1245,3383659),(1246,36574249303445074409619530),(1247,127007553347719),(1248,11806195462790361382941),(1249,28714054462873773724016654),(1250,8634058125027579388042),(1251,8634058125027579117706),(1252,1715905546915610656),(1253,4280058990355221512224),(1254,8486484158686758821927),(1255,255044362147287244147764895758),(1256,1670897591410032720),(1257,36574175471425635465281592),(1258,792729753094414482),(1259,130307833036972),(1260,14056963983500848717912),(1261,4464634542775094444088),(1262,1445688469694595098),(1263,1117012568180719711),(1264,1026940026012393672),(1265,136904500281551),(1266,837748151007264784),(1267,3416435),(1268,3088755),(1269,91277847263391892178780174),(1270,2213825487468602064910),(1272,4169446096401391386672),(1273,114363101986951),(1274,940909694381535612592572465212),(1275,1666398390298755122),(1276,69521315265629591570571398),(1277,8633913992245169733770),(1278,1089999768255258822),(1279,616566986052591759879292182730),(1280,136349642858551),(1281,265738769112760346),(1282,18740564079058764513411098),(1283,3505147117171974078490),(1284,9150422825756194070571),(1285,3468402267056396288026),(1286,1085492868750647503),(1287,13208332681418425950255),(1288,34156102421708652494954522),(1289,13872496541113814548536),(1290,1400971),(1291,6604362253341659758617),(1292,3481963),(1293,96218677321870),(1294,11585073225236054728730),(1295,3416427),(1296,1085496166949920910),(1297,4169446095850024706065),(1299,1612416766616289350),(1300,125359024177359),(1301,132505916866767),(1302,113809252540462),(1304,131953073455153),(1305,131951059410991),(1306,1711429987989159996),(1307,8892118868581959295122),(1308,3023191),(1309,1657386792460615728),(1310,1040449725315760270),(1311,1085496168627437740),(1312,1026942225773961416),(1313,120411020501200),(1314,1026942225639629000),(1315,114363102478511),(1316,1085485721589465289),(1317,74962293209726508034818248),(1318,125358889951436),(1319,136904500256972),(1320,136351858401432),(1321,68916926151810173283926151),(1323,125359158419656),(1324,13872496542762007986201),(1325,13872496542212252172313),(1326,136903694680169),(1327,136903694032953),(1328,8043744287072197853279),(1329,125908712800351),(1330,14497259731),(1331,8043708237934213775455),(1332,132506453704913),(1333,1121529363693240532),(1334,10335953035),(1335,981897980679020598),(1336,981897978665754648),(1337,1769677),(1338,136353804820632),(1339,119861130412127),(1340,136905573728361),(1341,125908444364895),(1342,7896134285344537362527),(1343,1802441),(1344,1053959974374162527),(1345,963883579619401744),(1346,963883581632667694),(1347,1080981572138434655),(1348,1040457423172321486),(1349,8043744272225300602907),(1350,99517547561103),(1351,981902378188660782),(1352,981902376712265752),(1353,100615515619352),(1354,1080983771698561119),(1355,977398780709625990),(1356,1058466322915647686),(1357,133056142303399),(1358,4464630031477811691576),(1359,7708172398799740258523926007078941),(1360,3948017612972844769342),(1361,2028466290842674116885172300431366),(1362,127007620407462),(1363,1441185969377378333),(1364,2028466291749516060052333485178886),(1365,125358889861273),(1366,132505110650929),(1367,7626978365443625745080110457028633),(1368,8892384613399460028624),(1369,32342381650910976496230442),(1370,75263528306233309789995094),(1371,1049465169229701263),(1372,27918057534),(1373,529894555037860557360940269600),(1374,262466865186225991416331452422),(1375,14698127502),(1376,1035925232752582790),(1377,3468267142023601274906),(1378,4464630031478080127036),(1379,522476936711864382),(1380,508965585724833840),(1381,14020647011079904788537),(1382,1085463729074913426),(1383,34760417753075723381891134),(1384,1657439569421631592),(1385,118761685926023),(1386,114363102478471),(1387,1035948325181448397),(1388,69823804979453883109982342),(1389,132505044336775),(1390,8486475169637500305608),(1391,8486466158589753508040),(1392,75264635363109006095343816),(1393,136903963369680),(1394,8486331036855090659496),(1395,15906570445),(1396,14631510227),(1397,13208413754460270772294),(1398,1121523315976634537),(1400,1121523315976364201),(1401,4280153591239116816464),(1402,8560329705974331457736),(1403,8929206035155875692742),(1404,1040455772629491847),(1405,1121530463808970968),(1406,8671005660219488985293),(1407,16617195862012035563948715911860674566),(1408,208923652759612),(1409,1802321),(1410,12618090910408166268998),(1411,7302553858654636807934968194465862),(1412,9187514494833246453960),(1413,1121530461929537689),(1414,16711868624),(1415,132506990485703),(1416,113811735658542),(1417,1163291),(1418,14429831231),(1419,1745104),(1420,221199),(1421,1121521666373574813),(1422,1040450275608510671),(1423,1121528814205984976),(1424,1612380482799722594),(1425,1802329),(1426,11806425144171730042905),(1427,14497259677),(1428,2434178864865468816020628893401122),(1429,1657386792527724561),(1430,70730683825120790760251596),(1431,8634058125577939419334),(1432,1117024664621359272),(1433,8523413693231168536710),(1434,1085496168627699916),(1435,13892796561),(1436,74962256293719261087293511),(1437,1842027227269890082),(1438,100949106390483070995275783),(1439,3984920108318981578781),(1440,4280068013498871275549),(1441,9187573055923462799573),(1442,16617114724944771795730637837180223498),(1443,120956816359563),(1444,15235211402),(1445,1441249191564632096),(1447,69521130771167260804972683),(1448,75264524655623515829674192),(1449,4464535438291236159520),(1450,13758603409),(1451,8670933587228797616155),(1452,2312442300053332916468614301057042),(1453,36574175471422334782791712),(1454,596758433233301074223443673120),(1455,1103507267864068296),(1456,127006881423399),(1457,127000640020519),(1458,16617195862012035674647215093927985158),(1459,145657470096019569166547312004427082432546),(1460,517282369294109227816516188389196643663906),(1461,28413151371721600143843357),(1462,264950301641537240492568870991),(1463,101716571013289),(1464,8117544776366216650892),(1465,279806791112572900514021892156),(1466,284758551638698843234070356047),(1467,423372453860278304),(1468,132505111232621),(1469,14020610977884839313457),(1470,1067481768373346442),(1471,2150183021712667094620374800023562),(1472,4746653365566915466453483746058440),(1473,14020043460559512240179),(1474,1769553),(1475,102816015007790),(1476,227808473205825071900833038350),(1477,828762946549137542),(1478,2028466291749552967052931537059858),(1479,1666466560019808338),(1480,112163609231406),(1481,1089990971021205705),(1482,51681006321696),(1483,279807395206457740615961870370),(1484,176479401771068),(1485,36574286084318489179586585),(1486,8892389116999087325389),(1487,34155991687202664580775968),(1488,136905372762332),(1489,8117544759873340907660),(1490,2028384577127457100133599765872650),(1491,2819502548305685706285523610517510),(1492,14020070494803673833564),(1493,127008761258150),(1494,1855517135095595040),(1495,132506453770452),(1496,14765711573),(1497,8892384605151780503753),(1498,132506453770455),(1499,4280162592940142247998),(1500,1121529364297220297),(1501,8560329705972183711912),(1502,136905573728345),(1503,75264524628591471362441389),(1504,8560329705974532849870),(1505,75264561580636860640370904),(1506,1441184319908610073),(1507,1121529912375042229),(1508,5050926655077383331691285249196232),(1509,1441185969578901536),(1510,175925820260384),(1511,9187568545176003158217),(1512,1085496168560664777),(1513,134706416484541),(1514,1121523865061089449),(1515,1121523315305275561),(1516,14295613486),(1517,1769565),(1518,4243179011357081313305),(1519,1044962122311327951),(1520,8486479672687237652682),(1521,9187564044322335940742),(1522,52174511276858908223245567086349860904),(1523,936862535503929483),(1524,127006881923177),(1525,1058460275534053515),(1526,1085496168627699915),(1527,1058460275534569670),(1528,1085495067505270953),(1529,13624262795),(1530,13893157003),(1532,133606837706953),(1533,1026942225236975816),(1534,9187564043226314367183),(1535,13208332681419164295238),(1536,34758904980434145750999072),(1537,114363102445713),(1538,1040450275608486035),(1539,74962256293719262833090758),(1540,1666466560019677234),(1541,114363102478481),(1542,100067437764751),(1543,1121530463137489065),(1544,9150670557827942441133),(1545,36574249190830341827788832),(1546,72846340947973834312122568),(1547,1121528813870399686),(1548,1121521666105155791),(1549,9187523509179930837204),(1550,134706416525492),(1551,9187568547375093317812),(1552,127008760971335),(1553,299616854756740847033538379810),(1554,104575551798932480008347677),(1555,986404330764066983),(1556,2150183023526277184971203076702218),(1557,819741454247182390),(1558,1116992766971658265),(1559,94018647244934),(1560,423372453793169456),(1561,1711427238203187229),(1562,299615645683329272013247643682),(1563,3984911084076289884192),(1564,1445717609974202416),(1565,1441218405373222944),(1566,14020966698481713848352),(1567,14315123789751940145186),(1568,125359158263965),(1569,29922832695026112912244742),(1570,819754099772031030),(1571,1666398390298886226),(1572,1085463729074946190),(1573,932356186829086859),(1574,981904030141407378),(1575,8486322025257252274310),(1576,282280555164959807612756787240),(1577,896312544523829383),(1578,9187564045425740382425),(1579,1044962122311000233),(1580,12550643854),(1581,114363102445743),(1582,842273196279382070),(1583,990894734506696851),(1584,7674741834561635860620),(1585,1040428282691272873),(1586,614091105752709613889171071176),(1587,11585037213481465929757),(1588,761945),(1589,972895730300936330),(1590,4243165518152533098566),(1591,96218677100583),(1592,995415378779332754),(1594,15975159617400802197518),(1595,1253439),(1596,12013617286),(1597,579425458483194356600140841094),(1598,8633913992245169840270),(1599,1711431637256339501),(1600,4169446089802912104465),(1601,579422437386256546727319519370),(1602,788210208669253766),(1603,247724370334842905),(1604,8523413684433464967302),(1606,11179006164834193850394),(1607,824254950485901447),(1608,11806425166162566520849),(1609,1089990964712218714),(1610,3505129099475265200145),(1611,8412526040113959207050),(1612,927840490828922958),(1613,1040455773166624934),(1614,14698004619),(1615,127007620407335),(1616,6862837375892594237487),(1617,111829918476942290041921591),(1618,15369437304),(1619,1878064824006098994),(1620,3468267135425726201894),(1621,11437499272096421175334),(1622,125908511481958),(1625,1441184319505956881),(1626,32342566145363964701524006),(1628,16443580632),(1629,963870934833348694),(1630,12282052694),(1631,1657439569421631536),(1632,117659959230603),(1633,101167352037514),(1634,100949253964441708053258310),(1635,1121528813870399654),(1636,6774904225824438227951665614864398),(1637,125358822776989),(1638,119857036214362),(1639,112712559599764),(1640,14429929535),(1641,96217066496016),(1642,100065222320144),(1643,729169),(1644,119858981978175),(1645,1089984367642452046),(1646,1089950282781990928),(1647,119861264679068),(1648,6936818042713322913939),(1649,963870387493060671),(1650,6936818044912748806298),(1651,8486321992267675230262),(1652,8486321976872633163830),(1653,2028466291749516073564784185065478),(1654,995390085313699978),(1655,1040455770549117063),(1656,127558852501670),(1657,125358554357905),(1658,121510666248348),(1659,11812593799),(1660,1062978720112394410),(1661,1053944579802652841),(1662,13577348635934797389872),(1663,13577348635934797389871),(1664,1085496168560754889),(1665,1121528814205984944),(1666,96768768688143),(1667,1085492869287575764),(1668,32644945174231206251159599),(1669,104576031423286146071388186),(1670,134704805904540),(1671,131957033476281),(1672,1094503917571219657),(1673,1040455770481959054),(1674,1058466322848276625),(1675,9150422813659485626426),(1676,9150548930945954291766),(1677,8855378519866314449039),(1678,1117024664621293736),(1679,74959009283906837427200087),(1680,74962293182682366792278184),(1681,1121528814071316649),(1682,1080981022584717456),(1683,8855428066060157960336),(1684,120407731691654),(1685,1103483076057931942),(1686,8117553796213210562699),(1687,96768768655499),(1688,8929061902373466046630),(1689,941344690761965702),(1690,132506453614745),(1691,128104850071694),(1692,968370136682676358),(1693,4746653365566915461945481910894726),(1694,4280058990354952880157),(1695,117659958689855),(1696,125358755676364),(1697,7969822201690302128264),(1698,1026942225773961431),(1699,8154438261760695328822),(1700,10268786742),(1701,134706416558269),(1702,13208386729564038815782),(1703,128106460790951),(1705,8744810635517526139046),(1706,4746653365566915461932287771361414),(1707,599232499111751435999570624679),(1708,16175112368),(1709,792729752087707787),(1710,8855410050012246818960),(1711,828762948495360138),(1712,100617059156106),(1713,1121523863249158325),(1714,14020070494802264154141),(1715,9150675058121249792105),(1716,9150639029324163661929),(1717,564555066033151200969620537478),(1718,1116991675178483832),(1719,113811735830666),(1720,1089988765688963158),(1722,13355924648408021327914),(1723,1058442681200779430),(1724,13651113095330339184727),(1725,1026942225639727261),(1726,111225640025575109828149265),(1727,136355684065397),(1728,9150675030637351862389),(1729,124806650757288),(1730,68915413320611904489603206),(1731,134706416476340),(1732,8929151952371149840465),(1733,1090003059340124272),(1734,1117012564825276509),(1735,1089990967061004381),(1736,2028392006581302911773276692037642),(1737,247610677466957843638193053736),(1738,4949432886693967323635782427803794),(1739,1116992770998689846),(1740,13872496542763753201720),(1741,1711429987989159965),(1742,1878063174201868317),(1743,136904500175005),(1744,1085463728873414798),(1745,6899906541816393212043),(1746,2292159898610742275262896285294626),(1747,16242204859),(1748,12618117945200271351833),(1749,136903225057464),(1750,9187564041576442626221),(1751,846779546565165203),(1752,1040432681274720431),(1753,12618036868861905264719),(1754,511804786775567017320404041085301027045410),(1755,1396179110363332663),(1756,8486430115490425069607),(1757,102266259095598),(1758,75264524642109965081100456),(1759,8486484121854260568154),(1760,102266795712559),(1761,96768767647783),(1762,8929151935873978343439),(1763,8633913996085943459883),(1764,70729023428980979902242951),(1765,564555065922452710034360025104),(1766,1035926881885814886),(1767,9150620988537844391975),(1768,1094495120404390089),(1769,28454928443),(1770,11806425148020893278240),(1771,1396148323769171987),(1772,16711614617),(1773,136904500183197),(1774,9187573055923462897873),(1775,6774904233074746505169469876854798),(1776,6125867125761139547940346212507662),(1777,13355951674954057474095),(1778,100063209406518),(1779,995414824928854044),(1780,101167352111242),(1781,842274297670402223),(1782,828762948562706598),(1783,9150688561780017922200),(1784,132502896590993),(1785,34156102430726847872761873),(1787,963866538062061654),(1788,963866533296349201),(1789,14765654105),(1790,13959405657),(1791,2434178864865948503441732438204450),(1792,6863017558368784269427),(1793,102816082534545),(1794,64684431138816591129526358),(1795,931042135182631542382517485616),(1796,11745312913),(1797,1058442681200525451),(1798,1914089222441812010),(1799,932341891634380939),(1800,10537279627),(1801,986402681496125579),(1803,7896048721899419648086),(1804,27716730939),(1805,1121530463808970936),(1806,136905573728409),(1807,75264524655624065786445995),(1808,4169446099700865785898),(1811,8892294512816187367510),(1812,14497210513),(1813,1026942225102381201),(1814,1026939476323311761),(1815,125358822367377),(1816,125354862911633),(1818,579425459663898571157869510798),(1819,1657386792259280913),(1820,963866537121988641),(1821,963867089025744982),(1822,224307486441571),(1823,8117544790661948219532),(1825,517946396499173408),(1826,125358822817937),(1827,7708172336237054321208571025776666),(1828,1026940026079535257),(1830,963867089025286177),(1831,423370803787333661),(1832,125359090770065),(1833,8412706207187052707864),(1834,4243174508307478405146),(1835,8892294511166784978960),(1836,508958438899179552),(1837,891425031574052344718489354278),(1838,1441214007125409839),(1839,213862125977699),(1840,129206978494550),(1841,16175005841),(1842,8892357585753643548848),(1845,549957784193497929607120731413282958934050),(1846,91276187042908412123127846),(1847,16175038609),(1848,132506722099376),(1850,794789847455291094870581010458),(1851,9187442420744721891414),(1852,9003105606939157668018),(1853,94904624722236330264117295),(1855,1040432681274704047),(1856,13651108587333000773682),(1857,34760565381074806249078826),(1858,487304290122605574901487157182466651111458),(1861,11806956639305094094880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c41d80b91729 0x254a260c397101a 0xb640c8806100ea 0x199433b866301b2) (w 0x2af41df86d90db6 0x10c10485d7099a 0x9bc13b846d07be 0x51450186430c8a)) (q (w 0x2d5c27087f70286 0x19c44b98d9f0f8e 0x1afc36086b11282 0x29dc4a680b9179a) (w 0x18a443e862f10e2 0xcbc3f2887510e6 0x15d4041883b062a 0x10e2608397101a))) (q (q (w 0x32f2030c59710f5 0x1d60688b13011e 0x21ec3c282551475 0x1044527842d085e) (w 0x13843e38ddb0a02 0x1b1473a89b709b6 0x25d206cc31510ea 0x37b46af81a1011e)) (q (w 0x8fc162851501ea 0x3645e683471d16 0xc54197863500ea 0x21e406880831076) (w 0x2aea06cc8710086 0x36440681db0172 0x10c43c80831076 0x6462a58b2081b3)))) (q (q (q (w 0xe5e2e589f51aa6 0x17b448b80610c81 0x152c3128621149e 0x1dac3ac87130a66) (w 0x37b42858e19031a 0x3a2c11f82c510ee 0x21f41438bcd068e 0xcbc43a880d0c56)) (q (w 0x344041883b062a 0x18606c804310f2 0x172c28585951a11 0xb1443d8437156a) (w 0xd1c11f82490f0a 0x21f41438bcd1966 0x20c41d8315065e 0x184315804310f2))) (q (q (w 0x11b413d406181b2 0xbec01a81430c86 0x1b04358867112e6 0x366270832f0d7e) (w 0x8e46b781a71179 0x2f34745823f0476 0x1e9c2e887c701b2 0x18d403a809b1b3e)) (q (w 0x21d44388a7701da 0x182c41d8315055e 0x34404180610086 0x32f407d89f880eb) (w 0x2c0427e40d98136 0x11741e3427b8c46 0x21d452784af050f 0x18942e2827a877f))))) (q (q (q (q (w 0x39dc07a8d5f077e 0xfd451d427b84b2 0x26dc35f89bb0dee 0x290c5df43f58d8a) (w 0xf4c22a44c19b5a 0x23c4b743d3925a 0x10b427380fb07a6 0x21d473b84c114d2)) (q (w 0x12bc52e43d381b2 0xe5c0c68a690a66 0x9ec1cbc3d31bda 0x36443083f510f6) (w 0x25cc35f88c110ea 0x21e443b850b0d82 0x366068862b10fa 0x9ee06881371979))) (q (q (w 0x230413d8875072d 0x142c36089730d7e 0x18ac43e887910ee 0x22411c439781a2) (w 0x16043c283d383a2 0xe5c43d859704aa 0x21dc06c850b047e 0x21f443c883b062a)) (q (w 0x1afc4dd862b04f6 0x2ccc04d84d681b3 0x18ac28881a901f6 0xefc6af439781a2) (w 0xd1c16286a301ea 0x18ac13d839701b2 0x20ec18a832f00ea 0x18402180d10106)))) (q (q (q (w 0x367c5458a0280eb 0x36643a8a770172 0x1e14329807909f1 0x32f417c8a6d04ee) (w 0x454022801b0d62 0x27b4342887d0d7e 0x2e43158bcd1406 0x20340ed80d9097e)) (q (w 0x10c43c806100ea 0x1f9442783150106 0x6e068883b065e 0x1402021c1a11a61) (w 0x1862178045949e 0x293a03ac9bb1bc5 0x1842814083885e 0x2e66fc8e5680c3))) (q (q (w 0x102c0af808b0f09 0x2fe425e8a451bce 0xcbc43f8ac510fa 0x2c5c26d883b062a) (w 0x21d42138503124a 0xf8c4ff40d98036 0x140c06c8a4f07de 0x36643a8925084e)) (q (w 0x12c413dc1610f4d 0x39bc2808baf0f0a 0x2e471d439790ea 0xb7434740b99c72) (w 0x2c4c49380710f4e 0x21e40ed83b90ede 0xcbc562887d0c52 0x21c441d8315055e)))))) (q (q (q (q (q (w 0x29142c943bf81a2 0x188431181d10ad2 0xb142ca85ed066e 0x30c432486450c86) (w 0x21d428b88d70eb2 0x136c41d8315065e 0x31545e143f581a2 0x21d431483f50abe)) (q (w 0x6c05c880d072e 0x13b45348dda87eb 0xee43b78a8b08ab 0x21fc1fa887903b6) (w 0x136c05c880d077e 0x6c1978875072e 0x364430883b062a 0x323448440d990e2))) (q (q (w 0x248c3d343bf83b6 0x1f1c534836902ba 0xe5c27584e709d2 0x10dc26143f590ea) (w 0x2e440682470f0a 0x36411f8875072e 0x1f1a05cc01b07ea 0x32f43d3812702ba)) (q (w 0x38e43c281591ca2 0x1e9a06cc8751bf2 0x6c1578161124e 0x398443c439781a2) (w 0x1e9c16e8ac9153a 0x21fc1cb87851ca2 0x126441d832f10ea 0xe5e05c887b0a02)))) (q (q (q (w 0x18425c827b0f09 0xe5c030c50110ea 0x36440682490036 0x2e443d801b01a2) (w 0xe5e07680d081b3 0x18a41fac6bb10f9 0x2b24360887912e6 0xe5c3d382dd1222)) (q (w 0x20ec18a80b910f6 0xb8c6ec439789b6 0x13b46798dda8983 0x5840ae87850f8e) (w 0x130e43a84c10f4e 0x1e9c3c28cf31245 0x1f1c1b4815d02be 0x21d427584e709d2))) (q (q (w 0x924726880c899b 0x130c43f8397047e 0x21ec00d80d101b2 0x10cc49140b98172) (w 0x1f1c5a38cbc81b3 0x1e9c25e815d08f6 0x29fc2808061124e 0x31844794061855e)) (q (w 0x22c2768b37028e 0x1e143e384291c52 0x3b43d3816102ba 0x2e403084cd14ee) (w 0x6e00d80d110ea 0x1f4a030c3890b91 0x110c4fb40b98bde 0xe261b58546828f))))) (q (q (q (q (w 0x123a1cbcb791165 0xbca261c34f06a6 0x1c40c682210476 0xc843e24221847e) (w 0x135e1b98a0e899b 0x340a27cc5ed0ef5 0x8f210cc2190422 0x159c2a345178132)) (q (w 0x161e60f86248ac3 0xbb2329c47d0c0d 0x1dca331c8d70d7e 0x8e2332c77d059a) (w 0x19de0f3867184ae 0x1a165008c2d0f3d 0x1e721c4c18d0711 0x9243b2468f8666))) (q (q (w 0x1a8e0098c968d43 0x2eea35bc19912d5 0x98c3f946d9837e 0x22743a6426184c2) (w 0x91c03c89ec84c7 0x1e54167877c8db7 0xd241a382470e9b 0x1742c58b7c8ef7)) (q (w 0x22f619087d08b17 0xd4c4288aa110b1 0x218c08e87c49183 0x249e0d28d30922f) (w 0x38124a6c55f0c49 0x23fc45e412f825e 0x546e5494f868e 0x28244574953801e)))) (q (q (q (w 0x25ae1ce874292bf 0x188a4b7c24916a5 0x19b409149758c0e 0xdcc29b40098012) (w 0x265e51386248cdb 0x27b6434859710d5 0x32624f7c8bb0299 0x35b24fac7c50646)) (q (w 0x1b4a4ffcc45059e 0x2826009800f002a 0x4c00780150da1 0x9cc22185e0944b) (w 0x1fa442888e0944f 0x70c01247e99102 0x47c0908650804b 0x70e21f86cc823f))) (q (q (w 0x1a8a517c59715e5 0x6646a64a438416 0x211c6cc884a94ab 0x76c4574a8b9086) (w 0x319c4464ab59096 0x2aee42588af0faa 0x2af642381db1155 0x2892564cca1108d)) (q (w 0xdcc4524a259132 0x254e3c5895295df 0x1912579cb6b0fa1 0xfd443f4b0193da) (w 0x54423f80e487eb 0x309c4a44b218296 0x23b468e8b1d0706 0xe146568bdf180e))))))) (q (q (q (q (q (q (w 0x249a5a6c5730a5a 0x149c29f49278302 0x4c0078d8496af 0x2de62b18a3e96d7) (w 0x2df60188493152d 0x23de12588f70cd1 0x2efe5728d571a61 0x41a5fbc54d08bd)) (q (w 0x229445388a30bde 0x307e2cb8ac6820f 0x6960d281cb0a81 0x25da504c7cb1411) (w 0x1fc64e4c27824e 0x2e2c0d68cc2985b 0x2fce03f8bf2835b 0x2bc05a83ad007d))) (q (q (w 0x153419788d8988b 0x1af438187e10da2 0x1e5403c886e98e7 0x32366e287929917) (w 0xf20e7c1cf0765 0x3bc4b640218042 0xece0768a92807b 0xbf217dc32f05f5)) (q (w 0xcbc17c42fd865e 0x1fde19787f685f3 0x3402549c0a91835 0xcbc4844c1b86c2) (w 0x168e27b85a29213 0x2e7264bc4f51989 0x3346704b9d86ca 0xefe19783be9943)))) (q (q (q (w 0x26c2176c33305d9 0xd845e749b19ab2 0x156e28f855a979f 0x2e92657c46f1ab9) (w 0x59c6c84ba582ce 0x1dbe197876e9963 0x1ad22d2c5210b49 0xce435b46b582d2)) (q (w 0x25be19c896e8d6f 0x378217fc32f05fd 0x13cc6ef4cb7865e 0x2d4e1988b52998b) (w 0x2b0a06bc16901ad 0xcbc54f4ac3865e 0x1866ac8060953f 0x34d20bac33302e9))) (q (q (w 0xccc47f4ce186c2 0x340627a8d0a91ff 0x2f3a684c32f1cf5 0x13cc39f4bcf8752) (w 0x1cfe6ac8e6489e7 0x5ba685c4f71b65 0x234269ac0fb01ea 0x3546435886719b6)) (q (w 0x1f3a6a9c20f0d45 0x355e33586b3023a 0x15de37c89e70aed 0x19a633486dd0b45) (w 0x76c55e824b0f1d 0x6b607a81ac9abb 0xc2a279c50b09e5 0x2c5c25e4d7384d2))))) (q (q (q (q (w 0x29d421c8d858a0a 0x36b651d88449b23 0x1f026d9cd171075 0x13626e2c83d09c2) (w 0x15c26c4dcb88de 0x378609b8ddf82b2 0x140425e846f02fa 0x13b471f85009bc7)) (q (w 0x381626d8e509beb 0x385628084b1175d 0x1644711c3731109 0x10442d14e25891a) (w 0x14143948d849c67 0x38e62cb8cfc8e53 0x21bc71dc41b0b45 0x38fe3ca88a91916))) (q (q (w 0x19a2394ca750e51 0x20e42a680790836 0x212c423877f1086 0x130c42746699076) (w 0x39060b68b329077 0x392e43c84a30f61 0x355e3358d57110d 0x39363e6811d1109)) (q (w 0x33f272bc28302e1 0x1c6e28585970e36 0x21da730c7af0f6a 0x3984251887d0e36) (w 0x398625187b28e37 0x399643b84a30f5d 0x26c2083c31b020d 0x138405c45718ae2)))) (q (q (q (w 0x190464986450c82 0x39a604980389ccf 0x34ce2828d330225 0xd6a690cd210ae1) (w 0x37321adc533003e 0x28946c086130a9a 0x210c08387cc9ce7 0x11ac2fb88e0820f)) (q (w 0xc6c619864107ba 0xcde0ed833691c3 0x102a73ac2690bd5 0x141273bccf9045e) (w 0x39ee25389831ba2 0xe6a021c1810085 0x7145a6439b972e 0x35920e2cbdf1936))) (q (q (w 0x306c1b44b4d89c2 0x39f631784e709d2 0x1a8a3ebc7d715c9 0x34a40ac46a383ce) (w 0x3a260d08d2e9d0f 0x2d6a705c0811c15 0x1b443cd8e8b85ba 0xb743cd4e8d8d7a)) (q (w 0x3a4612482249d1f 0x33e420582151371 0x7cc1e680930472 0x3a5659d86d49d27) (w 0x1b4a6d2cda519f9 0x1e5a74bc1310252 0x1c0a74cc12701da 0x1c0a74dc131026a)))))) (q (q (q (q (q (w 0xdcc4364e9d9c22 0x198e19986629d3f 0x3a860b4816b0bc1 0x36825f3c05d17cd) (w 0x110c7404ea38102 0x123474f88a69d03 0x91c4844e9f8b22 0x3a2612e8e889d4b)) (q (w 0x3a963d88ea50ee5 0xd741b283e51495 0x8da753cb2f080e 0x3042754c25d0342) (w 0x14c32645a98b52 0x100c1e84c1180b6 0x100e2858d7487a3 0x27ea0e1c4470385))) (q (q (w 0x18cc3178eab8052 0x271a756c1a70016 0xf045274eaf8066 0x32be657845c8783) (w 0x1ce248ec91d05f9 0x27ea241c483090a 0x1a8a242c1a70132 0x1a8e11d823d038e)) (q (w 0x304a758c3211825 0x219a759c81b134e 0x21aa75ac88509ea 0x1e1a75bc88909ea) (w 0x13d46494eb989ea 0xc546844c9399b6 0x3aee04d8c849a13 0x3af6013862d0035)))) (q (q (q (w 0x124c75fc6a9080d 0x15c2064ec1894a 0x114424a8ebe9d87 0x153416e8b9e892b) (w 0x180e13f86029d7f 0x2b8275fc6471d7d 0x3fc75e4ec58bfe 0x12a40544ebd8c56)) (q (w 0x2f844db8ad09d8f 0x26f446883b50ea2 0x23462a685970932 0x22546bf85970e5d) (w 0x27440cd472f8a9a 0x13dc437419b8b2e 0x17bc46849bd90fe 0x1c0c38286bd0d9e))) (q (q (w 0x3b417748d18da2 0xbbe0be81791716 0x237c20884870335 0x153428584fd0906) (w 0x1af436788d10bde 0x1b4449687030e0a 0x121e04889f88337 0x18bc07d80f50336)) (q (w 0x120c4ec419b9d7a 0x165c31f854d0a16 0x1c1435e86cf0bde 0x3d4368892d0e06) (w 0x136c269864d0122 0x3af407d862f0336 0x32bc6ef419b81fe 0x3ec53e813714da))))) (q (q (q (q (w 0x29f2241c19b1d7a 0x66c07d80f5193a 0x41c6be8d5091a3 0x26f45408a870e36) (w 0x23344b988c70e56 0x76c48486910d26 0x92c3348a8101da 0x23c3198a850c5e)) (q (w 0x13ac54188d100e2 0x29f4241813714da 0x3af407d8a8701ea 0x278a083c0ff0336) (w 0x121c08380fb0fde 0x1d43ac419b81f6 0x1f843268c33145a 0x165c285863309a6))) (q (q (w 0x1c1435e86cf0da6 0x13ac26d862f0da2 0x3af407d819b090e 0x10e203ac0ff01ea) (w 0x293c282819b979e 0x4dc5368caf078e 0x3ec07a8a7b14fa 0x3fc03a81071d7a)) (q (w 0x244608815880eb 0x41e0138cbd01f6 0x29da241c0ff00ea 0x1d603a848301fe) (w 0x120e3ff852717d9 0x121e59a85271005 0xf2424183af17d9 0x28ac52783c997c2)))) (q (q (q (w 0x149c06a840709a6 0x3ec56b862f166a 0x6a334c075084e 0x19a408346918c62) (w 0x149c29485c6820f 0x41e07f81068cd3 0x121a349c32112c5 0x140c2748ab1075e)) (q (w 0x29f238dca7b14ee 0x1ffe08380fb01ea 0x1ffc0088137050d 0x12bc25a8a7b06d2) (w 0x29dc315862f0e36 0xa1e2828075020e 0x11bc07a8de114f9 0x1c6e53b84e701f6))) (q (q (w 0xa1c53484e70a02 0x41c03a8a7714f6 0x13d441e407581fe 0x197c17e41079072) (w 0x1ffe5ab8c06850f 0x1f2c45b831b0d55 0x2e4444c8841112a 0x1c4045837f06d2)) (q (w 0x134c523840b080e 0x136c03a86330c5e 0x1aae27584e709d2 0x140c35586691cf9) (w 0x3b439446ab80ea 0x2445f548038d56 0x9c348880291a3 0x24453046918d56)))))))) (q (q (q (q (q (q (q (w 0x1a4425a8a450816 0x256c07d85050a06 0x2a5c3ff46918d56 0x18ac31785110a0a) (w 0x3ec3488a7700ea 0x12d42b28a928d57 0x13a427383690d56 0x29ec53b80750a06)) (q (w 0x39f428145658d22 0x1a4453b8a7b0aca 0x5cc64d456580ea 0x1a461c28c0518d6) (w 0x203a355c4d1092d 0x1e0a401c80b09ea 0x3fc2b248df9d72 0x1f1427a87c88acb))) (q (q (w 0x27663238b9a93a3 0x13624fcc4511639 0x23c422e8a7d026e 0x159407d871b01ea) (w 0x140407f8a7714f6 0xe8431789fc8e37 0x13a427383690756 0x1d453d8a770e36)) (q (w 0x34b238dc0ff0aca 0x23c64ae845d026e 0x3a1c1618d0f0a81 0x23b46f184050516) (w 0x23c41b384b1095e 0x1d421380ff01f6 0x18cc38d841f0846 0x159407a862f0a22)))) (q (q (q (w 0x7360e6892680eb 0x257203ac0750a01 0x3d426a81590122 0x108c07d807509ce) (w 0x1d62b2871b083e 0x2440ac81350035 0x3fc03a80270e36 0x3fc03a80271976)) (q (w 0x1356315807581f6 0x1d431680ff0035 0x320a03ac4d5004e 0x300226ac0110196) (w 0x272432045658c8e 0xb3c32b471b8c8e 0x224439788989393 0x1e7c75f882c8e5f))) (q (q (w 0x29324fec0751062 0x169c5264a618786 0x129c53089491496 0x22841b44a7d9456) (w 0x1aaa542c4a9094e 0x13a41b483a109f6 0x153451746ab89ce 0x22846bf8891112a)) (q (w 0xb4c39a4a2f9132 0x2a4e24c8aab0c2a 0xe8c54c8bd10791 0x25241f18b2c8793) (w 0xfbc4a48a4a952f 0x2f2432c4ad187c6 0x229c75887cc95af 0x207c20d8c80965b))))) (q (q (q (q (w 0x20c4411882f0efa 0x1e418983be96af 0x20bc3be8805103e 0x1a4a1dfc8230f7e) (w 0x304a349c6471926 0x22c43d988bd02ba 0x2f260af87729737 0x2e43cb89d90f81)) (q (w 0x1264314869297d7 0x29bc2558a7105a6 0x29c40ae89df00ea 0x351c41146938956) (w 0x5744b14c0180ea 0x191c6bf87cb0642 0x18ac27584991482 0x2a14255873505a6))) (q (q (w 0x221a602c4a509d2 0x27b42cb8c0789ea 0x23044264c6b9d6e 0x28d43fa48c18c8e) (w 0x2d7475b4c81986a 0x17e41f788c11902 0x25cc32289630bf6 0x185c19084db0d82)) (q (w 0x57455386c3118e 0x293427789d10c8e 0x277c169849914c6 0x30042558735180a) (w 0x13bc4e886930a06 0x30046028a63149a 0x301c43446938a06 0x1a4e34985049183)))) (q (q (q (w 0x29c25aec0f70fdd 0x1b24553815d01de 0x191c1908a350ec6 0x320652b8502980f) (w 0x1a4e3498a7b14ee 0x1dd2641c4a30f49 0x3b02657c15d02c2 0x2cba65dc505148a)) (q (w 0x141465d83650926 0x222a65dc5030d26 0x33746c588ad1446 0x276a05cc0b90bde) (w 0x1f3c3e685970a9a 0x2e44e58321117a 0x22c63040b98c8e 0x92c49f47158e2a))) (q (q (w 0x222427080b893b7 0x1f443c8815f0fa2 0x2f265e4879698c3 0x343e3c881610f65) (w 0x22a440e8161139d 0x1dd24e7c7b70f2a 0x34b63238cdd1a7a 0x2cb47598e8b1735)) (q (w 0x18c4657864717d6 0x1a4c39a8c4115a2 0x140c03a86850c52 0x291c4a48a4d0932) (w 0x1a4c530840b0116 0x273c41a4ad18956 0x12ac03a868515a2 0x22c0388a471292)))))) (q (q (q (q (q (w 0x273e3498a610816 0x124e04584930819 0x1b242498c910f15 0xb4c4488a130ea6) (w 0x19a43d68a2517be 0x61c29388a11056 0x273c0c485250306 0x1d428284990956)) (q (w 0x140a249c6931976 0x273e28284931482 0x273c4158c050a05 0x124e24980750a0a) (w 0x24b24e7c62d01a1 0x29142058ad50122 0x1a4c6c2850301ce 0x124c013895b0a0a))) (q (q (w 0x2f74319884a8927 0x320424946938faa 0x231c16786149483 0x22746bf8ba90ebe) (w 0x18bc44c88950c56 0x20ac45084990cd2 0x141428184db00ea 0x15ca249ca410926)) (q (w 0x222a520c16d02f2 0x141227ac86d09ea 0x124c53b8a61894e 0x2986530849295a3) (w 0x1ca256ac631165d 0x248c53080d10c62 0x2b44013849300ea 0x20746e7896695a3)))) (q (q (q (w 0x27c24b3c075106a 0x362c3214b2f84aa 0x34b43ca4b9b917a 0xc842f789ca97d7) (w 0x320612a8ebe980b 0x32ee3e384f70f89 0x21b26a3c62b15a1 0x30026a8c87d09ee)) (q (w 0x14141b0835d1526 0xc8435d875f118e 0x124c26d84eb1976 0x29844de85ef15a2) (w 0x29846a38d510a06 0x2cb65098b2c9527 0x2b4424983c91249 0x5a1e4ca611526))) (q (q (w 0x2cb45cd4a6182c2 0x6344b988c70a86 0xd2c4e186c10d86 0x32bc5188d2d1d66) (w 0x316c038808b0a22 0xebc1d188f31532 0xd841af86470932 0xf245498ad10926)) (q (w 0x13ac26d85051a8e 0x1a4c45a43c995a2 0x1d434283c9106a 0x1cd456884eb1a8e) (w 0xf2624989230a06 0x1d441284f71045 0x1e9427b87a68927 0x188c48d85ea8d27))))) (q (q (q (q (w 0x26ca361c5ff08a2 0x23ce0c4818305d2 0x20bc3df8707103d 0x1df471b88308e0f) (w 0x157c5e0491b9046 0x21146cd88469387 0x366c43d4a938f82 0x348a54cc7c710f2)) (q (w 0x157c2a08ad1837e 0x18c40684b2d9b7a 0x300603a80271737 0x2b7c5a889db1529) (w 0x291c547887910e2 0xfc438a878502b6 0x1cd425a8a45149e 0x29dc58d87c70972))) (q (q (w 0x12a4013850312b6 0x295a38ac3c90a0a 0x140c03a89db91e6 0xf2428284b9096a) (w 0x12a460047158e2a 0x276c38a83c90a0a 0x141428184b50972 0x261a1e4c0750792)) (q (w 0xc6c0c6853d1cea 0x16431a8107047a 0x19f40478115026a 0x31044e8807514de) (w 0x299c24b8add08fa 0x294c1b4847101ee 0xfa453184fb14ee 0x1b6c48b47158792)))) (q (q (q (w 0x76c4e8831b140e 0x1d453782d31182 0x10dc46f815b13be 0x1b6e4e88a710792) (w 0x324c4c3c6471a79 0x56c36d81070c5a 0x274426d843711be 0x3bc53882d31882)) (q (w 0x29dc4ef807514de 0x1c5440183c914c6 0x4d450881068db7 0x10e475b8a6d022a) (w 0x274426d88c10db6 0x294c07b8a671882 0xfa453184fb14ee 0x1b6e38a88030792))) (q (q (w 0x76c75a8c9f1185 0x10c475b85790496 0xb4c1e4843311be 0x39ea2bcc07514de) (w 0x15e4401808f0b1a 0x3bc0838a6714e2 0x2e4c07e862d01ee 0xf244608a770db6)) (q (w 0x1044640457993be 0x367439646db8792 0x152c75b8c6b0b76 0x11f4584861f15f6) (w 0x31041b489d108e2 0x136c53188c10822 0x15e41e483e909f6 0x24f4648471594ee))))))) (q (q (q (q (q (q (w 0x17b45388c6b0c7e 0x237c30f80ef058a 0x10cc1d58dab1d6e 0x13ec2bc87150862) (w 0x15e653b83c909b6 0x1c565318bb514ed 0x1cb612a8c391921 0x94c12785570fd1)) (q (w 0x17ec4db8a3b0b76 0x1b1427084e509c6 0xc845538c070e36 0xf24208864702ba) (w 0x1d453782d314ee 0xf24208872c8b77 0x3f47088a668e37 0x29dc07b85bb13a2))) (q (q (w 0x29bc169871b11be 0x3adc63589df00ea 0x16ee46085790e2a 0x29c438ac4ab0a01) (w 0x16ee2bc8a770b76 0x12a45a184511611 0x200e25485008e5b 0x15e62bc8a770b76)) (q (w 0x2c746568bfb0929 0xf2427d84230a5a 0x1c6c64a8830892b 0x9a40ac8c7b17b2) (w 0x125c2f5862d080a 0x1d4354847108fa 0xf2427d80fd084e 0x22622ddc4950a2a)))) (q (q (q (w 0x16ec4508cad0db6 0x1a141e4842702c2 0x285a2ddc075020a 0x32bc3ba85eb0642) (w 0x1aa4620847108fa 0x10a403a877d0f16 0x228a460c3c90846 0x16ec45788ab0db6)) (q (w 0xf2421388c102c2 0x17aa24ac4950a2a 0x15e22ddc47108fa 0x31844594495892a) (w 0xf242bc8429084e 0x1c6c05c88ae9183 0x1a1465788c117d6 0x15e4214842700ea))) (q (q (w 0x28bc62081050792 0x104424a8511038a 0xf2426d8423084e 0x3bc39a40b98af2) (w 0x58436d40b98172 0x32b444c878b0f5a 0x14042528a4d150a 0xf242148427083e)) (q (w 0x2e605c87150af2 0x2a443e38aab164d 0x21c44ad871b1446 0x256420f82cf004e) (w 0x109c54a887900ea 0x256c35484290f0a 0x21fc1e480270af2 0x1b4205cc0270172))))) (q (q (q (q (w 0x140224ac131026a 0x104438746db9882 0x2c74570470f8792 0x12a4054847108fa) (w 0x230605486a90a02 0x15e41e484270846 0x313a461c0b90952 0x57c49f495983de)) (q (w 0x2a5443c887104aa 0xf242148785084e 0x2e44ad8d9f0f8e 0x2e646180270af2) (w 0x295c5da45798c56 0x261a461c3c90862 0x1f443c8893f82be 0x136c27384eb19e6))) (q (q (w 0x4ac0a8495b8792 0x343c609830d117a 0x12945268cf307da 0x256c28084990956) (w 0x22cc45882cf1b16 0x1d432388c31062 0x54605c85790792 0x136c275893f0f95)) (q (w 0x24fe31988409187 0x12643d6816113b2 0x1e2c46185010e2a 0x27fc31584371afe) (w 0x60c0c388a11132 0xf2403a81510312 0xe8424b41518172 0x1aae35583c89187)))) (q (q (q (w 0x1e4c456871b0f69 0xc5412a877e92b7 0x25cc4db86411476 0x17bc30a874b0ea2) (w 0x1d2e2cb83c90822 0x1d2c3ca871b0f6d 0x276238dc0750d0a 0x1e3c42285ef02c2)) (q (w 0x256c38d88af0f62 0x1a1424c84a519e6 0x18cc35587150a02 0x15e405c83c900ea) (w 0x3f45ae457982a2 0xd841b28439185a 0xf240a885b30af2 0x251c1e441518172))) (q (q (w 0x4e407e8c7a8d57 0x1c3c409809b02b2 0x98c5ef88910a16 0x225444c878b0c56) (w 0x61c29388a11056 0x15e40c485250306 0x1d40a884270852 0x2f3a0a8c0b90792)) (q (w 0x2a41e48a571ba2 0x2e428085798952 0x2cba0a8c1510952 0x2a1c541870f8642) (w 0x2a0453d8a6919e6 0x136c0a884111976 0x1c5627584e70792 0x22641b4474b8172)))))) (q (q (q (q (q (w 0x1e2c38787ca8ea3 0x10444a38813912a 0x1d4421484eb09b6 0x139c3a584270846) (w 0x1d2e1e483e90172 0x34427b89c91071 0x1d431586331aa2 0x26f40a884930172)) (q (w 0xb4c3d949bd82a2 0x22c44238aab0cae 0x107c31586331452 0xf2421388311132) (w 0x54443d80b900ea 0xf244de84271166 0x1c6c32b88449393 0xf244de842912b6))) (q (q (w 0x1d40a880d11392 0x99c6e44657859e 0x1cbc47885731776 0x2aac0c181870a4e) (w 0x107c0a8841100ea 0x26f42118429084e 0x18ac28886330792 0x1d2c28084b10932)) (q (w 0x18ac32b80b901ce 0x140424c80b90c66 0x2aac38d46578e96 0x20ac41788330e37) (w 0x10a420f80750cae 0x18ac4e483c9137a 0x140424c80b90c66 0x1c6c45a46578e96)))) (q (q (q (w 0x107c32b88a1115e 0x27241e489bd0852 0x126405c86330c56 0xd1232bc74b0a02) (w 0x20c541471b8e62 0xc542b281610a02 0x20e46a88a57059a 0x34427b84930d26)) (q (w 0x2f3c03a88f302a2 0xf2432b80b90c56 0x54435589e282a3 0x195c05c807511e6) (w 0x22644a389e282a3 0xf2421386570172 0x2e431981508927 0x12e438a850082a3))) (q (q (w 0x13de05c81510cae 0x10a424988131451 0x140426d84eb09ee 0x2e432b81510972) (w 0x18a405cc3c90822 0x274471588de82a3 0x324c4e5815d02c2 0xf24323831502a2)) (q (w 0xb4c0838a6309b6 0x124e4ef807514de 0x124c27bc62f0171 0x2f744e844938e6a) (w 0x54427a8b931882 0x29dc5318a6f020e 0x261a2b2c3c900ea 0x36ac30f82c50bda))))) (q (q (q (q (w 0x2a0c0ad83c90756 0x29ec65d8a5719e6 0x159427384eb0af2 0x136c27d87350926) (w 0x58446f44938792 0x12642528c1319e6 0x298c53b83c90c8e 0x140403a8a6f05a6)) (q (w 0x54427a89df062a 0x200c083849314e2 0x41e27b849314ee 0x41a249c13514d9) (w 0x35a083c0b90c62 0x63c447884310ae 0x25946438199032e 0x18bc01344f5995e))) (q (q (w 0x13d44fe896689ef 0x28cc0fd8685195e 0x3a4c67c8b911372 0x56409d80590082) (w 0x2c7424b84050802 0x1aa462080f708e2 0x109c20f80b90822 0x9c06884230852)) (q (w 0xf2427d810700ea 0x32c4ae44018e6a 0x2bdc20281590b1a 0x3f4200836719be) (w 0xf24211841f09f6 0x1d401380d102a2 0x1b246484401820e 0xb4c0e28e730ea6)))) (q (q (q (w 0x61c41587ad0f16 0x1d440c485250306 0x14042528a4d150a 0x10a4213841f0802) (w 0x5441e481070846 0x54603a802701a2 0x3440a884a91181 0x108c2138075004e)) (q (w 0x2e431783c9020e 0x2e6c07780b90c62 0x2e427b80b900ea 0x212c4af8a02804f) (w 0x3dc09d407596a6 0x28c44f88a248173 0x1c142188433062a 0x5e4642817d02f6))) (q (q (w 0x3f40ab895d0fc2 0x2e427681250822 0x1efa083c3e909b6 0xacc413881f0fee) (w 0xd2c35f89610d62 0x4c0c682ad04d2 0x4451b8a1b047a 0x49c194805300b2)) (q (w 0x1d41df4151920e 0x10dc093811502a2 0xc543b74075804e 0x1e1c3bf83b903b6) (w 0xbcc12387830f1e 0x546013823f0472 0x1d4159ccaf1791 0x45426d843702a2))))))))) (q (q (q (q (q (q (q (q (w 0x241c0298059024e 0x20ba03ac68505d6 0x257c0ed815196a6 0x16ec29e823d05e6) (w 0xc5417d82fd04d2 0x1b0435889731526 0x18a426d834b0d7e 0xefe013862d120e)) (q (w 0x211c45e8abd1585 0x8fc11c82f30492 0xd121e4c027120e 0x1f02200c31513ba) (w 0x30c427ac7a102ba 0x1a1403a83c9077e 0x3fc56e8497120e 0x3bc1b3847108fe))) (q (q (w 0x14c67a8cdf1a1a 0x18a4083812700b2 0x9c28281150c5a 0x41e01388d680eb) (w 0xae442c88930d69 0x2b0c6ab893b03b6 0x125a1dfc0270ed6 0xeac1d0861f0bca)) (q (w 0x14e407f86c28793 0x3b1430f8011092e 0x343405c84710e5a 0x2a41e48c4106d2) (w 0x18b428283e900ea 0x31e40b985ba80eb 0x2e666f80f701fa 0xf2435e8bf70e05)))) (q (q (q (w 0x25745348aa5144a 0x5f40bd8705066a 0x3f43f7817902da 0x13bc282841101ee) (w 0x18a407f80b909da 0x2aea05cc0270c5a 0x2334358890902a2 0x9c18a83430d7e)) (q (w 0x207c5a9884a82a3 0xefa0a8c02702a2 0x1df43c38775023a 0x57c3cb43359b82) (w 0x37041238151195e 0xc5419a41518d0a 0x1cb434281510efe 0x3fc077807108a6))) (q (q (w 0x56466f867d0872 0x18a467a850514e6 0x1d405c8a6d0c5a 0xee40ed869682a3) (w 0x219444a8841047e 0x10445348d591106 0x36b455e4335804e 0x25445198227196e)) (q (w 0x36ec6e0876d136e 0x125c2f3853f004e 0xcd421c83ab0742 0x104407f8dbb1b82) (w 0x13bc282867d00e2 0x29b40a884ed0b1a 0x18b431480750172 0x9c5ca4075804e))))) (q (q (q (q (w 0x2d5c50083468173 0x9544884151862a 0x2dec48843358f1e 0x235c18a86bf0eb2) (w 0xefe1978bca8687 0x1b044a089731c8d 0x245c50283bf0d7e 0x21bc3d28c4105ba)) (q (w 0x12a425584a7062a 0x136c434886510c6 0x34021e4c027065e 0x26244a083fb1632) (w 0x2e2229c0270772 0x13ec39f84f7847e 0x3f4369453980ea 0x45408e867d01ee))) (q (q (w 0x1b2407f81508a7b 0x28c429e8d010e02 0x2bca0a8c0b9065e 0x2d40448dbb0492) (w 0xfc405c823f02a2 0x9c1dc84db09e2 0x159649e83be82a3 0x165c16e83150c8a)) (q (w 0x31043a88a850f5a 0x11dc26d815109de 0x129c25584a909f6 0x1f242b28c3282a3) (w 0x1ea4620859705ba 0x5444418889111a 0x129c25584a909b6 0xb743ab83be82a3)))) (q (q (q (w 0x12ac0a888af0f62 0xcbc03a862d0952 0x1d41e480270c52 0x1f120a8c5390c52) (w 0x129c62087a502ba 0xd0a1e4c8650956 0x1f3a1a1c027065e 0x15963d8853982ba)) (q (w 0x12ac07f86850685 0x1d426d84fb0952 0x15e601388d48687 0x1c42cb82490e39) (w 0x14f40ac87d11b76 0x14f60138115023a 0x14f42ddc5791a01 0x1f2229ec32f0772))) (q (q (w 0x14f42f2c7a902ba 0x13bc3ad87508a7b 0x11dc26d83150a7a 0x9c25384ab065e) (w 0x1ec462085388a7b 0x12ac253853d112a 0xf2431686290686 0x28d20a8c07502a2)) (q (w 0x1d642c18d0105ea 0x234c46b8a190dfe 0x9c2cb832f1ba6 0x3fc5a9881e8687) (w 0x212c45d873f047e 0x310425584f50952 0x9c3168841094e 0x1b246688aa68793)))))) (q (q (q (q (q (w 0xb741e48a930ec6 0x212c3d084f50f82 0x12a425584a71882 0x18b4420862909b6) (w 0x310203ac15100ea 0x180457d41519272 0x14e61f489928793 0x2f5229ec3e918c9)) (q (w 0xee41a145e78ad6 0x191e0138b728687 0xb4616881950571 0x340232bc0a90cb1) (w 0x1d8a32cca351286 0xee437b4287850e 0x1a5e2a68e368d27 0x3862355c4330a09))) (q (q (w 0x1fc05846b5804e 0x1c5612f823a8d87 0x1e1a21ac25f0869 0x9241a2471d82be) (w 0x1cbe342834a8e5b 0x1a4a398c0270ec9 0x9c5bb47358a12 0x9c3428b768e97)) (q (w 0x1e6c24987728ea3 0x32ba3abc15d02be 0x1e5c369813514da 0x1d5e07b80fd0eae) (w 0x1c3a3adc3331ba9 0x13e436047658836 0x1ecc166883089f3 0x1dbe190875b154e)))) (q (q (q (w 0x2de23f7c93d0eb5 0x9c34a480382fe 0x21e0d580868d2b 0x1582409c4ab0a09) (w 0x6ac2a445618346 0x1fbc51a438b8716 0x23060f7816e8fdf 0x2356238847715b9)) (q (w 0x235e45281991061 0x1daa46fc47d0cad 0x9c5a9476b804e 0x24f60138a0a91e3) (w 0x9c1dc87bb098d 0x2b7446a838e8f77 0x336c437438f80ea 0x31046bd838291ab))) (q (q (w 0x40407c816e9287 0x122601384888203 0x1322265c0270995 0x9c26344c9804e) (w 0x1236013848c898f 0x122a247c027091d 0x9c267448b804e 0xfee01383fa899f)) (q (w 0xfe21fec02707f9 0x9c1ff43f9804e 0x231601388c487ff 0x2a72330c0270cc1) (w 0x9c480495b804e 0x25960138b409203 0x266a471c02711c5 0x9c3244967804e))))) (q (q (q (q (w 0x261e0138ab88c93 0x1db2469c02711a5 0x9c4b4476d804e 0xbfe01382fe92d3) (w 0x2cfa4c9c027153d 0x9c59e499b804e 0xbce01382f2937b 0x1b1a390c0270e41)) (q (w 0x9c61246c7804e 0x117e013845e9393 0x2eda473c02711cd 0x9c72749cb804e) (w 0x23a601388e893a3 0x2b1a4ecc0271991 0x9c6dd49db804e 0x277e0138ac493bb))) (q (q (w 0x37ca359c0270d65 0x9c6e949e3804e 0x27f60138e2093e3 0x19aa501c0271c8d) (w 0x9c3b8466b804e 0x28160138e588ee3 0x32a2503c0271d05 0x9c35b4a0b804e)) (q (w 0x88601382208d6f 0x130a508c0271585 0x9c4b744c3804e 0x1a8601386a092df) (w 0x274a50bc0271ca9 0x9c60f49d3804e 0x23de01388f69447 0x31ca514c0271c49)))) (q (q (q (w 0x9c46c4a2f804e 0x20ee013883a91b3 0x198a2bbc0270aed 0x9c74f4663804e) (w 0x28de0148c8e804f 0x105403980771551 0xdcc1dc875507fe 0x2b7c1f28b8094a7)) (q (w 0xe3a531c4270b96 0x8e4179438f94ae 0x1232533c07100f2 0x19a41e04a6f8dea) (w 0x29c6254842717c2 0x123a53bc52514d1 0xdcc2474a7b8876 0x2a0e1b98dcc9503))) (q (q (w 0x13f20d9c02b0365 0x19744e44a8594ae 0x8dc55b82388cbb 0xee466288789393) (w 0x2a3e1628e1c950f 0xba24a1c4eb1285 0x2b446784a91854a 0xbca549c55f0c62)) (q (w 0xd1c162823f1cfe 0xe3254ac3490eb6 0x2f5c2b084b50062 0x28dc6d38b328ac3) (w 0x6a473f8d310416 0x2a7639f85048417 0x23ba52eca5d0b79 0x23be31286230ad2))))))) (q (q (q (q (q (q (w 0x10a54fc3210fa5 0x34ac70d4aa5838e 0x3043664ab785be 0x6dc11246cd88ca) (w 0x2c7c10a83a69573 0x2aee0de855a842b 0xd120cfcab9033d 0x19440bb82c7061e)) (q (w 0x63c0cb81d303b2 0x1b2434c8229044e 0x1fc367418f8662 0x38443674ab9810a) (w 0x1b3a561c0e701d6 0x552562c0eb01ce 0x24c442440ad815a 0x23c6244155865e))) (q (q (w 0x17e461a8644958f 0x2364471826b0eb2 0x2da2568c901020e 0x192408386c90eb2) (w 0x22b2570c32f062a 0x5543b88af38c62 0x226c570884901da 0xe4c26d87fd10ba)) (q (w 0x310467088b104aa 0x2c2644e815f0fa6 0x108c584819b1169 0x338427789230822) (w 0x22740af87d31882 0x127c5684b098f26 0xd12568cae1059e 0x38743a282c50dae)))) (q (q (q (w 0x17b456888b50bfa 0x1b243ac843d0c86 0x9ac3248107127a 0x212441981550d66) (w 0x4d4445887d01da 0x29b461680ef022a 0x136c3fe885d1136 0x2c2456187d30642)) (q (w 0x38c43e94155958a 0xb3c07688329587 0x141425c8ac5916a 0x2c240aa88b1086e) (w 0xd1408386be95a3 0x97c40d83331633 0xfbc56885cb047e 0x14143e98aab0642))) (q (q (w 0x55445884371c62 0x261a0aac89d1612 0xc545084ad192e6 0x2c9e0088d5a9613) (w 0x2cbe0aa889d1ca1 0x2e8a59ec30d1631 0x1e4c0af87d307da 0x140444e8aab165e)) (q (w 0x5560aa850302aa 0x49409380eb0d9d 0x1e4c0af87d302aa 0x380c40d4155965e) (w 0x2cbe19783331092 0xbc11a81d11421 0x32c42481150d9e 0x1e4c0448e031c12))))) (q (q (q (q (w 0x1ed40ae87d302c2 0x2cfe19f823f02aa 0x10dc737873f02a1 0x206c12488b11683) (w 0x1e4c44e823f167e 0x1ed40ae87d302c2 0x7441854b3f82aa 0x1c455c80cd044e)) (q (w 0xc34424812918b2 0x1afc4a883451222 0x1f4c59781070eda 0x1ed40b0879302ba) (w 0x2d0e45a82dd02aa 0x22742768cf31bb6 0x5743e981610f26 0x2d0a5a9c1550f6a))) (q (q (w 0x22745a98501149e 0x1f4c0b0879316aa 0x2d0e0aa87b502ba 0x74418a891d1221) (w 0x20cc01782cd047a 0x358442481150d9e 0x2247018e090196 0x2cbc59f8b4305e6)) (q (w 0x5843c9815d0fa6 0x1b0a48ec1550f6a 0x13ec1d8891d00c6 0x5743e98e2f1882) (w 0x5543da81610f26 0x49c0a643b1913a 0x11ec48e806380c6 0x38bc1d8850319e6)))) (q (q (q (w 0x5840ae87930fa6 0x55644e81550f6a 0x1d6a1d8c3330d41 0xf841e846a18642) (w 0x1b0e1d8881a87a3 0x1d6e51d86dd07f5 0x17842ed82930d35 0x6a42a4469b865e)) (q (w 0x2cbe2138214923b 0x294a59fc18b1ae9 0x2e92529c7550832 0x24c25a1c2030526) (w 0x110c49e4b5381fe 0x2d7622184ce96af 0x2dce2af8c5515f5 0x25c30e8be31985))) (q (q (w 0x255c2068bed078a 0xbca4abc42d18b6 0x110c2474b778452 0x2dee378848e96f3) (w 0x2e06009800f1ad5 0x28341b48b1f15f9 0x8dc1794425884a 0x2e8e1398846972b)) (q (w 0xda452683af1781 0x14cc4c78026976f 0x140a4c7c29d031a 0xe9430f4bc999e6) (w 0x2f5653485c6874b 0x2eb25ebc7d90f19 0x110c2644bad820e 0x2fae0488e1297bb)))))) (q (q (q (q (q (w 0x1caa467c8cf05e5 0x14fa5fbc5c1020e 0x261a5fdcaf50742 0x301e2f08c0193ce) (w 0x19c260fc2731201 0x1bd424741eb83d6 0x309656886408ce3 0x2eb2618c6f511a5)) (q (w 0x2a1c1fd4c338492 0x30e66538986950f 0x21e43adc3b90eb5 0x24dc3b64c618c62) (w 0x6c20d8c6098cb 0x31ae162874a98c3 0x32f2639c63110f1 0xccc5c88e09026a))) (q (q (w 0x2b4454c4b919a7e 0x310426d8b910c62 0x2e461b1835f10ea 0x31e621b8a9d1cdd) (w 0x39c07584931259 0x18c45d944938036 0x14146ed8b551b0a 0x6c43a84371c62)) (q (w 0x57424987a69767 0x2ece5d987c70927 0x1a1440683331679 0x2cf40368ca0967b) (w 0x293c124892d018a 0x38bc4068085197a 0x38c462c8a6d16aa 0x2ecc43d88751c06)))) (q (q (q (w 0x1b624987c70036 0x1b2352c6a50ed9 0x124c3e3801b0252 0x1e14075827a80db) (w 0x3494153427b80da 0x33846208e148927 0x379c0868b46967b 0x13ac6308870968f)) (q (w 0x2cf443d8b470a02 0x2444068861048e 0x31646fc892d00e2 0x57c3d387c701ce) (w 0x1e1413d801b02c2 0x3182036c87500da 0x21c443080790496 0x140462084eb0846))) (q (q (w 0x1e146fb880d0a0a 0x21d459e887b1c62 0xfb45b8801a84f7 0x9ec5558de70a06) (w 0x27ba13dc13d10ea 0x8fc47840a7814e 0x2d1e1518d6293df 0x18925b8c27b0f4d)) (q (w 0x1db2548c61f1522 0x165c6124bb39432 0x8e40d98236984b 0x21fc4b8895a8367) (w 0x1dbc3e34c6190fa 0x12646308ddb0972 0x203443a806d0a0a 0x1dbe67186490d92))))) (q (q (q (q (w 0x92e125877118e5 0x33cc5928b911ca5 0x1dbc208824b0f0a 0x21d4412806d01a2) (w 0x273c32486c90b66 0x2dc2125c80d19c6 0x23145d687c7059a 0x192435782b88edf)) (q (w 0x2dc60d58516939f 0xb345538e030f8d 0x344412806d0f4e 0x3812125cd3f0496) (w 0x16cc13d8a9910ea 0x1d6435f85750496 0x10446ed87c68497 0xd2451d89710642))) (q (q (w 0x92c3c282550696 0x1afc69f887500da 0x31cc69f81070e56 0x10142a1424b81a2) (w 0x158c0d1823b0b9a 0x385a13dc7e71c4e 0x28fc116830b026a 0x150e0c28b470536)) (q (w 0xe9c0f384050471 0x157c29f8e2704f6 0x2f042a1827b90fe 0x14fc019862115f6) (w 0xce43f855f0a82 0xa945dc827b0fb1 0x102a13dc87f0c36 0x28340308bed181a)))) (q (q (q (w 0x2f0460e8479030a 0x344019827b129a 0x21fc2af854110ea 0x344318824b10f6) (w 0x18603689ee8067 0x4bc185427b904a 0xad43e3830d04d2 0x1b243578aa7068e)) (q (w 0x34fc4b886130ea6 0x182c412806d01a2 0x8dc0c682390056 0x14fc2028bfa825f) (w 0x8e4097854b0b9a 0x1b44f7824b10f6 0x41c475412f904a 0x10163058d3f12e2))) (q (q (w 0x9ec2a1ca3f0a96 0x35c45cd812f03ce 0x92c43d80d10066 0x7c40f385428067) (w 0x4be125887b01a2 0x27240bf8631147d 0x21ec068812f0366 0xcc41280610496)) (q (w 0x1c641588e5a80c3 0x1cec1658b3b0bba 0x1dac5d6873111ca 0x21cc43c850b0eda) (w 0x18c443b806d0fca 0x18c4691412f847e 0x92c43d80d10366 0x19441de892884f7)))))))) (q (q (q (q (q (q (q (w 0x167413a823b02ee 0x177400f818d032a 0x14c414685330b02 0x1f9c4728a190e76) (w 0x281c3b6876b0a96 0x21e451f8d230a16 0x9ec0e881f103ce 0x1f944398d3f025e)) (q (w 0x34443e8825109e 0xcc43b824b10f6 0x2182030c06110fe 0x195436a836f084e) (w 0x16542ce859b0b96 0x14c42998581032a 0x1db42a588e51432 0x79c43c8a3f0a16))) (q (q (w 0x34413d81d103e2 0x209442787e510e6 0x17dc43b824b10f6 0x17bc43f8d3f0bea) (w 0x15fc6c98580825f 0x1cc450c82cb0c72 0x21e4285876d175a 0x34fc097823f0c62)) (q (w 0xcc43b80610bee 0xbc4412806d10e6 0x369c10d887d01a2 0x30744a6403381a2) (w 0x10dc43d40619c36 0xee4639412f8496 0xfec430863310e2 0x1b94097878500f2)))) (q (q (q (w 0x338c068886111a6 0x109c2088033101a 0x1012097c24b10f6 0x263443f42759ae2) (w 0x20942a5827514aa 0x2394406887d0496 0x9d60198ce30eda 0x9d42e6823f0edd)) (q (w 0x20940368b9b10f2 0xcc671824b10f6 0xee43524033825e 0x3443168032825f) (w 0xc94191894a8067 0x110c1dc84ce81a3 0x92e4138823105e 0x140213acad10c89))) (q (q (w 0x24c440f427b94ae 0x357456443bd865e 0x20b2202c2290456 0x1d522a1c8351426) (w 0x1d2455746a598ca 0x104c36a47538d7e 0xc4c508476f882e 0x1a142a14825823a)) (q (w 0x21d612a87308a87 0x23ae0af83130e61 0x2592494c73f0a05 0x29bc469494b8bde) (w 0x2e24f7c37312e3 0xc5413a4a0784aa 0x284e2f789da84eb 0x2912537c43114ad))))) (q (q (q (q (w 0x102c2068a998746 0x2b8c254838e955f 0x2b8e25a85049593 0x8dc5b782111449) (w 0x26b43684b6f8546 0x71c5c8c0f501f6 0x2041334a25944a 0x2060f78d2f047a)) (q (w 0x5f40f780530615 0xa8c15e802901ea 0x2060c080809737 0x2e6c0408d350479) (w 0xc2a040c2bf144a 0x22643518b6f02ae 0x79c0c282bd057e 0x125418540818102))) (q (q (w 0x23c51b823d0582 0x55e51b8daf0da2 0x8441338a6d1ac1 0xb0c0d08b910462) (w 0x2040ab8301060a 0x55e0f78d348103 0x12644cb40818102 0x142c3b589ef0e26)) (q (w 0x13843e7430186e6 0x265e5d98584860b 0x8a2512c2cf1095 0x12dc4f046958d2a) (w 0x302a51bce290852 0x28de51b8b6f8852 0xbfa5c8c1db132d 0x15fc42c42ff84e6)))) (q (q (q (w 0x10925cdc35106aa 0x11ac2fe44258b4e 0x1d6418a82750c82 0x95465f45fd820e) (w 0x8e40df88fa9767 0x15c1e84c0b83e2 0x1cfe45d873e87a3 0x15bc1af83af12e9)) (q (w 0x15be13e82850b0e 0x8dc4bac2590fe5 0x181a606c27d1d52 0x12a431186531a4e) (w 0xa143f9856f0416 0xaf44d98c0d04fa 0x1922105c2c103de 0x3a04430456f98ea))) (q (q (w 0x218c436886910ce 0x11742378622983b 0x92451d4c619b0e 0x31d607d8e5698e7) (w 0x1166208b550089 0x30325bcc37316f1 0x34c4434c0d83de 0x1a45904c7b9116)) (q (w 0x4d40768283064a 0x161c2b587f318ea 0x9f415e89b3050a 0x2054279880e80d3) (w 0x320640d880d102e 0x321e3c689ef0f09 0x323e4f7899f0915 0x1f1c03682471189)))))) (q (q (q (q (q (w 0x1cec60e8c87191e 0x3204199876b0de2 0xda453683c712ae 0x9a403484af0932) (w 0x15a41418c61026a 0x2c06a82c1181a 0x161c63a863101fe 0xaf413e80611366)) (q (w 0x267c2ef4069850a 0x10ac31983ce81ab 0x1fc03280b300be 0x3b40e7813504c2) (w 0x9f43f981ed0016 0x123c2218c8c80cb 0x2ce1b98c7b0b46 0x2ce05980d5114d))) (q (q (w 0x263443e80d310f1 0x1cec3728c1d0166 0x18cc3b588d30de2 0x28ac5ec84110666) (w 0x181c1b1806509fa 0x1a431185ed0ca6 0x161c030856b0c62 0x16cc13e828504d2)) (q (w 0xb0415e89b3181a 0x31d2030cc7501fe 0x2444d2406592f2 0x2ce19988d280d3) (w 0x8f2069c41108bd 0x38da06ac1ef011e 0x1e342c882619472 0xa0e453888510ce)))) (q (q (q (w 0x38dc298850b0f1d 0xdcc37989b711ca 0x13cc43443c79452 0x9a1e3c3c710c6) (w 0x21b4445879304c2 0x218a130c283078e 0x1cdc60443c79452 0x38dc24c872b0c46)) (q (w 0x219c3c6899f0506 0x82a141c8a5114e 0xb040f782350396 0x82e63a813514da) (w 0xaf42c386191971 0x9821e7c28504fa 0x152c1e786230932 0x4d4536827d0b0e))) (q (q (w 0xa1415e806518ea 0xccc180426184d2 0x204455881910d6 0x161c2a5828304c2) (w 0x31d409a8a6d04fa 0xa1415e806100ca 0x1b743aa426184d2 0x22c43c98d891c6e)) (q (w 0x984456886d1116 0x152c09a8a6d0506 0x31d403080650b0e 0x9a4142827d057a) (w 0x55436188b084c3 0x2c59982608507 0x31d407f80650a22 0x2032130c2850582))))) (q (q (q (q (w 0xfec03880790416 0x38dc20d872b1312 0x218443887850772 0x152c130887910f6) (w 0xa140328a6d0b0e 0x3fc03082bd04fa 0x18cc3188c75026a 0x196190877480c3)) (q (w 0x3912105c8c70ed5 0x9242e042618152 0x61c6ee8214850b 0xf3e20d83fc8603) (w 0x10ae41186a91bb5 0x386a279c39d1575 0x2f1a2efc2df0c02 0x180613f86011cf2))) (q (q (w 0x29a2303c2e31241 0x386c4a683a708f2 0x33dc0b644799ab2 0x186604d823b135e) (w 0x1fea329c0cb1255 0x20141978807026a 0xcc4402880b1622 0x83413346c38666)) (q (w 0xcc41de46dd8616 0x33d41d184fc8e6f 0x3fc6b0870917d6 0xe8e62d813d0136) (w 0x358473481f31331 0x211a3f9c09b01fe 0x201e3bf88450e1e 0x1a450d82c10db9)))) (q (q (q (w 0x186630c813503de 0x1fcc6b78011100e 0xcbc1d18411084e 0xe8e361809b0e6e) (w 0x1866008809b0c31 0x1bb400d836b14f5 0x1cac07f895509b2 0x95451d81370796)) (q (w 0x1dfc42288471b8a 0xcbc20884270c32 0xf2e26d87370d86 0x20f401b8a2b0c31) (w 0x2f9c5f580ff1332 0xcbc00583cb18b6 0x136c361809b0e6e 0x1b0c04d87371ac2))) (q (q (w 0x18663178dc48797 0xe8c27087f30795 0xe8e09e86c30e6e 0x24ac2c681350f81) (w 0x26c6b0809b065e 0xe8e36187370746 0x30421e5c00b1821 0x29b436ec0591332)) (q (w 0x26c07d80ff1ac2 0xe8e39b86c30746 0x25fc19789a51071 0x1cdc07d80f50fc6) (w 0x201e1d186c30436 0x1264251862310dd 0x15dc5a388d49017 0x16444c786ef0a96))))))) (q (q (w 0x110c15484e11016 0x142c4318c9913ea 0xc2c4348633041a 0x68416082bf0c62) (w 0x26644368867100e 0x25fc09a81ef0c5a 0x3d407687e30f4a 0x20e407f886101f6)) (w 0x1b0c10d87370746 0x3a3865e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,163425615864559321056148537350),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(13,14362820694),(16,114910240563337),(18,126455515504777),(19,103372086837123639960862807),(22,8523413693231168536719),(25,14362787926),(26,703177750965524787600633831443),(27,1035947225669755014),(28,8671005660219421343883),(30,14429536280),(33,8929061902373466005673),(34,1121521664963879057),(48,136901748514995),(49,990878239617589387),(50,85771571142672),(52,932347938948300939),(54,14362001441),(58,1094496220117393614),(64,1080966727188471920),(65,1121521666105155729),(67,1040428282691068039),(70,113813010899089),(83,564566249851293671611146838159),(84,16711983320),(86,66498631664601462463430801),(89,3506223),(92,3959816224),(99,66498742345067553988214924),(104,68915745429563624255717533),(105,941314451708903486),(106,102816082608267),(107,2028404386284037923462673126735878),(108,13490135185),(128,118209782309002),(131,3383358),(143,122407096840672632358789126),(151,3984978655114472964138),(163,13651135613328006242354),(167,66498447197157976588845200),(168,1085492869354684573),(170,16241279009),(171,102816619552939),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(186,155186539809360768382819225098628385595426),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(197,194621209362531),(199,71946493676244855658828510660783128590),(200,1612416770911297634),(201,2089335797133173826439968242941962),(205,75264561576121164908560528),(206,10846928735012546469894),(207,3367551376800435435113348226649338853659590690),(210,1040455771018895529),(214,127005942538378),(215,819750800968704134),(216,1035923583082487942),(217,8486322025807343861928),(218,1035927981531652230),(225,19109680895795185690677187267669344262),(226,74962330121229603585056975),(230,8929264587446643253417),(231,128103306305670),(240,10994520702001000833034),(241,10994736874783114616842),(242,6126025544605040431963892701560870),(245,1058442131310518414),(250,1053944579064430763),(251,1053937981860438154),(252,1053944578930204810),(261,3088446),(262,103915594293390),(266,1121528813870252205),(267,66498447057536491931697290),(268,1121528813870096557),(272,34088149114895),(290,13577348635934796931113),(293,7018293144695921571928420030791706),(304,136903694909585),(305,1089970077414260850),(314,59379802423355),(316,11289668611578937106450),(317,125359024177352),(321,1090003062896869436),(322,1657386792259289135),(323,1715904447336759322),(324,56826413423925238221193362),(325,1089973376486105234),(334,103916131229862),(339,8117522241875204046988),(345,85772108693537),(360,11437526317883843862569),(371,1121523315305160857),(373,136351858475160),(374,1441182670238515217),(375,1116993322700849286),(377,11677450286),(380,1414163272303001642),(381,1414163272303001626),(382,1414163272302936090),(383,517946396431958042),(384,1121529914053157037),(386,1053928081825964123),(395,1414162722278776874),(404,12685099164),(405,4746653366473757432139193024839814),(410,96722699293977305908994104),(411,1072111691360831840131811246127),(417,4169446096402129739835),(429,487301631484064890391735115939970007236679),(444,108208048433037489554079782),(445,2069053393575331976329668780900358),(448,132505044328583),(449,8929264583050610270409),(451,118211460325511),(452,127558851551271),(453,1040455773166362759),(455,69521647338553068435914952),(459,9150521906047507890285),(461,284383374390356128959444418741978210379772631227629602),(465,639039),(466,75264635318065312367788238),(467,1121528813870252208),(472,62126433886240),(473,12282052632),(478,12214329398),(479,175925820325920),(480,9187505489833484738763),(483,846820508149536170097108516951),(484,9187573055923462799541),(485,1035945575932190859),(487,12322933991431280402446),(488,119860794843279),(489,96768768483371),(494,1630361895557636173),(506,114857103538439095277240380),(508,1504246261309063238),(509,1504246261309063182),(510,1504246261309030414),(511,1504245711217672206),(512,2287662008307680673818),(513,109412029908202684592807978),(514,6125881982250684735367682497757198),(530,616566986015747811328042590413),(533,75264044941171464778399798),(538,1085494517279613073),(549,12470404365078758055954),(550,282280555275775397087943393298),(553,15237492540627860717647),(554,1121528813669032093),(555,1094495120471548102),(556,8966090515553747280019),(559,508965588744929342),(570,7859263338288086687922),(572,1121528813870055600),(577,74962293200719307437859016),(578,70729798237272470224715911),(579,74962293200719307437867208),(580,1540279456911474758),(581,188022394642514),(582,188022394642502),(583,188022327492678),(585,4868323061667661309640852731199628),(586,1080966725309087856),(601,1121521666105114777),(605,9187568547375831818456),(608,16711606425),(609,22951944259),(611,1558296054712647754),(612,1558296054712647706),(613,1558296054712582170),(614,113260167282749),(615,1558295504352788506),(618,70730278001252019864174739),(619,108202661326189092844003375),(633,297137347494756763937762803746),(634,837755302798901281),(635,11878752288),(636,176488058683452),(643,14765719633),(646,194620672491619),(647,194621209395299),(648,16242262243),(650,15705358563),(651,932341341542989959),(652,136355079839911),(668,132505983885488),(670,74962293182703810289180872),(673,931005871429744086342016106550),(681,2454431560583041301546289728946210),(682,1121529914053157077),(685,297137347494716228791800496162),(686,13282196226605859799080),(688,75264155630656302175609001),(690,1053928084913078305),(695,279249568330498062),(696,74962293200719305290121384),(697,9150666051479267508390),(699,126034796857422979273547858),(700,2842686),(707,1121529363692978356),(709,130305953980587),(710,10537255051),(711,16242204843),(712,1540294300586934359),(716,153825742750172195952898288667683769876514),(721,12322888959833724805134),(722,277331515939561726010775109666),(724,9150670557278186627245),(726,131957302050988),(727,130307833176236),(728,131957301805228),(733,3948017612972643303450),(751,9187573055923462529205),(754,981870490875019297),(755,1121528812863414441),(766,112434528956207938849431604),(768,9187573047676252905653),(769,8966135550450710536373),(770,136355885498580),(771,136904768413849),(772,963870386017157263),(774,940945655496914586780666634288),(780,1058448177483194426),(787,1121530463204606105),(803,34156102421726247030218812),(804,3539006),(805,14351864145614343323654),(806,8486466158039661658246),(807,14315123789751604543522),(808,14942159955973048975366),(809,13892968595),(810,15089887040847405711394),(811,9187577558973267247304),(812,34156102421726246828736538),(813,129204361674891),(814,11621863147636018077725),(815,3547451),(816,3984911101120263831612),(817,30789479956497),(818,819738704729284624),(820,16175112400),(821,481918149437308975),(822,13208332681419566997542),(823,3350811),(824,235851083300934),(825,3547421),(826,3318049),(827,842269349196734606),(828,3187043),(829,10884029392041627942946),(830,11745312907),(831,3186987),(833,3285287),(834,136351656902713),(835,3350823),(836,3219763),(838,163425616307353245215308726278),(839,95667712679960),(840,8523368657784717525126),(841,13355951674954057736271),(842,279249568330465294),(843,13577348635934461648913),(844,3547439),(845,503637012723911955489638223225871143288850),(846,14647165200672710262850),(848,1441214006319906845),(849,68915671633582329186009230),(850,32342566113845914806902846),(852,125358554357967),(853,14497161361),(855,3547447),(856,3383611),(857,32989308665882),(858,3383355),(859,463901001410535438),(860,3416379),(861,1711434386572542012),(862,1035908187906162790),(867,3959832618),(868,3547457),(869,14942313105852063088706),(870,16617236416925606785221221818539524102),(871,1089951383434608754),(872,1080944184179867760),(873,702641815480746012),(874,15052993570294320398402),(875,15089945614031377539106),(876,70126220951324129169359015),(877,125358822719645),(878,529900905477604360850783690886),(881,3948013103325701980174),(882,3514703),(884,1711431637659377756),(886,3383639),(888,3449175),(890,3514711),(891,1630365194696540234),(892,3416411),(895,3514715),(897,1116972981198831736),(898,1053922586415644778),(899,777497073694674804761036185626),(900,64685206127272410331078795),(903,4169446096401391132689),(905,3449191),(906,1085463728604979342),(909,1661862351387164720),(910,981863889644036125),(912,32342381650910976496189482),(915,132505110683753),(916,74962034874235885373218968),(918,11806425148020893351983),(919,96723215973969593140379680),(920,34088887386144),(921,1085494518957400233),(922,13356465088610716835919),(923,1491007),(924,35063091988392191936053318),(925,3449203),(927,1085492869354692784),(929,297140974714950986839901093940),(931,122408203798455938494070850),(933,34088887451680),(934,1116992772810154000),(935,114363102478407),(936,9150404799259163983904),(937,1020135437826175646525412343833),(938,100949254004974105169363023),(939,968376734692081697),(941,34156102417216599887314958),(942,1657386792460812368),(946,4169446096401324023825),(947,833263249520951440),(948,1441218408795824169),(949,3440702),(950,3473470),(951,123314603015258981840576578),(952,508965587134169136),(956,1085495067505197165),(957,792356585258722878209776803872),(973,684627416971264024),(989,32342160285473544417697806),(1003,8486331036855090684078),(1004,75264524642109967228846280),(1006,819735405792378934),(1008,837749804301860922),(1009,927821796849270862),(1011,963869287847886934),(1012,539769061058762446553242501160),(1013,981864992377716826),(1015,4169446096400049102880),(1017,129206509297839),(1019,1414180314733232157),(1021,100616992014382),(1023,9150666051479267909830),(1025,1085496168560328873),(1032,981886983818403975),(1033,14430109849),(1042,50031738830877),(1053,22952984643),(1082,508940846780121105),(1115,95667176218673),(1116,196819561537603),(1117,125359158403281),(1118,131951865233469),(1119,1085496168560591049),(1120,842269349062525062),(1121,972895731106586825),(1122,34088081948701),(1123,3449209),(1124,3088705),(1125,1094503917638443206),(1126,3383599),(1127,12215238702),(1128,129206576603275),(1129,3506238),(1130,1117025762320228430),(1131,8855473083357954695207),(1132,544992735422562360),(1133,132506990542897),(1134,1693419988130127897),(1135,75264487744115471537578184),(1136,284382826316084952122706882718765975769634922863804445),(1137,544999332492329016),(1138,3481959),(1139,4243233078742872473638),(1140,4464634545523806371902),(1141,279255615711453201),(1142,74962256293719262832951494),(1143,75264524628593670587252920),(1144,66524144861216),(1145,136904567079064),(1146,13651108582383788974135),(1147,4169432578454475628561),(1148,837768498281513018),(1149,1058448728514674830),(1150,91277699689437103546294314),(1151,1441214006924009504),(1152,34088619008050),(1153,1080949679992578107),(1154,113811266068646),(1155,12483739711),(1156,11142315338119512449038),(1157,12483674175),(1158,282280554095039643588122443794),(1159,111838699131638170830815314),(1160,175925820325936),(1161,1121528813668892873),(1162,136904500183244),(1163,8043708243427744768027),(1164,109962371203209),(1165,111230030769542853118722102),(1166,1040455772025577647),(1167,1044962122311065775),(1169,13960290457),(1170,16175005903),(1171,8929264565456276480169),(1172,132505715474608),(1173,13892968602),(1174,963850593868234838),(1175,819733752497750062),(1176,12550848575),(1177,1657386792259280973),(1178,1441184870067208224),(1179,3481935),(1180,16175005897),(1181,3449143),(1182,414381199000584218),(1183,15369723962),(1184,3383643),(1185,8929264588548503953565),(1186,837755852756664378),(1187,1026942225773895887),(1188,1040449725382910154),(1189,4464630029828141572125),(1190,1121528813870317752),(1191,96722920708921345050009632),(1192,3481903),(1193,810742502202146832),(1194,113813011087535),(1196,69520134529876093897367686),(1197,544998782736515128),(1198,7822338331537795268742),(1199,9150639005139001606187),(1200,3383607),(1201,36574286084318489246892064),(1202,522467590057451549),(1203,4464634545524142047294),(1204,4464634531228745654297),(1205,2434178864865653283477311055216692),(1206,118207701663768),(1207,544997681010171936),(1208,48384350666814),(1209,3416445),(1210,72846193157825370428661928),(1211,13892796555),(1212,13893066891),(1213,113811266068650),(1214,14315123807345938333762),(1216,102814740168794),(1217,14631379100),(1218,1761343),(1219,3407934),(1221,3394610784962907553862),(1224,13893214383),(1225,114860719424482289627127837),(1226,16308879423),(1227,481939041164967978),(1228,1040432130981970062),(1229,486438792501616669),(1230,8486484121853924925523),(1231,8929260079443331440723),(1232,1035930179346415677),(1233,1089973374874959933),(1235,95667981099054),(1236,128653330300989),(1237,13208413754460270542886),(1238,102816149790859),(1240,9150670557827942449320),(1241,16711983288),(1242,132505715417264),(1243,3481969),(1244,131957301846188),(1245,3383659),(1246,12322888955985366491143),(1247,127007553347719),(1248,11806195462790361382941),(1249,75264524642109967430238414),(1250,8634058125027579388042),(1251,8634058125027579117706),(1252,8597218666330316988586),(1253,522480785270915134),(1254,8486484158686758821927),(1255,34088619008038),(1256,32438814507037),(1257,4464621029226359275576),(1258,792729753094414482),(1259,130307833036972),(1260,827014676003959742973000204302),(1261,63778922922046),(1262,12483674158),(1263,544998783004950588),(1264,1026940026012393672),(1265,4169446089253357748241),(1266,837748151007264784),(1267,3416435),(1268,3088755),(1269,91277847263391892178780174),(1270,1080992567254687822),(1271,463919145969901630),(1272,3473467),(1273,114363101986951),(1275,1666398390298755122),(1276,8966158070098450620623),(1277,8633913992245169733770),(1278,508965588342104106),(1279,9150404814659709632569),(1280,136349642858551),(1281,940939005888303287318314573850),(1282,62126366777376),(1283,62126366654481),(1284,810742502202245148),(1285,279249568330498086),(1286,1085492868750647503),(1287,13208332681418425950255),(1288,32989308600346),(1289,544998784078938174),(1290,1400971),(1291,517946946456313882),(1292,3481963),(1293,96218677321870),(1294,11585073225236054728730),(1295,3416427),(1296,1085496166949920910),(1297,522479686363349054),(1298,1116994966062047287),(1299,111829881506892948957519927),(1300,103371644061172647422779471),(1301,132505916866767),(1302,113809252540462),(1303,5030631862444568721908888289083448),(1304,131953073455153),(1305,131951059410991),(1306,1711429987989159996),(1307,125358218354833),(1309,1657386792460615728),(1310,1040449725315760270),(1311,1085496168627437740),(1312,74962256293718157952106630),(1313,1026919682966642856),(1314,1026942225639629000),(1315,114363102478511),(1316,1085485721589465289),(1317,74962293209726508034818248),(1318,125358889951436),(1319,136904500256972),(1320,136351858401432),(1321,55497439296893703018447289698933293073),(1322,108203104088588605979025455),(1323,125359158419656),(1324,13872496542762007986201),(1325,13872496542212252172313),(1326,111230362855973273595641904),(1327,136903694032953),(1328,5387097863744825597977),(1329,596757829582484924594896044208),(1330,14497259731),(1331,6494019569317285339151),(1332,132506453704913),(1333,1121529363693240532),(1334,10335953035),(1335,1085492869354709201),(1336,9187564042676088807631),(1337,1769677),(1338,136353804820632),(1339,132506386596049),(1340,136905573728361),(1342,614091105937177054076980560079),(1343,1802441),(1344,1540287703248683087),(1345,69519876230419213707763783),(1346,1026941126060933320),(1347,827014676889547573699134742542),(1348,1040457423172321486),(1349,931005871798895159290219675704),(1350,99517547561103),(1351,136905573474361),(1352,9187523502580377649304),(1353,1121528813870080169),(1354,96722588789153246166351904),(1355,70730683838633239379574991),(1356,1026942225639628999),(1357,133056142303399),(1358,132505983910064),(1359,133051376877629),(1360,3948017612972844769342),(1361,2028466290842674116885172300431366),(1362,8929061901823307538601),(1363,1441185969377378333),(1364,2028466291749516060052333485178886),(1365,125358889861273),(1366,132505110650929),(1367,8412710712440176369806),(1368,8892384613399460028624),(1369,32342381650910976496230442),(1370,9150639005135377129515),(1371,9187564043223428407462),(1372,1089951383904444530),(1374,8855491099955487432747),(1375,14698127502),(1376,1035925232752582790),(1377,8929251036512834699292),(1378,1117025758763434041),(1379,1085463729074946187),(1380,75264118800223499019993288),(1381,14020647011079904788537),(1382,1085463729074913426),(1383,34760417753075723381891134),(1384,3121214),(1385,118761685926023),(1386,8043717278673002873019),(1387,616567288431679170618871972040),(1388,69823804979453883109982342),(1389,132505044336775),(1390,8486475169637500305608),(1391,8486466158589753508040),(1392,299615645351229325294250188834),(1393,16711811273),(1394,8486331036855090659496),(1395,15906570445),(1396,14631510227),(1397,13208413754460270772294),(1398,1121523315976634537),(1399,8855473044873370263623),(1400,1121523315976364201),(1401,133053457252458),(1402,8560329705974331457736),(1403,8929206035155875692742),(1404,1040455772629491847),(1405,1121530463808970968),(1406,8671005660219488985293),(1407,16617195862012035563948715911860674566),(1408,114856808354500720858873916),(1409,1802321),(1410,12618090910408166268998),(1411,7302553858654636807934968194465862),(1412,3959767066),(1413,1121530461929537689),(1414,16711868624),(1415,132506990485703),(1417,1163291),(1418,14429831231),(1419,1745104),(1420,34088887451696),(1421,1121521666373574813),(1422,1040450275608510671),(1423,1121528814205984976),(1424,56826155056903920744022156),(1425,1802329),(1426,11806425144171730042905),(1427,96768768565387),(1428,2434178864865468816020628893401122),(1429,1657386792527724561),(1430,75264524655623515695136942),(1431,1121528813870244013),(1432,1117024664621359272),(1433,8523413693231168536710),(1434,1085496168627699916),(1435,13892796561),(1436,74962256293719261087293511),(1437,1842027227269890082),(1438,132506453254297),(1439,896375582583990803756034416682),(1440,1085492866334302353),(1441,2373311824781095194888908734529546),(1442,16617114724944771795730637837180223498),(1443,136904768463029),(1444,15235211402),(1445,1441249191564632096),(1446,14020070494802197045277),(1447,69521130771167260804972683),(1448,75264524655623515829674192),(1449,14429937727),(1450,13758603409),(1451,4243165518152533000218),(1452,2312442300053332916468614301057042),(1453,36574175471422334782791712),(1454,12765664862997775466522),(1455,1103507267864068296),(1456,127006881423399),(1457,127000640020519),(1458,16617195862012035674647215093927985158),(1459,145657470096019569166547312004427082432546),(1460,517282369294109227816516188389196643663906),(1461,1026919682631073959),(1462,264950301641537240492568870991),(1463,13893189777),(1464,1040445325121503367),(1465,9187577559523358728420),(1466,284758551638698843234070356047),(1467,11142617080943813640206),(1468,12618090917005437362255),(1469,231453036789830),(1470,14564311239),(1471,2150183021712667094620374800023562),(1472,8412526041763293757582),(1473,14020043460559512240179),(1474,1769553),(1475,102816015007790),(1476,227808473205825071900833038350),(1477,828762946549137542),(1478,2028466291749552967052931537059858),(1479,1666466560019808338),(1480,3948044625223417815087),(1481,1089990971021205705),(1482,792727004046147630),(1483,279807395206457740615961870370),(1484,176479401771068),(1485,199027308986435),(1486,1085496718383546573),(1487,34155991687202664580775968),(1488,136905372762332),(1489,8855274888140710928435),(1490,247605539200129040543652315146),(1491,2819502548305685706285523610517510),(1492,14020070494803673833564),(1493,127008761258150),(1494,34088618950688),(1495,132506453770452),(1496,14765711573),(1497,1657439569421631505),(1498,132506453770455),(1499,69823878815975273420931276),(1500,1121529364297220297),(1501,8560329705972183711912),(1502,136905573728345),(1503,599232499111769452597506064552),(1504,8560329705974532849870),(1505,75264561580636860640370904),(1506,1441184319908610073),(1508,125359091253393),(1509,1441185969578901536),(1510,175925820260384),(1511,136905439715529),(1512,1085496168560664777),(1513,134706416484541),(1514,1085497268139491540),(1515,5050916746720406431396947072696336),(1516,14295613486),(1517,1769565),(1518,12765664863547799822362),(1519,1044962122311327951),(1520,8486479672687237652682),(1521,9187564044322335940742),(1522,52174511276858908223245567086349860904),(1523,114363102224523),(1524,127006881923177),(1526,1085496168627699915),(1527,1058460275534569670),(1528,1085495067505270953),(1529,13624287371),(1530,13893157003),(1531,508963937866727472),(1532,133606837706953),(1533,8560329705974331482318),(1534,9187564043226314367183),(1535,13208332681419164295238),(1536,3039294),(1537,114363102445713),(1538,36574249208844740068638749),(1539,517967838720802866),(1541,1058448728514699406),(1543,1121530463137489065),(1545,36574249190830341827788832),(1546,72846340947973834312122568),(1547,1121528813870399686),(1548,1121521666105155791),(1549,132506856513737),(1550,7505090787060779112545627602010162),(1551,517948045967949879),(1552,127008760971335),(1553,299616854756740847033538379810),(1554,522479686363103292),(1555,13892821131),(1556,2150183023526277184971203076702218),(1557,819741454247182390),(1558,14698029195),(1559,94018647244934),(1560,2809918),(1561,508940846511808544),(1562,299615645683329272013247643682),(1563,3984911084076289884192),(1564,522480784197009458),(1565,1441218405373222944),(1566,14020966698481713848352),(1567,14315123789751940145186),(1568,125359158263965),(1569,29922832695026112912244742),(1570,53198934853679317580349574),(1571,1666398390298886226),(1572,1085463729074946190),(1573,932356186829086859),(1574,981904030141407378),(1575,8486322025257252274310),(1576,282280555164959807612756787240),(1577,896312544523829383),(1578,9187564045425740382425),(1579,1044962122311000233),(1580,12550643854),(1581,114363102445743),(1582,842273196279382070),(1583,990894734506696851),(1585,1040428282691272873),(1586,2744382),(1587,11585037213481465929757),(1588,761945),(1589,101708986810400),(1590,4243165518152533098566),(1591,96218677100583),(1592,995415378779332754),(1593,1657386792460615727),(1595,1253439),(1596,16174678161),(1598,8633913992245169840270),(1599,1711431637256339501),(1601,7600743172038122463310),(1602,788210208669253766),(1604,8523413684433464967302),(1605,9150512881256066572303),(1606,8929151952371149299727),(1607,846824135369770900105581944894),(1611,12322906976431257542726),(1613,1040455773166624934),(1614,14698004619),(1617,111829918476942290041921591),(1618,15369437304),(1621,11437499272096421175334),(1623,85771570913305),(1624,247606446115881703097323814922),(1625,1441184319505956881),(1626,32342566145363964701524006),(1630,12282052694),(1632,117659959230603),(1633,101167352037514),(1635,1121528813870399654),(1637,125358822776989),(1638,119857036214362),(1639,112712559599764),(1640,14429929535),(1641,96217066496016),(1642,100065222320144),(1643,729169),(1644,119858981978175),(1646,1089950282781990928),(1647,119861264679068),(1648,16174882969),(1650,6936818044912748806298),(1651,8486321992267675230262),(1652,8486321976872633163830),(1653,2028466291749516073564784185065478),(1654,995390085313699978),(1655,1040455770549117063),(1656,127558852501670),(1657,125358554357905),(1658,121510666248348),(1659,11812593799),(1660,1062978720112394410),(1661,1053944579802652841),(1662,13577348635934797389872),(1663,13577348635934797389871),(1664,12765628834750780792858),(1665,1121528814205984944),(1666,96768768688143),(1667,1085492869287575764),(1668,1414189110826254383),(1669,1540287703315832911),(1671,1080947483117223969),(1672,1094503917571219657),(1673,1040455770481959054),(1674,1058466322848276625),(1675,9150422813659485626426),(1676,9150548930945954291766),(1677,8855378519866314449039),(1678,1117024664621293736),(1679,74959009283906837427200087),(1680,74962293200719306162569384),(1681,1121528814071316649),(1682,1080981022584717456),(1684,120407731691654),(1687,96768768655499),(1689,65288783417697960520188038),(1690,12282323082),(1691,128104850071694),(1692,968370136682676358),(1693,4746653365566915461945481910894726),(1696,125358755676364),(1697,7969822201690302128264),(1698,1026942225773961431),(1700,10268786742),(1701,134706416558269),(1702,13208386729564038815782),(1703,128106460790951),(1705,1067478468093370536),(1706,4746653365566915461932287771361414),(1708,16175112368),(1711,828762948495360138),(1712,100617059156106),(1714,14020070494802264154141),(1715,9150675058121249792105),(1716,9150639029324163661929),(1718,1116991675178483832),(1721,846779545692618803),(1722,13355924648408021327914),(1723,1058442681200779430),(1724,13651113095330339184727),(1725,1026942225639727261),(1728,9150675030637351862389),(1729,124806650757288),(1730,1117010369292337304),(1732,8929151952371149840465),(1733,1090003059340124272),(1734,1117012564825276509),(1735,1089990967061004381),(1736,74962256217145972794523792),(1738,4949432886693967323635782427803794),(1739,1116992770998689846),(1740,13872496542763753201720),(1741,1711429987989159965),(1744,1085463728873414798),(1745,6899906541816393212043),(1746,4103501831972760588003893858323376422833782818),(1747,16242204859),(1748,12618117945200271351833),(1749,136903225057464),(1751,846779546565165203),(1752,1040432681274720431),(1753,9150548933144977547322),(1754,511804786775567017320404041085301027045410),(1755,1396179110363332663),(1756,8486430115490425069607),(1758,75264524642109965081100456),(1759,8486484121854260568154),(1761,96768767647783),(1762,981886983817895994),(1763,8633913996085943459883),(1765,8117553800061904306330),(1766,1035926881885814886),(1767,9150620988537844391975),(1768,1094495120404390089),(1771,1396148323769171987),(1772,16711614617),(1773,136904500183197),(1778,100063209406518),(1780,101167352111242),(1781,842274297670402223),(1782,828762948562706598),(1783,9150688561780017922200),(1784,132502896590993),(1786,117110606110860),(1789,14765654105),(1790,13959405657),(1791,2434178864865948503441732438204450),(1792,6863017558368784269427),(1793,102816082534545),(1795,931042135182631542382517485616),(1796,11745312913),(1797,1058442681200550027),(1798,1914089222441812010),(1799,932341891634380939),(1800,10537279627),(1802,132506453770393),(1805,1121530463808970936),(1806,136905573728409),(1807,75264524655624065786445995),(1809,8486484108109022879815),(1811,8892294512816187367510),(1812,14497210513),(1814,1026939476323311761),(1815,125358822367377),(1816,125354862911633),(1817,12323366350190788861966),(1818,579425459663898571157869510798),(1819,1657386792259280913),(1820,13577348635934730281008),(1821,100949475365900790123339790),(1822,224307486441571),(1823,6774938895399978805198602399047727),(1824,69823804974949731310583942),(1825,517946396499173408),(1828,1026940026079535257),(1829,8634040080387332194393),(1830,8486484144393913065499),(1832,125359090770065),(1835,842273747645841542),(1838,1441214007125409839),(1839,213862125977699),(1840,8855121769051915493463),(1841,16175005841),(1842,8486466127797655748697),(1843,114856882069391935814860860),(1845,549957784193497929607120731413282958934050),(1846,91276187042908412123127846),(1847,16175038609),(1848,132506722099376),(1851,584378731421040985658298343599),(1854,1085494519091929307),(1855,1040432681274704047),(1856,111829881547431942942285874),(1858,487304290122605574901487157182466651111458),(1860,1085468127255666827),(1862,39881505204134218898388170430679998496),(1863,5608467799828595679289),(1864,11142342361366476963878),(1866,247613398103517356857493880866),(1867,842258351731556380),(1868,824243953288314904),(1869,1116995522328051832),(1870,9150292205975515480184),(1872,203417369329699),(1873,1085463728873414795),(1874,747786511497275891038583717902),(1875,614091105900292572028834799814),(1876,1085468127255675049),(1877,8633913992245169700999),(1878,120408805597319),(1879,70730204160208885702017159),(1885,932341339932147846),(1889,936862535571259531),(1891,16711983319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x341a361cc331161 0xb0a403c369136a 0x15ac2e6480b80c2 0x21862948d528b9b) (w 0x2e72490c2491579 0x4d474b495786c6 0x26262118ae292ff 0x2b1a1d9ce990765)) (q (w 0xce447e498d83d2 0x23f65c483a28673 0x3a424c7c32f1381 0x356439f49a58666) (w 0x26be3348ab08e7f 0x2b7a4dac6691495 0x2a425d49c1969e 0x27d62138a7c8977))) (q (q (w 0x14f226ac0cf09a9 0x59c5bf453d86ba 0x23ae19788ea9473 0x1b7213ac32f04e9) (w 0x26c6aa405380a6 0x1b361a986cc8dbb 0x70a3bdc3330ef5 0xccc4a741c386a6)) (q (w 0x10ae415842a929f 0x2b5a200c32f0801 0x7c411c4a4b8152 0x14f61b2853c94f7) (w 0x31fa029c00b00a5 0x83c4d843198632 0xff4711887094fb 0x13c5904a87950e)))) (q (q (q (w 0x222471d88849563 0x202a55dc8710f0e 0x319471d4ac7831a 0xa1e143864495af) (w 0x2b8e3d082dd1095 0x200e0d781bf1005 0x318a588c2d311c5 0x207a0e5cc570396)) (q (w 0xb3c4594a25944a 0xb3c1df4b219062 0xc5419087c0969f 0x25d612e897496ff) (w 0x38a25c4c315186d 0x260c2148b6f13c2 0x2e762138be693c3 0x2f1e4da84a709f9))) (q (q (w 0x31544c48b5f09f9 0x157c213895716e6 0x2dce3348b3c96bf 0x3052577caef10d5) (w 0x237a5f5c4771176 0x9742e6447788ee 0x237e51887308b9b 0xbe402481fd1471)) (q (w 0x3b0c5244c0985f6 0x8e2524c37d141a 0x11fc0894c0d8606 0x376c21980449823) (w 0x30560d5823c808b 0x2d546a08a4d1c59 0x315e6188590986f 0x2f0a542ca711509))))) (q (q (q (q (w 0x386a630c55f17d6 0x1d646cd4c638bda 0x110c4b44c75820e 0x31ee1718e1c92d3) (w 0xe3a635cc6b0c45 0x22ba63fc4a9124a 0x153c400885f0b32 0x16fc28f854d0aa2)) (q (w 0xee41fd45998b82 0xdcc2858aea9903 0x324618987c4990f 0x23aa649c1db10d1) (w 0x128c3a94c95848e 0x327e0ed8a109933 0x1ea2650c50d1395 0x23743d44ca7859a))) (q (q (w 0x15fa46ec871111a 0x1c6c2df4ca99432 0x2cae20d8b2a8e37 0x22244558e811149) (w 0x16fa656c87b1162 0x321c4424cb78492 0x32e6446888710e2 0x2cc65988d1d0a09)) (q (w 0x252420680570d21 0xd6c2984cbb870e 0x32fe2c7854886b7 0x80405e829116b1) (w 0x5140a183470692 0x1d205ec6730d92 0xb743cb42018c56 0x2d662e88bb88523)))) (q (q (q (w 0x1e4a662c1e71891 0x1e32664c4430c5a 0x171c58f854b16ea 0x2f3c5b68bd696eb) (w 0x1aec3ca8b750822 0x19844a085950eb2 0x1e4c2888443098e 0xee42ba83f30c5a)) (q (w 0x33243234b6d8f0a 0x3fc3c28b6d0f22 0x13841978cd50efe 0x39b43274b6d8642) (w 0x2dd616382cb187e 0x6de0de81b70a65 0x2442212c3630849 0x19ac50586bf0562))) (q (q (w 0x2f5e18a81db020e 0x3326422850b1085 0x38d266acce7105d 0x76c19c4cdb8136) (w 0x339e620850299c7 0x37c407580e7185d 0x1c642ae4c2f9c12 0x343606c8a568abb)) (q (w 0x349e21484271465 0x1e3406c847719e5 0x22440ae815f0f5e 0x224448a4d2b8b66) (w 0x1a8427c861e9a5b 0x136c6968d2b0756 0x293c27587cd0642 0x13e64488a5709d2)))))) (q (q (q (q (q (w 0x293c27c89391149 0x13e644884e914ae 0x312a695c0950d79 0x1a441c28d2d879a) (w 0x328e2f78ca28d23 0x103a698c029157d 0xb744e94d3d86d6 0x351e19087cc9a7f)) (q (w 0x220444d8d7910e5 0x1e52440c5230a3a 0x22b20a3c787028e 0x354645388b51c72) (w 0x354e3c68e810f1d 0x357a6aaca311759 0x1bd42454d57858a 0x357612a88ea9ab7))) (q (q (w 0x12124f9c02913e5 0x24c4ac44858016 0xfc455549598016 0x36d21f8c5051ca2) (w 0x36413d4d638ed2 0x35ae37f84ca84f7 0x18fa6b7c62d16fd 0x1b542fc88e308d2)) (q (w 0x1d6435f83451676 0x1cac2de8557020e 0x16dc3204469820e 0x3ec3694d71868a) (w 0xa3c7354d7981ea 0x277c3188b7e851f 0x1f542f78a230f9e 0x140c5d987749afb)))) (q (q (q (w 0x136c31e87cb1ca2 0x30d25d9c1070e56 0x18bc16b87c909ba 0x140424c895b0c22) (w 0x2ecc61286410f9e 0x1d2426d87c30f72 0x17bc6be81070eb2 0x2c8c4ad47b98faa)) (q (w 0x136c3ea87b90522 0x296c3cb47b99afa 0x1abc16847c38522 0x392428042d18c92) (w 0x4943814a5b8a06 0x165c4cd4b23824e 0x35f612a878e9767 0x331a53bc55514ed))) (q (q (w 0x2b626bfcb6b1b06 0x291256ccc9b005e 0x101c65d8a971a22 0x27e254bc075070a) (w 0x1d454b8a0d1176 0x15ac5f8862493f3 0x230e4618adc8ad7 0x34e2506ca050da1)) (q (w 0x2cca5f8c0891c22 0x163c65f8c9b8062 0x1c2c2fa8ca08b1f 0xeec1dc86511546) (w 0x1d6435d881c8777 0x131c40c89410abe 0x269c1dc84e10c8e 0x2472650c8170f7a))))) (q (q (q (q (w 0x20ca65fc1a91936 0x344619889070c5a 0xb145718c63108d 0x1d641a68d9b0c86) (w 0x35d439289bb0d92 0x21143e08dc509ea 0x8fc4cc81d103de 0x5cc697808f1ade)) (q (w 0xcbc25f80fb01da 0x144407a85090746 0x18c442447258352 0xcbc39285131377) (w 0x265440d45139a22 0x144e19985130e4b 0x326a392c3330e49 0x24740d483a307e6))) (q (q (w 0x247407f8c9a98c7 0x144c392891d8352 0x144e1d183f31a22 0x24761d183f31239) (w 0x191c57a8c1b1031 0x110c1f988171942 0x269c3de84e1101a 0x144c48e890b0c62)) (q (w 0x206607f83a30666 0x174440c8da71215 0x196c5a449a78a26 0x206428889a70352) (w 0xcc41de85130ba2 0x2066288891c8a27 0x5ca4d3c6310c5a 0x1c543bf4c9b9d56)))) (q (q (q (w 0xffc3b78077108e 0x24337837507f2 0x1b9437f8d010246 0x35d421e84450e46) (w 0x23c4cc81d11566 0x318c2848c9b0082 0xe8c42283b901ea 0x20dc41f87df0352)) (q (w 0x2607f801b065e 0x2432d8b491239 0x2609e81a9134e 0x122a091c6311215) (w 0x316403887bb19ae 0x110c26386fb0de2 0xee4199890b101a 0x265440d8b530746))) (q (q (w 0x242c1998123102e 0x2639b85130012 0x3b4153804f0ff5 0x242c0948bd918b2) (w 0x2543f041238666 0x1f82337c1590cfa 0x1c8e093871581f6 0x48c4d380f50cde)) (q (w 0x144c39b800909b6 0xcbc3914009865e 0x3d438a4513824a 0x3d43f04715865e) (w 0x19f438a89068e47 0x3162289c9070a26 0x2c0c3aa4715811e 0x262c37984db126e))))))) (q (q (q (q (q (q (w 0xdcc22183b9091e 0x3ec65e86cf0e0a 0x18b431883a301ea 0x144a39bc5130e2a) (w 0x3d469547bb9262 0x1eec38a873718b2 0x2e9a289c0090a26 0x31b435e836d06ea)) (q (w 0x190c2fa80f501f6 0x25043398759006a 0x131c0ae859b0e02 0x13841dc87af0cc2) (w 0x229c451899f01da 0x223c3f88d470f9a 0xe8c25f887710ae 0x18b407f85130012))) (q (q (w 0x12843a147158c62 0x190c24682dd0b36 0x25cc378834d0c8a 0x1b9c36f86e10d92) (w 0x834196828d14a6 0x8fc3c982c10616 0x7bc4d68a6d047a 0x3d407d86cf011e)) (q (w 0x110c21e889b0ffa 0x144c1dc898b06a6 0x57419084e10c5a 0x1b7e1d1871506e6) (w 0x17b44578a790a69 0x190c35d818d057e 0x7bc4728973047a 0x1c1437986ef011e)))) (q (q (q (w 0xdcc07a80fb091e 0x1b7c45684430746 0x138438a86310c5a 0x9441a646df8642) (w 0x2db401a869b036e 0x1b2433988e50e76 0x1c0437e86fb1be2 0x198404081d10406)) (q (w 0xcc43238721098e 0x142c0ae832109c2 0x172201ac3a30772 0xde20c8c2370322) (w 0xa8c15483f5031a 0x1b041858973053a 0x8fc713834d04fa 0x28642bf85950322))) (q (q (w 0x3fc43e850b11ca 0x192c1bb8cb48323 0x8dc3278ba5031a 0x8fc128811b0bee) (w 0x1d841a68d010c86 0xcbc0c886c50dfa 0x213c43983210666 0x18b443e850b0fca)) (q (w 0x1d9404083b90e2a 0x18c407f887909c2 0x7bc65e411b8746 0x1b14126834c836f) (w 0x1c5431681910236 0x2040db83b90642 0x3fc43c84e10eca 0x2e9208dc3a30c62))))) (q (q (q (q (w 0x287c6ba857f0b3a 0x2d1c2a585330e22 0x10413e818d0616 0x21fc6af8e271016) (w 0xb5416c80f51bd6 0x20408d82c505ba 0x1384199832f0eca 0xe8c1dc850b02ba)) (q (w 0x18c443c80350892 0x21f438a88730fca 0x1e9c07f81b70c5a 0xd607f878501da) (w 0x1ec422183b91315 0x1e5a08dc3a30f6a 0x35e208dc11b09c2 0xdcc08d86df0cfa))) (q (q (w 0x18c431685130746 0x1f1a08dc0ed0e2a 0x144c704811b006a 0x4d46bc403581fe) (w 0x32f41b98c6c8237 0x3ec38286cf0772 0x4c409a811b09c2 0x18b43188715006a)) (q (w 0xd649885130746 0xe7428585530e85 0x11b414c83df0412 0x14dc29a86450c86) (w 0x1d640a181450eaa 0x2504339893711ca 0xdcc68087010dfa 0x1044393411b8746)))) (q (q (q (w 0x51607a866e8287 0x110c2648b7b0df5 0x6340388c7c8323 0x21141dc811b11fa) (w 0x4540c888490c52 0x20dc3ef84f5028a 0x2dfc25f8dc50f82 0x3fc00d83730a26)) (q (w 0x2401a8843120e 0x241c07683a3065e 0xee45c34035806a 0x46e1b984431316) (w 0x20541d18b15101a 0xccc3de84e11216 0xd43928009006a 0x233c07f880c836f))) (q (q (w 0x136c09142098666 0x6dc1998035119e 0xccc08d88148247 0x242c39282090746) (w 0x260918009006a 0x59c0b58d750fe9 0x46e53e89c8806b 0x1754091c7450bf9)) (q (w 0xc5c2c086c70dae 0x197c4f88a190b2e 0xcbc18a8c250c92 0xcbc36b8122836f) (w 0x17544b585bc8247 0xc5c2c086c7036e 0x197c4f88a19136e 0xc54612846b0c92)))))) (q (q (q (q (q (w 0x165c13a83db065e 0x8241ce8b668413 0x1dc42de82cb07b6 0x1b244f889b71222) (w 0xc54612846b0c92 0x8262cb8275065e 0x122443781c50035 0x1b942be85d307f2)) (q (w 0x112a14cc5d10dea 0x1bdc26280c1091a 0x153c45482990bc2 0x217c36a8399073e) (w 0x286446986f5113e 0x16cc4c389e713e2 0xcbc18a8c2508d6 0x1bac425859704ea))) (q (q (w 0xf74285855a8183 0x28642dc80c106b2 0x48c36b827513e2 0x2004127884b0b2e) (w 0x21ba060c89f04a6 0x30422f876f12f6 0x17441398a1d0a22 0x1b5c09182f303a2)) (q (w 0x82411f8249036e 0x197c44f885f1002 0xc54612846b0c92 0x22bc2cb8275065e) (w 0x9ac15b40c19096 0x192435780c1058e 0xaea060c84b065e 0x20d411f8237031a)))) (q (q (q (w 0x212c19786490d5e 0x4547048794836f 0x39c3db427592be 0x23c381873102c2) (w 0xa661978159012a 0x3d4381429d847e 0x6dc015808f069b 0xa7414c82370472)) (q (w 0x4544af81d104ea 0xae42582f505ee 0x6de5da8a6f1a81 0x1f4a13ac1350d9d) (w 0xf5c5508d0115fe 0x229c5db84db09de 0xdd42828503162e 0xffc208836d06e6))) (q (q (w 0x234c37286ff1902 0x226c3fe886d0772 0x22b4288888b113a 0x222c6c785ba8533) (w 0xbd6646856e853b 0x20cc0c682cf139d 0x359c40d891f0a82 0x1dc422f82490a96)) (q (w 0xbde45a85750a22 0x1e4c20882550ee1 0xd6644e80451bb6 0x38441bcc0f70d9d) (w 0x119c226439981fa 0xa745508a23022e 0x12041cc87d31b1e 0x45e00484bf1136))))) (q (q (q (q (w 0x2426e843d1541 0x323c6fe8d00853b 0xffc0388159022a 0x1c2c0c5852d06e6) (w 0x45c43e829d0d96 0x1a4c20984171b12 0x226c42e83f30772 0x1bd437284bf0822)) (q (w 0x1db450c88d30dfe 0x2444541178012 0xa7619788490c66 0x192213ac27502b1) (w 0x295c70a4399853a 0x244c52b439d99c2 0x2f921cfcba109d2 0x202c14543df8676))) (q (q (w 0x188c0d880cd0542 0x892145c94d15ca 0xc440ff8849158e 0x904398881b053a) (w 0xa743b689511036 0x90c16c8bac87eb 0x112e0b0866285b3 0x41c42486bf1965)) (q (w 0x58440d829d0c62 0x2eb2226c7b50f26 0x2a644924467853a 0x10dc5b78c031cde) (w 0x119e0aa846688db 0x140a25fc9291249 0x132611f84c5953a 0x1b0c226843708ce)))) (q (q (q (w 0x119e0aa881b053a 0x1cc4289c4370991 0x4d44d183b11162 0x11455c86cf02b2) (w 0x20cc45a80f501f6 0x113423382cd05ba 0x55440d829d113a 0x1144d1444d8f6a)) (q (w 0x76c5f283df05ea 0x197c44e889b1092 0xfd414e82d90732 0xb7445a82cd1066) (w 0xb1440d844d115a 0x9d216cc7b502aa 0x1c40e88daf01f6 0x1cc41148225061a))) (q (q (w 0xe6434c8155053a 0xb64405818d1036 0x22d41668833058a 0x2da112c7b505ba) (w 0xe9c01280f51572 0x91c4588793086e 0x202c112823f0492 0xb7441988b505b2)) (q (w 0x1ed440d82c5059a 0x1e4c28988b0816f 0x2dc1768c33175a 0xe64364815507e6) (w 0x22c2112c29d1036 0xbb4619879308da 0x1b240aa829d113a 0x278213ac81b0732)))))))) (q (q (q (q (q (q (q (w 0x309c3e942d9808a 0x3ec07a86cf0642 0x1e4c123873105eb 0xb7441988b505b2) (w 0x8944368275059a 0x1ed40aa829d113a 0xe7c14142259036 0xb7441988b505ea)) (q (w 0x1ed444e8275059a 0x13ac4d14275844a 0x1e4c4588e6f0c66 0x2dc1768c330e96) (w 0x55414e822504ea 0x2de40d83990d92 0x1d2c3c983211585 0x2dc40d889d05da))) (q (q (w 0x55414e81070d7e 0x89456280b6844b 0x8941628dd884eb 0x19f205bc0b704ea) (w 0x8b451f4225824e 0xbc01488fa84eb 0x4d433e80b68507 0x1b3c065815885b3)) (q (w 0xa6443e42f585b2 0xbd403880f70136 0x18c405b829d0c66 0x350a14cc2d90d9e) (w 0x20cc16687b50972 0x1ed216cc2c51016 0xb3c16e883301e2 0x9741ac88b081e3)))) (q (q (q (w 0x3c445a82d904c6 0x1cc45d683210fa6 0x33dc11e823f03ce 0x22b40aa80b7053a) (w 0xa4011802f0c62 0xb4c15c40238532 0x98e0aa80b881e3 0xb141678e7f1065)) (q (w 0xa7405c874b047e 0xa664248315016e 0xb6614e823f0691 0x141217ac4a30919) (w 0x109c2054399955e 0x1136584884887eb 0x119e05b81d103e2 0x55431883bf1091))) (q (q (w 0x387a29ac2cf08db 0x353c206455b8abe 0x744226456f8476 0x113605b823914f6) (w 0x125c57b84711769 0x107c5f7457d913a 0x212411f8262883f 0x319464b42638046)) (q (w 0x22745da887c8b73 0x1d8c36485348b93 0x164c41985951cce 0x8dc1e881a91536) (w 0xc6c2828467089a 0x8c4248635023a 0x310423887d3092e 0x222c1c18369116a))))) (q (q (q (q (w 0x39f429c873f1786 0x21f405b889d0b92 0x382c1bc43d184c6 0x1a4431783830872) (w 0x227445d83e919ee 0xf44131887d016e 0x12a414c88b484c7 0x98c43e81550a0a)) (q (w 0x250c54f42638c62 0x22b44c38973146a 0xa7444e84db04c6 0x14041e888b110fa) (w 0xbdc08b886c84c7 0xa7428888ad038a 0x98c25483d11162 0x18cc445863110fa))) (q (q (w 0x98c25488b50532 0xa6208bc15510fa 0x339a0e2c8b502aa 0x11c6c783fb0822) (w 0x2aa40908b090996 0xdb421e84451546 0x1ff44b8848b06ea 0x1bc4445889d1136)) (q (w 0x1be43b689370ed6 0x48608b829d130e 0x21b435483c3148d 0x2dc44e84990242) (w 0xf5c1b1835d1092 0x31aa090ca730c5e 0x14145e7836908fa 0x55414e83150a02)))) (q (q (q (w 0x48444e8a4f1092 0x37d2090c631038a 0x1cfc0a841c580de 0x22d46ec87b482a3) (w 0x98e16282cf059a 0x98c14e818d139d 0x25404d8b328533 0x120405b82990476)) (q (w 0xa660908511022e 0x20cc0d48905197d 0x45c24080b70532 0x24aa14cc1210a22) (w 0x20cc65f81ad00a6 0x120405b82c504c6 0x2eb40908511022e 0xa6411f8155053a))) (q (q (w 0x22746208a9e80a7 0xb3c1658b28822f 0x19143a584610b3a 0x45c1b48c3d0c86) (w 0x1ff42808a7309b6 0x22b40aa889d1136 0xa7408387590d7e 0x359c04187928243)) (q (w 0x22743b8875d04aa 0x20e2088053053a 0x2ed44368d0b10f9 0x22ec04188b1084e) (w 0x229c44e81210932 0x41c39588ad00a6 0x48614e88d30dea 0x140c39f811705b1)))))) (q (q (q (q (q (w 0x41c35f81550a0a 0x1f4a14cc121053a 0x227426d8c4118ea 0xa6445888ad053a) (w 0x2122090c1210a06 0x2a9c1df87d31c06 0x2dc06c87b5059a 0x41c35f812102aa)) (q (w 0xd643e940d9853a 0x23c445a829d0642 0x3643c982550e62 0x36614e88ad02aa) (w 0x23c411f811b0ae1 0x2cd42b4856d116a 0x227406c88b114d2 0xabc0298155016e))) (q (q (w 0x366090835f06ba 0x41c35f826308d9 0x1ed206cc0d9053a 0x227424c8aab0ea6) (w 0x1ed208dc155053a 0x293c55588b51a7e 0x14c453829d113a 0x2f417d41218932)) (q (w 0x21244d1811d104a 0x192432f81551136 0x2f63e9829d01b2 0x1cc408d835d022d) (w 0x55414e88b5020e 0x46e281873f047e 0x46c25a81170e61 0x55414e873f047e)))) (q (q (q (w 0x2bcc05e411b8a06 0x1d6408b888b146a 0x41c1ae84ef09d2 0x136c08d88b10242) (w 0x26ea05ec29d0a06 0x20c12a88ad0172 0x41c217872b0f26 0x55414e88b10242)) (q (w 0x27bc43e4083817a 0x20c2138bb510da 0x227424c80bd1176 0x20e02988a7053a) (w 0xdac56e844f0af9 0x299c2d183fd10fa 0x6ec12683df03a2 0xc5405c83bf05b2))) (q (q (w 0x21b43c980231092 0x10c42138a69086e 0x55444e889b0822 0x1afc0418053114e) (w 0x1b94324865f020e 0x141414e80d911a6 0x165c52e40bd8106 0xb1431888ad1aa2)) (q (w 0x55405c8bad1092 0x22c4083872b0106 0x14e14e8053017a 0x21241df83d307bd) (w 0x93c12987930046 0x226c029823f04aa 0x41c35f8155016e 0x2f445886490cbe))))) (q (q (q (q (w 0x25d2011c29d01b2 0x14e6d88e7f04fe 0x2422041cab102b1 0x4fc35d40b79466) (w 0x17bc47440bd8282 0x18a401140d98f6e 0x25243d780d9022f 0x1eb452684990786)) (q (w 0x3663d283a30952 0x3e417984850f35 0x26ac342821d0c5a 0x7f40bb86cb072a) (w 0x160c14b85f90376 0x23a44e9845f0b7a 0x1e8c3cc854d0b2e 0x1cac1eb84990f56))) (q (q (w 0x1db450c88e5020e 0x12a43db83a30f62 0x29343d283c5076a 0x26d43d940f98f5a) (w 0x129c25483e501f2 0x1eb43d286a9149a 0xbca07cc7af094a 0x1e845b7809b1d4a)) (q (w 0x1aa420580710c5a 0x1a6425287ad0f4a 0x3e607c83a30c92 0x1db4472874f15d5) (w 0x1eb43d286a90746 0x46e25487b7094a 0x160414a81ff0aa5 0x1d6450c86110c82)))) (q (q (q (w 0x41c3b684650e92 0x17bc4ad8a131396 0x1e8c3cc89b50b2a 0x1ebc28587b707ae) (w 0x8fc10e8b948243 0x80c0c683950b32 0x14cc575857f03a2 0x239450c835b132e)) (q (w 0x17cc2f883b50e56 0x23a408d81070eda 0x142c09087b30a9a 0x1eac3d780f90046) (w 0x1edc25384990902 0xe8c52683d70952 0x12943d687a50d52 0xf8c5da40f98f62))) (q (q (w 0x129435480f91292 0x46e3d68a4d0f4a 0x1ecc3ff85090ded 0x12a43b68a190236) (w 0xed41c287b10746 0x129435480f91292 0x27d207cc7ad0f4a 0x3643d9411b8a7a)) (q (w 0x3e41e189490236 0x293425487a50d52 0x1ea206cc4a50f5a 0x46e00480f98c5e) (w 0x1edc01185ef11d2 0x12a43d784990c52 0x14f42d38bc68243 0x12a409087b314d2))))))) (q (q (q (q (q (q (w 0x48625287ad149a 0x184209fc7ad1769 0x2401185ef0416 0x4fc52b87a913f2) (w 0x129c24c89570a96 0x12a43db87ad149a 0xc844ef41418242 0x110433c890e82ab)) (q (w 0x17bc1038c350c9e 0x284c26e8e948417 0x1e8c3cc82950416 0x6f43b5873b0f56) (w 0x1b2c147420b8aae 0x190426e85a1186a 0x1e8c3cc820b0c86 0x41c3ac85ef0f56))) (q (q (w 0x155c0de876b0e76 0x41c3a4861101f2 0x126401185ef12b6 0x15d43d68a4d07ae) (w 0x12a43db81210a5a 0x46c31481410f66 0x18cc00487a881f3 0x14fa08dc32f0f42)) (q (w 0x1d24308854b16fa 0x8c28885ef020e 0x12a43db84990c5a 0x46c06c80f907e6) (w 0x1ecc2ca8bd48243 0x184461286410a96 0x18ac01141418f5a 0x12640a085ef0417)))) (q (q (q (w 0x1d2425487b7094a 0x1ec408d81070eb2 0x4843d0831501f2 0xdac49b8c968283) (w 0x16cc20d88ed0eda 0x172c3648b4a84c7 0x47426585950e02 0x9fe18a84e11336)) (q (w 0x8c147c31b13bd 0x136c6208a970f2e 0x129c3d68a69027e 0x46c25487b7094a) (w 0x4fe0a081210f42 0x1db41318a190e69 0x266c3cb8c370ee6 0xee409f87b30b2e))) (q (q (w 0x4843d081410f52 0x1ec425484a70f5a 0x48608d80d901f2 0x369209fc5ef1849) (w 0x105c39582970bf2 0x117c08388d911d2 0x1eac3d187990b2e 0x1eb452683d70932)) (q (w 0x153407c80d90f62 0x4843d784a90f6e 0x190a0a0c11b0f66 0x9bc2a9831508ca) (w 0x1cec30883190bba 0x1dac4e587490eb2 0x8c28585ef020e 0x1ebc1eb87a30f32))))) (q (q (q (q (w 0x2ed2131c32f0f6e 0x98c1f9862b00ea 0x36409081410f42 0x1eb452680f90f62) (w 0x32a2131c4990952 0x1db42ca850b0772 0x46c4da80230f52 0x1ec43d7862d0c66)) (q (w 0x29a409080d9094e 0x98c3d684a50282 0x8a06cc4a901f2 0x5062f780f98c5a) (w 0x91c3b942638f6e 0x2c3c3168af6852f 0x1e5c62084eb09da 0x18fc32185950642))) (q (q (w 0x140406c87ad09b6 0x98c06c81070eb2 0x136c5da42638236 0x1e843d683150c86) (w 0x1e84197829995a2 0x1144461426384c6 0xa7651584fd1a0e 0x26d45738629090d)) (q (w 0xa743158075084e 0x1edc13185ef0046 0x1e6a16cc7ad01b2 0xb641af84591492) (w 0x18ac03a8427070e 0x98c2f78023053a 0x98e3db80d90f5a 0x2ee214ec0d90a01)))) (q (q (q (w 0x1eb414e838f0402 0x2492100c26301b2 0x32ea100c20101b2 0x27e2131c427070a) (w 0x39f457b42d988ae 0x13f424b847105b2 0xbde06c850485b3 0xd6600484e102a9)) (q (w 0x136c27681550f2d 0x1eb453487b7176a 0x556004802305ee 0x1eb40aa8bc30539) (w 0x35fa0aac0d90402 0xa9415f8bbb131a 0x253457d8cc715da 0x18cc14c429d8abe))) (q (q (w 0x1e6c14e87b70bde 0x98c21684d515a6 0x113c288843114ae 0xbdc53481550f52) (w 0x8c3d680d90402 0x5543d4862f0236 0x18ac2dc87a882ab 0x46c31487a50f62)) (q (w 0x554228849706d6 0x98c17b841114d2 0x46e06c87ad0402 0x55619880ff0f3d) (w 0xf2100cb850ee1 0x1ec4100823f135a 0x46c3d980d90c62 0x1adc3d7420182aa)))))) (q (q (q (q (q (w 0x152c67842638f3e 0x98c34a818d17ee 0x24407f87a50836 0x9240aa815900e2) (w 0x46c3d982010f3a 0x25b409a8a6d0ee6 0x98e6e88a568403 0x1e943d883b91765)) (q (w 0x46c3d98a3d0c52 0x313c3cb87a90f42 0x327c31487b08533 0x8c14c879d0626) (w 0x49c3cb8313142e 0x45409b805b00b2 0x8043d0879f02b2 0xf3a02dc0ff0016))) (q (q (w 0x24dc2a582290712 0x1ebc3b68bf712a2 0x106c07f879f0d6e 0x1dcc3d2879d1462) (w 0x1c403f8091011e 0x55408d87b300b6 0x9543b9405b807a 0xc5456583be82ab)) (q (w 0xa6628586928403 0x66a14ec26300e9 0x370c17c419b87d2 0x9cc357865f1956) (w 0x49c092816e85ef 0x32ac10e82f886b7 0x128c446437984e6 0x123424784430f52)))) (q (q (q (w 0xe1e21384be8707 0xca1c4c6d90a81 0x126425483c58b22 0xf4e09b867c87a3) (w 0x26604c8eaf0a2d 0x24aa1efc09b1435 0x26438143e38262 0xed437b88b28133)) (q (w 0x2864625840d084e 0x142c473876d06d6 0x24c1f983a31152 0x10342e28d1c87d3) (w 0x109c45944458a7e 0xfcc1d184110ee2 0xf8c04c8e0f047e 0x11363198631115e))) (q (q (w 0x1bfc2448dfd098d 0x102c1da88d30dea 0xe1443f8443089a 0x6341f4844506d6) (w 0x2640498e0f047a 0x223401188af0a22 0xf8c319862d0c62 0x2661f983a307be)) (q (w 0xf7e45786e31119 0x15fc55086371395 0xee4004876d1432 0x1a745ff85b887c7) (w 0x784346868b06ee 0x1dac38983b9132e 0x136c2088bc686ef 0x1240238d0107be))))) (q (q (q (q (w 0x110c220887f06ee 0x166c2ce83e30892 0xa642bf88b30b2a 0x1db44cb86ff1432) (w 0x223400483b911a6 0x18c445786330a16 0x217c454862d0046 0x21bc10d82f1113e)) (q (w 0xe541bd42998132 0x402383df07fe 0xee42ba889f10be 0x36843ca4001911a) (w 0x16e41ff841900e2 0x1a34345869d06e2 0x166c459800103c2 0x86c44f885f0d26))) (q (q (w 0x15fc10188d30dca 0x1db450c8d750772 0xc8c6b64377911a 0xc343218d8d064a) (w 0xe5620883de86f7 0x16544ba85cb14ce 0x228461286411166 0xf8e2ba81070eb2)) (q (w 0x1dc34e837107fd 0x40f0868d0d16 0x1e541f1863d025e 0x217c6c684df186e) (w 0x1b9410d88a1113e 0x22341dc887f11a6 0x14b40e58d6d03f6 0x172c03883948003)))) (q (q (q (w 0x22cc2ca89751892 0x35b400086e913b6 0x15d408387591142 0x58439740018396) (w 0xb6411f84ab0242 0xffc208836b0b96 0xad2090c8a107be 0x8f4621818d0596)) (q (w 0x1e54090807100ee 0x165c2ce88b31d46 0x22341dc85750b2a 0x1de0208835051a) (w 0x36340a9804f18b1 0x1c0c03b89db09b6 0x413e8281053e 0x174c2ec837b0616))) (q (q (w 0x14440e5838b06ee 0x26443782f10aea 0x1b2446986e50ba2 0x41c3ac86490d5e) (w 0x110c43f84410892 0x614c852d111a 0x20d203bc0951d35 0x23c381833101ea)) (q (w 0x106c1cb4121812a 0x22341ef812f0822 0x74443788af0c66 0x26c0908071045e) (w 0x54e04487950c62 0x22cc45f8ce71b19 0xf7c55084110836 0x8c319888d0002))))))))) (q (q (q (q (q (q (q (q (w 0x1c40a982990c5a 0x1dc09088af1142 0x1e54318809b10de 0x33b462f40018112) (w 0x4b419180dd0296 0x12e413d4077830a 0x24f43ac8b8281bb 0x35fa090c1070d66)) (q (w 0x2362096c2150792 0x155c20b85c10682 0x18320a9c1070e56 0xd1416b82db172e) (w 0x3920e5c6d50dae 0xfb40a7806f0022 0x17bc4e5406f818e 0x276a0f0c443029f))) (q (q (w 0xfea0fdc4df0b3e 0xb1c6044215971a 0x35da13dc1bb04e6 0x17ac01142d984b2) (w 0xdde2e8860486e3 0x8a1bdc5d10a21 0x178c011438b8bd2 0xe5e2e8845c872b)) (q (w 0x8a1e4c5d10c69 0x174453543df8bfe 0xfa62aa802287c7 0x2f0a20bc8cb0045) (w 0x17445e744418ba2 0x11262e88b92888b 0x2f4a226cbf90045 0x174425d444f8ba2)))) (q (q (q (w 0x115e2e88d4a88a3 0x362a22cc5d119b9 0x17446c0445d8ba2 0x11962e88bbe88bf) (w 0x10a233c5d1124d 0x174401340438ba2 0x7362e881cc804f 0x8a236c6030045)) (q (w 0x1744525407580ea 0x11f62e888d488e3 0x8a243c5d11549 0x17442c3448f8bbe) (w 0x12ee2e88c1c892f 0x8a180c3010045 0x174465644bf8c02 0x13562e88c608997))) (q (q (w 0x2202284c5d11031 0x29dc01145118ba2 0xa2e2e8828a8a2f 0x8a29ac5d10b1d) (w 0x98c011405380a6 0xa7614e802284c7 0x8a0cdc5d10335 0x22dc5bb4023825a)) (q (w 0x14e66868e50825b 0x26922aac903108d 0x20f4444888703b6 0x15f612a8bac8adb) (w 0x246a2c1c00919b1 0x2441345878a96 0x164e00488868b1f 0x166600484e10b75))))) (q (q (q (q (w 0x1f8c4c0897f022a 0x3f475d86310e0a 0x4222cec131026a 0xd2c05285050932) (w 0x334c1fd81610822 0x1e6c75d87e300e2 0xb3464280fd01de 0x3f419880ef0f36)) (q (w 0x1b9408386670d7e 0x1f8c1dc833111a6 0x1faa052c0fd1d76 0x29607e80a50c66) (w 0x3f405286310e09 0x4261678c04814b 0x1d2a052c0f70149 0x3fc3ee45bb859a))) (q (q (w 0x29607e80a501ee 0x296052859d0cf9 0x138418d8a0305f9 0x95c009459d823a) (w 0x19743fb425784b6 0x23c0f98c4e84b7 0xa745d845c98016 0x1004058827319e6)) (q (w 0x45450d823f007e 0x164593898313c2 0x2246168e0900a2 0x32bc16687cb0da6) (w 0x29427a805b02ba 0xa7607e80ef01ee 0xf40b08bf1002d 0x3dc07e829d044a)))) (q (q (q (w 0x100602c867c853b 0x1efa2e8c6851759 0x49c2e9c8271326 0x4bc41145d9826e) (w 0x14d60d485348bbf 0x178e3b6850b1c19 0x17a61d1886710d2 0x28640978dbf0b01)) (q (w 0x334400d45eb8eda 0x35d438f86f116f2 0x74441e88431992 0x2b9a2f8c32f0b12) (w 0x1bc451485f78932 0x221428585810e3e 0x16542f5800910e2 0x17ac2f889d716a6))) (q (q (w 0x83c2c481d10b2a 0xc542ea86408be3 0x28642c08cc90d8e 0x3344083876d0eb2) (w 0x16426c8363072e 0x7e42d789d70022 0x7442ca85f10c66 0x17a42c5820f0b12)) (q (w 0x16062ca81d10b12 0x154c02d82dd0c25 0x137418f831d16e6 0x17bc5098641060a) (w 0x16542948ac9115e 0x221c45187f510b2 0x41c3ac876b118e 0x16042d686330b26)))))) (q (q (q (q (q (w 0x275c1f583d706ba 0x2b3a2eac589041e 0x221c2ea88790bee 0x83c31989d70b26) (w 0x228c2ca81d10bd2 0x221a2eac5890b02 0xd8c1cb45f196f2 0x16242d789d709b2)) (q (w 0x17c402c8011041e 0x1bd410781f90036 0x1624422832f11a6 0x9cc07f882e8be3) (w 0x17542f888450d8e 0x16540e885e91146 0x16062c485810b16 0x14d20fac40103e9))) (q (q (w 0x8b42ad41018202 0x9d42a0422d998e 0x20e4097883c84eb 0x162410781f4825f) (w 0x100625584fc83eb 0xddc20082eb1b29 0x2ccc2b1886118b2 0xdec59688030a82)) (q (w 0x154008800b0b02 0x16bc0f783070606 0x16b44eb83eb06c6 0xfae107858903ea) (w 0xafc599440181da 0xddc15680ff06f6 0xb7c5be828a8a6b 0x14d2145c733182e)))) (q (q (q (w 0xc1c181840101c6 0x2184145801106c6 0x16b44eb83eb0e66 0x2c0fa81ef041e) (w 0x38e2c4837b0b02 0xa2e1798009101d 0x1540fa8c5901c5 0xbac06282ac81c7)) (q (w 0xddc0738303060e 0x5bc080822d06c6 0x158c43085c319de 0x16041bd81f704ea) (w 0x38c0fc89d70b5a 0x20f2071c20f0b12 0x7e2080c32f0012 0x38c07c820f142a))) (q (q (w 0x177c41740e38b12 0x123c28a84be83eb 0x102c04d81f683f3 0x275c21083e517ce) (w 0x38e071820f0b12 0x7de42288e71085 0x162410780e30b59 0x83e2a68d4c81c7)) (q (w 0x6340d4856d13b9 0x16fc27985bc84eb 0x210c52a881e8607 0xb3460f4307908a) (w 0x256a1f5c7b31062 0x163a200c8350d0a 0x12ac342440b8c66 0x20d41de849912b6))))) (q (q (q (q (w 0x161c29f448f8952 0x208c4f7882d163e 0x293c24c83c107c2 0xdb441143c19056) (w 0x77c00c89550386 0x1c1c17e87dd05e6 0x136408a85d90266 0x10ec1b587db1052)) (q (w 0x1efc40f831b105e 0x70c1f283c08387 0x18bc1bd86331792 0x293c25783d709d2) (w 0x41c3ac872b1056 0x122c324865f0dfe 0x234c37a8591104e 0xef424c897106d6))) (q (q (w 0x20c20e1c48f0066 0x136c2718baf1b6a 0xc8416b86bb0c82 0x20843ed86850962) (w 0x6f43ac87bf1056 0x365c08387490c22 0x20d44ad848f0066 0x6f624c83bd0386)) (q (w 0x234c37a84ab0789 0xe5a0e1c499077a 0x4ac26c814d0192 0xf841f681c3104e) (w 0x2aac2588c4119ce 0x6f441584ab096e 0xda41f682a68193 0x33040538216829b)))) (q (q (q (w 0x5341b184a508f6 0x13ac53f850302b2 0x315c01941c38256 0xef424c84a505fb) (w 0x20ac06481c3104e 0x3f417e431b837a 0x3240e188271856 0x12640de83bd1056)) (q (w 0x29fc281831b029a 0xbf606481bd1056 0xbf445d8ddb0801 0xef424c882b0192) (w 0x3ac61540c9837a 0xef411f8b18837b 0xbf63df8321058a 0x1fc057805114d9))) (q (q (w 0x1df40ae879f1a92 0x43c17e87bf02be 0x43e3df815d0f3e 0x4545ab86591bc9) (w 0x84019883102b2 0xef458b80ef086e 0x209c72884db0642 0x20ac29c89e11046)) (q (w 0x1e7c0af877d0076 0x337a010c7bf02ba 0x1df429c80210222 0x5743cf882b02be) (w 0x1fc6a440218f7e 0x1df40ae879f0077 0x33ca088c7bf02be 0x2c217ec8bb1822))))))) (q (q (q (q (q (q (w 0x8408882fd07e2 0x1e7c3be8e51021e 0x20ac3df815d02be 0x840de81588043) (w 0x1dc46f2403b8076 0x20c4064841104aa 0x20ac59e85010a06 0xec3be8021077a)) (q (w 0x2444318881e821f 0x1d6c41781070d7e 0xb14112880500f2 0x104441181131a92) (w 0x108c1d6882704aa 0x13ac41884b71246 0xef44158b3d1882 0x43c01d877d0042))) (q (q (w 0x277c6ec88348223 0x1d6c18a882f022e 0x10441448827103e 0x20c426d814909d6) (w 0x91c59e85010a0a 0x36c06f83bd1056 0x201401d877d00f2 0x444085810d044a)) (q (w 0x84093815900aa 0x310201dc8231a92 0x20ac354810f1246 0xec010811101c2) (w 0x36e4158ce68077 0x27640e88d0505e5 0x308c08b81f5196e 0x238c39586e50ab2)))) (q (q (q (w 0x54c08388d311b2 0x1f6c34281c3104e 0x126401d83bd1042 0x10a441184110192) (w 0x11441a84371062 0x36a070c0211056 0x38601080e114fe 0x2ac1088c59064d)) (q (w 0x2f24281847b015a 0x2ae010882b01c2 0x2444056c0f9103d 0x19143bc883081c3) (w 0x38411f833f16d2 0x20843ed88290d0a 0x1d6441a803b077a 0xebc25a81070d7e))) (q (q (w 0x136c62088bb0726 0x841de882b0156 0x5843be40ab8192 0xec3cf80ab0217) (w 0x43622286da8157 0x20ac085ce2f0215 0x2ac01d879f0042 0x20ac064810a8157)) (q (w 0x42e01d879f0042 0x1a1408386bf01c1 0x8fc0b0877d008a 0x1e7c01083bd1056) (w 0x2da2087c10b0076 0x20c42ab81cb09be 0x17e4070833f1682 0x238c35f872b0eb2))))) (q (q (q (q (w 0x20d434288d9020e 0x1df461b80451a32 0x20843ed882902c2 0x1e7c01083bd1056) (w 0x42c055828d0076 0x42c105810f104e 0x316409480a68043 0x20ac7178cf308f6)) (q (w 0x41c3a485428077 0x2ce434940a7877a 0x82c41340ab8b72 0x29c08b882f0156) (w 0xef441589f11432 0x207c41188310192 0xea421b84290076 0x1147188d190822))) (q (q (w 0xee4158e2f186e 0x29e41683bd13dd 0x29c1a18bd11061 0x33041ea8b6f1046) (w 0x45c41780331a32 0x136c6c284eb104e 0x38bc064803b0a06 0x38c461b804516aa)) (q (w 0x38bc06480ad1056 0x315c07c403b9056 0x2f2a053c3f30746 0x41c35f80210d0a) (w 0x2ae40f83f30746 0x29e68c8033014e 0x209c055c6330155 0xc543a540a7814e)))) (q (q (q (w 0xe8c40f8021015b 0x32407c40e187e6 0x28ac2be88308217 0xe8c3be80210216) (w 0xdf456a410b87e6 0x42c62084ef0846 0x29c055868501c2 0x45a053c03b1056)) (q (w 0x32410540ab8192 0x306c674803281c3 0x140c67388311af6 0x27641ff84110836) (w 0x20bc1dc88d30dca 0x20ac41380ab077a 0x29c411803b0efa 0xbc4fd40e181c2))) (q (q (w 0x163462c80ab1856 0x1c403c880502b2 0x208c01d877d01c2 0x2b8440f40a7814e) (w 0x1f6c414807118b2 0xe4c26d88351042 0x31042768a691062 0x2ae282882b0a02)) (q (w 0x34641ba8ceb0915 0x1bd43ed88290066 0x234c37283fd07f6 0x112403a40e1877a) (w 0x209c1c9841101c2 0x3104211882309d6 0x2ac282882b0a02 0x2b5c20b882c8157)))))) (q (q (q (q (q (w 0x1f72070c82313b2 0x2014075822501ce 0x2fc1dd410b80f2 0xdd42218b5713ee) (w 0xfec1fe8ad701c2 0x1cec07780330216 0x234c3b580ab0dca 0xeac41388311046)) (q (w 0xe8453483930846 0x310427584ed0822 0x20a4280850509b6 0xef441588210fb6) (w 0x2ae41a803b0efa 0x1b94070c11713b1 0x42c105882711a6 0x36c52d84111046))) (q (q (w 0x29c55584b709de 0xef441580ab0192 0x1232053c03b0efa 0x384039848b16ca) (w 0x20a446986e50dea 0x30ac00c83bd0fb6 0xfb421582a70066 0x12bc45d8c1907ae)) (q (w 0x126425c84a9149e 0x376c208803b0efa 0x20ac1058827014e 0x1ba422987588033) (w 0x136c2088117105e 0x13b4215820b104e 0x187c2f684551062 0x376c2808c410756)))) (q (q (q (w 0x6605380191056 0x376c00c80c90219 0x246a00cc82b014e 0xbe201dc54b0abe) (w 0xac42ee40738056 0x2ae03886b6814f 0x240206dc4431871 0x42e13980e18662)) (q (w 0x6ca086c2431d09 0x2232087c17f03ce 0xde2088c7d5023a 0x5743e54113867e) (w 0x57c50441498f5a 0x57c3ea41bd92a6 0x11ac4e541f58f2a 0x31bc15a4211887e))) (q (q (w 0x287417f833d03a2 0x261c35c876b1276 0x7c41bd428d84e6 0x3c0d58acc85fb) (w 0x23ec1bd400f801a 0xc6e0b98b3285ff 0x30521a1c5251511 0xb74331437d812a)) (q (w 0xeb616686628753 0x253457d82a51afd 0xc6a152c25d04b2 0x7c447d837d145a) (w 0x1c141dc87e283e3 0x4c44c0831b96ba 0xd1a1ddc579022a 0x30c41c143bd859e))))) (q (q (q (q (w 0x32121e0c9c506d6 0x2be404d80690ca6 0x18cc1c143c586f6 0x1a1415c86ad0dea) (w 0x20d404c88c101ce 0x25c204cc3f30746 0xf560d18a910932 0xf521ebc67111a5)) (q (w 0xdac1f983a301ce 0x4d433e43d58a76 0xf541f2cebb07c3 0xdec57c836b0132) (w 0x271a04cc3c5031a 0x26c04c8bf50c66 0x1a469a40998c62 0x1a604d81a91332))) (q (q (w 0xfcc1d186330781 0x44318860b01ce 0x1a603480330132 0xf945b882fd15f1) (w 0x18c41bd406980d2 0x26604a80691666 0xeec185828102d9 0x25431985830c62)) (q (w 0x6a40198233011e 0xae462b8ca68467 0xec24c816d01ce 0x24ec4db8b470c46) (w 0xcc0c6876b0eda 0xa8c15486330b06 0x138407387c28077 0xa8e3b588c713be)))) (q (q (q (w 0x237217ec15f0779 0x231c2f782a301ce 0xa8e2c180330ed6 0x334c3ee82fd0da5) (w 0x432482a30d92 0x34431985830076 0xd0c5b58233061a 0x2640d181a90462)) (q (w 0x1a404a808f0112 0x1a14073817c8077 0x56409a817c8133 0x2c6434280e701d6) (w 0xc34606823f0463 0x316419642339262 0xdec2a042338466 0x68e60581a31a6e))) (q (q (w 0x68c6c18a891701 0xeec0ac41a380d2 0x8ec4d681ab0547 0x68c4988231047e) (w 0x68e318803300d2 0x24ec30982b91069 0x2bd42a5876b118e 0xab42f6837706be)) (q (w 0x39c14080c505d6 0xdec498809902da 0xf840d5818d0c62 0x18cc61083828133) (w 0x316019876b0de2 0xcc06280eb0545 0x7bc318837b1262 0x1f2a04cc099047a)))))))) (q (q (q (q (q (q (w 0x344c5c0832118b2 0x18c41bd81a30132 0x26601d80690466 0x1a459980310a91) (w 0x270c5ac40c586f6 0xf8415141a38fb2 0x24c401980c50356 0x31601d863100d2)) (q (w 0x3140d482ff197d 0xa2a01dc0690076 0xee01d80698c66 0x31609981370fc1) (w 0x30e2099c4e117b9 0x110c50b8b570c76 0x2b4451a423184e6 0xa2e62b88828467))) (q (q (w 0x126c24f82c90735 0x1fb428d88e91b32 0x25cc463854d10aa 0xb443b689b7130e) (w 0x165c2f142a38ed6 0xb26708895c855b 0x220a168cc2d12b9 0xcbc42086330012)) (q (w 0xf8c24c828a85d7 0x373428581e11142 0x1f9c441852706ce 0x3e40c18189030e) (w 0x117c5ed857685fb 0xdac58284990152 0x60c29385250a7e 0xbf42218189030e)))) (q (q (q (w 0xbac3b589870de2 0x6240c387e71106 0x225217ec0f90306 0xbf607f82fd0c62) (w 0x254a145c2eb0515 0x5240b080f50592 0x61c0c183610312 0xb263d6836706ca)) (q (w 0x6240c3828b0fcd 0xa2e05484990306 0xdc403180fb02e1 0x140c22d80e500de) (w 0x14ac292818901ea 0x1672031c367030e 0x1b04358894112e6 0x1f2c0a48aa70d7e))) (q (q (w 0x8cc44c406f85d6 0x18c26d84fb0cd2 0xc9c08b889500de 0x2a44d982c50516) (w 0x220c175852b18f6 0x61c17e8841062a 0x2a0c2dc40638312 0x109c20888650686)) (q (w 0x1f9c29485270b8e 0x1be0c18189030e 0x72c281855701a5 0x41c4db89730d7e) (w 0x11ac26f85fb130e 0x8cc61289f109b6 0x45c44a806f1132 0xbac42a87ed0a36))))) (q (q (q (q (w 0x1902037c3151106 0x1afc26e826f1ac6 0x277c61c88c712e6 0x1fb43b58987020e) (w 0x34e22182eb10aa 0x99458c82251aad 0x171c6ac8437047e 0x1f2c07a80d31132)) (q (w 0x14a4293845f1296 0x1bc221831505d6 0xbf442080631142 0x60c0c481870fce) (w 0x10dc4a940639106 0x62411f82470b9e 0x14a429381870306 0x18e07f806281a7))) (q (q (w 0x34e12480d31131 0x3562145c0f91081 0x26cc4ff42fd847e 0x61c0c18189058a) (w 0x23cc25c80a885ff 0x2284037828a8153 0x36da037c0630152 0x20ac32486af05fe)) (q (w 0x15da145c2eb00c6 0x117c44a895b18d2 0xbfc14588410c62 0x18c05488a1130e) (w 0x1f9c037844305d6 0x220c0c18189030e 0xa2e145884080df 0x254c536802912b9)))) (q (q (q (w 0x1d5c0b0812918b2 0x23c407b80ef0f5a 0xa2c05282f301a6 0x60c1b3836506c2) (w 0x20ac17581870312 0x1bc03180a91142 0x3f41ad82388517 0x34c17980891c12)) (q (w 0x210418a8b19047e 0x18c17f82eb01f2 0x2262145c28b00de 0x5845d682fd04aa) (w 0xa2c3c580ef0f5a 0x1bc03182ff05d6 0x1b2417f8aa68517 0x1f2c17580630c92))) (q (q (w 0x3bc0a440638516 0x18e037828b00c6 0x1be17580ad1081 0x4fc44c82fd0171) (w 0x210418a862f112a 0x82c76388a105d6 0x2b6031863300c6 0x18cc15782ff00dd)) (q (w 0x18cc031406f80c6 0xdcc68a88648293 0x329410789ab112a 0x22640c6825512a6) (w 0xb1438982fd1c02 0x37343a5876b0e62 0xbac2938525123e 0xc54037882b00c6)))))) (w 0x61c05687e71082 0x1be0a481830312 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1116995523670302840),(4,745535),(7,72846304054463144421294215),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,12215099446),(13,14362820694),(16,12214255649),(17,616566985868173859837609050226),(18,126455515504777),(19,103371644007129452095668311),(21,9150639005135377096731),(22,8523413693231168536719),(25,14362787926),(26,1630431714076123171),(27,1035947225669755014),(28,8671005660219421343883),(29,8523359635189950996526),(30,14429536280),(33,6863017558368448749683),(34,136904499765393),(41,72846304054465343981478002),(45,14429650968),(48,136901748514995),(49,1876186),(50,85771571142672),(52,12550783022),(54,14362001441),(55,125905826373664),(57,6369290704535133238451958136061979),(58,995415378846400626),(59,6899897521421455327370),(64,1080966727188471920),(65,56826155056903920744022155),(67,1040428282691068039),(70,113813010899089),(76,614088082847680097930114859123),(82,14429937839),(83,111829918476946136319320103),(84,16711983286),(85,644071375254192175),(89,3506223),(91,91282754466637057448337422),(92,3959816224),(94,14020070494798304485403),(96,9150639005135377670199),(98,986390583378493498),(99,66498742345067553988214924),(100,119309226369078),(104,68915745429563624255717533),(105,15368331311),(106,102816082608267),(107,2028404386284037923462673126735878),(108,119311441264664),(109,4280162589091381624882),(110,1121521666238914705),(112,3758546994),(113,1941675),(120,11437526295343385591833),(124,1532018),(128,14631256127),(131,3383358),(132,36574249208844740001529885),(133,63225878478903),(134,3991996744684384869592982791661288652735299618),(135,8486344547104082747565),(136,9150566931048664883227),(137,6369444173129775730842979851952161),(139,1925234),(141,132505580797976),(143,122407096840672632358789126),(144,34760011924691806308491290),(145,2434171436923296868801944423374882),(150,91280319496422626523660302),(151,539804123670811196266258055210),(153,12765664862997775097882),(159,4464630041924447223868),(160,12550348917),(161,132498466873425),(162,837770147750166586),(163,916150590515426508145647042576),(164,1876155),(166,564567156656573059495279935640),(167,544998783407767614),(168,1085492869354356893),(169,36574175403863393710882849),(170,684626315781218328),(171,102816619552939),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(186,155186539809360768382819225098628385595426),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(197,194621209362531),(199,71946493676244855658828510660783128590),(200,4243165518152533065754),(201,2089335797133173826439968242941962),(205,75264487703576477149823091),(206,10846928735012546469894),(207,3367551376800435435113348226649338853659590690),(209,75264524642109967228846195),(210,1040455771018895529),(214,127005942538378),(215,819750800968704134),(216,1035923583082487942),(217,8486322025807343861928),(218,1035927981531652230),(219,1085492869220458700),(222,6641602578040793202721),(225,8412701705239176388760),(226,64382827012832375533076618),(229,284383376665043029740690932085664414701097006211170338),(230,8523413677836462268531),(231,128103306305670),(240,4464630033677036478526),(241,10994736874783114616842),(242,6126025544605040431963892701560870),(245,1058442131310518414),(248,4766938249840723615202039720656942),(250,1116978479159509025),(251,579425458482892557694504747046),(252,75264524655616365983866994),(253,522479685289484350),(256,114859759901112006355673120),(260,19940712114008344720112716849116217378),(261,1794162),(262,103915594293390),(264,4243192540849809039422),(266,454633859402235799525011484646539853447182),(267,66498447057536491931697290),(268,1121528813870096557),(272,34088149114895),(274,11745337483),(278,75264524655623515695079595),(280,34759975013189260312764442),(281,508965587939475516),(290,13577348635934796931113),(293,7018293144695921571928420030791706),(299,8412526042863006523531),(301,3394610782212584783901),(304,136903694909585),(305,8412710713540157775986),(314,6125881982252345275668867631603802),(316,11289668611578937106450),(317,52174531574135881641439197620817240110),(319,72845454887184322930147357),(321,129205167054983),(322,1657386792259289135),(323,3984911084076289835034),(324,56826413423925238221193362),(326,433321934859509808119773667354),(327,4464630030376555208733),(328,702645112874147868),(331,684626311486234648),(332,9150620991290315456632),(334,118209244487713),(337,567013112278901096925530406967),(338,75264524642111066874454191),(339,8117522241875204046988),(342,4243260102541874544682),(345,85772108693537),(356,1031424930183430177),(360,66196510962232485110489222),(364,1085496714558021798),(371,1121523315305160857),(373,1876031),(374,1441182670238515217),(375,1116993322700849286),(377,11677450286),(378,1540297598853234713),(379,1072109273214080734491128037431),(380,1414163272303001642),(381,1414163272303001626),(383,15369420857),(384,1121528813869965426),(385,61146921975065661993044060364001869858),(386,1053928081825964123),(387,7261682063565781206096727329161263),(395,1414162722278776874),(396,1711431637256331309),(397,57493857411620293063866376159171895322),(404,12685099164),(405,4746653366473757432139193024839814),(410,96722699293977305908994104),(411,1072111691360831840131811246127),(412,11142297321521979711530),(422,1116993322163945592),(428,66528171745309),(440,1099002567986659442),(444,6369444173129812637842476311650351),(445,15705333875),(446,127005338452103),(448,132505044328583),(449,103372308143979643743690822),(451,16174932144),(452,8560329705972183736494),(453,15235178610),(455,69521647338553068435914952),(458,16443531378),(459,963886882650996851),(460,1026942225035681934),(462,132506453762201),(463,136905372762331),(465,639039),(466,75264635318065312367788238),(467,1121528813870252208),(468,544961395582771217),(470,247723820176318481),(472,62126433886240),(473,100615716044824),(478,11806461176817912307744),(479,175925820325920),(483,846820508149536170097108516951),(484,128657491705971),(485,1035945575932190859),(487,12322933991431280402446),(488,12618694462033774927963),(489,14698274955),(491,47834259308606),(494,1630361895557636173),(495,136905641074802),(500,1121528813870293106),(501,72542264476330953554772027),(506,132505044336782),(508,1504246261309063238),(509,1504246261309063182),(510,1504246261309030414),(511,1504245711217672206),(513,109412029908202684592807978),(514,6125881982250684735367682497757198),(517,102816551526454),(527,129206509478086),(530,75264524660125465249964237),(538,1085494517279613073),(544,75264524642111067210317939),(546,136903225057395),(548,981902930294153331),(549,30789479899153),(550,132505044328562),(551,134704403030131),(552,1121523865396904051),(554,1121528813669032093),(555,134705007009907),(556,648584874647511056),(558,1080930438875078768),(559,9150395803062139527283),(562,569508639911113083534869594227),(563,8523233532751855820915),(564,164715443125922526427241380262635662278690),(566,8338887703498350567538),(568,75264487744115471537471603),(570,7859263338288086687922),(571,9187559539076595622088),(572,1121528813870055600),(574,1117005965138223182),(577,74962293200719307437859016),(578,8634008573885799587975),(579,6863013051470286495859),(580,1540279456911474758),(581,188022394642514),(582,188022394642502),(585,4868323061667661309640852731199628),(586,1080966725309087856),(587,1121523862913581171),(601,1121521666105114777),(605,7505070978810781986970028349177906),(607,9187496482082192269426),(608,16711606425),(609,22951944259),(610,16174940336),(611,1558296054712647754),(612,16174940209),(613,7505085835300621971024521898885170),(614,113260167282749),(615,1558295504352788506),(618,75264524642111067210186867),(619,108202661326189092844003375),(634,837755302798901281),(635,11878752288),(636,9187514498132384464943),(643,14765719633),(644,8634116658627051675711),(646,194620672491619),(647,194621209395299),(648,1666451723256750181),(649,16174424113),(650,15705358563),(651,9187564043226381426802),(652,136355079839911),(668,125359023661201),(670,1117025214175879373),(681,2454431560583041301546289728946210),(682,1080966175620202557),(686,15053083657681976754216),(688,75264155630656302175609001),(690,1053928084913078305),(693,1121528812863619241),(695,70427603770432002836521102),(696,74962293200719305290121384),(697,9150666051479267508390),(710,10537255051),(712,1540294300586934359),(713,128657491050559),(716,481935193209544730),(718,114860719424477891580616733),(721,12322888959833724805134),(722,277331515939561726010775109666),(724,9150670557278186627245),(728,131957301805228),(733,279256165937053721),(740,1058472368484507787),(742,1121528812326477993),(744,9150404799259163885600),(745,7708172398803540684155615067988022),(754,981870490875019297),(755,1121528812863414441),(756,70730646877534465519370282),(757,569518308771681508285745709098),(771,136904768413849),(772,963870386017157263),(774,940945655496914586780666634288),(780,1058448177483194426),(787,1121530463204606105),(804,3539006),(805,14351864145614343323654),(806,8486466158039661658246),(807,14315123789751604543522),(808,14942159955973048975366),(809,13892968595),(810,15089887040847405711394),(811,9187577558973267247304),(813,129204361674891),(815,3547451),(817,30789479956497),(818,819738704729284624),(821,481918149437308975),(822,13208332681419566997542),(826,3318049),(827,842269349196734606),(828,3187043),(829,10884029392041627942946),(830,11745312907),(831,3186987),(833,3285287),(834,136351656902713),(835,3350823),(836,3219763),(839,95667712679960),(843,13577348635934461648913),(844,3547439),(848,1441214006319906845),(849,68915671633582329186009230),(850,32342566113845914806902846),(852,125358554357967),(853,14497161361),(855,3547447),(856,3383611),(857,32989308665882),(858,3383355),(859,463901001410535438),(860,3416379),(861,1711434386572542012),(862,1035908187906162790),(867,3959832618),(868,3547457),(870,2028471242300489109506482273075206),(872,1080944184179867760),(873,702641815480746012),(874,15052993570294320398402),(875,15089945614031377539106),(878,579425459663930110099156189318),(882,3514703),(884,1711431637659377756),(886,3383639),(888,3449175),(890,3514711),(891,1630365194696540234),(892,3416411),(895,3514715),(897,1116972981198831736),(898,1053922586415644778),(900,64685206127272410331078795),(903,4169446096401391132689),(905,3449191),(909,34156139261155254525689904),(910,981863889644036125),(913,837770145266974778),(916,74962034874235885373218968),(918,11806425148020893351983),(920,34088887386144),(921,1085494518957400233),(924,35063091988392191936053318),(925,3449203),(931,122408203798455938494070850),(933,34088887451680),(934,1116992772810154000),(936,9150404799259163983904),(939,968376734692081697),(947,833263249520951440),(948,1441218408795824169),(949,3440702),(950,3473470),(952,508965587134169136),(957,96723215973965194959642656),(973,684627416971264024),(988,9150287685331309805596),(993,113644783112539811334512668),(1003,8486331036855090684078),(1006,819735405792378934),(1008,837749804301860922),(1009,927821796849270862),(1011,963869287847886934),(1012,539769061058762446553242501160),(1013,981864992377716826),(1015,4169446096400049102880),(1017,129206509297839),(1019,1414180314733232157),(1021,100616992014382),(1023,9150666051479267909830),(1025,72846414748439485005226118),(1027,8892357585203552157872),(1029,1121499123901980838),(1032,981886983818403975),(1033,14430109849),(1042,50031738830877),(1053,22952984643),(1082,508940846780121105),(1116,196819561537603),(1117,125359158403281),(1118,131951865233469),(1120,842269349062525062),(1122,34088081948701),(1123,3449209),(1124,3088705),(1126,3383599),(1127,12215238702),(1128,129206576603275),(1129,3506238),(1131,8855473083357954695207),(1132,544992735422562360),(1133,132506990542897),(1134,113648177610738079072419930),(1135,8855220860884745682976),(1136,284382826316084952122706882718765975769634922863804445),(1138,3481959),(1139,4243233078742872473638),(1140,4464634545523806371902),(1141,32438814482449),(1142,74962256293719262832951494),(1143,75264524628593670587252920),(1144,66524144861216),(1146,13651108582383788974135),(1147,4169432578454475628561),(1148,837768498281513018),(1151,1441214006924009504),(1154,113811266068646),(1156,11142315338119512449038),(1157,12483674175),(1158,282280554095039643588122443794),(1160,175925820325936),(1162,136904500183244),(1163,8043708243427744768027),(1164,109962371203209),(1167,1044962122311065775),(1168,8855491099951259574315),(1169,13960290457),(1170,16175005903),(1173,13892968602),(1174,963850593868234838),(1175,819733752497750062),(1177,1657386792259280973),(1178,1441184870067208224),(1179,3481935),(1180,16175005897),(1181,3449143),(1183,15369723962),(1184,3383643),(1186,837755852756664378),(1187,1026942225773895887),(1189,4464630029828141572125),(1190,1121528813870317752),(1191,11806997156850347401248),(1192,3481903),(1196,8486434621845811880075),(1197,544998782736515128),(1198,7822338331537795268742),(1200,3383607),(1201,36574286084318489246892064),(1202,522467590057451549),(1203,4464634545524142047294),(1204,36574286205931623916429337),(1207,544997681010171936),(1209,3416445),(1211,13892796555),(1212,13893066891),(1213,113811266068650),(1214,14315123807345938333762),(1215,102814740168732),(1216,102814740168794),(1217,14631379100),(1218,1761343),(1219,3407934),(1220,16711803081),(1222,132502896615563),(1223,1441184320109936669),(1224,13893214383),(1225,114860719424482289627127837),(1227,481939041164967978),(1228,1040432130981970062),(1230,8486484121853924925523),(1232,1035930179346415677),(1234,1360149213027319846),(1236,128653330300989),(1238,102816149790859),(1239,1085496168627806416),(1240,9150670557827942449320),(1243,3481969),(1244,131957301846188),(1246,12322888955985366491143),(1247,127007553347719),(1248,8486466158589753491595),(1250,8634058125027579388042),(1251,8634058125027579117706),(1252,8597218666330316988586),(1253,522480785270915134),(1254,8486484158686758821927),(1256,32438814507037),(1257,4464621029226359275576),(1258,792729753094414482),(1262,12483674158),(1263,544998783004950588),(1264,1026940575700713617),(1265,4169446089253357748241),(1266,837748151007264784),(1267,3416435),(1268,3088755),(1269,91277847263391892178780174),(1270,1080992567254687822),(1271,463919145969901630),(1273,13960339591),(1277,8633913992245169733770),(1278,508965588342104106),(1279,9150404814659709632569),(1280,136349642858551),(1282,62126366777376),(1283,62126366654481),(1284,810742502202245148),(1285,279249568330498086),(1286,72540936247717693487439904),(1287,13208332681418425950255),(1288,32989308600346),(1291,517946946456313882),(1292,3481963),(1294,11585073225236054728730),(1295,3416427),(1296,1085496166949920910),(1298,1116994974383554617),(1299,111829881506892948957519927),(1300,103371644061172647422779471),(1301,132505916866767),(1303,5030631862444568721908888289083448),(1304,131953073455153),(1305,131951059410991),(1307,125358218354833),(1308,262473513392659557448776220682),(1309,1657386792460615728),(1311,1085496168627437740),(1312,74962256293718157952106630),(1313,1026919682966642856),(1314,1026942225639629000),(1318,125358889951436),(1319,136904500256972),(1320,136351858401432),(1323,125359158419656),(1324,13872496542762007986201),(1325,125359091212441),(1327,136903694032953),(1328,5387097863744825597977),(1329,596757829582484924594896044208),(1330,14497259731),(1332,132506453704913),(1334,10335953035),(1336,9187564042676088807631),(1337,1769677),(1338,136353804820632),(1343,1802441),(1344,1540287703248683087),(1346,616566985831280373339457708232),(1347,827014676889565655717609332750),(1349,931005871798895159290219675704),(1350,99517547561103),(1351,136905573474361),(1353,1121528813870080169),(1354,96722588789153246166351904),(1363,1441185969377378333),(1365,125358889861273),(1366,132505110650929),(1370,9150639005135377129515),(1371,9187564043223428407462),(1373,6774919088359793276237139554197518),(1374,8855491099955487432747),(1375,14698127502),(1376,1035925232752582790),(1380,75264118800223499019993288),(1383,34760417753075723381891134),(1387,34155954825249060804501518),(1388,8523413693780991590574),(1389,132505044336775),(1390,8486475169637500305608),(1391,8486466158589753508040),(1392,299615645351229325294250188834),(1393,1116994972370288697),(1394,8486331036855090659496),(1396,14631510227),(1398,1121523315976634537),(1399,8855473096552094556231),(1400,1121523315976364201),(1402,8560329705974331457736),(1405,1121530463808970968),(1406,8671005660219488985293),(1408,114856808354500720858873916),(1410,12618090910408166268998),(1411,7302553858654636807934968194465862),(1413,1121530461929537689),(1414,16711868624),(1416,4464634531777159290905),(1417,1163291),(1419,1745104),(1420,34088887451696),(1421,1121521666373574813),(1422,1040450275608510671),(1423,1121528814205984976),(1424,1117024661197946937),(1425,1116979029653635192),(1426,11806425144171730042905),(1427,96768768565387),(1429,1657386792527716369),(1430,75264524655623515695136942),(1431,1121528813870244013),(1432,136355549880488),(1433,8523413693231168536710),(1435,13892796561),(1437,1842027227269890082),(1438,132506453254297),(1439,896375582583990803756034416682),(1441,2373311824781095194888908734529546),(1442,16617114724944771795730637837180223498),(1446,14020070494802197045277),(1447,1441218405171912736),(1448,75264524655623515829674192),(1451,4243165518152533000218),(1452,1121528812863561843),(1453,36574175471422334782791712),(1454,12765664862997775466522),(1455,9187564045425673273551),(1456,127006881423399),(1457,127000640020519),(1461,1026919682631073959),(1463,13893189777),(1466,64473683330875471024555292341729280034),(1468,12618090917005437362255),(1471,12483526717),(1472,8412526041763293757582),(1474,1769553),(1476,486439341250707488),(1477,828762946549137542),(1479,1666466560019808338),(1480,3948044625223417815087),(1484,176479401771068),(1485,199027308986435),(1486,132505044082827),(1487,34155991687202664580775968),(1488,136905372762332),(1489,8855274888140710928435),(1490,247605539200129040543652315146),(1492,14020070494803673833564),(1493,127008761258150),(1494,34088618950688),(1495,132506453770452),(1498,132506453770455),(1502,136905573728345),(1504,8560329705974532849870),(1506,1441184319908610073),(1508,125359091253393),(1510,175925820260384),(1515,3947882487390025416751),(1517,1769565),(1518,12765664863547799822362),(1519,1044962122311327951),(1520,8486479672687237652682),(1521,9187564044322335940742),(1522,52174511276858908223245567086349860904),(1524,127006881923177),(1525,8892375604000712237256),(1526,1085496168627699915),(1529,13624287371),(1531,508963937866727472),(1533,8560329705974331482318),(1534,9187564043226314367183),(1536,3039294),(1537,114363102445713),(1539,517967838720802866),(1543,1121530463137489065),(1545,36574249190830341827788832),(1548,1121521666105155791),(1549,132506856513737),(1554,522479686363103292),(1555,13892821131),(1556,2150183023526277184971203076702218),(1558,14698029195),(1559,132502896451729),(1561,508940846511808544),(1563,125358755258513),(1565,1441218405373222944),(1567,14315123789751940145186),(1568,125359158263965),(1570,53198934853679317580349574),(1571,1666398390298886226),(1572,1085463729074946190),(1574,981904030141407378),(1575,8486322025257252274310),(1576,282280555164959807612756787240),(1577,896312544523829383),(1578,9187564045425740382425),(1579,517963990832963646),(1580,12550643854),(1581,114363102445743),(1582,842273196279382070),(1587,11585037213481465929757),(1588,761945),(1592,995415378779332754),(1593,1657386792460615727),(1595,1253439),(1596,16174678161),(1598,8633913992245169840270),(1599,75264524637607467582939336),(1600,12322906976431257542670),(1601,7600743172038122463310),(1602,788210208669253766),(1603,886401642377635721902182555727),(1604,8523413684433464967302),(1605,9150512881256066572303),(1608,927827290380279867),(1609,8634004010904221769771),(1610,32438747373585),(1612,1020135437826175645975656529945),(1613,70730536107031019956355210),(1614,14698004619),(1615,481918149437284378),(1617,111830102944383027137437751),(1619,981868287690743863),(1621,11437499272096421175334),(1624,247606446115881703097323814922),(1625,1441184319505956881),(1628,59487983428382150590640564383324520527),(1630,12282052694),(1632,117659959230603),(1633,101167352037514),(1634,1085470326278955150),(1635,1121528813870399654),(1636,8634112156672665083962),(1637,125358822776989),(1638,119857036214362),(1639,112712559599764),(1641,96217066496016),(1642,8634112154473641828406),(1645,70730646931628243549544618),(1647,119861264679068),(1649,91277847448039477437923375),(1650,6936818044912748806298),(1651,125358285848733),(1655,1040455770549117063),(1657,125358554357905),(1658,121510666248348),(1659,11812593799),(1660,1062978720112394410),(1661,1053944579802652841),(1662,13577348635934797389872),(1663,13577348635934797389871),(1665,1121528814205984944),(1666,96768768688143),(1668,1414189110826254383),(1671,1080947483117223969),(1675,9150422813659485626426),(1676,9150548930945954291766),(1677,8855378519866314449039),(1679,74959009283906837427200087),(1680,74962293200719306162569384),(1681,1121528814071316649),(1682,1080981022584717456),(1683,114912857038895),(1684,120407731691654),(1686,1058459725174530187),(1687,96768768655499),(1688,14698127495),(1689,65288783417697960520188038),(1690,12282323082),(1693,4746653365566915461945481910894726),(1694,113813010628679),(1696,125358755676364),(1698,1026942225773961431),(1699,126454307012669),(1700,10268786742),(1703,128106460790951),(1705,7505070978808051422927532427984912),(1706,8855220860884745650208),(1709,235851150450770),(1710,62126366629905),(1711,828762948495360138),(1712,100617059156106),(1714,14020070494802264154141),(1716,9150639029324163661929),(1717,1932094823784333338),(1720,940931148202611768844341444664),(1721,846779545692618803),(1724,100615784054812),(1725,1026942225639727261),(1726,1053921485226065969),(1727,75264524642111064458494120),(1729,124806650757288),(1730,1117010369292337304),(1734,1117012564825276509),(1736,74962256217145972794523792),(1740,13872496542763753201720),(1745,6899906541816393212043),(1748,12618117945200271351833),(1749,136903225057464),(1752,1040432681274720431),(1753,9150548933144977547322),(1755,1396179110363332663),(1756,8486430115490425069607),(1758,75264524642109965081100456),(1762,981886983817895994),(1763,8633913996085943459883),(1765,8117553800061904306330),(1767,9150620988537844391975),(1771,1396148323769171987),(1772,16711614617),(1773,136904500183197),(1778,100063209406518),(1780,101167352111242),(1782,828762948562706598),(1783,9150688561780017922200),(1786,117110606110860),(1789,14765654105),(1791,2434178864865948503441732438204450),(1795,931042135182631542382517485616),(1796,11745312913),(1800,10537279627),(1805,1121530463808970936),(1806,136905573728409),(1812,14497210513),(1815,125358822367377),(1816,125354862911633),(1817,12323366350190788861966),(1819,1657386792259280913),(1822,224307486441571),(1823,6774938895399978805198602399047727),(1824,69823804974949731310583942),(1825,517946396499173408),(1829,8634040080387332194393),(1830,8486484144393913065499),(1832,125359090770065),(1835,842273747645841542),(1838,1441214007125409839),(1839,213862125977699),(1840,8855121769051915493463),(1841,16175005841),(1842,8486466127797655748697),(1847,16175038609),(1848,132506722099376),(1851,584378731421040985658298343599),(1854,1085494519091929307),(1855,1040432681274704047),(1856,111829881547431942942285874),(1858,487304290122605574901487157182466651111458),(1860,1085468127255666827),(1862,39881505204134218898388170430679998496),(1863,5608467799828595679289),(1869,1116995522328051832),(1870,9150292205975515480184),(1872,203417369329699),(1874,747786511497275891038583717902),(1875,614091105900292572028834799814),(1876,1085468127255675049),(1878,120408805597319),(1885,932341339932147846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc17980d30e61 0x524420831505d6 0x1842037c0630416 0x9bc28085530932) (w 0x177426d83dd0422 0x228422f86bb0632 0x142c18a82c90c0e 0x82c75688951082)) (q (w 0x1fb4293862f0c66 0x231c037806310aa 0x25cc50f876b0e76 0x61c3f382eb130e) (w 0x6f2056c1830312 0x140428284eb086e 0x256c15184991132 0x61c0c181890bde))) (q (q (w 0x82c037806305d6 0x20ac17f80a91142 0x61c3f38063015a 0x2102056c1830312) (w 0x82c0c68cab0132 0x20ac17f80a90a82 0x14940568891123e 0x24ec03181870a4e)) (q (w 0x1ba054c2eb0ed6 0x3fc054882b053a 0xc5449f40a98152 0x34c03182ff1632) (w 0x2a617580a905e6 0x6f407a80fb05a1 0x61c0c183610312 0x1bc031836706ca)))) (q (q (q (w 0x3d4698895c815b 0x2b41b3836506c2 0xb22031c0630152 0x18c037800b01da) (w 0x30cc42340638152 0x2a62a5828480df 0x133a056ca310691 0x11bc53240d38dfe)) (q (w 0x60e03181498d52 0x14142818a571899 0x18c06781031246 0x60c2488504830f) (w 0x6244f981868313 0x134463841838306 0x60c07f80cf09fa 0x11bc1cb820a830f))) (q (q (w 0x3fc0678187189a 0x52603181490306 0x116c1af84730cad 0xb0a067c0cf15d2) (w 0x14541b84183858a 0x169c2b84187822e 0x6264d885ab1362 0x1aa2107c06306d1)) (q (w 0x18c526421180c6 0xa1603188ec84df 0x293a145c06314d1 0x18c55542a380c6) (w 0xb460318b508593 0x4a00ac0630029 0x18c220401380c6 0xbf60318bb485d7))))) (q (q (q (q (w 0x22ea17fc063175d 0x18c259431980c6 0xd0e0318c54864f 0x33ca1adc0631831) (w 0x18c4a3435f80c6 0xd960318a4486c3 0x39421b3c0631635 0x18c6ed436980c6)) (q (w 0xe5e0318e3086ef 0x1a8a1cdc0631cf9 0x18c52b43bb80c6 0xf160318d7a8783) (w 0x2e021eac0631881 0x18c71743dd80c6 0xf8e0318bc887c3 0x23ba1c7c063071d))) (q (q (w 0x18c06843e580c6 0xfc60318b3c81a3 0x290a200c0631a81 0x18c564441780c6) (w 0x10fe0318b6a8857 0x2faa220c0631509 0x18c4f0445380c6 0x117e0318c7e88b7)) (q (w 0x112239c06316bd 0x18c212404580c6 0x123e0318c36884b 0x13521ccc0630731) (w 0x18c6bf449180c6 0x12c60318ce68937 0x296a259c063146d 0x18c1ce44d180c6)))) (q (q (q (w 0xe7e031839e873b 0x2e820dbc063036d 0x18c29c44d580c6 0x138e031880689b3) (w 0x3720a8c06302a1 0x18c48a40dd80c6 0x98e031826289d3 0x8a029c06300a5)) (q (w 0x18c22a402380c6 0x95e031825688ab 0x70a0a6c0630299 0x18c66541c380c6) (w 0x13ce0318d4489db 0xa92007c063001d 0xf5417f406380c6 0x37fa152c36306ba))) (q (q (w 0x8cc3a5873108d6 0x8541fe44fb984a 0xd4c1aa8c46842b 0xd445c889dc87fb) (w 0x146e41b832f06aa 0xffa0a4c1491639 0x265c37281d11a0a 0xd541a8834f11a6)) (q (w 0x2c7c42f45258662 0x1044051859511e2 0x287c1ff83f91736 0xd3c46989870dca) (w 0x1e04198857506a2 0x28e292823f04be 0x2c7c42f82cf0571 0x2e6c11184110b2a)))))) (q (q (q (q (q (w 0x1abc50f83ff07f2 0x19244c389970dca 0xd541a8834f0166 0xabc46783310aea) (w 0xea051c84d0146 0x28c240809b198a 0x185a111c21b01f2 0x217c16783fd13d2)) (q (w 0x2f7c5fe84990a96 0x28c111884f0292 0x88e2ba80f906f6 0x12241fec4991249) (w 0x2cc37a8ad9109e 0x3e41bd8223119e 0x15d41578353069e 0x34a442842238146))) (q (q (w 0x45463e84cf0356 0x146a0d5c35306a2 0x1be40d580a31256 0x15d404d84c30dde) (w 0x6ae05182230a36 0x213c1c2842718b5 0x28c111851b0356 0x6ae18a83bc8147)) (q (w 0xc541df827b1799 0xd4c1aa88f48447 0x130e31888368903 0x146e051811710b1) (w 0x146c240cc010901 0x28c42c84c3065e 0xd4c1aa814e8147 0xd4c1a783d6829f)))) (q (q (q (w 0x120441b451b909e 0x120619881170c62 0x14c41fc81430afd 0x1db438989371432) (w 0xd541a8834f0ed6 0x216405188570662 0x109c2e341438902 0x1dac38985310a96)) (q (w 0x28642bf8595069e 0x21641aa83a30eda 0xd4405188570902 0x1bda051c143109a) (w 0x30a20a1c76d1432 0x12a40a4452583fe 0x50e0a188588a4f 0x50a20fc41f04dd))) (q (q (w 0x216c1aa83510902 0x2082051c3310146 0x213a0a1c0a301fe 0xd4c1a7814307ae) (w 0x3e40a1c837065e 0xd4c1aa8c068903 0x3fc28d45298902 0x202405188210666)) (q (w 0x14ae0a784808a37 0x14d605180ed1041 0x17cc340868904f1 0x176c2f081b9033a) (w 0x23944f385371172 0x128c24486f30dde 0x3fc42785350f46 0xd3c42b852b065e))))) (q (q (q (q (w 0xd4c003800306aa 0x146c10d80a31042 0x1422244c48110be 0x146c240832f0986) (w 0x217a261c0a31042 0x12242618481029e 0x22e40dc819c829f 0xc1aa834f0a6e)) (q (w 0xe28d821b0146 0x6a46d882df0775 0x1a7c341800310ae 0x1c4c1ff827900e2) (w 0x1dac37282690526 0xd3c46985291396 0xd4c003835506a2 0x146c24080a31042))) (q (q (w 0x1e0a182f1029e 0x6e434385b50ab9 0xfe429b80031736 0x1cf449b88e51432) (w 0xd441a787390bb6 0x12041ab835306aa 0x17840dc8b428007 0x14dc45c8b9b0b0a)) (q (w 0x1bbc4728a1913ce 0xd541a8834f0de6 0x12041a9800510a6 0x20ec42c851b0436) (w 0x3fc42b86310006 0x208430580070986 0x53c0a182f10146 0x18dc5cd4003909a)))) (q (q (q (w 0x272c37c8a1f098e 0xd4c1aa8351130e 0x18cc42883f30746 0xc24081430c62) (w 0x160ae898e8007 0x211a003c16105d9 0x28e41888b30356 0xc03e807b0c95)) (q (w 0x51407d80c480f7 0x242c198832f103e 0xccc034807d8202 0x142432d81f08203) (w 0xccc08080f50352 0x50e03e80f900fa 0x50c034c0a500d1 0x1f20a1c07d0666))) (q (q (w 0x37a408041458c66 0x12345de8382829f 0xdcc29b87170dea 0x2444288710a16) (w 0x164c10683dd0552 0x23c31980f90616 0xe8c318814f03de 0x3b407f814300fa)) (q (w 0xb0408081a1031a 0x50c09a8d5e8287 0x50e03e810101ea 0x1f40a180d5029d) (w 0x2443840d58202 0x50e4c2807d0c66 0x1faa0a7c15700f9 0xec07c40098012))))))) (q (q (q (q (q (q (w 0xccc03e81ed130a 0x1d240a08a5882af 0x20541b9848d0dda 0xb141d184a302ae) (w 0x35463b868f0286 0x5060a7833300fa 0x207417082df0025 0x1f419981ed0282)) (q (w 0xccc3fd814f01aa 0x3d40044141829e 0x3ec0a2823d011e 0x35415f81410202) (w 0x26198807d0816 0x5940b5866d0fe1 0x35600488d280fb 0x41a080c0090c91))) (q (q (w 0xc5a241418012 0x5161c287fe8287 0x53e00485550e95 0x24d41a381bb17c9) (w 0x55e00486c90cbe 0x16ea0d5c009130d 0xd0408941b98012 0x39c07a83ea8227)) (q (w 0x241058633108e 0x7c625b83d483db 0x9e64358c811155 0x2446986e50429) (w 0xaa60048b568527 0x12003c2cd000d 0x1ecc3e882f1859a 0xcbe08386bf01ce)))) (q (q (q (w 0xd2c179823f1209 0x2cdc3c88d0f000e 0x1ecc16682b9031a 0x1afc06580e70012) (w 0x20c432486af020e 0x2bba198c00901ea 0x185c078836b16c2 0x22cc25182d305ea)) (q (w 0x1d2419887b3008a 0x1bd432486af020e 0x39c07b887b11a6 0x19e459f41078012) (w 0x10540a1897d03be 0x10f408b82931156 0x123424589ef06da 0x21ac44b87f90b22))) (q (q (w 0x1db450c88d30dea 0x77e00480031112 0x22cc149841106ed 0x1c40ef84a3093a) (w 0x21ec083879102b2 0x225c3fc80bb01ee 0x7b444480e70f66 0x41e092833110d6)) (q (w 0x41c0efc0f51061 0x2407a8831065e 0x22f40dc81de820f 0x1ecc0ae80e70f66) (w 0x21aa0efc7d101ce 0x14042088367042a 0x126424e88b30a0a 0x1fe405d8c571b52))))) (q (q (q (q (w 0x39c3d98889112e 0x3dc43d8c5900e2 0x77c46986f50dca 0x240f68107108e) (w 0x41e083884701f2 0x77e27681f109a1 0x89a0f8c0090451 0x2411542278012)) (q (w 0x8ae004834a8453 0xd12149c0090691 0x2415b432f8012 0xae600482b8856f) (w 0xad2198c009068d 0x2415d42b58012 0xcce00488c48577 0x2a9a1a2c00912c5))) (q (q (w 0x244ad43478012 0xd2e00489668693 0x1db21a7c0090ed5 0xc3a343518012) (w 0xd56001865086a7 0x192a1abc0030da9 0x2456743678006 0xbce00482f286db)) (q (w 0x304a1d1c0091875 0xc0c943bb8012 0xf7600488e68327 0x23a20bac00302e9) (w 0x240f243eb8012 0xfe600489de83cb 0x1dc21ffc00913c5 0x24398440b8012)))) (q (q (q (w 0x35e00180d6882b 0x88221ec0091415 0xc08f42218012 0x120600489d2823f) (w 0x23da244c00311c1 0x2446c44b78012 0x131e0048b9e8987 0x2a520cfc009033d)) (q (w 0x245d644d18012 0x146e0018ae08a13 0x10120c7c003031d 0x244f744058012) (w 0x14ae0048c248a53 0x1a9229ac009132d 0x2456b45378012 0x14ee00488de8a73))) (q (q (w 0x1d2a29fc00910e9 0x2458845438012 0x154e004871a8a93 0x30ca2abc00916e9) (w 0x246aa45598012 0x82600182088ab7 0x35c22aec00917ed 0x243dc45638012)) (q (w 0xc00484688adb 0x15de0048bd688d3 0x7ea090c0090241 0x240e541fb8012) (w 0x243a840038006 0x78600481e08397 0x4fa096c0090259 0x24396413f8012)))))) (q (q (q (q (q (w 0x15f60048c988af3 0x17420a9c00902a5 0x241de457f8012 0xab600482ac877b) (w 0xa3a084c0090211 0x241eb428f8012 0x16060048c5687af 0x8ca146c0090519)) (q (w 0x242f542338012 0x161e00489ea8b07 0x4ba0fbc00903ed 0x24056412f8012) (w 0x16260048b18815b 0x1ba118c0090461 0x24078406f8012 0x13ee00484fa81e3))) (q (q (w 0x36a051c0090145 0x50435f40098012 0x162e0af87d081b7 0x135203bc01100ed) (w 0x200c0da445588aa 0x2660528098836b 0x25da041c0110105 0xa443ea458f826e)) (q (w 0x16ae12382268b27 0x99a2d6c23f0829 0x9543a64487890e 0x40436484150662) (w 0x7a4109805e8b5f 0x84e18c8dca80bf 0x20bc4228b4f115d 0x91c03c82268b6b)))) (q (q (q (w 0x16ee0d48ab68b73 0x150a2e1c30d0a85 0x175c6ad45cf858a 0xb4c2a480e101aa) (w 0x18542eb82b68a93 0x1bd406a42b7859e 0xe661cc85028ba3 0x175609a812716fd)) (q (w 0x1d2418a8e071095 0x17660a085890e56 0x142418f82db0c9d 0x50435f83a3082a) (w 0xbe402482fa8bbf 0xbe0178eba8bc7 0x309c07586531d75 0x36dc19e82f88bd7))) (q (q (w 0xd3c080893b0cbe 0x2e8c41845f184e6 0x17de36b83568be7 0xbca2fcce7f05e5) (w 0xf1415341eb83d6 0xb4c24045fd894a 0x74c0ec80d68903 0x40432f82fb1422)) (q (w 0x1f540ad87948bff 0x15b62b687d082b7 0x17fa300c18d0575 0xb3c19e82cb113e) (w 0x15746398d688bff 0x18164fd82f28c07 0x8ec11e81c7082d 0x13ac0e18500838f))))) (q (q (q (q (w 0x66c1fc815a8387 0x6dc1b0826306be 0x29cc28284db09ce 0xaca0adc05b0a02) (w 0x56c25284f307c6 0x2dfc07780ff0386 0x56e07780ff0386 0xfa0cdcb7f142d)) (q (w 0xfe05880b50392 0x140403a844907a9 0xaca0dbc26f09da 0x7260db81c381de) (w 0x17f2131c1610efd 0x2984255812700d6 0x3dc27f84ab01b2 0x70c20080fd09de))) (q (q (w 0x5c0b0803c80d7 0x124a01ec0f701fa 0x72206cc0ef05fa 0x163402780d909de) (w 0x1ac01e8127184e 0x140a035c15b0386 0xfe43ea40d980ea 0x136c1e28b7f02ba)) (q (w 0x141406c84a90a06 0xfa06cc0ef00b6 0x3f4253826f07ce 0x3640458b6f0a0a) (w 0xf8450440d981de 0x5f40bd817902ba 0x9bc02d80f701fa 0x56c07780d9085e)))) (q (q (q (w 0xa7401040d980d6 0x9242c4415b81fe 0x840ae82cd0fa2 0x38445bf805b086e) (w 0x3640ad82f301fe 0xfa0adc0ef00d6 0x1414253826f00ce 0x56c03f80fd1026)) (q (w 0x1b42033c06b01b2 0xcf4085406b820e 0x8d417940d9942e 0x70e32a835682b7) (w 0x52a0e4c25f05e5 0x184a06fc0df0646 0xc346b9414b8ac6 0x3fc010858901c2))) (q (q (w 0x3fc01082cd00ce 0x28cc02a80ef00b6 0xbcc09a8a6d02b2 0x1d5a052c067014a) (w 0xf403380ef091e 0x1002052c0a5007b 0xacc1528633036e 0xf409a8a6d01de)) (q (w 0x34a01ec067014a 0xac417c40678772 0x1ec327855703a6 0xb2c163833d031e) (w 0xbca052c6990682 0x12c29a40d38ca6 0x96417940498092 0x63e0f382f28097)))))))) (q (q (q (q (q (q (q (w 0x6e20dbc07b187d 0x164444641e7862a 0x97e188819e846b 0x24ec37882b70915) (w 0x63415c426f918e 0xade2c083c6853b 0xbca188cc4905e5 0xcec13d43578b9a)) (q (w 0x1bc4137823484f7 0x7b60f686d0846b 0x132a087c259021d 0x9660d589e70be6) (w 0x1ae40a086bf0445 0x9be50282238356 0xd860b381650451 0x58a05ec0bd0265))) (q (q (w 0x110c4b241338cea 0xf1e221894a82c7 0x150a1f3c31509f5 0xf9c41844018626) (w 0x20a43ed881f105e 0x55e1208156882f 0x7c211cc23905e5 0x12114c2291242)) (q (w 0x2dfc2a1400585ba 0x14e02982c5085f 0x112641a83151439 0x124e3bf84b30f41) (w 0xd264258a250691 0x152c5e688c90c21 0x17bc2e585c7047e 0x2f345568610894b)))) (q (q (q (w 0x1d8c3af86c9118e 0xc5425285950c82 0xe1420f44a58bde 0x5140a443858292) (w 0x52620087be828b 0xda434244018032 0x20c418985af0a86 0x107e00c83698f7e)) (q (w 0x129e4cc805d13f5 0x12ce11f82c50bf1 0x5960b289a50ff1 0x104c234833d0c19) (w 0x165c1248c73048a 0x20e44258845108e 0x5043ac872b107e 0x2e418a81568827))) (q (q (w 0x4044238897157a 0x211409f884682af 0xb3c06044cb9096 0x160c2f444ef9642) (w 0x1f341f887ae89e7 0x14c4307852889f7 0xcc227fc50b06e6 0x129229ac5951732)) (q (w 0x3cc00d44a59bf6 0x167c2d0817706a6 0xe8c5128ae305b6 0x1afc3a486130696) (w 0x211c1f581410a9a 0x17bc41f87df1086 0x8f611e82f281e7 0xe8e3d982dd029d))))) (q (q (q (q (w 0xfd21f5c48505e5 0x120e2138a210906 0x121629185210c81 0x158e4548b791119) (w 0xf4036849f02a5 0xb5c2fd814a82a7 0x8e2b580228297 0x134224fc2530455)) (q (w 0xb2c24f456b81b6 0x38e07185ca893f 0x10a256c4ad16b1 0x14d4681404385c2) (w 0x18c18a82c50bda 0x18e064894d15f6 0x88a29aca5f0a61 0x10ec5c745839126))) (q (q (w 0x1fd22cacadd0cae 0x171e0b3816b13fa 0x1736434859d0f89 0x130a2f9c3df1615) (w 0x21ba2fcc18d17d2 0x17bc44645fd9906 0x1ae42e6460f8bba 0x96a2e6c9730df2)) (q (w 0x1846221825b89c2 0x1b32309c8890fa2 0x15243d043d987b2 0x140c53f84388a93) (w 0x20c46e389fc8c2b 0x313a314ccd5105e 0x185a207c40f18a6 0x138409042d385a6)))) (q (q (q (w 0x20f45bc88388243 0x17462e8862b9086 0x212a1d7c3af135d 0x210c42387a10902) (w 0x17362e688628903 0x26c329802f18f9 0x2fb4203402f9256 0x210c507854b06d6)) (q (w 0xba183ccc9060e 0x101e4958cdb00b2 0x18b632985c91d75 0x183a31ac0eb0e05) (w 0x18d2307c273144e 0x16743e846358b92 0x17362e688388c6f 0x212a31dc50d0bc1))) (q (q (w 0x1ea2169c7a105a6 0x1f5231ec7971326 0x16743c3463f8f86 0x204449546478eea) (w 0x36cc24046498c5a 0x22bc17a87b08903 0x212c4c9888c8c97 0xf1449c83d48ca3)) (q (w 0x109427443c585fa 0x152442544e9884e 0x29022a4c01b1b66 0xd4c2c8465382e6) (w 0x7840fd850d0e16 0x211c425883d0bde 0xbca0fdc0d50dea 0x86c0d741a18342)))))) (q (q (q (q (q (w 0x7ce0f982f2835f 0xbca0d3c1a705e5 0x86c04e4095812a 0x8de11b82f2813b) (w 0xbca11dc23b05e5 0x86c132425d84ba 0x7be0f782f284cb 0xbca0d4c1a905e5)) (q (w 0x224179408f811e 0x24e04982f28113 0xbca04dc09b05e5 0x7a4179422f845e) (w 0x6c610d81b083d3 0x1d9a1a9c70905e5 0x83417945918436 0x195e32d82f2841b))) (q (q (w 0xbca32ccc4f05e5 0x3214179465b938a 0x198610d8c888cbb 0xbca333c9d505e5) (w 0x334c179466999f6 0x23604682f28cdb 0xbca337cd2f05e5 0x358417946719abe)) (q (w 0x19d610d8be28ce7 0xbca340ccf705e5 0x2a34179468398b6 0x1a264d682f28d0f) (w 0xbca345c99905e5 0x247c179468d8dba 0x1a466f682f28d1f 0x36f2349c21b15c9)))) (q (q (q (w 0x346c17946958436 0x19de33b82f28d37 0xbca232c21b08c9 0x86c3eb469d9cee) (w 0x1a8e75482f28d3f 0xbca33ec67d05e5 0x16a417946a59d12 0x1aa610d8ac08b53)) (q (w 0x2cb2012c21b0049 0x21c17946bb8436 0x10d621a82f2810f 0xbca2b0c56105e5) (w 0x382417946c39392 0x1b2e59382f28d8b 0xbca366c98d05e5 0x34417946cf92f6))) (q (q (w 0x1b5649582f281a3 0xbca040c08105e5 0x36c417941b38366 0x1b663f982f28daf) (w 0x6d229dc21b0a75 0x86c2ad41b58436 0x1b6e67782f28ab7 0xbca36eccdb05e5)) (q (w 0x326c17946df985e 0x1b8e4ac82f28dc3 0xbca112c22505e5 0x86c1c442838506) (w 0x15be2b782f28713 0xbca14cc29905e5 0xbdc17940018002 0xb6616c82f285ef))))) (q (q (q (q (w 0xbca096c21b0259 0xa3417946e79182 0x2b610d80ac851b 0xbca10dc25705e5) (w 0x34b4179410f821e 0x8b611682f284af 0xbca2e4c5c905e5 0xdf4179400f801e)) (q (w 0x1bae75d82f286fb 0xbca04cc09905e5 0x121c17946ed98fa 0x16ee2dd82f2890f) (w 0xbca02fc05f05e5 0x264417941c7838e 0x17ae2f582f28ddf 0xbca029c05305e5))) (q (q (w 0x18d417940438086 0x129e25382f28c6b 0xbca017c02f05e5 0x103c179462d8c5a) (w 0x101e20382f2881f 0xbca031c06305e5 0x192417943d387a6 0x1b601e806c85e7)) (q (w 0xe22b4c569041d 0x163c01740398122 0x18240ac4407880e 0x2d8c0784609807a) (w 0x1e8468b82d305ea 0xdac2fc42d39096 0xcc72582f501e2 0x40435780d50dea)))) (q (q (q (w 0x1d417e40f18f62 0xbf625c8a7285eb 0x17e60e8823f0d9d 0xae2324c30d0829) (w 0x664378c1010d5e 0x1be616788430de7 0x1bca37dc1990571 0x88c08b46fd859e)) (q (w 0x131a380c89f0aea 0x1a044a244c78836 0xefc383c77f0d8a 0x150c11f825516fe) (w 0xabc05182cf11e2 0x28e2384c1410d7e 0x27c0e242038406 0xa94383815109c6))) (q (q (w 0x8fc1868b7f077e 0x16a416788f10a86 0x1afc15785c90e12 0x7164b7809f8282) (w 0xa963bf81511cdd 0x150c11f8b7f077e 0x28c167866311e2 0x50435f809f038a)) (q (w 0x26c1cc409f855e 0x18bc27841c5884e 0x109c2818b170a7a 0x153412a84c689c7) (w 0x210c42388390efe 0x14f607586d0898f 0x3ac08a80d90901 0xf4157862d0daa))))))) (q (q (q (q (q (q (w 0x36dc2e84481813e 0x12042d4c1010d5e 0xb3c04f806d0c5e 0x14a441c4481822e) (w 0x1c26036803d1b66 0x1b7c27d815f0f19 0x16a408b44fb820a 0xb3c0e2806d0c5e)) (q (w 0x2a2a04fc09f0902 0x1bf404f44818bde 0x210c72e88a48b53 0x50435f82cf0b52) (w 0x10dc3c64711813e 0x1c5611f8247098a 0x16a442183150b12 0x27e388809f059e))) (q (q (w 0x1c0a2d4c0e70c69 0x1e5436280cb0d02 0x280231ac23f04aa 0x172431a89110b52) (w 0x50435f88b3055e 0x283c139850e8b53 0x19e41b3801d0576 0x7c40ec85571bae)) (q (w 0x373c12489a50af2 0x1abc38983150b52 0x4041a786bf0d32 0x212c2ba82af0282) (w 0x22cc454889f1002 0x2843ca401d813e 0x131420884370b46 0x7d20ecc06d047e)))) (q (q (q (w 0x280436f850f87e2 0x1afc37281d91222 0x714437814101aa 0x27c454884b0e02) (w 0x144c3bd41d9803a 0x7d22d4c3150172 0xfc41ce886f08b6 0x1bc46eb8a01014a)) (q (w 0x1afc357865f0b52 0x7646e781410202 0x227c400884b055e 0x8ea00ec01d013e) (w 0x1abc284823f053a 0x66415d409f8202 0xce40238524814b 0x11e3ef88430d6e))) (q (q (w 0x766291851d0bb9 0x27c12a80890efd 0x1abc6db409f8a12 0xbe410185be8a3b) (w 0xb2c163827b0bc6 0x10442ba851d067a 0x11a101c2730cbe 0x9241d8849f058e)) (q (w 0x1afc41f884700de 0x11e08086990282 0x26c36a81150519 0x1c34223863a84f7) (w 0xa3632a864f06ce 0x2c34280844508e1 0x37643d044718952 0x148e16282cd0a3b))))) (q (q (q (q (w 0x744238525813e 0x88e0ec82228b7f 0x18d6139834f0e76 0x13b22dfc5750b7e) (w 0x18bc37782f30546 0xbcc31785d085e7 0x16fc036801d055e 0x1ac0758d0e8c77)) (q (w 0x172402283770406 0x2de46664203855e 0x245c72686c50566 0x1b45bf8a17022a) (w 0x80c35bc0d50dea 0x1cac39d81d90c5e 0xbcc0a08101069e 0x16fc2e4863b04e6))) (q (q (w 0xdda101c01d055e 0xaea179c4ed06b6 0x1abc1578a0511ae 0x15d402382730202) (w 0x153c0e140478406 0x17042d0859f0bea 0x136c20886450c86 0x1e8425c85010a0a)) (q (w 0xb3419e82cb058e 0x210c42386fb0492 0x1d6439587df107e 0x70e08086af0282) (w 0x12e428084f91399 0x65c0bb87af023e 0xb3416582c70332 0x59c0e980e10576)))) (q (q (q (w 0x76418a86c7142e 0x1cec02381c304e6 0x80c080834f0d5e 0x1f42023c01d055e) (w 0x11c08b41c3872e 0x57c714877e808f 0x80e27a87c10972 0xf3404981f3081d)) (q (w 0xf0c34e85ca8127 0x1baa1adc5a70842 0x18921e1c0fd01ee 0xc9e19385f30ad2) (w 0x33d44f983c30721 0x24c31782f30d06 0xa8c5158427055e 0x24e023801d06b6))) (q (q (w 0x124a1adc03d09d1 0x1f0419981b9048e 0x12e449243c396fe 0x1bfc0f3863c881f) (w 0x40406a87590cbe 0xbcc1e1840f0282 0x11c1ad80930c5e 0x390a049c117003a)) (q (w 0x135c41c43c3859a 0xe3c26a44219086 0x18aa1c7c4a9095a 0xe3c0198493873e) (w 0x1bd40498047055e 0x88a1c7c01d01aa 0xd3c39d838f04e6 0x87415d42238aea)))))) (q (q (q (q (q (w 0xe3c13980b90d8e 0x45c11181010d5e 0x742498046843b 0x88e10e806d0126) (w 0x88c15785c90d6d 0x24c1cf80d50dea 0x115400e8047043a 0x3932111c047003a)) (q (w 0x9cc08086af014a 0x174418a8455142e 0xe7c03680930446 0x45c00e8047043a) (w 0x9543838b7e803b 0x211c4788543047e 0x11e157884b144a 0x7ea049c5750c6a))) (q (q (w 0x7ee29685750c5e 0x74049883f00da 0x9cc16780e0843b 0xf5c00f811e8447) (w 0x143438580d90576 0x20044468443144e 0x14b42ba862f0446 0x1cec08086af00da)) (q (w 0x1b12111c273069e 0x88c00e438f822a 0x4ea049c21d0126 0xacc3628cc10196) (w 0x25846db421d807a 0x1c0a111c3bd0d7e 0x124e11280eb01ce 0xcc2f789691079)))) (q (q (q (w 0xfc41e287a10c5e 0x12b64258093055e 0x12b43e086190211 0x1a1472141099096) (w 0x88a26bc2af07e2 0x42426b8b7f059e 0x18bc32842238126 0x1b04358894112e6)) (q (w 0x1f5418983310d7e 0x24c084822309ae 0x110c077803289d3 0x28041ce888d04b6) (w 0x135c11187d509d2 0x24c157810904e6 0x1b7c0af877e8213 0x24c25684f50f82))) (q (q (w 0x328c46e42238212 0xdd408f425b8bde 0x1434437888d0e16 0x183c12d844902d6) (w 0x1ae44f387490706 0x1ab435389610dea 0xfc4342862f1b6e 0x1f2208fc575055e)) (q (w 0x8fc197416b8e3a 0x83a12dc6c905ee 0x29d4737843509ce 0xbde01e82b3043a) (w 0xb3c651825b0e81 0xe7436f81f502d6 0x88c08f8b7f05ee 0x42401e806d038a))))) (q (q (q (q (w 0x24c00e852d055e 0x212c4b788468127 0x281445941098126 0x1ad435f80a2823f) (w 0x42404982af12de 0x4260498109023e 0x42403681fb0039 0xde4488411f907e)) (q (w 0xc5436486af0cbe 0xb3c085811e83f7 0xd5422385e0823f 0xaec33c81970a1a) (w 0x178c0e981770c9e 0x1abc32f873b05f2 0xd3c19e82cb058e 0x227c139810b0202))) (q (q (w 0x1b408f884b1002 0x7429685750212 0xa945bf41098126 0x23c43318543047e) (w 0x47e157884b144a 0x16a2111c1090126 0x88c152c6b50d7e 0x88e0848093055e)) (q (w 0xa3215dc1970575 0x2f43e041d383a6 0xfc43ac86ff107a 0x15240a080d5073a) (w 0x212c036803d0212 0xfc408840bd8446 0x280416785ff073a 0x40435782bb0216)))) (q (q (q (w 0x9cc11181090126 0x2bb2049c117017a 0x16f205ec5671782 0x9bc44441098492) (w 0x9cc1a7873b03b2 0x178c0b381d28447 0xcf416382cb05f2 0x1cec15d81d90216)) (q (w 0x4041a786af0cbe 0x29a0e9c27300da 0x19fc18181e50c72 0x193c39586990e76) (w 0xb2c0a08101069e 0x156412483b1058e 0x15d43ef883f108e 0x24c305801d0a5a))) (q (q (w 0x6e4162851c814f 0xbcc5bf8093013e 0x1e5a04fc093108e 0xb146ec87a90c22) (w 0x9cc17983c31c86 0x18bc2938033013e 0x27e157801d0126 0x7961d882f316fd)) (q (w 0x24c04f828d908e 0x2dfc1d8861285ef 0x27c17b827305e6 0x24c31785270066) (w 0x80a04fc2af003a 0x353c228420385e6 0x4ec28082570cae 0x34c36a82f30546))))))))) (q (q (q (q (q (q (q (q (w 0x27c10181d30dde 0x24c317852d0aea 0x7423982af003a 0x13643bf409f8126) (w 0x211c292809281a7 0x2cec71e80a684af 0x127c12b83b1063e 0x20fc42381410d7e)) (q (w 0x7429685750fbe 0x95e2ba8634814f 0x1fdc29d81c30f65 0x197c18a8a0503ce) (w 0x9cc12b81010446 0x29e2ba862f014e 0x157c1a1845109a9 0x24c00e80a70387))) (q (q (w 0x10e417e87a0814f 0xddc022844504c6 0x39c33681ea8447 0x1dfc6ec82e511f2) (w 0x95c20880a884af 0x14040af850508a2 0x13d43e084b905ce 0x211c0a0872b0446)) (q (w 0x95e08a80d88153 0xf5453984b9029a 0x11422284391a4a 0x1a6c0ac42e586ee) (w 0x12e408a8a730a0a 0x2dfc10e89830d66 0x2a413982af05ca 0x24c317809f014e)))) (q (q (q (w 0x15d405481d3003a 0x27c049801d0a5a 0x7404981c3014e 0xabc203401d822e) (w 0x4ac0cd4093803a 0x95c0ac409f822a 0x2a618e8cb0814f 0x1054163824f1749)) (q (w 0x1bdc02680a90a86 0x2114423849f055a 0x1afc41f88431992 0x740d58a1f0282) (w 0x1ec417887ce809b 0x66e503878c8153 0x70e15784ef0215 0x136c10041d3803a))) (q (q (w 0x1afc25c850104af 0x55405c42e58eb2 0x5040e982e503ce 0xb9e026809f0d8a) (w 0x28c0f382e50f65 0x1afc157804d05ce 0x12a41d242e78282 0xef40398a1685e3)) (q (w 0x40432f81410d7e 0x189a039c273003a 0x14c41628ca70a96 0x12ec74083730216) (w 0x10ec2f682f10066 0xabc28585e10bba 0x9cc1a7873b0e26 0x66c1c7823085e3))))) (q (q (q (q (w 0x11c41788033110a 0x24c2c182af03a6 0x136026801d05ce 0x13412c84710145) (w 0x50435f82af05ce 0x106c6a9404d803a 0x1c40448a871576 0x1202051c4bb014e)) (q (w 0x13d20e9c84b144a 0x2cac3bf80dd008a 0x74c10185d11072 0xabc42288470b2e) (w 0x740a087490e56 0x70c06ec04d00da 0x14e43c741c3803a 0x8240e9c8691146))) (q (q (w 0x36dc2e38341058e 0x1b14038809500d6 0x182c1e9809f014e 0x76408086af0386) (w 0xd3c39d809304e6 0x74026806d01ba 0x70c05182588387 0x1b406e82730126)) (q (w 0x1b94157804d007a 0x741a7873b01aa 0x28e0ed85f0809b 0x104403884091071) (w 0x8a41b583b507ee 0x66450786f718e6 0x210c6648845108e 0x40434c81410e56)))) (q (q (q (w 0x6ac50f834f0e26 0x1b1a06ec04d003a 0x228a0e1c27303b6 0x29613981c3014a) (w 0x404357804d01ba 0x1494023404d803a 0x124c3ea4047908e 0xb3c0398a010626)) (q (w 0x376402d40dd8216 0x17b470e87728463 0x1aa12cc52b04aa 0x1b6c11c8259011e) (w 0x2e4363823f03a2 0xf2404f86c5062a 0x160c06e82c5059a 0xdec02382730216))) (q (q (w 0x102a035c04d003a 0xcfc24c84db0a0e 0x212c26583491752 0x1ac0a08759055e) (w 0x27e423801d108a 0x2cac27a80d30791 0x27c10188390446 0x1cac42288470b2e)) (q (w 0x27e035801d0282 0x9ec05386010059 0x404357809f04e6 0xf4026801d06f6) (w 0x59c0b2406b80d6 0x165c18f8302813f 0xec44b782c701a7 0x2114423824911fe)))))) (q (q (q (q (q (w 0x1afc026852d0fbe 0x7403581410e56 0x76413788aa809b 0x34241a7873b04e6) (w 0x40432f804d04e6 0x1412026c01d00d6 0x3761bb84f50972 0x2ea412283db08d1)) (q (w 0x104406e884b144a 0x211c1248c730b2e 0x1cac157883f108a 0x27c02681410eb2) (w 0x1ac00e81010d32 0xb346ec87b082cb 0xabc48882c509de 0x59400e81410d7e))) (q (q (w 0x1ac0b2804d0146 0x197c02681650226 0x13603581010d5e 0xec4208837716fd) (w 0x212c12488450816 0x211c023801d12de 0x24cc2fd85f6808f 0x15346cc815319fa)) (q (w 0x20fc3ef884b144a 0x1ae0a087490e56 0xd7c21984770a01 0x1264231806b01ba) (w 0x2cac3bf852907ae 0x210c203883906e6 0x21144238597055e 0x1b400e81410e56)))) (q (q (q (w 0x3714119406b808e 0x17ac3768d290baa 0x211404d86d5005e 0xa7437640a381d6) (w 0x59636280890227 0x28c41c8b2b0efe 0x165c1578a2505a6 0x8e2051c01d108a)) (q (w 0x1dfc11f81d10112 0x82c595840b025e 0x80c06e88390822 0x1abc37a806b0146) (w 0x3542cb872b0e92 0x211402681410202 0x11c0368847003a 0x33fc06e884a80d7))) (q (q (w 0x165c205872b0822 0x7442288430282 0x211c0358249008e 0x106c2bd83fa8147) (w 0x4be2dc8b2b00f2 0x251420e8b370efd 0x16244df846916fe 0x212c5128413048a)) (q (w 0x102c395841101ba 0x92405181410b2e 0x2114423804700d6 0x7415787df107e) (w 0x41c112853c808f 0x1afc27783be80d7 0x11c00e82af0282 0x59e0cb82b88147))))) (q (q (q (q (w 0xba0cbc3150a85 0x44c36a4223844a 0xf9a089c09b003a 0x12143d887b30f32) (w 0xb9212cc31503ce 0x1d6412c426f8282 0x74023826f0282 0x28e02680a30c16)) (q (w 0x98212cca051155 0x12e4162827b8be6 0x1e3c0af87ce853b 0x1e3429b878285cb) (w 0x1f1429b87cc85cf 0xb9e03682e702be 0x1c14508804103c5 0x1b1433f80e7022a))) (q (q (w 0x93c6be814b0c9e 0x224c48883150ed2 0x1d643a486bf0b8e 0x1abc0b241e38282) (w 0x5da0b2c01d0202 0x52c12782550266 0xc5424289110ed2 0x1d643a486bf027a)) (q (w 0x13940014105820a 0x9543c1877502a6 0x52c2c4848508d6 0x4145bf82330a56) (w 0x3ac0f181650226 0x11c2e382af09de 0x1d2439586bf0182 0x40435781410eb2)))) (q (q (q (w 0x146a001c01d0146 0x364430a839309b6 0x88c18a848514ea 0xf400181650566) (w 0x11c2e382af09de 0x28c0a087590182 0x2fcc0464003803a 0x1e44035858a8183)) (q (w 0x304017406b9a1e 0xc0b2806a8183 0x28c00e82af09de 0x2860508c808007) (w 0x822082c4b904f5 0xb3408280a90f56 0x5941628341058e 0xc305804d008a))) (q (q (w 0x742e381410d7e 0x2a3a089c0a3008e 0x8cc32183350bda 0x12e428084db062a) (w 0x48a099c7590d7e 0x2444070859704d6 0x12142e386bf066a 0x48e0a08759062a)) (q (w 0xd041668a3b0f61 0xacc1bb84110246 0x182c02381130266 0x504395804d0006) (w 0x1eca089c01d0146 0x59416282cd020a 0x28c026811300d6 0x5743e840038006))))))) (q (q (q (q (q (q (w 0x3974023406b8f66 0x44e00181410d7e 0x62c024816701ad 0x9041218c3f0cf2) (w 0xc5c36386fd193e 0x2af445983150aee 0x13bc08988971156 0x1abc023804d055e)) (q (w 0x40434c809f0cbe 0x1ec2024c003003a 0xb141668dd90aee 0x7402382490226) (w 0x2222026c0490006 0x57463387b309b2 0x15dc51980450fa2 0x197c024804d1156))) (q (q (w 0x11c05180030202 0x1ec2c34003803a 0x19ac61f82710562 0xb1c0808699082a) (w 0x12613187a0808f 0x89407580e70fc1 0x7541208338809b 0xe240e0847880f7)) (q (w 0x28e2af85410d2a 0x8fc0e88d230365 0x43206bc0b90d8e 0x1afc1988509063a) (w 0x4361a787130282 0x43416382cb1d09 0x3324421819900f6 0x16cc3ef883f108a)))) (q (q (q (w 0x1c4c08086990006 0x140203dc01d069e 0x12645bf823f02a2 0x212c1a483bd11e2) (w 0x34ca086c003055e 0x3ac53984f108fe 0x12e4280839d0dbe 0xb1411f87a11a46)) (q (w 0x2dfc2a184150372 0x50435f810d08aa 0x1ca086c003003a 0x43413980d7062a) (w 0x1ce001801d055e 0x17441cf839d0a91 0x24c036803d0006 0xb3c01540d780e6))) (q (q (w 0x1abc06c8db70be2 0x35c039801d0202 0x36622a82e48057 0xc1cf84550d6d) (w 0x1cc053808f0126 0x1ea015c02b01ae 0x1abc052802b0df2 0x1ce015801d0202)) (q (w 0x33242108427060d 0xd3c3898003055e 0x1cc036802b003a 0x178c6eb836680e7) (w 0x7ec18a81990aae 0xaec0e187f51146 0xac039827303b2 0x1a64357865f0e76))))) (q (q (q (q (w 0xae00e8101069e 0x1ce1ab80e30365 0xcc03dc4110a6d 0xf142628839107a) (w 0x2dfc11f82230416 0x211415783bd11e2 0xcc2049c003003a 0x212c22a8b7f0a46)) (q (w 0x1afc01580030126 0xc9a049c8430282 0x1e8451284b914e6 0x66437882c5059a) (w 0xc15788430126 0x167444640938056 0x1edc1f8839d0faa 0xc00e82af0b6a))) (q (q (w 0x109c29b87a4814b 0x1ebc3d887a90822 0x9bc10580730066 0x8fc16280a50462) (w 0x2d3c0f380b9077e 0x1afc0158003055e 0x40432f81410eb2 0x24c00e80d50dfe)) (q (w 0x2d3c0f380a4814f 0x197c0a087590d7e 0x29606a86ff0202 0xe7c00140d78126) (w 0x1e3c08287b081c7 0x191c22d8916820b 0x19ac0b4804708aa 0xb140718105193e)))) (q (q (q (w 0x12140f383bf1966 0x24c05380d7062a 0x1d6435f802b0006 0x1bfc080865f0282) (w 0x1bc2023c01d01aa 0x29e0cc80938682 0xfc43bf815f0f81 0x71442187090dbe)) (q (w 0xb9206bc003008e 0xdcc32583f10dbe 0x71403688a310d2 0x10dc0e484c481c7) (w 0x11bc1348186820b 0x54428080e11bde 0x1314145843107e2 0x44e173816a821b))) (q (q (w 0x44c1f886850219 0xabc26284110416 0x1bd407181c5007a 0x2802071c10501aa) (w 0x8fc48882cf0a1e 0x50435f810501c6 0x11c00e802b01ae 0x1ec41e40d78006)) (q (w 0x2114421883901ba 0x2e1429b407b80da 0x173417284b909f6 0x1154082821d02d6) (w 0x1b400e81ab055e 0x35c1058047038a 0x212a06bc0030056 0x22ba06ec0d70df2)))))) (q (q (q (q (q (w 0x24c67140e38dfa 0x15da049c19901c6 0x1a6404988a30e2a 0x7400180dd0202) (w 0x1ea049c0d7008e 0xa74379407b8406 0x115445180d90152 0x15dc0538e4c8153)) (q (w 0x2dfc03d80a9193e 0xac0018455073e 0x24c00e81410d7e 0xca015c04701ae) (w 0x2dfc02683c505a6 0xac157884b077a 0x1abc0a087490d7e 0xc06a86f50202))) (q (q (w 0x47c0014047814a 0xabc02385a9008e 0x11e00181410d7e 0x1e840af83f10f81) (w 0x13608282630efe 0xabc17283f101e1 0x5aa049c2cf007a 0x742e686470142)) (q (w 0xdc409286e08143 0x11bc134818d042e 0x38415c8def08f6 0xfc41ea8cc10a02) (w 0x10b414580930142 0xabc08284c50822 0x1b9432f87590356 0x306c01e80d50dfe)))) (q (q (q (w 0x1afc488823f038a 0xb3c12d820b0282 0x11c357804d062a 0xac00e80030202) (w 0x5841f887b6809b 0x134082879503ea 0xfe2026c0470006 0x31e43bf40a19b8a)) (q (w 0x1f042c4815f047e 0xac16983f116fe 0x40435781410e92 0x1b400180d50dea) (w 0x852052c2cf008e 0x1e1c18b80bf036e 0x82c0ed8c9f0cd6 0x24c3c1877708c2))) (q (q (w 0xe1c20884370516 0x121411f8247098a 0x29408583151222 0x5043ac86bf059e) (w 0x35437281010cbe 0xac026804700da 0x1e52023c003003a 0x8fc12384c5086e)) (q (w 0x11c42588af0aee 0x11e001801d009a 0x12e416680b90f41 0x124426a404d8a12) (w 0x740158c1b008e 0x13401140938006 0xfa451f828b047e 0x157c00e80930602))))) (q (q (q (q (w 0x136001802b008e 0x124428b842717f5 0x13401e84d505a2 0x74023855f1836) (w 0x1ec2001c0030056 0x2e200ec78f02c2 0x163c339402b9afa 0xf2c33e40478136)) (q (w 0x1b52017c03d005e 0x474090404d8dda 0xc4c3178117104e 0xc40f80190f7e) (w 0x82052c6d90127 0x182c20b40a78db2 0x35e05284068153 0x1b3a06ccd3b138d))) (q (q (w 0x1934346805d0b5a 0x88c0238b7f01fe 0x29406b83eb0136 0xbe052802f00bb) (w 0xc4c41880c10b5d 0x24c40f80190f7e 0x10a42b740a58006 0x8fc12a86250efa)) (q (w 0x3242008415058a 0x643df83131062 0x294001809b103e 0xa1c2fc8b88814b) (w 0x209c2cb811d09c2 0x24c41780a50416 0x20c400c87bf0626 0x1b64049c003103e)))) (q (q (q (w 0x19a41c586d6814b 0x2342438267034a 0x181411d84a703d2 0x6a4052809b047a) (w 0x29c046c02f0126 0x26c02640938006 0x840d48093009b 0x236001802f011a)) (q (w 0x45c049c0c91249 0xf22052c003011a 0x26c1fa8a2b09a6 0xc052808d0192) (w 0x1efc1da827e814b 0x209c213801907ea 0x207c052809b0416 0x1b64052c08d0006))) (q (q (w 0x29c02383c8814f 0x17141a94047814a 0x26c30240a78cde 0x1812053cbab014e) (w 0x45c04d823d173a 0x23402e80470352 0x109c1cc4047814a 0xdec053868e80bb)) (q (w 0x23401781a90db2 0xc0238021007a 0x45c0d4804c811b 0xc0238021005e) (w 0x2814418402f811a 0xc40f8021008f 0x28343f0404d805e 0x3fc01c80f5005e)))))))) (q (q (q (q (q (q (q (w 0x23602680fb009a 0xbba052c0bb0325 0xe407a80a781f6 0x2ee026808d007a) (w 0x3a32060c2591089 0x2b8c03740d79a3e 0x22246d487b280df 0x35c2c7806f140a)) (q (w 0x35437a80f501da 0xbc02680ff0036 0x1f54591815880df 0x212c459824913a2) (w 0x1f82037c02f00de 0x77441f8843014a 0x30414a81ff1212 0x28cc113855b0a76))) (q (q (w 0x1c40458091080a 0x40434c80bb00de 0x3ec026406f805e 0x22c05b406f80de) (w 0x3b457140a580e2 0x3064238559016f 0x3040018a0502ad 0xbc03780bb01af)) (q (w 0x2fcc5b7406f809a 0x3d400e870501bb 0x251427a40e381da 0x16342518a2e81e3) (w 0x35e2085c1591646 0xecc08582b301ba 0x3c464f833d0626 0x3b40ac80f5022a)))) (q (q (q (w 0x1bc01780e300da 0x1c8a06ec0bb009a 0x38c06e8091014a 0x13403781010d32) (w 0x13407d802f0176 0x207a037c05d009b 0x1340178003054a 0x109c46887228177)) (q (w 0x1e6a06ec0bb009a 0xf1407a801b0afa 0x109c271810b87e2 0x1340a0806f0122) (w 0x32cc3ca410d8176 0x374037808b021a 0x1be01781410d7e 0x105206ec4830099))) (q (q (w 0x2794085824716fe 0x212c21380dd0122 0x1bc0a0804d07e6 0x372086c0bb005e) (w 0x198c3ba40dd80de 0x50435f82dd000a 0x2ad42d58794823f 0x3a9c25580368243)) (q (w 0x47c752839d124a 0x24421381210216 0x43406e80710116 0x1340a081010d32) (w 0xde017806f0176 0xde01b80fb0175 0xe400187230041 0x1c0a037c037007a))))) (q (q (q (q (w 0x3d418a85891d1e 0xe1c57e82c9047e 0x3ec0378427124a 0x8401e804d0072) (w 0xd9201cc003006e 0x24942818be1075e 0xdc01e8039084e 0xc3c12f4037809a)) (q (w 0x4041d885590d32 0x3d432940398492 0x1362c7803701f6 0x1be4e884270991) (w 0x1efc18983b11062 0xbc001881f0032 0x78472f85de8177 0x20fc423883d0492))) (q (q (w 0x3b43d940dd8fbe 0xb742518344821b 0x281422e810d062a 0xe14317801b01ba) (w 0xdc2ba852d005e 0x2b8c1dd40dd8176 0xf1c3cb411f87fa 0x3d417741238f52)) (q (w 0x37421388d1024b 0x37608b80bb01f6 0x128c0ed80390219 0x108c206410d9c96) (w 0x3b40864133850a 0x1c4099836b160a 0x110c75080c10452 0x1a6439d82750a22)))) (q (q (q (w 0xd3c00d818d0dea 0x5142b980d50202 0x14b40178003009a 0xdc06e837b039a) (w 0x2dfc08f404d8176 0x3ec2c7839d0216 0x3740a083c9084e 0x1292060c0bb009a)) (q (w 0x30401b84270736 0x13606e83c9009a 0x13406e80d7005d 0x132420a404d8176) (w 0x109c60d84b116fe 0x13601b80dd009a 0x109c07d88d10699 0x212c0178a051166))) (q (q (w 0x2ee001804d106a 0x39c42c785191985 0x263c11f888d058a 0x12c43ea89d1104a) (w 0x109c0a086bf06fe 0x300c03881208183 0x22cc21380c1081a 0x2ad408080390d32)) (q (w 0x20d444f88010176 0xbc001804d1096 0x194a01cc0370a5a 0x13607d80f5184e) (w 0x48a050cb7f0141 0x2840ae80bb81da 0x18bc08b856d00da 0xc01c8021009a)))))) (q (q (q (q (q (w 0x363415440c1806e 0x304425888d0222 0x18bc08b806d009a 0xdc01c80030042) (w 0x3a452885908183 0x234404582ef035a 0x304213805d070e 0xc01080fb005e)) (q (w 0x1832060c0370072 0x211c12485790b2e 0x2c4c64f40d7908a 0x2dfc06b80e3014a) (w 0x1afc39587590d32 0xbc07d81410202 0xc010804d0182 0x1eda060c0370072))) (q (q (w 0x3043ea815d01da 0xc01c8021009a 0x2440924037806e 0x8407d803700ba) (w 0x1aea01bc0030072 0xa54069403986f6 0x1762c781ec809b 0x109c5388b590881)) (q (w 0x1ccc1ca8c0e8183 0xc31440d38936 0x11c40f40d7805e 0xa3401b40478006) (w 0x35c40f40dd805e 0x2b206bc08d0006 0x163c1798b7f08b6 0x1ad435f80f5141a)))) (q (q (q (w 0xdc06b80fb005e 0x11c01740ad81ba 0xc0f2815681af 0x234074c037005e) (w 0xc049408d815a 0x173c6614093811a 0x109415185e70362 0xbc46880ff16fe)) (q (w 0x24c07d8455084e 0x3041e4808d006e 0x1efa049c08d006e 0x1154001881f00de) (w 0x330a037c08d006e 0x2fb451586a90c3a 0x2b7c4e0832b14c6 0x45c105844d01fe))) (q (q (w 0x109c049806f01f6 0x1be01b802f011a 0x2441e68d3d0321 0x1f44368811d09c2) (w 0x2dfc1d881071112 0x37431780fb005e 0x1bc293801b01ae 0x23601b82f3006e)) (q (w 0x2dfc1e483b100b9 0x35c07d808d05e6 0x3a202ec037005e 0x39ba02ec05d022e) (w 0xe45788265135e 0x2cbc2af802f06f6 0x1bc21383a708e6 0x331a01cc05d006e))))) (q (q (q (q (w 0x99470d81bf072a 0x8c2298e6f0b22 0x157c59783a70072 0x1bc4c4805d084e) (w 0xaca011c037005e 0x18bc179845b0982 0x45418a8c9e8073 0x1a6407180a502b2)) (q (w 0x80c01c80fb0202 0xdc01180030042 0xb44195402f805e 0xe7c49284d5096a) (w 0x3ec017835b084e 0xdc011803d0042 0x7cc11c40238006 0x8fc1628671011e))) (q (q (w 0x8c6498838805f 0x25416f81c6806f 0xe635e8671034e 0x1efc3ac84db1ac9) (w 0x6441a86b5083e 0x212a02ec003103e 0x23ac3ea406f81e6 0x11f44f6834a811b)) (q (w 0xd44472854d190e 0x24450387948123 0x1bc317819b0056 0x17407f801b0046) (w 0x1f8c68f852880df 0x3ec07a81370d7a 0x6c03786c501da 0x1be02e802301fe)))) (q (q (q (w 0x1dfa048c0ff00b9 0x212c41c88430d2e 0x17f401340938046 0x3994514402790c6) (w 0xe0c01383730ac6 0x24400d80ed014b 0x8c03780d50dea 0x254368406f80ba)) (q (w 0x246083866f0476 0x6c0768e610a51 0x8c435805d01fe 0x17603788b3114a) (w 0x12a42ca844509f9 0x95a037c34f0e76 0x1ad403786bf0eb2 0x3fc317881f19aa))) (q (q (w 0x17401180030952 0x81c16a867a80df 0x2cac2848415033a 0x1dfc12a841b137a) (w 0x31430386c50f42 0x14c407d854b0aa2 0xdcc31781f71992 0x1f7c41f881f1072)) (q (w 0x24dc4db80230006 0x14d2056c35111ca 0xdcc317898f19aa 0x6406488230f7e) (w 0xd4447280230006 0xf5a060c1010d92 0xdcc359852b0bae 0x4dc3f1870516fe))))))) (q (q (w 0x3ec07a81150256 0x1e0a062c0230d8a 0x53206bc023140e 0x29fc28180ed06c6) (w 0x376275812b0c2a 0x1dd42a785b70911 0x93c12a85310f12 0xac20a850b04a6)) (q (w 0x1f41b980dd16fe 0x30431780c501ae 0x2864472801b015a 0x1bc0a0875906a2) (w 0x37c02300ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1116995521522630702),(1,1523767),(2,1441218405171699737),(3,1441182120482643985),(4,522480784801194034),(7,8892371074009248358446),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(12,12215099446),(13,14362820694),(14,1053925885352951841),(16,12214255649),(17,1695930),(18,126455045496879),(19,6937198172229635169688718655807566),(21,8633724806971932500000),(22,8523413693231168536719),(23,8670793953643472494638),(25,14362787926),(26,1630431714076123171),(27,1053944572620955691),(28,75264118597523577938690094),(29,8523359635189950996526),(30,1761313),(31,62871522002217068389302406),(33,9187316318854703898670),(34,16711393425),(35,1080966177364500512),(36,837753103238774817),(37,132503030833198),(38,7464223873909345674024313214599202),(41,596756921264649077257536913440),(45,14429650968),(46,74962256289192566011052064),(47,61057284817148273964965934),(48,136901748514995),(49,5050916748230382704389428429045792),(50,85771571142672),(51,15827788350436206567450),(52,14429937710),(53,1080949682677350433),(54,704545),(55,4868347823490023507346247641317408),(57,75264524637596469849096238),(58,995415378846400626),(59,842272646657892496),(61,75264266383184935740981281),(64,1080966727187955758),(65,6936786505969716887691),(67,1040428280677720110),(68,9731956782),(70,9150287688076464881681),(71,9597706286),(72,1080960678733152302),(73,111230326025536622551769146),(74,9597673518),(76,74961924054142260064706606),(77,13892706350),(78,7600707155339020124207),(79,166042362306595),(80,8043618171438083498042),(81,9187564043226314096687),(82,6937198172229635205747204971978839),(83,136351723962506),(84,616566683747210250740216283168),(85,644071375254192175),(89,3506223),(91,1116994974450663481),(92,3959816224),(93,539797171240602318920810455064),(94,9187519004480456212649),(99,66498742345067553988214924),(100,119309226369078),(103,9187559539076394303699),(104,6973711529760827613230),(105,75264524642086325446869106),(106,428),(108,579425459663930110096941596806),(109,321),(110,8855423556960958783632),(111,6899897521421925163148),(112,3758546994),(120,6862886936934072401953),(124,1532018),(128,432),(130,16174424110),(131,16107331696),(132,1657386792527921199),(135,8892366574258851520558),(137,569518312129205122825842196513),(139,1925234),(141,132505580797976),(144,747790745763099768247554531342),(150,11142482000992471924750),(151,911224825362320089969479507985),(159,544998784414605372),(160,413),(161,2028456387322359838346022978994186),(163,916150590515426508145647042576),(164,6715317436811498143776),(167,8855274910680699306016),(170,684626315781218328),(173,792727004046802990),(177,4280162589091381600285),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(186,18943669410320545996094440448819847202),(188,92918531571846),(189,95117554827398),(190,99515601338502),(193,100617260679225),(195,1099004767009914994),(196,9150670554527729844392),(199,102815948431406),(203,3959881760),(205,8486150854381987651616),(207,411078048925822023393198867443441444667426),(208,100616656707630),(209,75264524642109967228846195),(212,127005875298350),(213,416),(214,127005942538378),(215,819747502366441519),(216,1035920284480225327),(218,8892384585907574980655),(220,32989040082969),(222,6641602578040793202721),(229,1116992773347049504),(231,128103306305670),(233,579425459220892948674533580814),(239,13892821145),(245,1058441029919817774),(247,102815813951534),(248,1360113478899384334),(249,129204093018158),(252,75264524655616365983866994),(256,114859759901112006355673120),(261,1794162),(262,103915459821614),(263,14228750536),(264,14228791503),(265,8080651302515938771098),(267,66498447057536491931697290),(268,1121528813870096557),(269,810745249437671470),(272,3288653839),(274,10537230382),(275,1360113478899417102),(277,175925618933792),(278,75264524655623515695046702),(279,97318255845422),(282,127248593081348227167084599),(283,96768433111086),(284,96768432914478),(286,93469629595694),(290,13577348635934796931113),(293,7018293144695921571928420030791706),(302,132503030800430),(304,136903694909585),(306,797231703320035375),(316,827016490425814930981164548110),(321,129205166727214),(324,56826413423925238221193362),(327,544998783004925981),(328,702645112874147868),(329,175925887369248),(331,684626311486234648),(332,9150620991289979502638),(337,16711885004),(339,8117522241875204046988),(340,517964540790104090),(342,517976086736068650),(345,85772108693537),(346,1396146674501828646),(347,103371644061222677013790807),(348,170428060852262),(356,14564294809),(364,1085496714423746606),(370,1053928084376207393),(373,9187564043225978830963),(374,1441182670238515217),(375,1116993322700849286),(377,16711803037),(378,1085487371393810546),(381,1414163272303001626),(383,16175038676),(384,1121528813869965426),(386,1053928081825964123),(392,1085462629361762350),(396,14832836817),(397,57493857411620293063866376159171895322),(404,12685099164),(407,175925887434800),(409,3221487645),(411,1072111691360831840131811246127),(419,175925618802717),(423,420),(424,424),(427,1121528812326428718),(428,66528171745309),(431,14228791441),(432,166029410197518),(436,614090803152112627430698958880),(438,4243215057748501389391),(443,16711811229),(445,15705333875),(446,127005002620974),(448,132505044328583),(449,103372308143979643743690822),(459,10537345169),(462,16175030425),(463,16712081627),(465,72542412068318283310170144),(468,544961395582771217),(470,247723820176318481),(472,62126433886240),(478,1441218405239021600),(480,14832853192),(482,16174997661),(484,128657491705971),(487,12322933991431280402446),(488,12618694462033774927963),(490,14832697501),(492,2028471242300452216018334853971974),(494,517972787932479526),(495,136905641074802),(496,14496800913),(497,14765686929),(498,9187564034978970435768),(504,16174522521),(508,66528171753532),(511,508965587066945553),(513,109412029908202684592807978),(519,136905372590233),(522,4026925088),(533,9187514494833112236232),(535,102265050824736),(542,26391433527334),(543,98967590600871),(546,136903225057395),(549,30789479899153),(551,134704403030131),(553,1085495068377948360),(554,16712081565),(555,134705007009907),(556,648584874647511056),(557,119860660240529),(559,9187564042676223008968),(562,569508639911113083534466506799),(563,8523233532751855820915),(564,2454451369135417437953835462361122),(566,8338887703498350567538),(570,7859263338288086687922),(571,9187559539076595622088),(577,9150670556728431075470),(578,25502195772),(581,188022394642514),(582,188022394642502),(583,14429692049),(586,1080966725309087856),(587,1121523862913581171),(589,9187564043223227007144),(595,579425761341856577560853463086),(601,1040432123062132782),(603,508963937799495697),(607,9187496482082192269426),(608,16711606425),(609,66527433523256),(610,16174940336),(611,4868347819561014724207487043960864),(614,113260167282749),(615,1558295504352788506),(616,11806956639300933353504),(618,16712081628),(630,14497210525),(633,579425459663894030720105799722),(634,837755302798901281),(635,11878752288),(639,886401642377608698104321269817),(644,3758489632),(648,1666451723256750181),(649,16174424113),(650,15705358563),(667,3948067152569081397327),(668,4169428079254035374094),(669,1080943079433035808),(671,62126433763345),(673,4026990624),(681,4169450593402606780464),(682,1080966175620202557),(684,62126165450784),(685,1080943079164600352),(686,62129386946608),(688,75264155630656302175559726),(690,1053928084913078305),(693,1040432126820319264),(694,1117024659453141020),(696,74962293200719305290121384),(700,1441214007192518703),(703,1116992773346951200),(704,63228026224727),(708,4026990640),(710,10537255051),(713,1116978479695863836),(716,481935193209544730),(721,12322888959833724805134),(722,277331515939561726010775109666),(727,9150404794864540024864),(728,131957301805228),(732,1360130521329647633),(733,9187564043223428407342),(737,12684034080),(744,69521278336101100448047162),(745,7708172398803540684155615067988022),(746,10403012669),(748,9150422792220015263792),(754,981870490875019297),(755,1121528812863414441),(756,70730646877534465519370282),(763,279804675123381625397363220514),(769,911198830948968105872728653871),(772,819739804778512417),(778,1080984870674071696),(790,8671005656369452859438),(795,7708172398804352223777078184206395),(798,7708172398803540567059825733099544),(799,113648177331480814831722524),(803,7708172398803540567055427149717520),(804,12683968544),(808,7708172398804647650946117236842525),(810,15089887040847405711394),(811,129203757473838),(812,8486322022506594091054),(813,8634058125027579084846),(814,657603620183785518),(815,3547451),(816,8523413684433464639535),(817,30789479956497),(818,819738704729284624),(819,792727003308638254),(822,80273945772048),(824,828762946549137454),(825,100614844530734),(826,9187564044321865908271),(827,842268247806033966),(830,10335903790),(832,11812266030),(834,136351656902713),(835,99515601379374),(836,102816149495854),(837,1040432130646196270),(838,579425459663930110096673128494),(839,1044962122311065646),(840,828762948562632750),(841,8486331036855090610223),(844,3547439),(847,8486331036855090683951),(848,1441214006319906845),(849,1085468126920122414),(850,1085468126852767790),(853,14497161361),(855,3547447),(857,32989308665882),(858,3383355),(860,3416379),(861,75264524655623515695136815),(862,1035908187906162790),(865,8597218666330316947502),(866,10335952942),(867,3959832618),(868,3547457),(869,96767426256942),(870,132502762119214),(872,1080944184179867760),(873,702641815480746012),(874,13892796462),(878,70730646931628243549503534),(881,8486434621845811585070),(882,3514703),(883,842267148361449518),(884,1711431637659377756),(886,8633913987296629211182),(890,3514711),(895,3514715),(898,1053922586415644778),(903,4169446096401391132689),(916,74962034874235885373218968),(921,1085494518957400233),(925,3449203),(957,96723215973965194959642656),(973,684627416971264024),(1006,819735405792378934),(1009,927821796849270862),(1012,539769061058762446553242501160),(1013,981864992377716826),(1015,4169446096400049102880),(1029,1121499123901980838),(1042,50031738830877),(1123,3449209),(1126,3383599),(1133,132506990542897),(1134,113648177610738079072419930),(1138,3481959),(1141,32438814482449),(1158,282280554095039643588122443794),(1160,175925820325936),(1163,8043708243427744768027),(1164,109962371203209),(1174,963850593868234838),(1175,819733752497750062),(1178,1441184870067208224),(1179,3481935),(1181,3449143),(1191,11806997156850347401248),(1192,3481903),(1209,3416445),(1212,13893066891),(1215,102814740168732),(1216,102814740168794),(1217,14631379100),(1225,114860719424482289627127837),(1230,8486484121853924925523),(1232,1035930179346415677),(1236,128653330300989),(1239,1085496168627806416),(1243,3481969),(1244,131957301846188),(1247,127007553347719),(1251,8634058125027579117706),(1270,1080992567254687822),(1279,9150404814659709632569),(1282,62126366777376),(1288,32989308600346),(1292,3481963),(1296,1085496166949920910),(1300,103371644061172647422779471),(1305,131951059410991),(1311,1085496168627437740),(1324,13872496542762007986201),(1327,136903694032953),(1329,596757829582484924594896044208),(1334,10335953035),(1337,1769677),(1338,136353804820632),(1344,1540287703248683087),(1347,827014676889565655717609332750),(1353,1121528813870080169),(1374,8855491099955487432747),(1375,14698127502),(1389,132505044336775),(1390,8486475169637500305608),(1393,1116994972370288697),(1402,8560329705974331457736),(1408,114856808354500720858873916),(1411,7302553858654636807934968194465862),(1419,1745104),(1424,1117024661197946937),(1426,11806425144171730042905),(1432,136355549880488),(1433,8523413693231168536710),(1435,13892796561),(1446,14020070494802197045277),(1452,1121528812863561843),(1453,36574175471422334782791712),(1454,12765664862997775466522),(1468,12618090917005437362255),(1471,12483526717),(1477,828762946549137542),(1492,14020070494803673833564),(1506,1441184319908610073),(1517,1769565),(1518,12765664863547799822362),(1522,52174511276858908223245567086349860904),(1529,13624287371),(1549,132506856513737),(1558,14698029195),(1570,53198934853679317580349574),(1576,282280555164959807612756787240),(1580,12550643854),(1582,842273196279382070),(1588,761945),(1593,1657386792460615727),(1605,9150512881256066572303),(1608,927827290380279867),(1610,32438747373585),(1614,14698004619),(1615,481918149437284378),(1619,981868287690743863),(1625,1441184319505956881),(1628,59487983428382150590640564383324520527),(1630,12282052694),(1632,117659959230603),(1635,1121528813870399654),(1639,112712559599764),(1642,8634112154473641828406),(1647,119861264679068),(1650,6936818044912748806298),(1658,121510666248348),(1660,1062978720112394410),(1671,1080947483117223969),(1676,9150548930945954291766),(1679,74959009283906837427200087),(1680,74962293200719306162569384),(1682,1080981022584717456),(1683,114912857038895),(1688,14698127495),(1689,65288783417697960520188038),(1690,12282323082),(1699,126454307012669),(1700,10268786742),(1710,62126366629905),(1717,1932094823784333338),(1729,124806650757288),(1730,1117010369292337304),(1745,6899906541816393212043),(1748,12618117945200271351833),(1749,136903225057464),(1753,9150548933144977547322),(1756,8486430115490425069607),(1772,16711614617),(1778,100063209406518),(1786,117110606110860),(1800,10537279627),(1817,12323366350190788861966),(1819,1657386792259280913),(1823,6774938895399978805198602399047727),(1824,69823804974949731310583942),(1835,842273747645841542),(1841,16175005841),(1842,8486466127797655748697),(1847,16175038609),(1869,1116995522328051832),(1870,9150292205975515480184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3ec07a81370d79 0x268420a407d8d8a 0x1f43c680dd04aa 0x8c001806f105a) (w 0x207c00c85d280df 0x197c0a087590006 0x1f606a86ff0202 0x2b63f58b790fc5)) (q (w 0x2b402884f71889 0x3d407f801b0ba2 0x1b1404480ed01f6 0x10c01180d50dea) (w 0x297c28440c180ba 0xdb412a8e370932 0x8c41c883d0efe 0x2b2062c1410e56))) (q (q (w 0x14fa06bc0f5044a 0x38e01187831922 0x2de43e48d5d0f0d 0x31407d80d701c6) (w 0x1f406080ff0036 0x17401180d50dea 0x3fc416407d80de 0xedc2fb40c18006)) (q (w 0x2f1424e84a1082a 0x1ebc4d0848b099e 0x1b140768045022a 0x1fc44218003105a) (w 0x1b240118867111e 0x35437f86f50202 0x30400d899d0336 0x1bc03e88851086)))) (q (q (q (w 0x3274444405d80ba 0x1bd4368808f16f2 0x3fc06a80fb0036 0x20c4083886b114a) (w 0x176011800300ba 0x136c6b5406f8416 0xda406a83b9023a 0x45c413882f0f7e)) (q (w 0xc40f80191046 0x1f6037805d0046 0x30607a8225014d 0x3fc6d98ae30c2d) (w 0x212c421854d01da 0x24d411f8238818b 0x3d409d805916fe 0x40436486c50112))) (q (q (w 0x95432340e98182 0x1b245bf802b126a 0x5043ac81010cbe 0x3a4015c0d50dfe) (w 0x5043a480c50182 0x1f4037805d022e 0x1acc0eb8c5081d3 0x47441282d7099e)) (q (w 0x22ac49a81bb0772 0x211c43588891166 0x15543e8814f112e 0x1b2400180c101d2) (w 0x45c06a86ff0202 0x174037807d0046 0x45c00180a880fb 0x1b42054c07d00ba))))) (q (q (q (q (w 0x3ec2f687050dd2 0x18541d584db0c3e 0xc3466782a3041e 0xb14171854301ca) (w 0x8941bb86711a4a 0x45c01180f5008a 0x56a072c1410eb2 0x1644c180af1232)) (q (w 0x23c36280ed00a2 0x954015877e80b3 0x222431b88aa8057 0x19c402c802b108e) (w 0x150c11f82c501ea 0x12fc0728b7f082a 0x1bc02e81170a2a 0x1d64080865f0152))) (q (q (w 0x1f406a86ff0282 0x1af429b801a8057 0x1c1407f87eb0fc6 0x8941bb841101f6) (w 0x16202ec02301ea 0x11c01540598436 0x3d461680a680df 0x212c05b84c680fb)) (q (w 0x1562054c06f0046 0x5b40b886d10306 0x2de07a8c2d01f6 0x2dc29d80dd16fd) (w 0x396037802b0046 0x210c5718db316b5 0xc4c2c940e99096 0x3a607483b10ab2)))) (q (q (q (w 0x3b407483a31165 0x3d417780ff1c22 0x3a6015806f01f6 0x2a60158a050151) (w 0x2a4079c0b9108d 0x2a601580e91466 0x3a60228b7f0761 0x87c0288e330169)) (q (w 0x2094536807f047e 0x15543e886d1082a 0x211c43588a51112 0x3d407f801b01d2) (w 0x394015804501f6 0x2a41a8893700de 0x14bc25b406f8046 0xf3c29781f0816b))) (q (q (w 0x210c3bf8e3700f2 0x1882072c0231072 0x333c1f680c70556 0x157410783d50a96) (w 0x37642088d251b56 0x2d44d040c786ee 0x38c03c83cf03e2 0x39418980c70eea)) (q (w 0x156c1628a33136e 0x254449b853b061a 0xac054806f06a2 0x1bc51980f30046) (w 0x1b2c6a4402b8056 0x16bc11f86850d8a 0x1efc18984150a86 0xc40f88310032)))))) (q (q (q (q (q (w 0x3045bf856a80df 0xe8a03cc06f0056 0x30403c88b301da 0x9541ff406f80de) (w 0x8c41c877f108a 0x32c365865c80f3 0x1df43628089010e 0xc4c20a823f04aa)) (q (w 0x207c41880190f7e 0xb2043c02b0006 0x89407f865d02e6 0x6a407d802301ea) (w 0x1afc2688b7f0153 0x2d601580870282 0x129c02f86c504cd 0x158404786570dda))) (q (q (w 0x24407d80ff0da2 0x21c0d480b5020e 0x17e015802300de 0x28145714047808e) (w 0x17c023855901da 0x3b400287b280df 0x2e2002ce110fa2 0x1b42043c8471466)) (q (w 0x1afc04380fb000a 0x22cc08388470282 0x1be023805f00de 0x2463bf812f1089) (w 0xb1407480c716fd 0x9241d88559061a 0x2d6011805f00de 0x14408b84671889)))) (q (q (q (w 0x29b411f8abd01da 0x105441282c500fe 0x1f440a788890da2 0x11405b80fb0aaa) (w 0x2d44238107010e 0xac02f804700de 0x1aac1e085008057 0x12d41e083e2808f)) (q (w 0x20e2023c047095e 0xfa02fc0230122 0x33e42d889b906ba 0x19cc5f981f300a2) (w 0x3b436280fb03d6 0x264c2f2406f8112 0x1ae44b980c50ada 0xd3c0d586ff118e))) (q (q (w 0x1f406080ed01aa 0x21e001802b0042 0x83c15f847508d9 0x29d402c89830dda) (w 0x2dfc19482fb04d2 0x21c0d580f10d72 0x145406082ef00fa 0x22407a811500de)) (q (w 0x3ec01e86c501da 0x166001802b0042 0x1a7c1618025015d 0x15e435982c504d2) (w 0x3c40a086bf0baa 0x29b402880ed022a 0x3ec07a82ef00fe 0x164001802b0042))))) (q (q (q (q (w 0x1ec416e8910804b 0x3b41594059915e 0x84043c0c100df 0x246012802b0006) (w 0xac057c0ed0041 0x153425b40b58006 0xb743d787730f4a 0x24c71f80b51222)) (q (w 0x5044db89370d7e 0xac011806d06a2 0x9604880251466 0x24607a8e1105dd) (w 0x22433986570dd9 0x282049c6c50352 0x15b40ae86510176 0x6ac37f86b912e6))) (q (q (w 0x244036811701aa 0xac010807d01f6 0xcdc02c40a18006 0x4042c486bf058a) (w 0x13d45bf80b78282 0x24c05080b50492 0x8401280fb0122 0x2cc2050c0030056)) (q (w 0x152c2ec82c508ce 0x18bc1c1836b0a8e 0x8403680d50dea 0x16205dc0030056) (w 0x63405d805f03b6 0x1634038812d044e 0x1afc15980f505de 0x5044db8951126e)))) (q (q (q (w 0x21c51980fb06a2 0xac0018021004a 0x2da012c0b50142 0x9408b8079062a) (w 0x2840438a33016a 0x96001802b0042 0x3ec36880db0009 0x8408388b3108e)) (q (w 0x343a002c0030056 0xac010800501da 0xaa2002c0250006 0x1794012c58118d2) (w 0x3d45c58a6d022a 0x3b4022804700da 0xc010800501f6 0x2de44d040598056))) (q (q (w 0x15e427a85e51922 0x1afc06a86f50046 0x311202fc06d0282 0x3d409d80510436) (w 0xb7c02f86c50112 0x11c02c82c505c2 0x1407d80ed008a 0x16601580030042)) (q (w 0x73c257835f0161 0xfa02fc6210c46 0x17c1ef835f1306 0x2e2c03f8a6d00a2) (w 0x3b4022804701ea 0x186c130403f81f6 0xaf40c3405187be 0x16401f8051019e))))))) (q (q (q (q (q (q (w 0x3b40358047007a 0x1402280030042 0x45401240518056 0xb140d6802594da) (w 0x50435f85790bca 0x24c076804700da 0x1145bf80030042 0x27c0ba856480b3)) (q (w 0x9242bc86bf119a 0x45c01f82c509ea 0x14b40498b7f00b2 0x114076806b00a2) (w 0xac00280030042 0x49c07d8b8a80a3 0x10e41ea83ed054e 0x349407a84c11b56))) (q (q (w 0x35c01c405986ee 0x3d40368023044a 0x39201cc0030042 0xb14519832f062a) (w 0x144001802100b2 0xd4449b8951136e 0x1401581410d7e 0x3ec01c405f8046)) (q (w 0x8402880dd00be 0xac06a86f50006 0x17201cc0050046 0x165c2a9405d822e) (w 0x104403d801d062a 0x28cc02c82c506ee 0x1304687803900ba 0x84002802301ba)))) (q (q (q (w 0x45c02880030056 0x1442608d0f0072 0xc0158021000a 0x1ad435f89108073) (w 0x130402480a91466 0x140288059058a 0x8c01580030042 0x14426082b30072)) (q (w 0xc0158021000a 0x150c2598414800b 0x360a01cc3130057 0x6a4021837b05b2) (w 0x207a021c68f0b76 0x10c002800300c6 0x15c2021c0050abe 0x32543e740518d9a))) (q (q (w 0x322c090405d8f1e 0x3244508405f8046 0xde0118037122e 0x1052031c0fb0121) (w 0x13c45bf83ef11b6 0x39bc03e8063162e 0x1421b85050192 0x1a140a4406b8006)) (q (w 0x1e6001881f0032 0x34c417780570425 0x2afc28182ff0a02 0x169202bc12b01ea) (w 0xa3c32084e509fe 0x1dcc00d824d0bde 0x3fc3d787990f4a 0xb6c16e8ae30522))))) (q (q (q (q (w 0x150c20a802b05ae 0xd443ac88e516fe 0x1ac2d980230282 0x141ce80790182) (w 0x14275805680fb 0x105416e829680af 0x15c0358b7f0a86 0x141ce807900fa)) (q (w 0x88420c85a280fb 0x22bc28583dd160e 0x6c1b987190c5e 0xb5407f88a90caa) (w 0x24dc4728251049a 0xd4447585430056 0x21bc400889f0b66 0x1edc03587950046))) (q (q (w 0x1e406087d50626 0x1f44258005073a 0x15c123808c80ff 0x1f4425879500fe) (w 0x141ce806b00f2 0x1efc3ac8b4c80f3 0x6441a88270d6a 0xdb203ec003103e)) (q (w 0x1fac3f186bd1a3e 0x3d407d82250036 0x1401183f1078a 0x18f4571407f80f2) (w 0x2dfc2a182dd01da 0x1bfc03f81010cbe 0x1f40a0875901aa 0x3045bf408780f2)))) (q (q (q (w 0x1e403e80870056 0x197c37f86508057 0x40406a87d50eb2 0x1e403e807f0282) (w 0xe43ea407f8056 0xac425807f0182 0xbb2015c07900fa 0x1dca01cc77f15c6)) (q (w 0x1afc0cb82dd1966 0xfc403fc0390282 0x50435f806b000a 0x58c3ba40878056) (w 0x91c3bf878708b2 0x6c0438b7f082a 0x1f4015806b01fe 0x3b401c407980f2))) (q (q (w 0x1e1c41287748073 0x1f608086990b72 0x1e5412380b91095 0xae015807900d6) (w 0x19b41f881610f35 0x1407a82250cba 0x1ae001802101f6 0x14035810500dd)) (q (w 0x1ae001802b0042 0xe0c51483731cc9 0x50c3d24027804e 0x36a413b84df09ba) (w 0xc5446e80090c86 0xd841c180230bde 0x1d243ac8699090a 0x2cc0a081010dea)))))) (q (q (q (q (q (w 0x1042c68071062a 0x3ec04882ef0092 0xfc407a806d007a 0xac0108057000a) (w 0x3a72004c06b0006 0x1edc0b0879501f6 0x1407a83f10012 0x26001802b0042)) (q (w 0x10600180af0055 0x39bc26d8b7f07f1 0xac02082b3000a 0x3ec01040418012) (w 0xe7432840578006 0x1d6437f865f0f6e 0x1ad4059810102ba 0x24020884b0faa))) (q (q (w 0x26002802b00d6 0x1e943d48b790f5d 0x35437a82b68057 0x2422a80048083) (w 0x7c1b783d880d7 0x176c29885850402 0x18bc66a882f0a66 0x209450888270232)) (q (w 0x17b42a586c303a2 0x286439d86230c4a 0xb1435f875911ca 0x5041a8834f047e) (w 0xc4c41684150a86 0x208c06487bf0086 0x207c3ed88290042 0x130400fc0230006)))) (q (q (q (w 0x12021c00900d6 0x150a03cc009073e 0x3d45bf8415005e 0xf24004806b003e) (w 0x414159401f80f2 0x1ac002801f005f 0x398c3be401f8086 0x1efc1898415048e)) (q (w 0xc40f80210192 0x10e00f806b000a 0x188c34982a108c9 0x10203cc0050bce) (w 0x8c03c80878932 0x24607f8042811b 0x1e41b984990919 0x91c162878d0f06))) (q (q (w 0x6c5bf84150a86 0x10c03580470122 0x7c00480d50dea 0xdc41c40478046) (w 0xb1404640378046 0x3fc00d8b7f0a86 0x2400f806b008e 0x94369401f8086)) (q (w 0xac15985e502ba 0x3d402b80d50dea 0x7c03684c1073e 0x1400480230086) (w 0x33d4229401f80d6 0x157c26a839f05d6 0x14004806b003e 0x141ce81ca8013))))) (q (q (q (q (w 0x207c00c87bf0626 0x2a0400d401f8006 0xb5c48682f50186 0x1acc37a81fd0376) (w 0x47406a84150a86 0xc4c00f8827104a 0x20d441680190f7e 0xc40f88291046)) (q (w 0x6e00480050046 0x17a012c0090415 0xfc4060806300fe 0x40434c81410d7e) (w 0x240028043822e 0x68402840478036 0xb1434880f50ce2 0x2dfc20a8543047e))) (q (q (w 0x6c0238005022e 0x76c03e40518012 0x50435f803900ba 0x3b425e4037806e) (w 0x1d42828b1719ea 0x14401b8e6f086e 0x45c0118025008e 0x6e00280090036)) (q (w 0x166201cc009022d 0x11e00c87bf023a 0x208c00f88271bca 0x240118003103e) (w 0x240028043003f 0x6c00480530087 0x105200dc01f000a 0x2dfc00d80370a26)))) (q (q (q (w 0x7c10581170086 0x296200dc009000a 0x91c48687730bf6 0x2fc1a082430482) (w 0x1b1c2428c9f016e 0x1d243ac869900be 0x8403681410202 0xc5400e81db0006)) (q (w 0xfc406080630092 0xc00d8021022e 0x361200fc0050012 0x8401e843701da) (w 0x6c00f89830006 0x7c0378005004a 0x6e001801b0042 0x209c01180471045))) (q (q (w 0xe4417881f004a 0x1a94009401f8006 0x3d433840138d9a 0xb1422a842e8047) (w 0x45c0fc80130046 0x6c004801f0416 0xb8c22a802f000a 0x82c0fc80130046)) (q (w 0x7c0048005022e 0x1e245f2402f8036 0x904123865f03b6 0x1054080805d0376) (w 0xfc3bf40378a86 0x150c20a82c5048e 0xbc00f811700f6 0x11540128b7f0012)))))))) (q (q (q (q (q (q (q (w 0xfa01cc0050036 0xde2a18037058a 0xfc282861d135d 0xdc26a806f086e) (w 0x7c08b80030072 0x11545bf8009005e 0x34a001c0050036 0x940fc80030602)) (q (w 0x2400d801f022e 0x163188003800a 0xa004c6330005 0xa04001401b84fa) (w 0x961918002803f 0xa017c1390005 0x4a40014037826a 0xfe18480028073))) (q (q (w 0xa021c1310005 0x3e400140478616 0x1460c780028093 0xa029c1ef0005) (w 0x26040014057864a 0x17e62e800280bb 0xa031cc590005 0xa24001406b99ca)) (q (w 0x1e6344800280eb 0xa03dcda30005 0x3a6c001407d8cee 0x2364bf800280ff) (w 0xa048c4950005 0x34400140939526 0x20604080028143 0xa054c80b0005)))) (q (q (q (w 0x1b8c001406180c2 0x2c61418002815f 0xa03bc0770005 0x400140b58532) (w 0x2de37380028003 0xa05cc10f0005 0x264001406980d2 0x2ee4bc80028133)) (q (w 0xa01dc03b0005 0x37c00140bf9cae 0x20c429f877c8007 0xb840d080a88187) (w 0x209c2018822818b 0x32e444440c7905a 0x27b42f440cf90c6 0x2e43618a3e81a3))) (q (q (w 0x364018865a81a7 0x14057c0af0136 0x2ba06bc0690012 0x2c431640af80d2) (w 0x16643f140b1815e 0xdc08a808d00ba 0x2b435e40d98086 0x1401f86dc815b)) (q (w 0x14c69a40dd8012 0x37e324804680a7 0x1e603c8061047e 0x222444282ad110d) (w 0x1efc190829281c7 0x31c41740e58032 0x36e06d80e4818f 0x1f8a074c2cd0455))))) (q (q (q (q (w 0x254543802701ce 0x56420880710002 0xcc034867d0a0a 0x35437a86e5015e) (w 0x24078c069000a 0x4545ed82a881e7 0x2bc067803301e6 0x24002835111ca)) (q (w 0x8d406440cf80d2 0xcc1a780cf0932 0x5f2067c0690012 0x15fc28489ff01d6) (w 0xfc069823f04ba 0x2e400280370086 0xfc04380f0807f 0x1401980af019e))) (q (q (w 0x1b4201fc0690012 0x19b43f186bd0a72 0x122043c071012a 0x1c429c403f807e) (w 0x19b43f186bd0da2 0x39c075867d02b2 0x5e41f881bc815f 0x39c057868702f6)) (q (w 0x1b5436280690066 0x33e33e8159012a 0x33c00480270091 0x56400080d50dea) (w 0xfc03480330daa 0x3542218066804f 0x3ac02e87050fc6 0x45403480330092)))) (q (q (q (w 0x2c401b8043000a 0x12201fc027005e 0x2c406a86f5014a 0xcc01f8027005e) (w 0x6e40aa402780d2 0x19e0348cc0807f 0xac11f80e901b5 0x1bd4019865d0d02)) (q (w 0x2408086c901aa 0x2c6033806901ae 0xcc0578067010e 0x351a033c0d700d2) (w 0x38c06881b916f2 0x19640e8802b018e 0x286406a86f500c6 0x1a401980af06a2))) (q (q (w 0xc340dc80c2810f 0x1bd4066802b008e 0x165c27981d101aa 0x41c043807103a6) (w 0x2bc3628067001a 0xcc06b80050012 0x1d2033c04900d2 0x5f4043c0b7065a)) (q (w 0x115407380eb0cfa 0x2bc0588048815f 0x2c601380670172 0x2c404a8687010d) (w 0x19c05c802708aa 0x8142cd87e8810f 0x100c279826d032a 0x133407082b90a12)))))) (q (q (q (q (q (w 0x6e416689a91a8e 0xac06384a1093a 0xcc32c81d10082 0x40435780d50dea) (w 0xae03483511432 0x25626681b90f49 0x8fc117801f01bd 0x2e41ab8073002a)) (q (w 0x2a1c04a892e802b 0xac03880150822 0x11540578087001a 0x1b9403380b90092) (w 0x1a406b800901aa 0x374006c005004e 0x136c154805c802b 0x45425c850101d6))) (q (q (w 0x2d741dc8304803f 0x329c1a3402b8552 0x25401580678f92 0x40436480d50dfe) (w 0xcc125801f00e7 0x35437f8039022a 0x14006802f002a 0x360248069004e)) (q (w 0x1dc18681d100d5 0x2a1c67a8b0101a2 0x1404208843909b6 0x10424c850514e6) (w 0x1d6406a86e50066 0x182403880490282 0x1a436280cf02b2 0x1400480d7001a)))) (q (q (q (w 0x136c1e88500802b 0xcc00f85e50552 0x7e01c811500d2 0x1bd400680150092) (w 0x56013800901aa 0x41400f80cf0565 0x1bd400a804908aa 0x9c006800901aa)) (q (w 0x28402b8266801b 0x105411f8d20802b 0x14c006401f861a 0xa4c16e8154804f) (w 0xc3406082b30a86 0x1b140768081008e 0x2d400681010d92 0xb0411e4077804e))) (q (q (w 0x9c03b80bf011e 0x1a3203bc00d01f6 0xdc017806901f6 0xdc02180a68103) (w 0x7a03bc00d00ee 0x3b402380c10566 0x9c35180050d8a 0x2fa00fc00d00ee)) (q (w 0x3ec00f801b0026 0x24b2009c077001a 0x1bfc07d805d0636 0x10c002808101aa) (w 0x1240098115006e 0x8a009c069001a 0xacc2a18079058a 0x3b4023830d002a))))) (q (q (q (q (w 0x4c06280530d8a 0x184006401b801a 0x3d40bd401f8026 0x11c01182df065a) (w 0x14c00f801b08aa 0x19f4009800d01f6 0x3ec0568cbc8027 0x20406a86f50037)) (q (w 0x12400980370086 0x360068009000a 0x4e41883bd1165 0x7e02b8025087d) (w 0x12c03580cb0ccd 0x8b4049849b0432 0x34002804906f6 0x9604c80488047))) (q (q (w 0x1aa013c00d00a2 0x5fc3628015802a 0x26c106806a80a7 0x1afc2d7801280ef) (w 0xc3403540138282 0x4e01386c50026 0x5ec03cc0e70565 0x14c00986c50cfa)) (q (w 0x9c1be80690076 0x92009c049001a 0x4e0068013030a 0x34028837d02f5) (w 0x94013c043006e 0x1f2009c00d0026 0x115c27e40258112 0x14e69284af0c46)))) (q (q (q (w 0x188c15c83d1194d 0x39c1748053089e 0x834061808f02f6 0x2ccc0c68009061a) (w 0x24ec06a86f506f6 0xdf403b8005069e 0x14401380250026 0x1a401d818502fe)) (q (w 0xfc20a4053801a 0xad43be403f8186 0x13203ec33b04aa 0x3942848067006a) (w 0xfc4d484cd00fa 0x1d4134810701ce 0x24ec00a8053008e 0x63435f872b1432))) (q (q (w 0x2ccc0a08351069e 0x14b4002837b0012 0xdf40bf80130c16 0x614028802700ee) (w 0x34034803b004a 0x5ec02b80788027 0x94009867d00d6 0x614028802706fa)) (q (w 0x124034800d0076 0x152c68c84c28027 0x11c1348af5056a 0x306c07386850b86) (w 0x141bd81010d5e 0xc44000818500ee 0x1440258237031a 0xaca000c0690076))))))) (q (q (q (q (q (q (w 0x4073806b00ae 0x94011800f02f6 0x5fc02886cd004e 0x1a4006803b030a) (w 0xb2000c0490026 0x1a2c002809b06f6 0x6a4034803b00a2 0x6024800d0002)) (q (w 0x225a006c54b0b79 0x3e28f85210212 0x19d40d88181092d 0xcf423440138152) (w 0x2ea409f83db048a 0x221c1248c730b2e 0x1d643958889111a 0x40434c809f0282))) (q (q (w 0xf41a7873b0a22 0x564014809c802b 0x244592879a8047 0x96021803700be) (w 0x6ba013c3210fdd 0x1e5a016cb33017a 0x253c16687b30d42 0x5bc0b88046806b)) (q (w 0x1400489c68077 0xc604b8031007f 0x2cca025c0a30001 0x170c023404d836a) (w 0x28841c8803e80a3 0xec1238648807f 0x562029c001002e 0x126411a4057810a)))) (q (q (q (w 0x5f4196806a80bf 0x1a6536817b02de 0x40406d86c90069 0x1384013406b9466) (w 0x1de0358000804f 0x19633180650a85 0x10b41f28079858a 0x331c5ac842b15ba)) (q (w 0xdec2548077036a 0x1de0348001000a 0x1dc03ec68500c9 0x1e4203bc00100d2) (w 0xb343318559091e 0x16c03b8019078a 0xd4072405b8002 0x16c08140779466))) (q (q (w 0x140421b847680b7 0x10424c850519be 0x260c1c68661014a 0x10601980d50dea) (w 0x64022805f07c1 0xd3c004837b0082 0x6600080f70066 0x1402d80110046)) (q (w 0x60c02840418002 0x10405f816f02da 0x1e141d487a6808b 0x184023405190fe) (w 0x2a40c6843d03a2 0x14ec284830d058a 0x1e4009405b9466 0xdec02d84550346))))) (q (q (q (q (w 0x74403d40138002 0xc7c2b6819f0106 0xa5418682af0666 0x16c29680a480b7) (w 0x1424028800f0012 0x29b4519809f0a76 0x40434c80d50dea 0x3e07f81410e56)) (q (w 0x91c3b982dd0f29 0x1d2431f80650666 0x154023405b8282 0xb0402d8063003e) (w 0x1443998b3314da 0x24052405f94da 0x1bd4007805100be 0x114536801301aa))) (q (q (w 0x1402080ff06f6 0x3e02080f50002 0x2cdc009c0bb00a5 0x11607b8041801e) (w 0x105401f80ab1a8d 0x1aec332824701ca 0x4179807700ca 0x440078b3706f6)) (q (w 0x1408086c90082 0x349c2624011808a 0x442bf823f1466 0x3e0078b370002) (w 0x3e00780f50081 0x2c00080310045 0x1a2005c00f00ae 0x3b407380eb072e)))) (q (q (q (w 0x11141ea8064801f 0x12e416285010a0a 0x2c00780011bb2 0x6240978b208023) (w 0x13344d48b330592 0x6bc699826500ca 0x614001829b028e 0x1d4134829f0302)) (q (w 0x1cec3bd830d008e 0x1b9436486990e56 0x3540808141069e 0xcc04e8055009e) (w 0x14004837b01de 0x3b40ac80e701d6 0x44005800f0002 0x39c075800f0026))) (q (q (w 0x6430440038016 0xc0ac808b0052 0x6a005c005001e 0x1bd400580f51c82) (w 0x141bd80090166 0xf40008a6d0116 0x2e00181590052 0xacc2bc82c500b1)) (q (w 0xc3408086c91a1e 0xf46608061008e 0x4014809d00aa 0x3e00181590016) (w 0x3304007845500dd 0x5640008029013a 0x3e001803d0016 0x6342cb800d0a89)))))) (q (q (q (q (q (w 0x343c519812d003a 0x7c6fa400d80e2 0x29d4599820f0566 0xdac00687331836) (w 0x330400780a50706 0x13c01e800906f6 0x5640058029013a 0x40434c80b30dea)) (q (w 0x1400081410e56 0x36e2006c00300da 0x141415c8411150e 0x376425c802d058a) (w 0xf4004837b00e2 0x40435780b30dca 0x1400680ed0042 0x400181590052))) (q (q (w 0xe843308602801f 0x28cc00a843904f2 0x1cac05986e506f6 0xb92008c4110282) (w 0x441f8804d0226 0x12642828a730822 0x3b4010800f046a 0x4004834f001a)) (q (w 0xa4038806d007a 0xdec005800302b2 0x11ec108400d800a 0x29d43948319042e) (w 0xf415982f309da 0x3405d80090016 0xea001c0050006 0x77c0bd817d065a)))) (q (q (q (w 0x3405d800301ce 0xca001c1590052 0x9401a80fd0496 0x2cc08086ff0d92) (w 0x2608a802f0072 0xac5ee84e10f89 0x322005c06d0bca 0x117c282803300e6)) (q (w 0x2473784370d76 0x45405986ff0016 0xe4017898306f6 0x3e06c8704801b) (w 0xdc000800d01f6 0x3600280030086 0x1cc003811b0065 0x1dc332824701b6))) (q (q (w 0x45408086c900ca 0xacc0008005005e 0x1e0018039001a 0x1e6c00b81830895) (w 0xdc007400d82da 0x14001800f8086 0x362003c00701f6 0x26a44c18d8501fa)) (q (w 0x2c0048543086e 0x45434280b30dfe 0x4053802f0072 0x140018043006e) (w 0xacc03e4009800e 0x3fc02d80508017 0x2401c800b0566 0x1e0018001000e))))) (q (q (q (q (w 0x1c00280eb001d 0xeb400b40078006 0x10c01b879b0fba 0x116c159806a8013) (w 0x242005c039005e 0x1740468705004e 0x4002800b01f6 0x116c1598043006e)) (q (w 0xc01c802f000e 0x36c5ae80668017 0x40411f86ff0d92 0x298c1da80330166) (w 0x12c1c08adb01fa 0xacc08a80010012 0xc01c802f08b6 0x141bd80070016))) (q (q (w 0x3ec0b8800c8013 0x10c01b80010012 0xbc01c800708b6 0x26fc24140018006) (w 0x1fa004c427012e 0x3602e808d06b2 0xc00580050012 0x1c12000c001000e)) (q (w 0x1400b84110e1e 0x103c22d85050122 0x138401c802f0972 0x17404680370086) (w 0xc003800101d6 0xc00080eb001a 0x92 0x0)))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  intro h32 h55 h59 h61 h62 h75 h79 h80 h95 h96 h97 h112 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4013,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1082 18),Z1985,Z2995⟩,⟨⟨Z329,Z4125,Z329,Z329⟩,Z1267,Z2170,Z3500⟩,⟨(R u75 Z558 75),(R u125 Z1480 125),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3741⟩,⟨(R u82 Z907 82),Z1779,(R (R Z2722 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1135,Z2040,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z361,Z4150,Z361,Z361⟩,(R u82 Z1323 82),Z2232,Z3560⟩,⟨Z638,(R u62 (R u32 Z1516 32) 62),(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z948,(R u98 Z1826 98),(R u62 Z2768 62),Z3924⟩⟩,⟨⟨⟨Z194,Z4058,Z194,Z194⟩,(R u32 Z1184 32),Z2070,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u1 Z424 1),(R u75 Z1381 75),Z2277,Z3615⟩,⟨Z675,(R u32 Z1623 32),(R (R Z2642 u119 119) u123 123),Z3841⟩,⟨(R u82 Z998 82),Z1880,(R (R Z2884 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4103,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1224,Z2117,Z3341⟩,⟨Z498,Z1429,(R u62 Z2339 62),Z3683⟩,⟨(R u32 Z794 32),(R u98 Z1737 98),Z2679,Z3877⟩,⟨Z1044,(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4020,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1095 18),(R Z2006 u111 111),(R Z3017 u126 126)⟩,⟨⟨(R u79 Z334 79),Z4129,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1285,(R Z2191 u59 59),Z3517⟩,⟨(R Z590 u11 11),(R u125 Z1493 125),Z2488,Z3765⟩,⟨(R u82 Z914 82),Z1791,(R u125 Z2735 125),Z3910⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4042,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R Z1154 u55 55),(R u112 Z2046 112),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z386,Z4156,Z386,Z386⟩,(R u82 Z1332 82),(R u112 Z2255 112),Z3575⟩,⟨(R u79 Z647 79),(R (R Z1549 u96 96) u126 126),(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨Z961,(R u98 Z1836 98),Z2783,Z3930⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4062,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1191 32),Z2083,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z441 65),Z1398,(R Z2299 u61 61),Z3619⟩,⟨Z716,(R (R u32 Z1630 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨(R u82 Z1008 82),Z1892,(R (R Z2907 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨Z281,Z4109,Z281,Z281⟩,Z1235,(R u34 Z2128 34),Z3434⟩,⟨(R u75 Z541 75),(R Z1441 u96 96),(R u112 Z2357 112),Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2690,Z3882⟩,⟨Z1052,(R u98 Z1942 98),(R u125 Z2956 125),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4026,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),Z2011,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u79 Z341 79),Z4142,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1296 18),(R u75 Z2200 75),Z3538⟩,⟨(R u75 Z600 75),(R u32 Z1502 32),Z2513,Z3786⟩,⟨Z923,(R Z1796 u97 97),Z2745,Z3914⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4046,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1161,(R u112 Z2054 112),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R Z401 u80 80),Z4162,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1343,(R u112 Z2262 112),Z3589⟩,⟨(R u79 Z656 79),(R u63 (R u32 Z1560 32) 63),(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨Z966,(R u98 Z1840 98),(R Z2805 u126 126),Z3935⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4083,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1199 32),Z2093,Z3325⟩,⟨(R u65 Z449 65),Z1403,(R u125 Z2308 125),Z3635⟩,⟨(R Z721 u80 80),(R u34 (R u1 Z1666 1) 34),Z2654,Z3862⟩,⟨Z1023,(R Z1900 u97 97),Z2912,Z3957⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,Z1247,(R u98 Z2148 98),Z3452⟩,⟨(R u75 Z546 75),Z1447,(R Z2380 u126 126),Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),Z1753,Z2697,Z3886⟩,⟨Z1064,(R u98 Z1949 98),Z2968,Z4005⟩⟩⟩,⟨⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R u82 Z1120 82),Z2018,Z3111⟩,⟨⟨Z345,Z4146,Z345,Z345⟩,(R u18 Z1308 18),Z2223,Z3543⟩,⟨Z626,(R u62 Z1509 62),(R Z2539 u97 97),Z3800⟩,⟨Z935,(R u34 Z1802 34),Z2756,Z3920⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,(R (R Z1179 u95 95) u119 119),Z2060,(R u62 Z3195 62)⟩,⟨(R Z405 u80 80),(R (R Z1366 u11 11) u59 59),(R u112 Z2268 112),Z3595⟩,⟨(R u79 Z660 79),(R u63 Z1571 63),Z2623,Z3835⟩,⟨(R u18 Z974 18),Z1866,Z2878,Z3941⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4093,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1212,Z2106,Z3333⟩,⟨(R Z483 u2 2),(R u32 Z1411 32),(R Z2324 u111 111),Z3665⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z1719 34),Z2665,Z3873⟩,⟨Z1037,(R u34 Z1910 34),Z2932,Z3982⟩⟩,⟨⟨⟨Z310,Z4119,Z310,Z310⟩,Z1256,(R u98 Z2157 98),Z3491⟩,⟨(R u75 Z554 75),(R Z1469 u61 61),(R (R Z2404 u15 15) u48 48),Z3735⟩,⟨(R u82 Z901 82),Z1768,Z2707,Z3899⟩,⟨Z1074,(R Z1979 u55 55),(R u62 Z2977 62),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4014,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1083 18),Z1988,Z3001⟩,⟨⟨Z330,Z4126,Z330,Z330⟩,Z1273,Z2171,Z3503⟩,⟨(R u75 Z562 75),(R u125 Z1482 125),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3756⟩,⟨(R u82 Z909 82),Z1780,(R (R Z2724 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4038,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1141,(R u112 Z2042 112),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z362,Z4153,Z362,Z362⟩,(R u82 Z1325 82),Z2233,Z3561⟩,⟨(R Z639 u15 15),Z1532,(R u34 (R u18 Z2561 18) 34),Z3808⟩,⟨Z950,(R u98 Z1827 98),Z2769,Z3926⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4059,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u32 Z1187 32),Z2076,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R u1 Z426 1),(R (R Z1389 u95 95) u123 123),Z2280,Z3616⟩,⟨Z694,(R u32 Z1627 32),(R Z2643 u119 119),Z3848⟩,⟨(R u82 Z999 82),Z1881,Z2898,Z3947⟩⟩,⟨⟨⟨Z275,Z4104,Z275,Z275⟩,Z1227,(R u34 Z2119 34),Z3380⟩,⟨(R Z507 u66 66),Z1430,(R u62 Z2348 62),Z3684⟩,⟨(R (R Z799 u15 15) u48 48),(R u98 Z1739 98),Z2680,Z3879⟩,⟨Z1046,(R u98 Z1936 98),(R u125 Z2943 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4022,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),(R (R Z2008 u111 111) u119 119),Z3071⟩,⟨⟨(R u79 Z335 79),Z4130,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1286,(R (R Z2193 u11 11) u59 59),Z3521⟩,⟨(R u75 Z594 75),(R Z1494 u95 95),Z2499,Z3773⟩,⟨(R u82 (R Z916 u66 66) 82),Z1792,Z2736,Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1155 u55 55),Z2047,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z389,Z4158,Z389,Z389⟩,(R u82 Z1334 82),(R u112 Z2256 112),Z3577⟩,⟨(R u79 Z648 79),(R (R Z1550 u96 96) u126 126),(R u98 (R u82 Z2587 82) 98),Z3826⟩,⟨Z962,(R u98 Z1837 98),Z2795,Z3932⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1192,Z2086,Z3317⟩,⟨(R u75 (R u65 Z443 65) 75),(R u32 Z1399 32),(R Z2300 u61 61),Z3620⟩,⟨(R Z718 u80 80),(R (R u32 Z1631 32) u64 64),Z2647,Z3859⟩,⟨(R u82 Z1009 82),Z1893,(R (R Z2909 u119 119) u128 128),Z3954⟩⟩,⟨⟨⟨Z282,Z4110,Z282,Z282⟩,Z1236,(R u34 Z2134 34),Z3437⟩,⟨(R u79 (R u75 Z543 75) 79),(R Z1443 u96 96),(R u112 Z2359 112),Z3706⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,Z2691,Z3883⟩,⟨Z1053,(R u98 Z1943 98),(R Z2962 u123 123),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4027,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1114 82),Z2014,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z342,Z4143,Z342,Z342⟩,(R u18 Z1297 18),(R u75 Z2205 75),Z3539⟩,⟨(R Z617 u80 80),(R u32 Z1503 32),Z2525,Z3787⟩,⟨Z924,Z1799,(R Z2749 u119 119),Z3915⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4047,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1167,(R u112 Z2055 112),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z402,Z4163,Z402,Z402⟩,(R Z1362 u11 11),Z2265,Z3591⟩,⟨(R u79 Z657 79),(R u63 (R u32 Z1562 32) 63),(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨Z967,(R u98 Z1841 98),Z2859,Z3936⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4087,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1200 32),Z2096,Z3327⟩,⟨Z460,Z1404,(R u125 Z2310 125),Z3639⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),Z2655,Z3864⟩,⟨Z1025,(R Z1901 u97 97),Z2920,Z3958⟩⟩,⟨⟨⟨Z304,Z4116,Z304,Z304⟩,Z1248,(R u98 Z2151 98),Z3458⟩,⟨(R u75 Z548 75),Z1453,(R u63 Z2394 63),Z3721⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,Z2699,Z3895⟩,⟨Z1065,Z1958,Z2969,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4031,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1129,Z2021,Z3113⟩,⟨⟨(R u79 Z346 79),Z4147,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1316 82),Z2226,Z3553⟩,⟨Z627,(R u62 Z1510 62),Z2541,Z3801⟩,⟨Z936,(R u34 Z1810 34),(R u62 Z2761 62),Z3921⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,(R (R Z1180 u95 95) u119 119),Z2064,(R u62 Z3196 62)⟩,⟨Z406,(R (R Z1367 u11 11) u59 59),Z2269,Z3596⟩,⟨Z669,(R u32 Z1617 32),Z2630,Z3837⟩,⟨(R u18 Z981 18),Z1867,(R (R Z2880 u55 55) u64 64),Z3942⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4095,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1214,(R Z2112 u97 97),Z3335⟩,⟨Z486,(R u32 Z1412 32),Z2329,Z3670⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),Z2671,Z3874⟩,⟨Z1038,(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨Z316,Z4120,Z316,Z316⟩,Z1259,(R u98 Z2158 98),Z3495⟩,⟨(R u79 (R u75 Z555 75) 79),(R Z1470 u61 61),(R u112 Z2472 112),Z3737⟩,⟨(R u82 Z902 82),Z1770,Z2710,Z3900⟩,⟨Z1076,(R Z1982 u55 55),(R u62 Z2978 62),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4017,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1087 18),Z1991,(R Z3012 u126 126)⟩,⟨⟨(R u79 Z331 79),Z4127,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1274,Z2175,Z3505⟩,⟨Z565,(R u125 Z1483 125),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3757⟩,⟨(R u82 Z910 82),Z1789,(R (R Z2726 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1151 u55 55),Z2043,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z372,Z4154,Z372,Z372⟩,(R u82 Z1329 82),(R u112 Z2250 112),Z3572⟩,⟨(R u79 Z645 79),Z1534,(R u98 (R u82 Z2577 82) 98),Z3809⟩,⟨Z952,(R u98 Z1828 98),Z2776,Z3928⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4060,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1189,Z2077,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u75 (R u65 Z434 65) 75),Z1394,Z2281,Z3617⟩,⟨Z695,(R (R u32 Z1628 32) u64 64),(R Z2644 u123 123),Z3849⟩,⟨(R u82 Z1000 82),Z1882,Z2904,Z3949⟩⟩,⟨⟨⟨Z276,Z4107,Z276,Z276⟩,(R Z1229 u96 96),(R u34 Z2122 34),Z3415⟩,⟨(R Z509 u66 66),Z1436,(R u62 Z2349 62),Z3686⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),Z2681,Z3880⟩,⟨Z1048,(R u98 Z1937 98),(R u125 Z2944 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),(R (R Z2009 u111 111) u119 119),Z3086⟩,⟨⟨Z336,Z4131,Z336,Z336⟩,Z1288,(R (R Z2195 u11 11) u59 59),Z3524⟩,⟨(R u75 Z595 75),Z1500,Z2511,Z3774⟩,⟨Z917,(R Z1794 u97 97),(R u125 Z2743 125),Z3912⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1156,(R u112 Z2051 112),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z395,Z4159,Z395,Z395⟩,Z1337,Z2257,Z3578⟩,⟨Z650,(R (R Z1552 u96 96) u126 126),Z2594,Z3827⟩,⟨Z963,(R u98 Z1838 98),(R Z2801 u126 126),Z3933⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4079,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1196 32),Z2088,Z3318⟩,⟨(R u75 (R u65 Z446 65) 75),(R u32 Z1400 32),(R Z2301 u61 61),Z3632⟩,⟨(R Z719 u80 80),(R (R u32 Z1632 32) u64 64),Z2652,Z3860⟩,⟨(R u82 Z1011 82),Z1894,(R (R Z2910 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨Z287,Z4111,Z287,Z287⟩,Z1239,(R u34 Z2137 34),Z3445⟩,⟨(R u79 (R u75 Z544 75) 79),(R Z1445 u96 96),(R u112 Z2368 112),Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,Z2692,Z3884⟩,⟨Z1057,(R u98 Z1944 98),Z2965,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1115 82),Z2015,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u79 Z343 79),Z4144,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u18 Z1299 18),(R u75 Z2211 75),Z3540⟩,⟨Z618,(R u62 (R u32 Z1504 32) 62),(R Z2537 u97 97),Z3789⟩,⟨Z926,(R u34 Z1800 34),Z2753,Z3916⟩⟩,⟨⟨⟨Z146,Z4048,Z146,Z146⟩,(R Z1176 u95 95),Z2056,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨(R Z403 u80 80),Z4165,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1363 u59 59),(R u112 Z2266 112),Z3593⟩,⟨(R u79 Z658 79),(R u63 Z1566 63),(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨Z969,Z1852,Z2871,Z3937⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4088,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1202 32),Z2097,Z3328⟩,⟨Z471,(R u32 Z1406 32),(R u125 Z2312 125),Z3641⟩,⟨(R Z723 u80 80),(R u34 (R u1 Z1669 1) 34),Z2656,Z3866⟩,⟨Z1027,(R Z1903 u97 97),Z2921,Z3959⟩⟩,⟨⟨⟨Z306,Z4117,Z306,Z306⟩,Z1251,(R u98 Z2152 98),Z3473⟩,⟨(R u79 (R u75 Z550 75) 79),Z1455,(R u63 Z2396 63),Z3722⟩,⟨(R u18 Z891 18),Z1764,Z2700,Z3896⟩,⟨Z1071,Z1960,(R u62 Z2971 62),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4032,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1130,Z2027,Z3117⟩,⟨⟨Z349,Z4148,Z349,Z349⟩,(R u82 Z1319 82),Z2227,Z3555⟩,⟨Z628,(R u62 (R u32 Z1513 32) 62),(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨Z938,(R u34 Z1811 34),(R u62 Z2762 62),Z3922⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4055,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2065,(R u62 Z3197 62)⟩,⟨(R u1 Z414 1),(R u75 Z1370 75),Z2273,Z3613⟩,⟨Z671,(R u32 Z1618 32),Z2636,Z3839⟩,⟨(R u18 Z985 18),Z1868,(R (R Z2881 u55 55) u64 64),Z3943⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4097,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1215,(R Z2114 u97 97),Z3337⟩,⟨Z491,(R u32 Z1413 32),(R u62 Z2335 62),Z3680⟩,⟨(R u32 Z789 32),(R u98 Z1735 98),Z2673,Z3875⟩,⟨Z1039,(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨Z319,Z4121,Z319,Z319⟩,Z1262,(R u98 Z2160 98),Z3496⟩,⟨(R u79 (R u75 Z556 75) 79),(R Z1471 u61 61),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3738⟩,⟨(R u82 Z903 82),Z1777,Z2719,Z3901⟩,⟨(R u18 Z1077 18),(R Z1983 u55 55),Z2989,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4018,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),(R Z3016 u126 126)⟩,⟨⟨Z332,Z4128,Z332,Z332⟩,Z1282,Z2181,Z3506⟩,⟨(R Z588 u11 11),(R u125 Z1491 125),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3763⟩,⟨(R u82 Z912 82),Z1790,(R u125 Z2734 125),Z3908⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1153 u55 55),(R u112 Z2045 112),(R Z3123 u128 128)⟩,⟨⟨Z383,Z4155,Z383,Z383⟩,(R u82 Z1331 82),(R u112 Z2254 112),Z3574⟩,⟨(R u79 Z646 79),(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2583 82) 98),Z3813⟩,⟨Z960,(R u98 Z1829 98),Z2782,Z3929⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4061,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1190 32),Z2080,(R u63 Z3246 63)⟩,⟨(R u65 Z437 65),(R u32 Z1395 32),(R Z2297 u61 61),Z3618⟩,⟨Z706,(R (R u32 Z1629 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨(R u82 Z1007 82),Z1887,(R (R Z2906 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨Z277,Z4108,Z277,Z277⟩,(R Z1234 u96 96),(R u34 Z2125 34),Z3432⟩,⟨(R u79 (R u75 Z539 75) 79),Z1440,(R u112 Z2356 112),Z3688⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),Z2682,Z3881⟩,⟨Z1051,(R u98 Z1938 98),(R u125 Z2955 125),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),Z3091⟩,⟨⟨(R u79 Z340 79),Z4141,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1290 18),(R (R Z2196 u11 11) u59 59),Z3536⟩,⟨(R u75 Z599 75),(R u32 Z1501 32),Z2512,Z3784⟩,⟨Z922,(R Z1795 u97 97),(R u125 Z2744 125),Z3913⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4045,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1158,(R u112 Z2052 112),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R Z400 u80 80),Z4160,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1341,(R u112 Z2261 112),Z3579⟩,⟨Z652,(R u63 (R u32 Z1557 32) 63),Z2604,Z3828⟩,⟨Z964,(R u98 Z1839 98),(R Z2804 u126 126),Z3934⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4081,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1197 32),Z2091,Z3321⟩,⟨(R u75 (R u65 Z447 65) 75),(R u32 Z1401 32),(R Z2302 u61 61),Z3633⟩,⟨(R Z720 u80 80),(R u34 (R u1 Z1663 1) 34),Z2653,Z3861⟩,⟨(R u82 Z1012 82),(R Z1899 u97 97),(R Z2911 u128 128),Z3956⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4112,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1242,(R u98 Z2145 98),Z3449⟩,⟨(R u79 (R u75 Z545 75) 79),(R Z1446 u96 96),(R u112 Z2370 112),Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,Z2696,Z3885⟩,⟨Z1063,(R u98 Z1948 98),(R u62 Z2966 62),Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4029,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1119 82),Z2017,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u79 Z344 79),Z4145,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),Z3542⟩,⟨Z625,(R u62 Z1507 62),(R Z2538 u97 97),Z3791⟩,⟨Z934,(R u34 Z1801 34),(R u62 Z2755 62),Z3918⟩⟩,⟨⟨⟨Z158,Z4051,Z158,Z158⟩,(R (R Z1177 u95 95) u119 119),(R u112 Z2057 112),(R u62 Z3194 62)⟩,⟨(R Z404 u80 80),(R (R Z1364 u11 11) u59 59),(R u112 Z2267 112),Z3594⟩,⟨(R u79 Z659 79),(R u63 Z1568 63),(R (R Z2620 u55 55) u59 59),Z3833⟩,⟨(R u18 Z972 18),Z1854,Z2872,Z3938⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4091,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1211,Z2102,Z3331⟩,⟨Z472,(R u32 Z1407 32),(R u125 Z2322 125),Z3644⟩,⟨(R u79 (R u75 Z761 75) 79),(R u34 Z1714 34),Z2664,Z3868⟩,⟨Z1032,Z1905,Z2922,Z3981⟩⟩,⟨⟨⟨Z307,Z4118,Z307,Z307⟩,Z1254,(R u98 Z2154 98),Z3488⟩,⟨(R u79 (R u75 Z551 75) 79),Z1464,(R u63 Z2399 63),Z3733⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,Z2706,Z3898⟩,⟨Z1072,Z1971,(R u62 Z2972 62),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1132,(R u112 Z2039 112),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z353,Z4149,Z353,Z353⟩,(R u82 Z1322 82),Z2231,Z3559⟩,⟨Z637,(R u62 (R u32 Z1515 32) 62),(R u34 (R u18 Z2557 18) 34),Z3805⟩,⟨Z941,(R u34 Z1813 34),(R u62 Z2767 62),Z3923⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4057,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,Z2067,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u1 Z423 1),(R u75 Z1375 75),Z2276,Z3614⟩,⟨Z674,(R u32 Z1620 32),(R (R Z2641 u119 119) u123 123),Z3840⟩,⟨(R u82 Z997 82),Z1875,(R (R Z2883 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨Z244,Z4099,Z244,Z244⟩,Z1218,(R Z2115 u97 97),Z3339⟩,⟨Z497,Z1424,(R u62 Z2337 62),Z3682⟩,⟨(R u32 Z791 32),(R u98 Z1736 98),Z2678,Z3876⟩,⟨Z1043,(R u34 Z1924 34),(R (R Z2935 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4122,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1265,(R u98 Z2161 98),Z3498⟩,⟨(R u79 (R u75 Z557 75) 79),(R Z1473 u61 61),(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3739⟩,⟨(R u82 Z906 82),Z1778,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨(R u18 Z1081 18),(R Z1984 u55 55),Z2994,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
