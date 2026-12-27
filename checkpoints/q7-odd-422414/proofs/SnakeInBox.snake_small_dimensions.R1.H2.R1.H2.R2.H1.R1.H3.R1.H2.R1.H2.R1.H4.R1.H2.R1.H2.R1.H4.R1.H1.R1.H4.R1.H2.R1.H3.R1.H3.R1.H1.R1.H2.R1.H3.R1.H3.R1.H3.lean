import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2563851 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 100066161770526) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 1646665) (lf 132506990739632)) (node (node (lf 17043571204103) (lf 117660227125306) (lf 17043571204103) (lf 17043571204103)) (lf 7315234829) (lf 133604958691475) (lf 3195139)) (node (lf 30238650327047) (lf 1482805) (lf 136904298930377) (lf 3178821)) (node (lf 8043618172539944263818) (lf 846779546229620890) (lf 15168225446) (lf 3449251))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (lf 12282306727) (lf 14698520779) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 16643981379) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3154436111) (lf 7852433429) (lf 3178773)) (node (lf 118209782145159) (lf 16443187381) (lf 15101288661) (lf 3342675)) (node (lf 10805829783) (lf 103916399599773) (lf 7315742763) (lf 95667175669776))) (node (node (node (lf 110511187370119) (lf 16241279011) (lf 110511187370119) (lf 110511187370119)) (lf 12416524455) (lf 7315496973) (lf 139104933028053)) (node (node (lf 1812111379) (lf 133055537627226) (lf 1812111379) (lf 1812111379)) (lf 7583703085) (lf 119311441748119) (lf 3309861)) (node (lf 7969822190145161576596) (lf 1515577) (lf 1008926177527169180) (lf 3440993)) (node (lf 6509830175) (lf 4094107697) (lf 68727060930667) (lf 95667712540696))) (node (node (node (lf 13624254603) (lf 133052584837166) (lf 13624254603) (lf 13624254603)) (lf 102815948431499) (lf 62128917192721) (lf 136904835801273)) (node (node (lf 10182981059645284720658) (lf 16643981413) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 63225878470707) (lf 66526963769417) (lf 3424567)) (node (lf 50031738707979) (lf 136901614297241) (lf 860261) (lf 3211631)) (node (lf 88521223381137) (lf 1876169) (lf 9298226494919463764140) (lf 95667980976156)))) (node (node (node (node (lf 1204363) (lf 119857371365406) (lf 1204363) (lf 1204363)) (lf 1417385) (lf 7047094345) (lf 1990771)) (node (node (lf 9961448974183116652550) (lf 15369453626) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12685025453) (lf 133605361344659) (lf 3293443)) (node (lf 87421443301523) (lf 7852171315) (lf 9150593986187843240136) (lf 3293509)) (node (lf 10805813403) (lf 4094124061) (lf 16712081641) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 12282290311) (lf 129206375243915) (lf 68727329415253)) (node (node (lf 79724190736521) (lf 14362124374) (lf 79724190736521) (lf 79724190736521)) (lf 97318524477583) (lf 14295916693) (lf 3391773)) (node (lf 7896026205551422750854) (lf 31339772796951) (lf 16980336853) (lf 3490135)) (node (lf 10671546511) (lf 139100905906333) (lf 7181262891) (lf 117657408552976))) (node (node (node (lf 900812294115631238) (lf 16912449571) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 1941709) (lf 9298276040563618513108)) (node (node (lf 5570224147) (lf 15369764960) (lf 5570224147) (lf 5570224147)) (lf 91882494582086001678942224) (lf 118761685926038) (lf 3424553)) (node (lf 1269787) (lf 3825655833) (lf 53332287299617) (lf 3539297)) (node (lf 2214830097) (lf 175925887369248) (lf 68726792233005) (lf 117657945423896))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 129204361715851) (lf 63228026200147) (lf 136904768684216)) (node (node (lf 117108257235091) (lf 131957099724906) (lf 117108257235091) (lf 117108257235091)) (lf 133602945179827) (lf 123709622509781) (lf 3391803)) (node (lf 120407060603027) (lf 1116994424628740264) (lf 1908965) (lf 3359091)) (node (lf 725166411895472272) (lf 125358554317000) (lf 876591) (lf 117658213859356)))) (node (node (node (node (lf 1105927) (lf 128653464518686) (lf 1105927) (lf 1105927)) (lf 1876141) (lf 13490512009) (lf 1666395641519685682)) (node (node (lf 9731956871) (lf 136351925076026) (lf 9731956871) (lf 9731956871)) (lf 8707709976289488486540) (lf 1089990970819895442) (lf 3482023)) (node (lf 100615985504407) (lf 4094074901) (lf 1794139) (lf 3342663)) (node (lf 10537312397) (lf 8389107765) (lf 16712016041) (lf 3441021))) (node (node (node (lf 11208417415) (lf 14631067738) (lf 11208417415) (lf 11208417415)) (lf 7046766631) (lf 129207314768011) (lf 112434676543674628493180980)) (node (node (lf 97317584773257) (lf 133055269191766) (lf 97317584773257) (lf 97317584773257)) (lf 11745419407) (lf 1745045) (lf 3408159)) (node (lf 84122774184073) (lf 1396146674501828630) (lf 16980336797) (lf 3391835)) (node (lf 18144022470673) (lf 1135011022027194524) (lf 129207851638955) (lf 128652524994576))) (node (node (node (lf 2885787659) (lf 11677491246) (lf 2885787659) (lf 2885787659)) (lf 8560118009301034123400) (lf 13557612686) (lf 2039929)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 53332287348821) (lf 3211569)) (node (lf 32437539397643) (lf 3825639449) (lf 1585320401054597152) (lf 3260771)) (node (lf 6509830169) (lf 680003) (lf 132507057873069) (lf 15369175064))) (node (node (node (lf 1155085) (lf 12214640694) (lf 1155085) (lf 1155085)) (lf 8633913990596238000266) (lf 102157552558725185994768402) (lf 208915598835772)) (node (node (lf 1237015) (lf 133057014022256) (lf 1237015) (lf 1237015)) (lf 102816619585683) (lf 136904298930391) (lf 3277117)) (node (lf 102815008776339) (lf 1414163272303001626) (lf 15638225063) (lf 3539315)) (node (lf 417827) (lf 1646791) (lf 7584194609) (lf 128653330300956)))) (node (node (node (node (lf 1543626759) (lf 138549069316126) (lf 1543626759) (lf 1543626759)) (lf 30239724199943) (lf 1044953874296258696) (lf 134156727894226)) (node (node (lf 11745222795) (lf 15033172035) (lf 11745222795) (lf 11745222795)) (lf 3288719399) (lf 7852433491) (lf 3522823)) (node (lf 118209782161559) (lf 12148170901) (lf 1558295504352788506) (lf 3342667)) (node (lf 1288047087694594062) (lf 68723570745373) (lf 9150666052578913616040) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 15704342563) (lf 40133852274697) (lf 40133852274697)) (lf 3825541129) (lf 7315497035) (lf 136905641320629)) (node (node (lf 792721505079378056) (lf 14630559834) (lf 792721505079378056) (lf 792721505079378056)) (lf 3288719401) (lf 1540279456911474710) (lf 3178789)) (node (lf 119307280490633) (lf 12416639143) (lf 15101173917) (lf 3539291)) (node (lf 2214846489) (lf 1499311) (lf 129758144315562) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 11677769774) (lf 2885902347) (lf 2885902347)) (lf 32438747488267) (lf 62128917192781) (lf 1693419988130136120)) (node (node (lf 14161240211) (lf 16107044965) (lf 14161240211) (lf 14161240211)) (lf 797232803100295312) (lf 66526426882121) (lf 3309875)) (node (lf 32437673615371) (lf 101717107974297) (lf 13060772240729089523746) (lf 3211625)) (node (lf 123705863954589) (lf 696393) (lf 139104396091597) (lf 136349643374616))) (node (node (node (lf 112710479126669) (lf 133053121708086) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 133605092925651) (lf 16980549821)) (node (node (lf 47832447000599) (lf 138554706460786) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 136903762043033) (lf 3440961)) (node (lf 120409073901723) (lf 12685107371) (lf 15571108006) (lf 3252619)) (node (lf 1466531) (lf 1761479) (lf 62129722695729) (lf 138548935098396))))) (node (node (node (node (node (lf 1138823) (lf 102265185058846) (lf 1138823) (lf 1138823)) (lf 1384611) (lf 5436416071) (lf 132506990739632)) (node (node (lf 25840603766799) (lf 119859250413626) (lf 25840603766799) (lf 25840603766799)) (lf 11879686315) (lf 133605361377491) (lf 3227907)) (node (lf 47830836371463) (lf 3825639475) (lf 123709622395033) (lf 3195205)) (node (lf 1286173) (lf 1548349) (lf 1908841) (lf 3506553))) (node (node (node (lf 79187223900077411688054791) (lf 12482723875) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11342766215) (lf 15772262603) (lf 68727597867123)) (node (node (lf 1187857) (lf 16912449603) (lf 1187857) (lf 1187857)) (lf 97318524510375) (lf 14564368595) (lf 3424537)) (node (lf 6715326495144419672198) (lf 16443220149) (lf 15101288653) (lf 3359063)) (node (lf 10805829775) (lf 139100906021037) (lf 59930564976683) (lf 100065222246416))) (node (node (node (lf 92919001391241) (lf 16241680498) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 1679563) (lf 139104933028021)) (node (node (lf 3422724115) (lf 136354072559706) (lf 3422724115) (lf 3422724115)) (lf 3288670225) (lf 118211661586583) (lf 3326245)) (node (lf 7969822186296669536392) (lf 3825655861) (lf 1135026967093543068) (lf 3473761)) (node (lf 18143888220177) (lf 4094042145) (lf 68726792478765) (lf 100065759117336))) (node (node (node (lf 10403045515) (lf 136351119769646) (lf 10403045515) (lf 10403045515)) (lf 129205167038635) (lf 12396716465226405969936) (lf 136905574121688)) (node (node (lf 10182981059645553156114) (lf 16644874360) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 92484965266054652776169490) (lf 53332287234073) (lf 3506487)) (node (lf 87421711769747) (lf 136901614280857) (lf 893029) (lf 3244399)) (node (lf 123705863938201) (lf 1745101) (lf 9298240007367613317292) (lf 100066027552796)))) (node (node (node (node (lf 1335435) (lf 123155906297886) (lf 1335435) (lf 1335435)) (lf 1482921) (lf 5436416009) (lf 64329148424243)) (node (node (lf 87420906365067) (lf 128655343566906) (lf 87420906365067) (lf 87420906365067)) (lf 11879686285) (lf 1089990970954121427) (lf 3326211)) (node (lf 100615582834835) (lf 4094107701) (lf 8265118743802991411352) (lf 3342661)) (node (lf 86322065875085) (lf 8389107771) (lf 16175145161) (lf 3375485))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (lf 6715398561535624495238) (lf 15772377291) (lf 68727329415221)) (node (node (lf 97316511015053) (lf 15369683030) (lf 97316511015053) (lf 97316511015053)) (lf 11879702671) (lf 1777877) (lf 3490077)) (node (lf 1253401) (lf 30239992635415) (lf 14698586269) (lf 3539287)) (node (lf 720663361889681550) (lf 851282596235411612) (lf 130307900334283) (lf 119856431841296))) (node (node (node (lf 900812294652502150) (lf 16912769148) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 1679501) (lf 9150688575524852891828)) (node (node (lf 3422773267) (lf 128657893703776) (lf 3422773267) (lf 3422773267)) (lf 97318524526737) (lf 118761685827734) (lf 3244331)) (node (lf 32437673631771) (lf 8120639543) (lf 193520556769360) (lf 3162467)) (node (lf 6509830173) (lf 175925618933792) (lf 110016382146554406048989228) (lf 119856968712216))) (node (node (node (lf 13624369291) (lf 117659958689846) (lf 13624369291) (lf 13624369291)) (lf 129205167022219) (lf 63228026216531) (lf 2072701)) (node (node (lf 99516339658901) (lf 133056611369066) (lf 99516339658901) (lf 99516339658901)) (lf 102816485367955) (lf 136903762043093) (lf 3440955)) (node (lf 102814874558603) (lf 1531963) (lf 1941733) (lf 3391859)) (node (lf 1008894837821505680) (lf 1630279) (lf 201218144944174) (lf 119857237147676)))) (node (node (node (node (lf 1006706695) (lf 131951999451166) (lf 1006706695) (lf 1006706695)) (lf 1876149) (lf 15638143177) (lf 1666395090623021106)) (node (node (lf 10671497359) (lf 138550948364346) (lf 10671497359) (lf 10671497359)) (lf 1433647) (lf 1089990970954113170) (lf 3514795)) (node (lf 118208171548823) (lf 7852236853) (lf 190221619183690) (lf 3162443)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 136905372803273) (lf 3506557))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 3825606697) (lf 1053962173263995018) (lf 112434676557187076642734132)) (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792729753094504590) (lf 1761367) (lf 3440927)) (node (lf 101715094462613) (lf 1396146674501730326) (lf 16980386005) (lf 3440987)) (node (lf 2214846493) (lf 1532087) (lf 129758144512202) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 117659421818926) (lf 1812062219) (lf 1812062219)) (lf 1400875) (lf 1654926) (lf 66528305946681)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 53332287348809) (lf 3244337)) (node (lf 50031738724379) (lf 8120639541) (lf 15101272225) (lf 3309923)) (node (lf 6509830161) (lf 811075) (lf 139104127639757) (lf 128653061865496))) (node (node (node (lf 42333143965709) (lf 15369420854) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 102158438002440724053245970) (lf 208915598770236)) (node (node (lf 17044108140563) (lf 136355548954736) (lf 17044108140563) (lf 17044108140563)) (lf 133603213631667) (lf 123709622509721) (lf 3350935)) (node (lf 120407194820755) (lf 1414163272302936090) (lf 15637995687) (lf 3277173)) (node (lf 811043) (lf 13490512007) (lf 7584161873) (lf 131951865233436)))) (node (node (node (node (lf 2617368583) (lf 11677319203) (lf 2617368583) (lf 2617368583)) (lf 10846892702916925472774) (lf 1663051) (lf 134156727894194)) (node (node (lf 10671480967) (lf 15704342595) (lf 10671480967) (lf 10671480967)) (lf 3288719375) (lf 5704933397) (lf 3293449)) (node (lf 118208171532435) (lf 16443154611) (lf 14698569931) (lf 3211601)) (node (lf 1288047087694561294) (lf 95509714816837451367415836) (lf 1925227) (lf 85771570872336))) (node (node (node (lf 9740205152083657228297) (lf 15704809578) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 7046897705) (lf 5167996941) (lf 139104664576213)) (node (node (lf 792721505079361672) (lf 15369715802) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288719377) (lf 1540279456911376406) (lf 3195173)) (node (lf 101715631349897) (lf 12282388647) (lf 16980385949) (lf 3318163)) (node (lf 53328528793625) (lf 1499295) (lf 1062978719843958954) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 15369355310) (lf 5033385995) (lf 5033385995)) (lf 58827831894059) (lf 53331750395921) (lf 1693419987324829752)) (node (node (lf 14161436819) (lf 16108003440) (lf 14161436819) (lf 14161436819)) (lf 1466419) (lf 66526426882073) (lf 3326259)) (node (lf 50029859659787) (lf 136901614297269) (lf 16309379299) (lf 3342697)) (node (lf 88521357598865) (lf 11953940565911115726914) (lf 139104396091565) (lf 138548666662936))) (node (node (node (lf 918828892453707914) (lf 136351656640566) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288702989) (lf 118211795902611) (lf 139104597409980)) (node (node (lf 30238650327059) (lf 138555109113976) (lf 30238650327059) (lf 30238650327059)) (lf 8929061901273753084066) (lf 136904298930389) (lf 3506497)) (node (lf 120409073868947) (lf 12685107355) (lf 127558517047462) (lf 3375481)) (node (lf 1859747) (lf 14430036103) (lf 13577312604388730732592) (lf 10603487262))))) (node (node (node (node (node (lf 1204359) (lf 10603749406) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 5973286983) (lf 16175169712)) (node (node (lf 25840603750411) (lf 123157785346106) (lf 25840603750411) (lf 25840603750411)) (lf 12684992683) (lf 120410953375891) (lf 3260675)) (node (lf 47832447049751) (lf 4094074931) (lf 136904298930329) (lf 3227973)) (node (lf 10478020867438799962132) (lf 4094124085) (lf 13282196226605860028488) (lf 3539321))) (node (node (node (lf 9597689991) (lf 12483584058) (lf 9597689991) (lf 9597689991)) (lf 12282355879) (lf 13758980235) (lf 66528306159701)) (node (node (lf 9346855575561) (lf 119861129461846) (lf 9346855575561) (lf 9346855575561)) (lf 11879702699) (lf 1745107) (lf 3490073)) (node (lf 7895918115861830975622) (lf 9002857885867424759956) (lf 16980386011) (lf 3408215)) (node (lf 87421577519247) (lf 139100906021021) (lf 7181459531) (lf 102264245534736))) (node (node (node (lf 110511187435657) (lf 16643981347) (lf 110511187435657) (lf 110511187435657)) (lf 12416589993) (lf 15906480331) (lf 136905641074869)) (node (node (lf 1812127763) (lf 138553095848026) (lf 1812127763) (lf 1812127763)) (lf 7583703081) (lf 118761685926086) (lf 3211559)) (node (lf 7969822190145161576584) (lf 66524279136309) (lf 1135030265628426396) (lf 3490145)) (node (lf 2214830105) (lf 175925887434800) (lf 68727060930637) (lf 102264782405656))) (node (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (lf 129204227498123) (lf 1728595) (lf 136905574121656)) (node (node (lf 86321931657363) (lf 16912449637) (lf 86321931657363) (lf 86321931657363)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3522871)) (node (lf 87421711769739) (lf 136901614182553) (lf 958565) (lf 3285391)) (node (lf 123705863938193) (lf 1876173) (lf 925803) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 10604027934) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 14564270279) (lf 1666395641519816786)) (node (node (lf 9731956875) (lf 131953878499386) (lf 9731956875) (lf 9731956875)) (lf 15906250925) (lf 981902380739747986) (lf 3350935)) (node (lf 118207768879251) (lf 3825639445) (lf 9150562459341049888920) (lf 3162439)) (node (lf 10537361557) (lf 68723570860085) (lf 16175145129) (lf 3391869))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 14698504331) (lf 68727597867061)) (node (node (lf 88520417992841) (lf 128657222615126) (lf 88520417992841) (lf 88520417992841)) (lf 11745452199) (lf 16443449557) (lf 3522845)) (node (lf 84628054252200188107210772) (lf 11437233557518980268054) (lf 16980336845) (lf 3293529)) (node (lf 1318945) (lf 1135011022429913244) (lf 130307900334251) (lf 123154966773776))) (node (node (node (lf 1138699) (lf 100067235512366) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 13624729743) (lf 9298262528114529304756)) (node (node (lf 5570453523) (lf 131956428636256) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 118211594469526) (lf 3309867)) (node (lf 50029859676187) (lf 66524279136297) (lf 193520556769312) (lf 3195235)) (node (lf 2214797329) (lf 581699) (lf 139104396091627) (lf 123155503644696))) (node (node (node (lf 13624500363) (lf 119858981978166) (lf 13624500363) (lf 13624500363)) (lf 6862972516324592599178) (lf 50033618214931) (lf 208915598835820)) (node (node (lf 117108525703317) (lf 136355146301546) (lf 117108525703317) (lf 117108525703317)) (lf 133603213615283) (lf 119311441764505) (lf 3506491)) (node (lf 120407060603019) (lf 33539064487963) (lf 2007269) (lf 3424627)) (node (lf 319523) (lf 1468213065706651654) (lf 1974385) (lf 123155772080156)))) (node (node (node (node (lf 2617319431) (lf 133051511095326) (lf 2617319431) (lf 2617319431)) (lf 1026919682631073954) (lf 14564270217) (lf 134706483716275)) (node (node (lf 11745239183) (lf 14362001475) (lf 11745239183) (lf 11745239183)) (lf 26941189349415) (lf 1744981) (lf 3547567)) (node (lf 100615582834823) (lf 12416622771) (lf 190221619183642) (lf 3195211)) (node (lf 1302559) (lf 8389107757) (lf 136905372803241) (lf 3539325))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 3288670217) (lf 1679437) (lf 139104933028083)) (node (node (lf 720655664502898824) (lf 138552827412566) (lf 720655664502898824) (lf 720655664502898824)) (lf 1450033) (lf 48934106587159) (lf 3490079)) (node (lf 101715094462601) (lf 1396146124410372118) (lf 15101239453) (lf 3473755)) (node (lf 53328528793629) (lf 1532079) (lf 129758144512170) (lf 133050571571216))) (node (node (node (lf 2885804043) (lf 119858445107246) (lf 2885804043) (lf 2885804043)) (lf 32438747504683) (lf 1622158) (lf 1693419988130267224)) (node (node (lf 14161207443) (lf 15704342629) (lf 14161207443) (lf 14161207443)) (lf 132503030833297) (lf 66526963769431) (lf 3162419)) (node (lf 32437673615379) (lf 8120639529) (lf 15101264032) (lf 3342691)) (node (lf 88521357631641) (lf 598083) (lf 139104127639725) (lf 131951596797976))) (node (node (node (lf 86321394720907) (lf 128655075131446) (lf 86321394720907) (lf 86321394720907)) (lf 3288703019) (lf 102158438020455122562727954) (lf 16980549869)) (node (node (lf 30238650343447) (lf 138554572243056) (lf 30238650343447) (lf 30238650343447)) (lf 133602945163411) (lf 136903762043081) (lf 3375425)) (node (lf 102815008776331) (lf 1414162721943142426) (lf 15235342503) (lf 3309941)) (node (lf 1368227) (lf 14430052551) (lf 7584161841) (lf 133051376877596)))) (node (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (lf 11745435815) (lf 12175328519691929477186) (lf 134156727763122)) (node (node (lf 11745222791) (lf 16107044931) (lf 11745222791) (lf 11745222791)) (lf 3154468903) (lf 7852466261) (lf 3211535)) (node (lf 118209782145171) (lf 12685090997) (lf 14698504347) (lf 3162451)) (node (lf 1288046537603203086) (lf 103916399665309) (lf 7315742819) (lf 86871082516496))) (node (node (node (lf 84122371432583) (lf 16107044899) (lf 84122371432583) (lf 84122371432583)) (lf 89464347826477860678582280) (lf 7315529805) (lf 139104664576181)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (lf 7583703087) (lf 1540278906820018198) (lf 3227941)) (node (lf 6789122479188201341064) (lf 12282290327) (lf 16980287645) (lf 3375457)) (node (lf 2214846481) (lf 1433759) (lf 129207784521898) (lf 86871619387416))) (node (node (node (lf 5033517067) (lf 128654538260526) (lf 5033517067) (lf 5033517067)) (lf 90068884478223274941366282) (lf 62128917192777) (lf 136905641238745)) (node (node (lf 7748434236364146507923) (lf 16241279077) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32439284441139) (lf 66526963769429) (lf 3359031)) (node (lf 50031738740763) (lf 101717107875993) (lf 1089999767986790562) (lf 3244397)) (node (lf 123705863954585) (lf 1679561) (lf 132507057627309) (lf 86871887822876))) (node (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 133605361361107) (lf 3162371)) (node (lf 47830836371475) (lf 8929043885775664726162) (lf 123709622493337) (lf 3522881)) (node (lf 120409073868939) (lf 103916399648939) (lf 127558517047462) (lf 3408249)) (node (lf 368681) (lf 1630343) (lf 132507057856689) (lf 10940039198))))) (node (node (node (node (node (lf 1335431) (lf 117658348077086) (lf 1335431) (lf 1335431)) (lf 1482915) (lf 5973352521) (lf 16175136944)) (node (node (lf 25840603750407) (lf 12483076154) (lf 25840603750407) (lf 25840603750407)) (lf 15906218155) (lf 133605092909203) (lf 3285391)) (node (lf 47832446984199) (lf 3557187605) (lf 136903761928345) (lf 3260741)) (node (lf 10478020867438799962124) (lf 4094124077) (lf 13282160193960214593576) (lf 3187075))) (node (node (node (lf 11208302727) (lf 548899) (lf 11208302727) (lf 11208302727)) (lf 11745419399) (lf 129207314784459) (lf 66528306159669)) (node (node (lf 44533509398543) (lf 123159664394326) (lf 44533509398543) (lf 44533509398543)) (lf 11879702695) (lf 16443416787) (lf 3522841)) (node (lf 7896026202252887867526) (lf 1499191) (lf 15101288605) (lf 3424599)) (node (lf 10671579279) (lf 139100905971869) (lf 7181459499) (lf 9664225296))) (node (node (node (lf 756688309946753158) (lf 16644333688) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879653513) (lf 13758980237) (lf 139104664330421)) (node (node (lf 3422740499) (lf 15033213024) (lf 3422740499) (lf 3422740499)) (lf 7583703057) (lf 972895731106496662) (lf 3309863)) (node (lf 7969822190145161560200) (lf 3825655849) (lf 1843297) (lf 3514795)) (node (lf 53328528777241) (lf 175925887434784) (lf 68727060930605) (lf 10201096216))) (node (node (node (lf 13624270987) (lf 102266795671606) (lf 13624270987) (lf 13624270987)) (lf 129205167055019) (lf 50033618231379) (lf 136905573990584)) (node (node (lf 99516071190675) (lf 16913309820) (lf 99516071190675) (lf 99516071190675)) (lf 92487031319405306755432466) (lf 103972048106303450790821912) (lf 3359035)) (node (lf 102814874558611) (lf 833265998702641304) (lf 1876195) (lf 3457393)) (node (lf 123705863905425) (lf 1876181) (lf 925743) (lf 10469531676)))) (node (node (node (node (lf 89070240874630) (lf 15369224222) (lf 89070240874630) (lf 89070240874630)) (lf 1482925) (lf 15638012103) (lf 1666395641519816754)) (node (node (lf 87420906365063) (lf 133053390143546) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 1089988771796639890) (lf 3449251)) (node (lf 87421443301511) (lf 7852204085) (lf 9150593986187708924056) (lf 3211591)) (node (lf 10537361549) (lf 68723570860061) (lf 16712016073) (lf 3416479))) (node (node (node (lf 13355835527) (lf 14630469667) (lf 13355835527) (lf 13355835527)) (lf 3288670247) (lf 15772246155) (lf 112434528969722038816768052)) (node (node (lf 97317584773263) (lf 131955757547606) (lf 97317584773263) (lf 97317584773263)) (lf 11745452175) (lf 2007253) (lf 3359007)) (node (lf 84628054252200188107210760) (lf 1396146674501828646) (lf 14698520733) (lf 3359067)) (node (lf 18144022470681) (lf 1135011022429847708) (lf 130307900137643) (lf 15369109520))) (node (node (node (lf 1006739467) (lf 102266258800686) (lf 1006739467) (lf 1006739467)) (lf 15637749897) (lf 1654982) (lf 9298276040562678857908)) (node (node (lf 14161191059) (lf 133055940280416) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 1777753) (lf 3326251)) (node (lf 32437539397651) (lf 66524279136281) (lf 193520556703776) (lf 3228003)) (node (lf 53328528744465) (lf 614467) (lf 132507057873101) (lf 10201374744))) (node (node (node (lf 7453250302387237781643) (lf 123157516910646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633859947400709554314) (lf 63227757748243) (lf 1711436585663037500)) (node (node (lf 954862087519248530) (lf 138554169589866) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602810945683) (lf 123709622509769) (lf 3522875)) (node (lf 120409073885339) (lf 1414163272303001642) (lf 15638225095) (lf 3506547)) (node (lf 352291) (lf 14430052551) (lf 7584194641) (lf 15369207836)))) (node (node (node (node (lf 4764803079) (lf 136350046027806) (lf 4764803079) (lf 4764803079)) (lf 1368103) (lf 15638012041) (lf 133605898215603)) (node (node (lf 10671480971) (lf 14630469699) (lf 10671480971) (lf 10671480971)) (lf 3288719403) (lf 5973385299) (lf 3383707)) (node (lf 118207768879239) (lf 12685058227) (lf 190221619118106) (lf 3244363)) (node (lf 1288047087694594070) (lf 8389107741) (lf 132506789159081) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 1876131) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046832169) (lf 5436448843) (lf 136905641320661)) (node (node (lf 792721505079378060) (lf 123159932829786) (lf 792721505079378060) (lf 792721505079378060)) (lf 3288719405) (lf 1540279456911474758) (lf 3522847)) (node (lf 119307280507017) (lf 12416639155) (lf 16980385997) (lf 3490139)) (node (lf 18144022437905) (lf 1532063) (lf 1062978719843958954) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 123156980039726) (lf 5033287691) (lf 5033287691)) (lf 58827831877675) (lf 13557612686) (lf 1693419988130267192)) (node (node (lf 12013756563) (lf 15705350250) (lf 12013756563) (lf 12013756563)) (lf 132503030800529) (lf 53332287348761) (lf 3277107)) (node (lf 50029859659795) (lf 8120639513) (lf 1859683) (lf 3178857)) (node (lf 88521357631633) (lf 630857) (lf 130307900154029) (lf 133051108442136))) (node (node (node (lf 95118293082253) (lf 131953610063926) (lf 95118293082253) (lf 95118293082253)) (lf 3020251149) (lf 120410953392339) (lf 139104664527037)) (node (node (lf 47830836387863) (lf 136355683172466) (lf 47830836387863) (lf 47830836387863)) (lf 133603213598867) (lf 119311441666201) (lf 3408193)) (node (lf 120407194820747) (lf 12685107379) (lf 15571108038) (lf 3342709)) (node (lf 1400995) (lf 118210990497927) (lf 7583965233) (lf 136349911810076)))) (node (node (node (node (lf 4764917767) (lf 12214255651) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 12175328511995280900106) (lf 133605831098546)) (node (node (lf 11745353871) (lf 16241279043) (lf 11745353871) (lf 11745353871)) (lf 3154468879) (lf 5973385237) (lf 3244303)) (node (lf 118208171532423) (lf 12416622741) (lf 120410617757850) (lf 3277139)) (node (lf 88521357582479) (lf 139100906021045) (lf 7315742795) (lf 10939924496))) (node (node (node (lf 92919001325703) (lf 16107462768) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 5436448781) (lf 134706483601589)) (node (node (lf 1543675923) (lf 131956025983066) (lf 1543675923) (lf 1543675923)) (lf 3288702993) (lf 119311441748167) (lf 3260709)) (node (lf 7969714099905612644488) (lf 828762948696850582) (lf 16980222109) (lf 3408225)) (node (lf 53328528793617) (lf 102266796621982) (lf 1941613) (lf 10200834072))) (node (node (node (lf 10403029131) (lf 131953073193006) (lf 10403029131) (lf 10403029131)) (lf 129204361732267) (lf 53331750363153) (lf 136905641107641)) (node (node (lf 1220629) (lf 16242221170) (lf 1220629) (lf 1220629)) (lf 32439284424723) (lf 53332287332377) (lf 3408183)) (node (lf 50031738707987) (lf 136901614297257) (lf 827491) (lf 3309933)) (node (lf 123705863954577) (lf 1745097) (lf 8855504637150434525356) (lf 10940022812))) (node (node (node (lf 17043571204107) (lf 12482797626) (lf 17043571204107) (lf 17043571204107)) (lf 7315365933) (lf 120410819158163) (lf 3187075)) (node (lf 47832446984211) (lf 8929061900174174208146) (lf 136903762026649) (lf 3547567)) (node (lf 8043618172539944263826) (lf 12550824107) (lf 15570878630) (lf 3424633)) (node (lf 434221) (lf 14430036103) (lf 16175169768) (lf 95668115193886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8247ec4830989 0x1aba47fc2c7057a 0x240e37a89018f2e 0x1e5c37a4905832e) (w 0x242648183c8920f 0x23cc46684e50fa9 0x24360ae81969217 0x114a487c0650141)) (q (w 0x1a5437e4911812a 0x1bea489c3cb0dfb 0x245635a83cb0d26 0x1be448bc7810efd) (w 0xf2c48dc6571233 0x247e0ae8884923b 0xfa2490c55b0aed 0x24043bd492389ee))) (q (q (w 0x1e043a049258336 0x1542494c77f124f 0x240439e492b8382 0x24be3cb877a925b) (w 0x1cf2498c3570cb1 0x1e5c37349338f2e 0x1e7249ac73d0dcf 0x1b0249bc81308c2)) (q (w 0x24e610087090e76 0x179c429493b87b6 0x24be49786dc927b 0x115249fc2430b31) (w 0x10941f449418056 0x251634987829287 0x66435bc6950d6d 0xfac22b494782ba)))) (q (q (q (w 0x252e082890c9293 0xe243f9494d8382 0x25461f58454929f 0x132a4a9c3eb096d) (w 0x5740cc4955822e 0x1eb24acc1c112af 0x22324adc1c1037a 0xbdc007495d8bca)) (q (w 0x1e1c36a495f83f2 0x80417286b90dab 0x258e1a5832e92c3 0x193a4b2c38b0789) (w 0x3d40cd49678642 0xc5417c49698376 0xa14143867a92d7 0x25be37386f492db))) (q (q (w 0xe2c1e3897186de 0x17342ff49738382 0x25de112857892eb 0x66a4bcc6350c39) (w 0x15524bdc3c91206 0x1e3c39f497d8a06 0x20b4007497f8f1a 0x260e34b878a9303)) (q (w 0x1d124c2c35d0279 0x262637d89878e8e 0x1a3c370498b8a9e 0x1aba4c6c3330dc3) (w 0x24b42a746af9306 0x1e343c786f6931f 0x1cba4c9c3c91323 0x265e39e89958f2e))))) (q (q (q (q (w 0x1ba24ccc6930dd9 0x266e35886e98f1e 0x3a4ccc9990e6d 0x26543c548319062) (w 0x267e425800e933b 0x3a41ac835001d 0xfe42274825904a 0x268e29b83e89343)) (q (w 0x26962aa850309fa 0x269e29b853307d1 0xf22491c4ed1245 0x22ec4d249a99312) (w 0x604004817e9357 0xfa441b800e82ff 0x20de3cb86dc8303 0x19624a2c9450cb1))) (q (q (w 0x1bf41e449ad9232 0x26c641b86f4935f 0x1a4c37149b38666 0x26de35a8333136b) (w 0x1acc4dcc7810e4d 0x1c8a4dec4bb1377 0x26fe3bd87238f2e 0x3a4e0c6e10d65)) (q (w 0x251439448219042 0x21ac1a588b2928b 0x271629683e89387 0x21bc43584d510f5) (w 0x2726391873c938f 0x1ad23c6c78f0f19 0xd2c46846938d26 0x1a1c36b46b590de)))) (q (q (q (w 0x852343c6bf05ce 0xf6a416c8ab105a 0x15b433d49cb8e02 0x212c10a49cd8ad6) (w 0x179c2c3484b91ce 0x80434686c2939f 0xf6c18689388d1b 0x1b0e31a8666861b)) (q (w 0x24e62b3856d0c35 0x1b7a4e8c5d90bfd 0xcd41b889d38dd2 0x275e31a861a93ab) (w 0x3a4ecc55b0b69 0x1e3c39849db82e6 0x23d24efc72513bb 0x11ac28a49e18b12))) (q (q (w 0x279631a866293c7 0x2824f3c589115d 0x27a622a844f00ce 0x27ae227844307d1) (w 0x20424f6c9bd0335 0x15fa4f7c8130bca 0xe243fc49f1844a 0xe2444749f38716)) (q (w 0xe5c43249f58fea 0xe5c47749f78fc2 0x24540cd49f98fe2 0x27f640e800e93f7) (w 0x27fe2b3856d0c31 0x108c12f85d70b6d 0x13b423d84c89403 0x8fc12186069407)))))) (q (q (q (q (q (w 0x15a42b68664940b 0x28262098606940f 0x217a348c6910ecd 0x21723b3c8e90bd2) (w 0x1d9e3b385e70bca 0x282e42984d510c5 0x215c506c5e91195 0x28462c58418941f)) (q (w 0x284e142828f0b71 0xf2a50ac3fd08a9 0x1e043b64a178576 0x1da250cc6eb0edb) (w 0x286e37a87978f2e 0x2876104820f06d1 0xf1a50fc24505b1 0x288e3388a219322))) (q (q (w 0x28963b5878f0dbd 0x10623b4c9830ed1 0x1a3c3c84983849a 0x1782347c77f0ce2) (w 0x1e343be477f8ad6 0x28a64b78370944f 0x1ae4515c7870cf9 0x195a516c2010002)) (q (w 0x139432c4a2f8b06 0x28ce31188169463 0x1223b5c78f0ed5 0x1bd41e44a35882a) (w 0x28e61a588ec946f 0x2519ca331031 0xcc233ec67f0cfa 0x115233fc6970dba)))) (q (q (q (w 0x188c3084a3b8066 0xccc497865a947b 0x29062528544947f 0x290e1a4834b0fb1) (w 0x2132522c96f06e5 0x1a543774a478696 0x1bbe31186708d2b 0x1e2a518c34f1461)) (q (w 0x1ac2de4a498dce 0x10ac22b406980d2 0x19403385bc9497 0x293e1a583ca949b) (w 0x183a528c5cd0b69 0xb843094a538c42 0x14a629489c494ab 0xf1c4e2c9b10661))) (q (q (w 0x274e4e9836e94af 0x17fa52cc2e106e1 0x16fc2ff4a5b8b16 0x297e15a860694bb) (w 0x1c0438ec7870e39 0x1c4e3c3871294c3 0x27f24edc9db1185 0x147a531c09b013e)) (q (w 0x160c2bd4a658856 0x217c15d87b28af7 0x85c1994a6791fe 0x29ae1f8845494d3) (w 0x13241f784e907d1 0xfbc2654a6d899a 0xfa2538c4ef14df 0x120c28f4a73894a))))) (q (q (q (q (w 0x29de29183e894eb 0x29e601880350999 0x114a53dc4ab07d1 0xfbc2274a7d813e) (w 0x2a0621083e894ff 0x13a627484ef07d1 0xfa2541c3fb0999 0x10341f44a858a02)) (q (w 0x19a4190864c950f 0x148453b4a898cc6 0x2a3626d86589517 0x1e2c3394a8f8c46) (w 0x28ac38046978d2e 0x28b2380c3db0002 0x193a515c2dd05be 0x3a548c6790646))) (q (q (w 0x15b454442038406 0x14342aa4a938cc6 0x1fa254ac3dd07c6 0x1f0254bc8a502a6) (w 0x153254cc84d0692 0x11842a849a99352 0x255649189549537 0x11f454ec4af0c31)) (q (w 0x2a86215844e953f 0x2a8e331824d0ccd 0x2a96266840d0991 0x802553c0830f45) (w 0xde433d46878d0e 0x2aa64dd84b886f3 0x65c555c92d0a99 0x2abe221851e955b)))) (q (q (q (w 0x1ac2558c0f7032d 0x156c30c4ab38f1e 0x2ade4cd8372956b 0x2ae619889c10335) (w 0xf1a55dc397078d 0x11242f049ad935a 0x144c34b872e8bc3 0x160c31086548d2f)) (q (w 0xa4208804a957b 0x2afe2c486068053 0x2434398cab30e61 0xfa2559c15d0a2e) (w 0x181a560c50309fa 0x196c561c2b50b06 0x2b1e1ab83cb158b 0x178227dc4fb1509))) (q (q (w 0x178630385ff051a 0x664496c92d0aa1 0x2b260a58196950b 0x27a2565c3f90999) (w 0x114a566c455005a 0x1ae0358acf80c6 0x1454568c9970a99 0x18343a3876e95a7)) (q (w 0x1bcc38c4ad58e6e 0x2b5e000841f0d16 0x108c56cc5d30b65 0x2b76049845495b7) (w 0xf0e2a783c30ce5 0xcc24dac9b50e51 0x27041984adf85b6 0x1532571c19715c3))))))) (q (q (q (q (q (q (w 0x66a393c727124e 0x2b9625c89279376 0x65a496c92d032d 0x1f824dec105137a) (w 0x16342bc4ae78396 0x7043ff4ae98442 0x1c2e38583da95d7 0x1b7208cc1190f81)) (q (w 0x264433946dd9266 0x264603e84529267 0x213a576c97f0cd9 0x1ffc1db8aef8716) (w 0x1ca63a3872895e3 0x9b2135c26b12bd 0x1b92579c2f90012 0xcc26446e58dfe))) (q (q (w 0xfac2274af5898a 0x114c017844e95ef 0xfec015845695f3 0xecc5774afb9506) (w 0x1d1c3c9867295df 0xe3c1b847458e8a 0x2bfe2ad8a9c95fb 0x1e84580c0930ffd)) (q (w 0x2c160e0854c9607 0xd4110826b15e5 0x193c2c885770af2 0x187c2de831b042a) (w 0x174c2eb855b0c32 0x207457f83e9088a 0x265c2a7426b90b6 0x2bce0828196903b)))) (q (q (q (w 0x11e457fc44907d1 0x1d044dc84b8960f 0x15e412086689613 0x8842bc4b0b8b22) (w 0xba430d4b0d8b22 0x129c57f4b0f8c72 0x2682588c26b10b6 0x11f457f4b13888a)) (q (w 0x12942464b1590aa 0x2c4430d80db162f 0x9ac583855b0a22 0x9ac42d8b1510b6) (w 0x1c1638283da84d7 0x1602583cb0108a5 0x24fc2c04b1187fa 0x1624331493f8aee))) (q (q (w 0x16040168454962b 0xe2c1b74b1987fa 0x2c7620d85b89637 0x18843384b1f84a6) (w 0x2c8e310866c9643 0x1f02592c3610a15 0x57428b4b2781ee 0x1c2638483da9653)) (q (w 0x186430f831b0c9d 0x7040e98b029657 0x298653083da9607 0x2cb642783b31099) (w 0x1cda597c4ff0ccd 0xedc3ff47378e8e 0x241c3974b31909e 0x241e08283308e5f))))) (q (q (q (q (w 0x2cce0a681531661 0x16e459ac06508a5 0x24d649a8370966f 0x46652383570231) (w 0xfa259cc4ab0aa9 0x216c54e8b3b8846 0x2cf6135855b0b66 0x131259fc5830ca9)) (q (w 0x29243384b4187f2 0x2d162c485fe9687 0x8aa17fc1f905fd 0x15b4324422b83ea) (w 0x192e2b6864a8c93 0x1572326c56d0c99 0x7e417e455d83f6 0x9b60fb826c85fb))) (q (q (w 0x9ba138c1f704e1 0x7e417d426f83ee 0xbe60fc82f885f7 0x193a4b3c56d12cd) (w 0x15ac2ef464f8ada 0x16662b485988bbf 0x25aa2f1c56b0bc5 0x25c531496b83f2)) (q (w 0x2a462578a9094c7 0x161212ec1ef04b9 0x15842c345858ac2 0x18c62b286308b0f) (w 0x107a20ec3cf0839 0x1594319441f879e 0x18be2b2862e8c67 0xb92173c1f105cd)))) (q (q (q (w 0x7c417142e583e2 0x172e2b185ca85c7 0x11c223ac3d108e9 0xf44239447187a2) (w 0x86e0f6821a88e7 0x15621f6c3cd07d9 0x15844e7455983e6 0x280e0868a02939f)) (q (w 0x276a508c3f11421 0x7c44b049db908e 0x2b5e1e78ad692c3 0x25a3c3dd13d5) (w 0x1a2c00046898d12 0x1a0634080008d17 0x2341c6830001 0x1a6401140018d0a))) (q (q (w 0x1a1635c82008047 0x80234cc6bb0401 0x1afc10046b98d7a 0x80636082008d77) (w 0xf6a11ec6c90479 0x1c1c1ed46bd8e06 0x1afe3b185ea87b7 0x1aa22f5c7610bd5)) (q (w 0x1e0435146a98f1e 0x8f63c0823c8d47 0x1aaa352c7470d49 0x1bfc35346ab8e8e) (w 0x1ab637f86ac8d4f 0x1d2a011c6ff0045 0x1e1c38646c18f0e 0x1bfe3c4874c8d93)))))) (q (q (q (q (q (w 0x1a02381c7890e29 0x1e2434c46818f12 0x1af63c486bc8d33 0x1a0a383c7790e9d) (w 0x1de435c46838ef2 0x1c163bc87048d73 0x2386c7650ea1 0x1d9435d40018eca)) (q (w 0xf6e3b283da8d77 0x1cb234dc73b0d35 0x1cec34447158e76 0x1c2639d87088d13) (w 0x1b6a367c6f30d9d 0x1bcc34546db8de6 0x7d60fa800e8d17 0x3a103c207001d))) (q (q (w 0x7dc00741fb83f6 0x7e60fc800e83ef 0x3a102c205001d 0x1ff400746f39052) (w 0x1cee421800e8e5b 0x3a3a3c83f001d 0x211c007474b8fbe 0x1d3e41d800e8e9b)) (q (w 0x852007c79f001d 0x2c10a4007800e 0x3600682148017 0x8562af83d30ab1) (w 0x2a422acc5670ab9 0xf945a3455d8ada 0x2cf42118a728ea3 0x9ac2ad85b310b6)))) (q (q (q (w 0x1d8e37483708ec3 0x7e23b2c15315f9 0xf1a3bcc00b000e 0xd5c55d47818712) (w 0x1e2622486048f0f 0x6623c7c3bb0ffd 0x1a2436c479f8e62 0x19644df84b88fbf)) (q (w 0x1d8e3b186b08ffb 0x2bca414c6e50661 0x129454e483b829a 0x186c253861e907f) (w 0x210e0cc87fe894f 0x113c423c0670865 0x17842b78a9188aa 0x14cc41f885b0ece))) (q (q (w 0xa343bf4a9d8a42 0x14623bfc5ff0c0e 0x2a741f44afd8e62 0x1a2a54ec76110b6) (w 0x2d1e0cd810301fa 0x1d9a5a4c3950d19 0x267428b4b4b8ec2 0x2d361c781530ce6)) (q (w 0x2c525a7c3eb127d 0xd5c1e34b518c6e 0x15bc5954b538716 0x11943b385ff0b12) (w 0x66435889dd0a2a 0x1f40d18b330ffe 0x14e4229844f0fc2 0x15540d684490886))))) (q (q (q (q (w 0x2d5633583e310b6 0xf225abc4651595 0x2d5454e4b599266 0x36c2464b558ec2) (w 0x2d76345875496b7 0x1abe33986af0331 0x1f824a9c46512a5 0x196a5afc1b30a72)) (q (w 0x160c5b0c3cb1232 0x2d8e30285ff056a 0xdc407e825712c1 0x2404373819706e6) (w 0x5741c583c90dea 0xd2c1a983b3109e 0x2d8c15a8355148e 0x1ffc5af84490c0a))) (q (q (w 0x3f6429860910b2 0xad432d891912c9 0x11242f086050b06 0xedc1dd884f148e) (w 0x217442d886301fa 0x2a74267866b0ec2 0x95e2c485e081fb 0x19ac3b0885b01fa)) (q (w 0x3f41fc875081fb 0x2a741f18b551696 0x3400389fc81fb 0x85c2bf47618016) (w 0x2d561f58b4b8b06 0x2a7407e853710c9 0x2af655e85fe81fb 0x16a43398a4906e5)))) (q (q (q (w 0xad44d74b5f8b3e 0x145c2df86050e72 0x16fc15a8b5896cb 0x2d9e2c485ff0c0e) (w 0x2da608e812113f9 0x2a7407e852310a9 0x18343b4866c81fb 0x2dae4ce8514953b)) (q (w 0x3dc28a89df0971 0x14525b6c46b09b6 0x4641e34b6f9666 0x2dbc235885314da) (w 0x1e543c586fd132a 0x188c25289f70ce2 0x15540d680fd10c2 0x14cc43285350fc2))) (q (q (w 0x12ac431852110aa 0x1ff208cc85b07d2 0x1cbc28a47fd81f2 0x15540d68b331576) (w 0x2aea397c46b0682 0x2ccc0d087ff120a 0x29b42aa80f1035a 0x199c1a0872f10a6)) (q (w 0x215425280fd10c2 0x1f8429988650a42 0xfa425784ab0a6a 0x145208cc11910b6) (w 0x2dac33841a18e62 0xf1a397c38f02a6 0xeec4264b6b9206 0xfac25e4b718ffe)))))))) (q (q (q (q (q (q (q (w 0xb845714b7388ae 0x264e4c9867096eb 0x178a5bbc623072e 0x2dee2de8b79850e) (w 0x1e1c3e04b7d8b66 0x23fc3ca81e70dfa 0x188c1cb8b770ce2 0x3e425c4787835a)) (q (w 0x2dc607c8b7091ff 0x19623fec34f0ff9 0x18843064b7f8d1e 0x2b925c1c5571703) (w 0x2e1626d80f7036e 0x1d7a5c3c0f70971 0x9fc5c4c5cb0e12 0x1a643ac85869717))) (q (q (w 0x2d765ae82148eb3 0x25425c6c06713f9 0x10ac3b34b8f80fa 0x2cb60828b2c9723) (w 0x240448b86f5158d 0x10e456b4b938d66 0x171c2e2893a972b 0x5dc0b989fc8b8f)) (q (w 0x2e6638883ec972f 0x199a5bec42b16f9 0x14525cdc3410c42 0x1db43994b9d829a) (w 0x2b5656a8512973f 0x17fa5d0c02f0999 0x245c32a8ba38b06 0x2e9620d85130e66)))) (q (q (q (w 0x26a23b0c85b0ec1 0x1f8415a8ba78396 0x19ec29f83830c0a 0x29842394ba98bb2) (w 0x161e11d858694c3 0xfa25d5c1130991 0x17fa5d6c53d0a7e 0x2eb43f04baf8ade)) (q (w 0x184a5d8c85b029a 0x11942894bb38aae 0x2ede20d8512976b 0x2cf42ad84650b66) (w 0x2eee0e8854c9773 0x12425dec2d50ec1 0x2efe26584c501aa 0x1d742e54bc187ea))) (q (q (w 0x2f0e2c585768ebb 0x160c52e4bc587ea 0x2f025e3c6550cda 0x119428a4bc187be) (w 0x2f2e1fa85769793 0x17fa5e6c55b1789 0x2f341354bcf881e 0x2f4e2ad8b2a97a3)) (q (w 0x18625eac55b0b65 0x15fa5ebc63b08f2 0x18f430d4bd987ea 0x2f4c4a9892097b7) (w 0xf741ef858b0efe 0xfa423e8b3c92a7 0x161c32c4bdd90b6 0xedc13645878caa))))) (q (q (q (q (w 0x2f860b489fc97bf 0x183c30680cd08e1 0x173c21385b297c7 0x2f9e22380b497cb) (w 0x2ef22c3c3d70b0d 0xe0c4d44bbd8b1a 0x1e3c5234be9856a 0x2fae32c81c10f1f)) (q (w 0x2fb653a816d0a89 0x2fbe338897f0a99 0xf1c5f8c9890a99 0x2f4c1ef8b3c97e7) (w 0x104c2624bf590b6 0x2fde59e83f51242 0x10c41ee83df17d9 0x9425f6c483167a))) (q (q (w 0x7443e042518086 0x2fee363821a97f3 0x9ac14383dd0bc5 0x2ff62ad8bd50b7a) (w 0x2ffe2c0840f0af1 0x2e9a584cb090a99 0xffc2654ba78712 0x263e4c781969803)) (q (w 0x27f2601c41312e9 0x372602c117021a 0xd544b24c0781ca 0x3dc25d4c09858a) (w 0x2fd420d8bb49817 0x28141154bb597fa 0x303e2778554981b 0x30461ee858b0efd)))) (q (q (q (w 0x2f1e3c68917178d 0x12e2609c2150c19 0x2c9e2678503164e 0xfa260ac5cd16c5) (w 0x2de260bc52f0a56 0x2de62d985bd0892 0x1b2e35c86cb04b9 0xdc260cc5cd1689)) (q (w 0x213c42682e10712 0x303260dc3b70776 0x15dc2bc83bb006a 0x1d142a74c0d8b12) (w 0x15dc01a822a983b 0x13d426540358af2 0x133c3334c1f87ea 0x308e08d89fc9843))) (q (q (w 0x2c2c33483390069 0x173c2ff4c258af2 0x30a62e785b2984f 0xfa2615c59307d1) (w 0x15da275c4f509d6 0x163c5e54c2d8b1e 0x30be0908c009797 0xfa2618c4d10a95)) (q (w 0x2a22619c50709fe 0x162458a8c35895e 0x30e61a083ca986f 0xe2c3388b9b078d) (w 0x30ee2e983e89737 0xf2261ec38b078d 0x16246124c3f8716 0x190c1ad86649883)))))) (q (q (q (q (q (w 0x2b662138ad89887 0x181a362c6c50435 0xc8c3264c45848a 0x2b541418b1c988f) (w 0x190c12285570ec2 0x18043348c250c42 0x11ac2e68589162a 0x2e0610a8b80963b)) (q (w 0x19a2624c35f0cd1 0x17342ca8601048a 0x313602181449897 0x462627c28305b1) (w 0x1462628c3df07c6 0x15bc2d94c538836 0xe9c1d4876098ab 0x2ec65d887fe98af))) (q (q (w 0x1a1262cc38b1351 0x2c2c01a4c5b870e 0x317e244861e98bb 0x2d9a630c85b0a51) (w 0x17743b04c638716 0x2b9e62b8ae698cb 0x154262bc0f5032d 0xd843e084d703a2)) (q (w 0x31a629684ea98cf 0x29763c58a5d0cd9 0x2fe63b0836317f1 0x19ea635c55b1849) (w 0x2d6c30d4c6d8bb6 0x156c5e54b5b8c32 0x31c620d8af698df 0x2682639c06504d9)))) (q (q (q (w 0x216c2758c758846 0x1c3c31486bc98ef 0x17bc22c83ed0cda 0x2c143ff4c798806) (w 0x31c42894c7b8126 0x31f63918995096e 0x108c63fcb0308a5 0x1f04640c4ff07d2)) (q (w 0x31f439e854d03a2 0x11ac20984cf10b6 0x320e4308c7710a6 0x113c2c4856f16f1) (w 0x320c42a8c858856 0x321e2c487669907 0xfa2641c8571906 0x13fc2ff8c898b9e))) (q (q (w 0x11843e0885f0a0e 0x32020e7c85b039e 0x7443e08c818a0e 0x216c63e873d0a9a) (w 0x31dc429846b099e 0x69c4214c8b90c2 0x12dc232851f0292 0x1d2439e86b70e46)) (q (w 0xfac581807d0a9a 0x133c0d3c44f08a6 0x10ac63b8c8d90a6 0x15da63bcc8b10aa) (w 0x17745fc4c8b87f2 0x19942ff877f0482 0x1d0452e854d0c42 0x11ac25b89b90e46))))) (q (q (q (q (w 0x11146464c8f90ca 0x323c42a85ff0efe 0x2184267857907d6 0x15642bb8c8b10a6) (w 0x215c6418c770ece 0x13ac63a8c8698ef 0x27443b34c8390b6 0x216c2758c8318ea)) (q (w 0xde463949d198ee 0x19ec2dc84531426 0x13fc1f485d30846 0x1cf42a681d10f82) (w 0x321c267885b18fa 0x2c1a1bcc4130cba 0x13fc1f484230382 0x1e840e887c10a0e))) (q (q (w 0x30ca0e7c85b039e 0x7442ff87c10bb2 0x15342a581cf0ece 0x133c42d8c7d0e7a) (w 0x2744429846b06f2 0x73e63b886110ae 0xde603e8a631085 0x32324e8c85b18d1)) (q (w 0x141c2944a138856 0xfac60587fe960f 0x321c3b38577181a 0x1c8c4298a130ab2) (w 0x133c0e8854d0e7a 0x21544e88b070f82 0x31dc42b885b039e 0x1c441eb83ec839f)))) (q (q (q (w 0x16c062868b15ae 0x12dc2898515003e 0x2e5c42143d78972 0x12dc232851f0292) (w 0x114c57c83eb00fa 0xa1c1364843889e 0x284e61187fe93a3 0x1b4249dc22f1275)) (q (w 0x48a34cc2c90d32 0xac0d48c0516d2 0xfa4265845508f6 0x216c5a08bc107f2) (w 0x1b462d786048247 0x25061fd89410995 0x31d44d0842f0245 0x2c1e29e83e88247))) (q (q (w 0x48c2ac8c871915 0x2344fe41238a22 0x73c0914b698122 0x272c389841e8247) (w 0x184c1848632972f 0x41c5164c0b8c1a 0x21342fd8273058a 0xd8c1b0885f0ec2)) (q (w 0x199c5518b150b06 0x314310862b0cc6 0x10e421b84bd0cda 0x1f042278b9707d6) (w 0x134426b841b00b6 0x1e34289851509a6 0x1c8c4ca8c7d0d22 0x216439e87430e7e))))))) (q (q (q (q (q (q (w 0x316235881b10a2 0x213417081c11661 0x184c310866718ce 0xf0c2fd462b8c1a) (w 0x160c2c4885f0b8a 0x171459186628787 0x1bfc38483c30bd6 0x1e2c31582150ea6)) (q (w 0x1ccc4ca86910eda 0x30c442888590e6a 0xf0e2a584d30a9e 0xf0c289841b18fd) (w 0x316062846b0a9e 0x2a721e1c4d71775 0x17bc22e87050c52 0x1c0c38385eb042a))) (q (q (w 0x10dc02d841f0e2e 0x214442c85130a2a 0x188461c86668b8b 0x17ee2f785f70cda) (w 0x17ac58a86ff1701 0x7c63c469190be 0x17ec2a484b70972 0x26e43b6878b0d22)) (q (w 0x1ce439989950dfa 0x214442c80c50b8a 0x2c1a062c59b08d6 0x2e5c3f083f1086a) (w 0x106c02d8b33089e 0x145426984d100b7 0x216c4ca8c7d0a26 0x15262cd885110b2)))) (q (q (q (w 0x216c289805b0a29 0x16e2cd885110b2 0x2fe457385d50cf5 0xfa432086670b8b) (w 0x309463f858f0846 0x1db431585571616 0x134c268805b0e66 0x1cf442d854f0a96)) (q (w 0x114a2fdc46b0a92 0x16c20d84d118f6 0x854605405b8a26 0xf6c38487730ea6) (w 0x18ae581845487b7 0x13442a684b707d6 0x1ccc4dc876d07b6 0x117423087a100b6))) (q (q (w 0x152439e85fb08b2 0x3144328b1d10be 0x11ac328885110b2 0x48c42988610b36) (w 0x12da02dc857039e 0x1f0426b81d10e4e 0x15dc62e83eb06c2 0x16c2ac8c870cd2)) (q (w 0x215c091885308d6 0x198a02dc1cf10c2 0x318464280c5986a 0x10ac42d844f07e2) (w 0xf6e26b88fe8247 0x152625e807d1291 0x73c02d812310a9 0x15646438c2480b7))))) (q (q (q (q (w 0x115202dc1cf00b6 0xfe44d08941171a 0x73e0cd87fe8247 0x2d622fdc42b16f1) (w 0x66c509469193ee 0x1334381c0f10056 0x1adc4ca851308ca 0x7442a687490e7a)) (q (w 0x10bc03e89230f82 0x268422a841b0846 0x1c16267885b07f2 0xfb238bcc7f10ad) (w 0x26e425c84b7003e 0x1cd620d85130e66 0x189435e870f0e2e 0x117422c85f30caa))) (q (q (w 0x1cf43bd854d0a96 0x1c14429846b18fa 0x215c4288859099e 0x1c5e430805b10c6) (w 0xfe409180d50995 0x1cd463f41239682 0x195431286bd0e1e 0x152c22e84590be6)) (q (w 0x31f439e877b0a9a 0x48c4298a0b08d6 0x215c42888590e2e 0x1176430805b10c6) (w 0x1f407881a9039d 0xf5e23583d6839f 0x117642f845d10a9 0x1c145a084a5177d)))) (q (q (q (w 0x297238bc85507f2 0x2f1c3a04735967e 0x2cd42de47438e7e 0x14224a4c42f11ff) (w 0x1cd2509cc030956 0x1bfc60947358ef6 0x188c39a85eb0f2e 0x196a39ac46b0bda)) (q (w 0x1dec2c18b050f1e 0x219463e89750e7a 0x214c505846b0e6a 0x215c42a845d0e2e) (w 0x166c430805b10c6 0x1c5e1fc8aa088bb 0x214a39ac3f1089d 0x10ac50581a7834e))) (q (q (w 0x117438b885700b6 0x1c16382812288bb 0x13942658c050f81 0x17d41e54a5d899e) (w 0x108c6144a9d8cb6 0x25244a089fc95cf 0x25fe4bf8670960f 0x115403384430865)) (q (w 0x117458ec3f91342 0x11dc08e8aca9647 0xb41f489fd0456 0x11542098421085a) (w 0xfe442d81231342 0x322c2c08b230486 0x2c8e22e855907f2 0x10cc31284350d79)))))) (q (q (q (q (q (w 0x160c033870f0caa 0x7c2bb845507da 0x12dc25c83eb0806 0x106c28987331372) (w 0x31fc2358c7d0ef6 0x31f439e854d0a96 0x2154235885110b2 0x156442981a70807)) (q (w 0x3a406e41a790c2 0x2b1c0cc87c10292 0x1bf435b89170ffe 0x11fc19e833b0776) (w 0x27f411587490e82 0x1f4016854d07d2 0x115431582430b16 0x3a642d85810aee))) (q (q (w 0x1e343388b0515e1 0x160c3a186550efa 0x14a4432877f0c46 0x10b43b380e907e2) (w 0x100c42d81a70842 0x282c430855910a6 0x16c43188571646 0x24a42a6405b88ba)) (q (w 0xb04162868c81d3 0x100e3058330834f 0x31f2219c1050335 0x9ac5dc445d88d6) (w 0xc0e18189608c4b 0x2cf42c783f11241 0x10ac42a851308ca 0x265402d8bfd0836)))) (q (q (q (w 0x106c229477d8e7a 0x2cf424083e890b3 0xff41f889fd1253 0x24a45b44b0590b6) (w 0x2c1449084550b1e 0x156c5fe89490846 0xeec575492990b6 0x118449487a095d7)) (q (w 0x215c3be854b10be 0x1dd4317477d80b6 0x1df43b349298e12 0x108c5ea477d90c6) (w 0x31bc5eb826b07d2 0x2d6a591c55b10b6 0x163c598cc61107e 0x214c25b83eb1242))) (q (q (w 0x156c55a84651646 0x2cfe39e87230c6a 0x32043338aa30b89 0x2cfc2a681d10f82) (w 0x29ea2e2c63510b6 0x17143b34b3f8886 0x16c42b88630efa 0x1c1638287668b8b)) (q (w 0x2fd43b3477d90ae 0x16c3be88550906 0x2d6a3bec5c50ca2 0x17bc1ef866d0c42) (w 0x1e2c582854b127e 0x2654211842f0e7e 0x2ed42ad8bfd13ba 0x2194288885f10b6))))) (q (q (q (q (w 0x10ac5fe45ef8ece 0x17bc42a876716b3 0x16c2e286510efa 0x2f842a245ef90ae) (w 0x147c1ee83df17da 0x120c2158b3d15f6 0x121c2098b068efb 0x156c5fb8921127e)) (q (w 0x1d9c57dc3f910b6 0x2c1e02d85c50ca2 0x11941ef8b4f096d 0x18925a7c61916b6) (w 0x19542c1892107e2 0x265448b8b4f0c42 0x216c39e87410e46 0x156c288865110a6))) (q (q (w 0x9ac21185b28c4b 0x252431583f1160a 0x1d9c2ad86250a9a 0x2b6439a8bdc8c4b) (w 0x196a5a7c55b0856 0x213452389631696 0x1d9a179c2db05e6 0x2c1c3128855169e)) (q (w 0x16c2f785c510ae 0x50c1a0832e8b8b 0x8a40188027109a 0x1ce44fe82db0dca) (w 0x2ee42548481094e 0x85c59e826b07d2 0x2c1449085810b1e 0x2d64211842f10aa)))) (q (q (q (w 0x1f043b3855b17fa 0x216c091885309ae 0x24a2135c863099e 0x114a189c313093a) (w 0x47426445ef885e 0x18dc30c4625890e 0x19cc189866c960f 0x12240bd851e8627)) (q (w 0x16c13588569697 0x2c8c598426b8b8a 0x198c31a858f0ab6 0x16c1358b238c6a) (w 0x1d9c43185c5099e 0x23f4382885484d7 0x194450584cf07f2 0x9ac42b805b0b8a))) (q (q (w 0x1716211845284d7 0x2684382c4450bfd 0x216c2758b318b12 0xd04534857e969f) (w 0x18dc25d866507d6 0x214c3e0850b01f2 0x142c1f1877e94d3 0x17fc2228c7e9703)) (q (w 0x2e065c084ff07d2 0xfc41f484a31679 0x216c2ad892115ce 0x199419b861c971b) (w 0x29a431b84a3109a 0x1c8c3a486e50a16 0x10cc4264a698e7a 0x114c5778af100fa))))))))) (q (q (q (q (q (q (q (q (w 0x17fc2df84450ce6 0x1e3453484ff07d2 0x15343a4873f0d6e 0x215c5a7885310b6) (w 0x2e04135805b0b12 0x2d3c42d8b8d1822 0x162442b805b10ca 0x108c22744ff84d6)) (q (w 0xfa42c9877e94d3 0x2d3e2c48c6a95df 0x1dfc31c824518c9 0x2c5433485ff0c0e) (w 0x13fc5c0cb4f0b12 0x2e0227fc26b00b6 0x16c27f8863099e 0x19ea27fc26b10c6))) (q (q (w 0x17640e8860517d2 0x216c27c84eb0f82 0x300c53d4b81899e 0x2eee4898748976b) (w 0x1f041a081d10786 0x28242838665056a 0x2ea453d43c38b26 0xf0c31a84cf10b6)) (q (w 0xf0e31a8b8110a6 0x13fc1e186351629 0x9ac02d885710c6 0x27f401685808787) (w 0x2684423845489ff 0x6fc2a6459387f2 0x27743ff87a10e7e 0x121c2898a6316d2)))) (q (q (q (w 0x301442a8acb08ca 0x115420d84250842 0x143c26783f91342 0x16c42b83dd07c6) (w 0x2152212c3c30ca2 0x1df45e88bcd1772 0x120c3818aca8efb 0x1f4033877d0b26)) (q (w 0x26541fc89a108aa 0x15343a4873d0d6e 0x109449187c103a2 0x9ac02d885710b6) (w 0xf8c2844425899e 0x8bc362470387ba 0x41c4b183cb0d02 0x257c4268a47009a))) (q (q (w 0xb6c40d88510766 0x128c20985088d8b 0x14223becbf5171a 0x1df63be84ab1822) (w 0x16a423c40d0c55 0xf0c328826b0efa 0x16841b74425884a 0x11523bec38b0ce6)) (q (w 0xfa4582848109fe 0x216c2ad8ae71292 0xad461f44ff967a 0x2cf618b82f8960b) (w 0xb6c179877d109d 0x1b943a186210c3a 0x1cfc3c687490d2a 0x219442e8741122e))))) (q (q (q (q (w 0x15bc2f042f38a9a 0x216c3a186210c32 0xbce179854d10ca 0x215423e8a811085) (w 0x1c8c179846518fa 0x15343a4873d0d6e 0x1a3c5f542f390b6 0x1c16382877e8d1f)) (q (w 0x1a3c31086190ade 0x2c0c0e0845315e2 0x297c1e2468f90ca 0x70432d8af10b06) (w 0x1c8c37e877b148e 0x1a3c23284b70e56 0xbcc575862b07d6 0x13fc3288a0b10a6))) (q (q (w 0x57459642f390ca 0x10ac0cc819b10aa 0x18ae22a844f00fa 0x1cf4391885b12a5) (w 0x282c42986510a9a 0x1a3e09182f30ca2 0x1e843e080451421 0x1a3c0e981d10e87)) (q (w 0x215c212812305e6 0x48e1e1826b00b6 0x21545318bb106f1 0x73c2668483090e) (w 0x29742a687490d6e 0xfe422a844f00ce 0x176455e8ba885e7 0x2a42212c6511416)))) (q (q (q (w 0x1f82347c85b0a52 0x213c5d388438a7a 0xff430386c5056a 0x32430c861d0ade) (w 0xfac25b84bb08ca 0x10941f4863b0d1e 0x1bf4429885b09fe 0x1cf439187490dca)) (q (w 0x282c2a68741122e 0x1332179c65105e6 0x11545b48487021a 0x18f45de442587f2) (w 0x17645d485ff0c0a 0x72c42144ff9416 0x1e8421284ff07d2 0xbcc0e881d30f82))) (q (q (w 0x2a42179c65110b6 0x132c5528bb50906 0x15343a486b7039e 0x1154227806714ba) (w 0xbcc1ee885b07de 0x3054315878e839f 0x18f4177861c884b 0x2814016876113fa)) (q (w 0x162c2ff857f0bb6 0x13fe22a844f00ce 0x213c0ac8b471731 0x1ffc082884d0766) (w 0x12e45318379003e 0x13fc2328489096e 0x115403e84251522 0x10041ee881b10a2)))))) (q (q (q (q (q (w 0x1d2435b873d0e46 0x194450582f30a9a 0xbcc1f881cf10a6 0x211c0e98742803f) (w 0x48c179801f03a2 0x16c42b826b0786 0x16e2218a72803f 0x1cf4391899507ad)) (q (w 0x1e7c28a41238a9a 0x9ae21b8ad6839f 0x115a179c4d50aa1 0xb8452b437987fa) (w 0x8a458843c38716 0x8a41fe857e87af 0x13fe2518490884b 0xfe426580d51681))) (q (q (w 0x3640688aca8c77 0x16d4217826c8d1f 0x104c49f46c58b66 0x1ca43b747438aee) (w 0x16441b286688ec3 0x210e1f88c2c8f1f 0x8aa423ca050af1 0xd7c3324857847e)) (q (w 0x11ac25c485d8b22 0x27f60b181aa92a7 0x2182505c46b096d 0x144c232846b17a6) (w 0x216c0cd86b113ba 0x1ffc07b801f18a2 0x1ffc0dc8a4790a6 0x113c03e80930836)))) (q (q (q (w 0x1f0442a8a9108aa 0x2b042748527081a 0x155429c811909f6 0x295e00f81e510b6) (w 0x26b252ec4230ecd 0xfac5054a638c46 0x131255ec44f1503 0x1432575c3ef090e)) (q (w 0x314422a840d07f2 0x321c2ff4af1803e 0x108c2228af10ece 0x114c22a840d0232) (w 0x11ac5724af1803e 0x2c4c5b14ae581ee 0x218c1ab8c750ece 0x2b9442984f109d2))) (q (q (w 0x2b96267885b003e 0x104c20689211521 0x2184581c0fd07ba 0x2154578807d15ca) (w 0x1ff2572c7c1003e 0x2182578c62308d6 0xeec4268af11242 0x133c4328855148e)) (q (w 0x2b043e088630826 0x2a4427d84e910a6 0x106c22a807d0a4e 0x4642aa840d089e) (w 0x73442d801f0a72 0x216c2aa8ac10f82 0x7c29c8a570f42 0x144c4ef84bc8f43))))) (q (q (q (q (w 0x7c5358118948f 0xac24884c695e3 0x131e1f789e9000a 0x26e42898c710979) (w 0x66c35886b313ba 0x131c42980f708d6 0x215400f8c510c12 0x27a2263c07d0ffe)) (q (w 0xb9a589c3ef1282 0x1b5c55c83c70722 0xecc000884d1532 0x145c427846d02b6) (w 0x106c0088ab30a26 0x206c428844f13d2 0x240437a86b113ba 0x1ffc3e080f70336))) (q (q (w 0x131c589885307e2 0x78c3e08af100fa 0x1e840d6855303b2 0x14e4293811910aa) (w 0x11b652b8865003e 0x1562263ca5d08a5 0xf7449f844f0846 0x1c944ee8b6e8f43)) (q (w 0xfe4429846b1416 0x133c2a1875107d6 0x215400f8c510aaa 0x1e823a8c46d0fc2) (w 0x2b2a3d0c85b07f2 0x11940578acd033e 0x15645d286050b02 0x11542278423088a)))) (q (q (q (w 0x218c31187a107f2 0x216c00f84f109d2 0x1d4443288550c12 0x2b94580419f899e) (w 0x13ec2828a67098e 0xad42df88630c0a 0x19c41e486730c46 0x31f437a878b13ee)) (q (w 0x133c0cf885308d6 0x219442a885b003e 0x67e3a881ad08da 0xdca263c4431341) (w 0x315454447a19332 0x217c3b3878710c6 0x110c22784490c12 0x216c628819f0a86))) (q (q (w 0x7c3f088650ea2 0xad45bb478788da 0x1e1c61b860510c6 0x6b40cf85430892) (w 0x216c00f8c510ea2 0x2194304846d0fc2 0x1d4621089a0833f 0x2e44227478789d2)) (q (w 0x1034550877e9037 0x206a427c1190826 0x67c291811907e2 0x10ac608485f803e) (w 0x16fc15a869090c7 0x10ac39a46918c0e 0x46442f8c1113ef 0x46600f819f0a46))))))) (q (q (q (q (q (q (w 0xf742368c510a85 0x7c08c886101fa 0x1034427881a833f 0x46443080fd07ba) (w 0x67a40dc19f003e 0x1d9c08c886116b2 0x103c3488bce909f 0x218c0d68865089e)) (q (w 0x67c07e846d109e 0x206c2aa811910c2 0x2c9c5b84119803e 0x144c39989b90972) (w 0x1f04227846b0836 0x13bc281840d10a6 0x7c08c885b134e 0x2a420cfc861099e))) (q (q (w 0x67c42a446d881a 0x1a462ec8b44833f 0xf742068c031521 0x306c31587fe9037) (w 0x1ce435b869507e2 0x11ac0d68b330a2a 0x21545e088530ece 0x1f8443089a70aaa)) (q (w 0x7c42d819f0a76 0x162c4ba419f8232 0x7c42d8119134e 0xfc4548419f833e) (w 0x269c29b819f109f 0x67e00f811910b6 0x67a42fc01f1606 0x218e08c885f1646)))) (q (q (q (w 0x1ffc28b87310c55 0x113c59981a30836 0x2bec1f8885308aa 0x6b40cf80fd10aa) (w 0x217c29d87e10aaa 0x1d9c4318119003e 0xf745da846c8c57 0x145c3cf87fe90bf)) (q (w 0x1f40d68b330346 0x103c22784550836 0x1f842aa885512ea 0x3f4315885f0a76) (w 0x46400f885b033e 0x67c07e83dd109e 0x7c08c8525003e 0x3f63218666803f))) (q (q (w 0x2ae208cc4af07d1 0x11242ff419f81ea 0x12b4326462b87d2 0x1e7e2ad861a8c9b) (w 0x24fa3f0c1530a29 0x3540fa484f8ab6 0x188c4c940318062 0x10fc24f830c90ab)) (q (w 0x61c0c2823304f6 0x216e0b18820861b 0x1f0a42fc35710f5 0x262c61f48638226) (w 0x271c272886290cb 0x16f2431c54710f6 0x179c43b49938ab6 0x29761cb887c94af))))) (q (q (q (q (w 0x216a544c3fb08a9 0x24cc61f485b82ca 0x2b962f288749533 0x2bc6272835717e5) (w 0x1a2a57dc5e910e9 0xf1a345c15502b2 0x19c2580c3530722 0xc3e1c883c7061e)) (q (w 0x2c0e15b82b90d09 0x2c4e1c58a45187d 0x2c8e0ab815b0d11 0x14d629c853507d1) (w 0xd461c28351078d 0xae615b82b90401 0x2082593c4231221 0x2cb6439800d0016))) (q (q (w 0x14e429b8a5d0fc5 0x2cce311860c94bb 0x2d1e2f382b11099 0x215e01682a910ad) (w 0x215c3038b4710ed 0x103420984550afe 0x2d661558604968f 0x115425583e9088a)) (q (w 0x21345a38873089e 0x21d42f288770bd2 0x2cb60038b2c96d3 0x113a5b7c07d08a9) (w 0x128c30c4b718886 0x29a453d4b81895a 0x2da64398b4716d2 0x24325c6c55b1701)))) (q (q (q (w 0xdd25c8c46b1552 0x128c2464b998b52 0x21cc5a38a7a974b 0x21ec5a987c29753) (w 0x2b9c2e78bae96a7 0x2ee615784529763 0x213421184490b72 0x2da45d888770bce)) (q (w 0x2ec64398b4714f6 0x19ba5d4c5231751 0x29da5dec3730b42 0x188c4bf4a778956) (w 0x14a412b850892ff 0x2d1c4398ba90956 0x21d41fc85e510ee 0x28da5d4cb691762))) (q (q (w 0x6c40cc890114ba 0x1f43d182b5029a 0x114c48886050fc6 0x20045a285090a72) (w 0xfa4224844314fa 0x21345a388730956 0xfe42f288770bd2 0x21b45b48bb110ea)) (q (w 0x3dc4f641b19752 0x297661384fa946f 0x15e25a3c5cf1689 0xe2c5314b69843a) (w 0x2ec62e786049753 0x144a5e3c5bf0c09 0x12da4cbc54d132e 0x2cb25e6c51913be)))))) (q (q (q (q (q (w 0x14e45604b2d90e6 0x244046882097a3 0x2f542ad8b7a97bb 0x2f8620983e896f7) (w 0x2fa6410895f18bd 0x2fae17686390c35 0x6625f6c2890c09 0xfc41f44bf5829a)) (q (w 0x11425fcc52d17ef 0x113a228c3fb0122 0xb843074bfd885a 0x18345128332980b) (w 0x198c33486210682 0x131401884ca981b 0x160c10b8a3e9827 0xf2251fc5770b02))) (q (q (w 0x26cc1e54c15948a 0x308e27f84ca9837 0xbe2614c0d303f1 0x30b630f86190636) (w 0x187a618c4830c3d 0x30d624186190636 0x120c61a82f90c3d 0x30e65578a7a986b)) (q (w 0x8aa60dc3491835 0x31462bb85810486 0x31561c481c90791 0x132a630c0e50281) (w 0x31961fd8a830946 0x16ca254c4a90281 0x15fa4e8c5bd13a2 0x2a9461c4c678826)))) (q (q (q (w 0xfe42c04aa58992 0x31ae1fa83e89873 0x184a639c3f918a1 0xb843084c7788ca) (w 0x31ee170832e98f3 0x31f62b385691915 0x15fa63fc3f908a9 0x17fc46d4c8187f2)) (q (w 0x32162b4856b1907 0x321e209840f0995 0x323637a8837065d 0x160233cc679188d) (w 0x2742623c02d005e 0xaec61f4c8f889a 0xc00481269923 0x24c626d89309927))) (q (q (w 0x123a513ca270cdd 0x16242bc448f894a 0x325e2568664992b 0x15e401a8c5d0482) (w 0xb741c6836e9933 0x326e04d8a14871b 0x269a633c3f118cd 0x17543bc4c9d87e2)) (q (w 0xc542b4837f0b6a 0x199c551866312d6 0x146c2758b5a993f 0xdfc2da85bd0ad6) (w 0x328631a86190c36 0x25ac1098be10cc9 0x327c6508be185f2 0x18d430d861901b6))))) (q (q (q (q (w 0x16ec1be82f8993f 0x174c33d8443062e 0x17541d1867a86fb 0x25ac18a85690ef2) (w 0x16ee3338aa30cc6 0xdf42dd8b81193d 0x18d430d861901b6 0x91430385e286fb)) (q (w 0x104c33283670412 0x16d42b58c3307d2 0xdf45f0837f17d6 0x2e0430d861901b6) (w 0x16d422285bc8b77 0x36c57c81f697c3 0x327e5f084451292 0x9b425f82ad0b01))) (q (q (w 0x16cc213842916b6 0xdfc17c820f193e 0x186406d85bb17c2 0x12e225fcb810c36) (w 0x52c3f945bb820a 0x16d264fc88d1026 0x20fc1f44ca18ba2 0x25ac1318be11947)) (q (w 0x2a8c33383150ef2 0x36c25f86630ad2 0x2ae2652c61b0c32 0x163c6524ca7820a) (w 0x1cea25fc4bf0cc6 0x329646f800b000e 0x222400580071049 0x2c3964ca9801a)))) (q (q (q (w 0x203c006880f000e 0x289e51386569957 0x259e30d84a712cd 0xda074c0e90cb1) (w 0x156c2c04cad87fa 0x32c62ad8578995f 0x4fa325c4af0c95 0x17542da40418082)) (q (w 0x1f2a65ac25f1967 0x180265bc8c309ca 0x188c0744cb98b9a 0x11ee23d83e89977) (w 0x254a65ec6350cf5 0x11242ef4cbf8e4e 0xf741ef85428bbf 0x177e2ef867a9983))) (q (q (w 0x3282646cc8d0789 0x165c4234cc384be 0x211e022813e8b2f 0x1532662c5890c01) (w 0x1ef40e88bbb9776 0x19942678c330682 0x331e321880f0cc6 0x17fa664c5951889)) (q (w 0x165466486650cea 0x311662286689993 0x19a42ac82410af1 0x2c5431a85951896) (w 0x332e3218b149897 0x32aa666c5cd0cf5 0x331a665cc4b1996 0x13ec4058607056a)))))))) (q (q (q (q (q (q (q (w 0x331e2ff880f0bb2 0x332c6638cc91955 0x17a44084cc78b12 0x332e15a89129993) (w 0x1662667c78d0e49 0x1986330824d0826 0x2482668c5e70ffd 0x15e2669c413081a)) (q (w 0x11245ea4cd58b22 0x179c4094cd78846 0xfc466b8ca299b3 0x1cb2651c55b101e) (w 0x1ff266bc4890862 0x162c1f447fd89b6 0xf745bd4cdb8b9e 0x337631e8cdb0b32))) (q (q (w 0xba430d84a70c72 0x9945ea8c511956 0x203c001806d04d2 0x24842ad85810486) (w 0x89c39642659946 0x186430d826d01b6 0x9b25f5c63917d6 0x36c176872d044e)) (q (w 0x337266fc6190c36 0x32ac5f58cdf0c7e 0x90c40782870b5e 0x328c490855b0b02) (w 0xecc1364cdd84ca 0x2c646284ce1844a 0x1604132820f19c2 0x195a671c55b1946)))) (q (q (q (w 0x144c39989170696 0x338c1138cd71012 0x2cac2328ce11002 0x205c310863f0c7a) (w 0x203c1078beb19be 0x24842c1855b0b02 0x2f5420d82651946 0x181466c426599ba)) (q (w 0x32ac141825f0ffe 0x16041218cdd04ca 0x99665189210ab6 0x1ffc113842f0e59) (w 0x16042e688130bce 0x9942da85bd1946 0xed417c47ff8ab6 0x2fae668820f044a))) (q (q (w 0x16641ef864f0c36 0x328c49085810486 0x2f842f1820f1026 0x156c13285b50ffe) (w 0xfa45f584a699a3 0x204c2f18cd10b1e 0x328c2c08921101e 0x156c1328be10b6a)) (q (w 0x20fc66d47ff8ffe 0x328c490880f0ffe 0x1ffe2ad82650b6a 0x336c65582ef094d) (w 0x1604121880f1942 0x9942da8ca31242 0x213a5f5c7ff0ab6 0xfa2427c3df0c6e))))) (q (q (q (q (w 0x17544278b2b0b1e 0x36c17786191956 0x24842c08243101e 0x9945f085b51946) (w 0x1ffe5f587ff0ab6 0x213e65585d50c9d 0x213c107863d0bc5 0x186c25383e90b1e)) (q (w 0x16d45f08beb0ffe 0x24842c0824304ca 0x996407855b1946 0x114a3ffc33d0995) (w 0x83c1d7484f8856 0x11ac52343ad875a 0x224426d87c4875f 0x21ec26d87c297d7))) (q (q (w 0x135426d87cc9947 0x1f6426b88d099a3 0x13943e44cd199a2 0x335e66888b3114e) (w 0x337646584d70fa5 0x337e3eb84d7119d 0x181a671c2651029 0x6bc62b4ce58b2a)) (q (w 0x1b3e3678718835f 0x202a62bc4110091 0x256e4ad879d03a6 0x51a673c4e90aa9) (w 0x18841924ce981d6 0xdc433880df05b6 0x1aa4374878d030a 0xd8c67440df871e)))) (q (q (q (w 0x43c4104ce99866 0x12bc33c4ceb8212 0x33ae0888cea8cf3 0x336a3bcc00d0ef1) (w 0x27fc5954cdb8ad6 0x29861e88a609657 0x2e5a494c5651251 0x84c6744b97879e)) (q (w 0x171e2b185c699d3 0x2bc2670cce1067d 0x1a7c0444af183a2 0x22246544ced8d06) (w 0x129c327861a9953 0x2e860158ba08c9f 0x251650586231289 0x33be2b4856b0c01))) (q (q (w 0x114c1f5841b1799 0x15e45ff859899e3 0x1b4141826c99e7 0x199267ac9d917aa) (w 0x2643964cf78646 0x27451d4cf9813a 0x33f61c786ee99f7 0x33fe2da8be10bc5)) (q (w 0x1c005800d0e99 0x254c4534d0191c6 0x188c45a4d03916e 0x26743384d059162) (w 0x16b4300499d973a 0x3426235860c9a0f 0x13a2325c64b18d9 0x5345b64d0b8a72)))))) (q (q (q (q (q (w 0x2c00681fa96db 0x7d2686c567000e 0x188c4784d0f801a 0x1aec3784d1191ea) (w 0x344e651886a8de3 0x2bd21bcc09d06f1 0x11842a74af58906 0x18e031872c9a2b)) (q (w 0x1324266840d14f5 0x346626d89529a2f 0x18a2bdc3eb0af5 0x1dac30740638056) (w 0x1da63b486ee9a37 0x20424bfc97f0a99 0x347e40a8d1d84ca 0x2a1a690c2e10661))) (q (q (w 0x31762c48c5d1932 0x3266006800703ed 0x255c691c14b0fd5 0x162401a4d258332) (w 0x34a631a86649a4f 0x1f22691c15d1a45 0x20d2695c10501ea 0x34b6005800d000e)) (q (w 0x34be0a9815d0fb9 0x2202698c14d0fc9 0x34ce3e2880301ee 0x34ac3e180f710d5) (w 0x34de005800e9a6b 0x3292696c8c91a59 0x120c5524ca5801a 0x103c20988fc954b)))) (q (q (q (w 0x34c21681f89a73 0x2cfc2578af50c3a 0x2a9453a8d3907d2 0xcca69cc483155e) (w 0x52c0d74d3b820a 0x34fe61484c89a7b 0x32ca6a0c2ed17b5 0x6e41e34cb384c6)) (q (w 0x16412e4d438692 0x23326a2c36f06e2 0x35264658d478bca 0x27ea6a5c44b0325) (w 0x31e26a6c2bb0106 0x25d43244c7988d6 0x18bc36d87768c93 0x308236dc30905ca))) (q (q (w 0x15a43314c218c42 0x24cc4b24d4f8ada 0x354e00482f89aa3 0x25f24cec3971339) (w 0x1e8428b4d5583ba 0x355e2f288ae8f43 0xed46acc5e910a5 0x20c0cc4d5b915a)) (q (w 0x201a6afc15d1abb 0x1d7c2e54d618106 0x2d261c88b489ac7 0x359632d89190789) (w 0x2c426b3c5e7115d 0x16743374b11844e 0x35140fe821a8b3b 0x34841708c7b003a))))) (q (q (q (q (w 0x86a6b4c6e7106e 0xd143464d6b803a 0x59c4c04345869a 0x35b620d8b28869b) (w 0xbe26b7c0750325 0x3c40cb4d718416 0xe8c1cf882c9ae7 0x22c46828c049aeb)) (q (w 0x35de0488a14980b 0x193a6bcc25f13b1 0x8fc01a4d7b841e 0x35fe21680309afb) (w 0x114a6c0c42b15f1 0x36160468d83885a 0x10dc203827d1711 0x153c2a68673092e))) (q (q (w 0x1cdc4c3878b0a2a 0xdcc3d086ed0dce 0x7041c5815d1626 0x2e260ac867c8f43) (w 0x22ba6c3c5890cc9 0x30cc49585f71762 0x270c15a8667099e 0x22ac0e089730792)) (q (w 0x350c3e486ed130e 0xe2c1b786e70dea 0x1bbc4594bb190d6 0x14143334d899162) (w 0x2ec44538d891b17 0x1bd46a187c90f16 0x22c4170836f0dce 0x3636456886b0716)))) (q (q (q (w 0x270c2f289e70cc9 0x16c45dc4d8f92e6 0x288a2d8c8ad0c36 0x2ee60e0838b1386) (w 0x156c66ac21d19a9 0x364e157884e9b23 0x2ee431c8d911059 0x22b412f85b10c42)) (q (w 0x1d7635c875c9b2b 0xd043c58b211761 0xb841b789730dce 0xe2c4358d951162) (w 0x18124b9c8ad04a6 0xa942bc8cf319b6 0x18fc456855b055a 0x193a6cac20b0c72))) (q (q (w 0x3654416855b1b22 0x22b42d8825f0cd6 0x36241b18d8a8b63 0x1bd46a187c90f16) (w 0x22c4170836f0dce 0x2a8a6cac86b0716 0x1f243c58d890a0a 0xdbc37386f51a86)) (q (w 0x21ac1c588b105c2 0x36246ca882c9b13 0xdbc373878b1642 0x229c2d888b105c2) (w 0x201c1c5886b12e6 0x16c6456825f04a6 0x25ce45789e70c0d 0x181c6c4c56f08a9))))))) (q (q (q (q (q (q (w 0x179445782a5055e 0x365e15289729b2b 0x22042d88d950c35 0xb44166882c9b33) (w 0x18e42f288af12e6 0x1fa25dcc6211772 0x12342938a230366 0x193c10782710012)) (q (w 0xe2c33584a70c3e 0x166c4e18d951102 0x36645dc88a70c42 0x2ee644088070b62) (w 0x16c45dc85e51b2d 0x34142ce4bb99102 0xe2c33588b3180a 0xa8c2bc459d90d6))) (q (q (w 0x16742f289e712e6 0x1bac373876d0f16 0x22c42ac82e106de 0x94c2d8859b1772) (w 0x1676440838b10d6 0x106c2158b291149 0x181c15a89648b63 0x19bc3ca8bb98dfa)) (q (w 0x186c253862119b6 0xe2c4ec855b0b7e 0x156c6bd8cfe9b2b 0x35ee33589c31b2a) (w 0x173c6cbc4230b71 0x366e2e8882c9b33 0x2f84253884307d1 0x22b44558d7b0ab6)))) (q (q (q (w 0x85434587549af7 0x34841b88c05003a 0x20dc373879712c6 0xe2c335882b112a) (w 0x1bba602c8b105c2 0x270c6028d9d8f16 0x21ac458838b1166 0xe2c0e08b66980b)) (q (w 0x368652e8c369b3f 0x22ac2c48d9f114e 0x35a26cfc8ad0cd6 0x16434486c70d9a) (w 0xdbc1b8801d01f6 0x20dc373832f1a42 0x17c43394d6985c2 0x35a437a878b12ca))) (q (q (w 0x20ac44a8d9f115e 0x16e26b4c8b10716 0x147a6cfc5cf084e 0x16f4452855718ee) (w 0xdc42d8814902ba 0x31de37389950f2e 0x17c44958c210cdd 0x1cf43c583c90bee)) (q (w 0x2d9c4578c770dea 0x2292495c38b0382 0x5240ae846514ca 0x1b9c3cb83710c22) (w 0x31de3c586709843 0x141433386211842 0xd243e4892b114e 0xe2c6028d690682))))) (q (q (q (q (w 0x21ac45882e1115a 0xa4c6bd88071257 0x17fc5ac8d88980b 0x179445785bf1843) (w 0x188430d838b0ce6 0x22ac2248a729ad3 0x1e542c18bb894e7 0x1874310866f144e)) (q (w 0x22cc1c585bf14e6 0x114c02d861e944f 0x30445138b591842 0x22bc2cd866b1156) (w 0x2cfc4884a278bca 0x229c3d48c110aaa 0x22ac0d681c1037a 0x2d662df8b4494e7))) (q (q (w 0xe2c5ac8d690cdd 0x114a5acc5e5115e 0x1e345ac4bb98556 0xe2c1e386f7144e) (w 0x166c2f288af14e6 0xb444164a278cd6 0x2bbc5a286070bba 0x361c4f386390c6e)) (q (w 0x22bc51383411386 0x166c33588ab0bca 0x2d665e88554944f 0x289c4034c218fd2) (w 0x18a42384a27980a 0x1a2c30786130e42 0x3ec08085a702ba 0x1e5c690836f06e2)))) (q (q (q (w 0xf1c37a88370dce 0x181a238c2e10716 0x270c4f38579054e 0x17944578a7308e2) (w 0x22c4335882b112a 0x11c62cd855910d6 0x19ac2d3cd051445 0x301451384708c53)) (q (w 0x167640388810b3a 0x7040d98c21114d 0x6e43e488ab035a 0x29ce0ee8554944f) (w 0x301630f84a70919 0x168e33985a30a2d 0x16f22cec3bd0b39 0x1284494426984d2))) (q (q (w 0x614338843d080e 0x24a62a686730a9e 0x15c21b859f15ad 0x153c33980fb0202) (w 0x1e2c48689570a2e 0x1b9c3498737130e 0x30860ae83710dda 0x16fc456842b0b71)) (q (w 0xa941c586730efa 0x57445286f70f1a 0xf2437a86e706e2 0xb6c1c582b5144e) (w 0x201a152c8810b3a 0xa94403447188e2 0x2ec46c788ac854b 0x185c0c48a649ad3)))))) (q (q (q (q (q (w 0x1df26bdc42b0b7a 0x1bd437b86e70f1a 0x181c4f389c3078e 0x355c456838b0bda) (w 0x35a41298d7b115a 0x3084452831b062a 0x20ac43582db0716 0x179460888ae8efb)) (q (w 0x5a45328c17115a 0x22ac3be82f901b6 0xe2c61088a50cd6 0x20ac440886b05b6) (w 0x355e2c586068efb 0x1df60f1877d114d 0x1ea433482c713cd 0x24a445381e70a0a))) (q (q (w 0xd044e1834b0686 0x1bd43c583c70792 0x1bb437386ab130e 0x1df43f4814b06e2) (w 0xe2c16d886b112a 0x350a3bec6091102 0x1f2469a8349138a 0x33ec0a049c590d6)) (q (w 0x305c0b68a091302 0x94c2de861714ca 0xc6418d83151762 0xe2c4e288ab05de) (w 0x29920b6c42b05b6 0x5b417c80db02d2 0x305a0b6c59d1102 0x19ac455816d1822)))) (q (q (q (w 0x308445289c50efa 0x167416d8a270716 0x5b6415888110d6 0x10ac2ad8d930b79) (w 0x5b445785e5115a 0x289c1c58c21114a 0x2204435859d05b6 0x5b640382a51056)) (q (w 0xf1c187834b1251 0x1aac4c386f50f16 0x52c1b886ed0dce 0x21ac44a816d0fd2) (w 0x201c51386090716 0x5b6440859d05b6 0x155218cc8ab16b1 0xf1c4e189298a0a))) (q (q (w 0x52c1b886e70dea 0x5b445383190fd2 0x27141528a270efa 0x167416d838b100e) (w 0x94c6c6416d9102 0x11c418d83151256 0x1674149816d05f6 0x19f20b6c8071102)) (q (w 0x94c15942a58202 0x5b61de816c862b 0x2fc00c84070e01 0x19c421f804f0942) (w 0x6640cb854d0a9e 0x261c3c58187030a 0x1bb437386ab0d26 0xc661c7814b06e2))))) (q (q (q (q (w 0x22bc2f28cb11159 0x10fe1688249047e 0x11c61d383a91059 0xf2a2cec58d1971) (w 0x18123bec4611316 0x17546bc492b8bb6 0x24ac45785e5115a 0x27163108a2e9317)) (q (w 0x1bd44ca8bc90c39 0xd0445283cb02ba 0x18f407583250a62 0x11c415a82cd105a) (w 0x156c5ff4471887e 0x28c0444bb1843a 0x17343024bc98526 0x270c2c48d289843))) (q (q (w 0x1bd46a14cfb8682 0xe240a581af1202 0x156c4eb8cf29ad3 0x11c445785e5115a) (w 0x22d444082a7087e 0xc5221fc80702da 0x24040cc837300fa 0x164469443158dce)) (q (w 0x2e2238c3411386 0x35e63d481e1008a 0x6642a780a700fa 0x1bf435b873d0796) (w 0x22b2053c739132a 0x181445785e51762 0x2ec631e8675105a 0x29c1a086671385)))) (w 0x11945698515099e 0x22940ae8bb10c3a 0x22ac4c58531175a 0x14f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,1425454),(17,130868802688602808906743815),(20,109412682498185),(24,116009685147786),(26,1044959370579132584),(32,65289410570967669760229511),(45,125358487199944),(49,5829869268257387700254),(52,129207784136843),(53,1269899),(83,189339275035840294885290899930947107217972129962393631),(98,9298280542513307353304),(111,8458230325794783856379381913198618),(116,4464634536726706454560),(126,1139547609419415733),(140,134705476894920),(145,2332739577028079428812985531121696),(182,7896044233145682206806),(191,981886983952629915),(192,7822338331537795268742),(207,16926990841650492131713038),(208,157786026164250),(211,15089945614031377539106),(215,10551785325185745502233),(216,14564114486),(231,3357676734178849406990),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(256,14905419600110310195234),(257,92918531571846),(258,95117554827398),(259,99515601338502),(266,23757406307),(269,1324083581899038726),(277,819750800968704134),(286,127243279689435022388150280),(296,70124486732194071539032209),(299,1135044011470176484),(302,10994736874783114616842),(306,133606434652190),(308,1058470170803429515),(309,32039522930116279035576326),(310,837765199746654346),(311,1053937981860438154),(312,1053944578930204810),(338,963137299869344482792256454666),(348,14905419600110645796898),(369,11289668611578937106450),(370,11289920813158069854226),(371,11289920815357093109778),(377,12987052816778589241376),(380,837769598330101906),(381,1089973376620331187),(382,1089971177462849682),(383,1089973376486105234),(385,282280554205729115229634494482),(390,25942769221037435847080815516898551768567796441114),(391,1711543788650274848),(393,63140865398124028221031240494364557378),(394,8377070974098597536367892620369946),(396,20771215915279992755492794126762762269),(418,123617129618052973334986786),(422,64684431138816591129526358),(424,1441184319908610073),(444,13557424263),(446,9335174031210683580598),(454,11585118260682304167978),(470,138551150198940),(471,4243161012353010024470),(481,37783174879837282938126358),(491,15168102535),(493,12618009843415447429145),(502,179225227747334),(513,93696068076206599713513494),(526,1486246157188956235),(527,1486246156249423882),(530,15570755719),(537,10551929453568162258958),(543,2709831854235797776328628478006816134285410336),(552,118211057164423),(558,1860049874130239575),(566,1053962174136418505),(568,76473524172115505299767353),(569,12470512451469814947858),(570,12470512453668838203410),(573,8412683687543608770707),(583,133055269986450),(595,133605831123122),(596,65289853522526062886723734),(607,9187577560622870315190),(611,1761485),(628,1026944424662982860),(629,1121521666105204940),(637,1121521666642092236),(639,1089990971155439762),(660,139103523528904),(666,125359426699421),(676,12618482721376321060879),(684,16242262243),(686,16645005501),(701,124255954870343),(706,1621361844068098120),(707,113652309244507547402698829),(713,128657491943628),(715,132506319397033),(716,1117024664621220008),(718,1139543212647907497),(721,940939006552453627966268989466),(723,5111766447781378651271684673699872),(728,104580754330261993560694815),(733,12617969311018801094687),(738,15772262542),(739,2535581007851665260734022372622370),(741,13429734148749316948012),(751,9335151511563211866284),(752,1135039612953886948),(753,1135039063399170220),(757,215511796105262),(759,15771746443),(765,1135039063265132763),(786,1094493471136735379),(788,599227661157704436977349623840),(789,1085495068847669448),(791,13724918087124272185396),(792,13724936101522781667380),(793,13724936103172250435636),(797,14497276051),(804,74962440810706743259365588),(805,76473708765689468830515373),(806,1135041812513890484),(807,9298276039463032750258),(816,131957033476281),(828,16443654333),(830,14351864145614343323654),(831,1860017436120989718),(832,14499438098204019736582),(833,14647012050793696149510),(834,14315123789751604543522),(835,2312442300355490579888528234397714),(836,14942159955973048975366),(837,123615100291544634567647238),(838,15089887040847405711394),(839,14429675667),(840,139104932995277),(841,3514655),(842,3547451),(843,4612172457220426514492),(844,2271877479334687806636249575604240),(845,3318025),(849,3449113),(850,3514649),(851,3547417),(852,3416349),(853,3514653),(854,3547421),(855,37782916629910654881579022),(858,1117015865104793657),(859,3547423),(860,14647165183078376472610),(861,14794739135668052885538),(862,14499591248083033849922),(863,217710819360814),(864,3187043),(865,1139547611231617208),(866,8707921672960638042284),(868,3187015),(869,2150183021712667094620374800023562),(871,2711851),(872,1085496716437094571),(874,3186995),(877,36272091640008663909163026),(878,2892087),(880,3449143),(882,3547447),(883,3383611),(884,3416379),(887,1711436585998639164),(888,11695686131284848214050),(889,80273610948675),(894,3547457),(895,3219811),(896,2028448957264014187361744988487686),(897,1117015867454570701),(898,1135039612953886923),(899,3252579),(900,14942313105852063088706),(901,15052993570294320398402),(902,3285347),(905,3187019),(906,3318105),(907,15772377303),(910,3187027),(913,3383639),(915,188572754444320),(916,3514711),(918,711649014735487006),(919,4612208486017445355549),(920,2842911),(922,1654985),(923,3514715),(925,1089951383434608754),(929,9150666049830000468166),(930,194072191795260),(931,1080944184179867760),(933,702641815480746012),(934,1116972981198831736),(935,1053922586415644778),(936,14698602701),(940,277330306792363168098576302114),(942,2271899778577775211286597128749090),(944,3039575),(945,1292566082363998234),(946,11585118278274758623261),(947,16108044462),(948,1670904189352304700),(949,3416435),(950,3449203),(956,1026919683100868776),(958,4169401040611760668689),(959,1135039612953886924),(960,1441184320109936669),(963,1026944424797216983),(964,16174915760),(966,3416445),(967,136903694557337),(971,3383667),(975,134156727967922),(976,20771459326488434554278665570593619999),(1007,11326598117525976858630),(1008,1558295504352665629),(1022,4464634531228745654297),(1023,972895730301067431),(1037,1139543211507392713),(1038,190771777634336),(1040,819735405792378934),(1042,837749804301860922),(1044,1950089428668399638),(1046,963869287847886934),(1048,981864992377716826),(1050,1008886590141939808),(1051,3383607),(1053,86441553801710807428620317),(1055,16309305557),(1057,16711958729),(1059,65289410570967669760229521),(1061,1135006073687965820),(1063,15772377230),(1066,4612231017208245256224),(1067,100067437764751),(1068,1163339),(1069,6715331001493094449206),(1070,136905573720233),(1071,1116992766971658265),(1073,74960116147105199498666038),(1074,4612122911575667769376),(1150,1094495120471548102),(1151,129207784521867),(1152,3383583),(1153,2629919),(1154,1445673074652561430),(1155,11437373169657520209951),(1156,157783945510944),(1157,9150666047626010296409),(1158,10551947470165694996502),(1159,6420237140058287759494),(1160,13557424273),(1161,238048025903136),(1162,157783677075488),(1163,3449209),(1164,3088705),(1165,1445722008624889912),(1166,4464634540572849602592),(1167,8264979067335235330075),(1168,133606435258566),(1169,1026940026482163865),(1170,1697874653785276430),(1171,1544752266454679566),(1172,136904298463385),(1173,139104395591853),(1174,29319698112917294823981078),(1175,3088695),(1176,1693419988130127897),(1177,176480005750844),(1178,1589803657770450970),(1179,8855148803293056737310),(1180,16309330098),(1181,16617053857906804222948496783695994914),(1182,117659422040150),(1183,9150666049830000328902),(1184,14497276039),(1185,1026937276897755275),(1186,309521584070549424160954171448),(1187,15975290227836303171598),(1188,15772434571),(1189,86441553801713007995387935),(1190,86441775180671684450902047),(1191,1080949679992578107),(1192,1163335),(1193,12618090910408166268950),(1194,8412683683694915035271),(1195,10551947470165694996494),(1196,10551974509357457203214),(1197,123155906691105),(1198,131953878458426),(1199,1094477525801844870),(1200,282280554095039643588122443794),(1201,1396182408629731366),(1202,1441220604195176496),(1203,9298276039463032791218),(1204,10551974489564368805902),(1205,837771247731761298),(1206,139104596893867),(1207,2629947),(1208,1445688469694595114),(1209,1121513966771503190),(1210,139104396075240),(1211,127558516924591),(1212,1139547611231568050),(1213,2213825479221526577166),(1214,123708548317337),(1215,37783396492990288788684832),(1216,963850593868234838),(1217,7969898772231695442056),(1218,55314591967526261657600136),(1219,3514721),(1220,2892097),(1222,1896046233139855382),(1223,3579028655864109285398),(1224,1654799),(1225,133606435012778),(1226,3383643),(1227,3579078226249758883872),(1228,2842939),(1229,2580767),(1230,4612208486017445126173),(1231,1134987379708313724),(1232,1761482),(1233,1139536065151533256),(1234,1139536065151107225),(1235,139103523578056),(1236,436897546393485344),(1237,9335065931070697578586),(1238,4464634531777025081376),(1239,238048294338592),(1240,2629943),(1241,1445686270402805782),(1242,2810167),(1243,1292563883072208918),(1244,3449175),(1245,2810143),(1246,26599578080272879938953242),(1247,3088727),(1248,2547999),(1249,1117010367546572857),(1250,1693488165703065656),(1251,9150593984536427307062),(1252,2892119),(1253,14315123807345938333762),(1254,16980418748),(1255,1621353595046060072),(1256,8670987639222433071242),(1257,1400652473420890154),(1258,18136064257745605194104854),(1259,1139547611231699122),(1260,133606502391978),(1261,74959267578856266007511130),(1262,3416411),(1263,2842967),(1264,1135044010932404336),(1265,1558308699096408090),(1266,1139547611231748312),(1267,1121524414682103894),(1268,891808394335355014),(1269,125358554284230),(1270,26599578080260235488051214),(1271,131957100101662),(1272,127556637876399),(1273,138548934582331),(1274,1089973374874959933),(1275,15772377289),(1276,1135035759427665981),(1277,2066251526631850164238),(1278,5903674262249538740366),(1279,16309330130),(1280,1058470171004756141),(1281,118211795427475),(1282,16174620839),(1283,16711983288),(1284,132505715417264),(1285,12618090910408166268998),(1286,128657893621807),(1287,128657894260832),(1288,132505648308360),(1289,76473708761182573084483798),(1290,1163399),(1291,1441182670238515217),(1292,3039547),(1293,3039553),(1294,136351858475181),(1295,833263249520951440),(1296,209460992081952),(1297,563013729122713632),(1298,3039543),(1299,117653515804703),(1300,1445688469694595098),(1301,16616688732438838669006218255830958086),(1302,2028404384168011861222355525255174),(1303,1693481561117065272),(1304,13872496542762679066649),(1305,9298275992726473170974),(1306,977373487780929670),(1307,26599578080260235488075790),(1308,1117021357562339383),(1309,10134601863),(1310,13651153631026661179442),(1311,68311614263863674535338006),(1312,1135030265561317532),(1313,136349642858551),(1314,1445688469694529562),(1315,3357699279667662995478),(1316,3121467),(1317,129207314727054),(1318,129207784038539),(1319,1441218404903419936),(1320,1139543212648317098),(1321,1666466560019808306),(1322,13651108582383788974135),(1323,131953609588783),(1324,11585073225236054728730),(1325,16175169737),(1326,75264524660127665212891353),(1327,16175136817),(1328,282280555275775397087943393298),(1329,37783396492985339107278880),(1330,129207314825370),(1331,131953073455153),(1332,15772262598),(1333,1646734),(1334,8412728725739308417174),(1335,118761685852310),(1336,123709488177302),(1337,123709554942105),(1338,1094495120404332698),(1339,1026944424797216968),(1340,118211594215559),(1341,125358889861320),(1342,13557424287),(1343,14430060745),(1344,12618469225971206258775),(1345,118211594076295),(1346,29319698112917294823981070),(1347,1026940026280837319),(1348,14429569159),(1349,125359426855112),(1350,13872496542762007986201),(1351,113643639274792352479641625),(1352,128657491853510),(1353,9298280542513307254996),(1354,9150598488137598763160),(1355,8043744272225300602907),(1356,4612172440176452567072),(1357,12987016787981636993041),(1358,113650833504979999760252960),(1359,133605831172309),(1360,15772377286),(1361,136905573990569),(1362,8966144560948835467414),(1363,6715263390866586460175),(1364,1292581477406097430),(1365,157786428866592),(1366,3579064684661128249366),(1367,120410617782426),(1368,10551929440923711389721),(1369,3357640720225304567830),(1370,134156727967954),(1371,1292566082363932698),(1372,16926990841650492131688462),(1373,1441220603993653277),(1374,12618482736770088370263),(1375,16712081584),(1376,1026944424662892697),(1377,16174096433),(1378,13873036977466138624049),(1379,113650834045416353091026969),(1380,10551803340134145040406),(1381,14430126230),(1382,891808394939449488),(1383,13557260427),(1384,190771777699872),(1385,3579078226249758539802),(1386,4280162592939940921418),(1387,32039338462675541940060166),(1388,1139539913509396685),(1389,139103993348301),(1390,13288857745),(1391,1396214294534086678),(1392,1292563883072307222),(1393,16926990841650492131721238),(1394,128655075188790),(1395,132506923581645),(1396,132506319249577),(1397,1094493471136882835),(1398,194072191860844),(1399,76171514199766513722491084),(1400,66526963531801),(1401,10551929453568162258970),(1402,1094495120471548039),(1403,1654855),(1404,1654919),(1405,128655074705455),(1406,1292583126337929242),(1407,130307430449352),(1408,1441220608355901472),(1409,14315123789751940145186),(1410,1441249195926708256),(1411,1121529913046376658),(1412,3579064714901120614422),(1413,136904366031017),(1414,136904365760681),(1415,1121529913046130869),(1416,15168036999),(1417,4611951757196500664346),(1418,136905574195416),(1419,119861130453138),(1420,1851527),(1421,1414199006430904362),(1422,15705260247),(1423,129758143275051),(1424,208923651973180),(1425,122407096840658888262115334),(1426,616561847416868611005405929655),(1427,129206375014545),(1428,1558295503815794719),(1429,9298276039463033012434),(1430,819754099772031030),(1431,1121530461929537689),(1432,136905372655821),(1433,13651153631026661310546),(1434,13557391499),(1435,129758144315531),(1436,15101239456),(1437,1058471270986375368),(1438,851282596369686674),(1439,125358889853128),(1440,14497276114),(1441,173181470933052),(1442,16712081644),(1443,136905372819661),(1444,15089999657227509891106),(1445,1094495119531794579),(1446,4612172457219889520669),(1447,9187573055923731234990),(1448,1121529914053034197),(1449,792356585258758941641344991264),(1450,7047012391),(1451,14429634643),(1452,1026944420837302425),(1453,9003105606939157643476),(1454,32040186972370535933100038),(1455,4612167944823229603866),(1456,4464580488581228134432),(1457,8892393559566422835232),(1458,72841802431857728506036250),(1459,1121528806755500064),(1460,127558516859049),(1461,157783945576480),(1462,36574249204354882658869273),(1463,1622031),(1464,1679558),(1465,12618482751613226860566),(1466,284744042757759830836367278102),(1467,4612231017207439818781),(1468,1135039063265132746),(1469,9298253519816232632522),(1470,9298240006267967594700),(1471,4612231017759880216632),(1472,133605831155925),(1473,1666466567536140370),(1474,36573216146123571549315086),(1475,12617969311018800898073),(1476,963137300016918435382201303046),(1477,2271899778577775247328590166507581),(1478,133606435135701),(1479,581647),(1480,284753715345052498618726211606),(1481,10589516532345838239769),(1482,32947139632030936394186758),(1483,32040223946946570214768650),(1484,11585037204685372932122),(1485,114859759901112008570265632),(1486,1558295504352436253),(1487,3039579),(1488,118211594018951),(1489,16175169641),(1490,981904030141407378),(1491,436897546326376477),(1492,37783396492985339040170016),(1493,972895731106177177),(1494,139103523373213),(1495,132506990698695),(1497,1666456664415027250),(1498,9335137998015148269772),(1499,190229135450194),(1500,13557440687),(1501,436897546125049888),(1502,940929335145937252125610827802),(1503,8929206035155875692742),(1504,1089990971088363721),(1505,132506319397062),(1506,132506319511753),(1507,16174678125),(1508,9962030009453547438086),(1509,136904366022857),(1510,27506309415048039130251290),(1511,132506990485703),(1512,1026944424662507673),(1513,76171477315286115313942738),(1514,133606502392010),(1515,1139544311555875029),(1516,127557778874534),(1517,1139544311555596466),(1518,819735406262214710),(1519,783720904639373450),(1520,129207784546474),(1521,916177787583101432530488442964),(1522,1085496717980950733),(1523,7564079388915934544008),(1524,601707171482019217629267410998),(1525,9150422813659485626426),(1526,132506990387373),(1527,4612208489316382900256),(1528,176478126538784),(1529,436897546393550880),(1530,10551947455322220896270),(1531,125358554316999),(1532,1139536064748880071),(1533,1819479540909793286),(1534,14698463371),(1535,15168250022),(1536,118761685434503),(1537,1139543212648243401),(1538,8966135553199758000274),(1539,63475173277808086433841299),(1540,11806479223655571611689),(1541,921139219441970303187357958226),(1542,5050894460773731803735194545209366),(1543,123709488177312),(1544,138554640253129),(1545,972895730300936330),(1546,2213875027614258954266),(1547,125359024046237),(1548,139104932995307),(1549,2029358041783033077782),(1550,4612172460518827065376),(1551,136903627710614),(1552,139104396075184),(1553,73148055835491134084399250),(1554,1121523865732448430),(1555,132506923630797),(1556,98416425255046),(1557,9187564044325960188108),(1558,8966135548799832473746),(1559,118761685704839),(1560,1094498968963571890),(1561,1121521666105114777),(1562,73450582456316567458594962),(1563,9298280542513911333080),(1564,15168364710),(1565,9335119983616638746824),(1566,1441220604195176480),(1567,1441220604195110944),(1568,1121528813534773422),(1569,1139547610493149365),(1570,1121528813937426601),(1571,15167774855),(1572,1121523865061089449),(1573,1139547611097399465),(1574,65288783422205408773849233),(1575,797232803033186448),(1576,1017922379652120710),(1577,1558357077607989274),(1578,1441184319573041169),(1579,896308694488260742),(1580,4612122915973714280480),(1581,117269494126185788209430562),(1582,616566985757484381598423367854),(1583,1094498968963268755),(1584,65288783381671362860073107),(1585,1121528806755491872),(1586,118211795402887),(1587,14564270246),(1588,9335174022963272556759),(1589,1026938926769209543),(1590,1139544862318100653),(1591,1121529913650372809),(1592,614471),(1593,1017931725500956806),(1594,15772344525),(1595,226507784880188),(1596,111829918476942290041921591),(1597,11437499272096421175334),(1598,1876183),(1599,1761422),(1600,15571017894),(1601,129757943210096),(1602,1876080),(1603,128107534688406),(1604,8892398125847609508040),(1605,15571108055),(1606,2213861520664204541990),(1607,71032730726999372837544074),(1608,11806479189566281744401),(1609,963870386017198219),(1610,136905372745894),(1611,1121523865128444088),(1612,8412526040113959207050),(1613,1302663),(1614,139103523578055),(1615,8855274911783164182555),(1616,1085496717980573866),(1617,9150404799260976144438),(1618,8929251051358054056050),(1619,26296202859679909463449614),(1620,837768498281513018),(1621,810742502202261534),(1622,747680011046158471),(1623,133606434980006),(1624,133606435258534),(1625,1139539913509134509),(1626,1139539913509036205),(1627,9150566928848098377817),(1628,1139543212648366256),(1629,37783396492990288788652064),(1630,1139547611231781052),(1631,34760196392146838866886678),(1632,138553096478876),(1633,1085496717980590253),(1634,136905372827824),(1635,9335174030106943537182),(1636,128653464035358),(1637,238056146141216),(1638,1139544862318485692),(1639,3121495),(1640,1117015863091470423),(1641,133606435135689),(1642,136904365695145),(1643,1117015867252736089),(1644,131951998918686),(1645,1085497818096672980),(1646,8634085116382599127127),(1647,8929233021562488823895),(1648,55617340012339222881157258),(1649,129203220398110),(1650,136905372336297),(1651,1026944424528674976),(1652,75263159357832243644145800),(1653,716156463526002742),(1654,163421989087055435124835434502),(1655,16175112368),(1656,60149298811020685395771418),(1657,1117024664151195814),(1658,8966180598540001484974),(1659,1121523863249158325),(1660,788216806007496734),(1661,76473524293730288297230393),(1662,14020088512500852023325),(1663,9298240006267967209642),(1664,1116991675178483832),(1665,846818694760842776950768074774),(1666,9298249001915302977622),(1667,8892389116999019921579),(1668,13651113095330339184727),(1669,1026944424662982813),(1670,124806650757288),(1671,68915413320611904489603206),(1672,9298249016208954138736),(1673,9150548930945954291766),(1674,1585329197751205905),(1675,1026938926634991766),(1676,103367622207080622914215958),(1677,1878064824006230066),(1678,133601266843678),(1679,86869069873182),(1680,11437499272096421175318),(1681,981870484633411611),(1682,86446239585456102966550542),(1683,9187564040474582171816),(1684,1139547611231748280),(1685,963853886832238615),(1686,1008905284121591904),(1687,711654509138894875),(1688,6862891406993494630427),(1689,7896044219949998620695),(1690,963870386016215063),(1691,564555065922452710034360025104),(1692,8966167083895043580058),(1693,11437373169657520111647),(1694,10551803352778528759833),(1695,7969961829223145488518),(1696,1139544311555645621),(1697,1441184869798633497),(1698,777516413555760094553181634604),(1699,131956428595296),(1700,131957100642400),(1701,7564011834922329391252),(1702,2066247023032222793745),(1703,16711983320),(1704,4612172440176452632624),(1705,837769598330101899),(1706,123708548309145),(1707,16174882992),(1708,117659421990998),(1709,128657223278678),(1710,10551749296938616569873),(1711,86441553675605619815735313),(1712,7895918079570966880271),(1713,14905473674646081077292),(1714,4464580488581496635440),(1715,131955757334575),(1716,265742616665235481),(1717,1324083581899038743),(1718,1558357077607800863),(1719,56825417187140972093513867),(1720,837769598262911122),(1721,1288112508703596570),(1722,9335016375533689962582),(1723,1187975),(1724,529899091830539455982283178000),(1726,8560307163784455504039),(1727,986404330495336599),(1728,15772377223),(1729,14698004619),(1730,14698029195),(1731,136905574195384),(1733,1121530462734844057),(1736,1121529913650045097),(1738,601711705544098043852789080120),(1739,129758144340138),(1740,132506923409578),(1741,72846525446935918360723542),(1742,1855551774074495036),(1743,1085496717511073962),(1744,623997044361412297609090728161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563851,get4 s2563851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc053853b114d 0x5b445a88071102 0x11944bc8cd6814f 0x277439e85150a9a) (w 0x57448686b11202 0x14c429d88a5114e 0x201c44080a71a6a 0x22b2053c16d116a)) (q (w 0x8f221fc5e50ab6 0x1ea44d680a50b0a 0xf6424f84a10bca 0x1a74070825d1792) (w 0x1a843ab86850d9a 0x9dc33e86890d02 0xcac02a82dd0652 0x61c0c280fb0202))) (q (q (w 0x2b240cc837106e6 0x1be448086e70d52 0x22541e486f50dee 0xe24149882b1152) (w 0x201c43582b50296 0x38424f854c814b 0x19f429286a1114e 0x40402782dd114a)) (q (w 0x1f840c3818501f6 0x261c564819906e2 0x240437389950d52 0xf1c37a86f70df6) (w 0x119421f88af19f6 0x20ac44a861d0c36 0x4ac0a5838910d6 0x20b4038829081c3)))) (q (q (q (w 0x1aa4156821d030e 0xf1c37a86f7062a 0x18f42ae86751386 0x52c1c480e10c6a) (w 0x5b445a812b014a 0x220405387e9100e 0x1fa46b487c880e3 0x22040538071100e)) (q (w 0x1264319407190d6 0x29e3aa8214814b 0xb6c17080711161 0x34f2038c86b1102) (w 0x1c02070c14b0ec6 0x15c11ec497086e 0x15342a780fb0202 0x24344ab8b290a2a))) (q (q (w 0x1bb43498737130e 0x1004453815d06e2 0x14c45d6853b114a 0x20ac45588a9112a) (w 0x52c5144315900e 0x404027867c8653 0x52c564819901f6 0x1a4c0c3827b0d0a)) (q (w 0xd0c1b886ed0d56 0x22541e483c7068e 0x52c435882b1152 0x21ac18a87e90652) (w 0x15411e404f900e 0x15342a780fb0202 0x6641ba8b290a2a 0x1b9c4ca8987032e))))) (q (q (q (q (w 0x57437a86fb1202 0xdd44cc8b28847b 0x40433e805500ae 0x5740cb819901f6) (w 0x153423484e684f7 0x24044ee873d0a2a 0x1b0c458827b0d62 0x141c34282010e2a)) (q (w 0xd044e1834b068e 0x21ac41588a9112a 0x4ae0ae84010256 0x1f434282c31af1) (w 0x22a444a819904f6 0x9ee15a815d1056 0x69c38d82c308c5 0x1c2438586bd0402))) (q (q (w 0x15342a78497086e 0x277439e8b290a2a 0xf2c13d86b11202 0x229c0ae823d0256) (w 0x2eb429d88a50802 0xe241c287e90a62 0x22a444a804f070e 0x201c435882b1156)) (q (w 0xe1c24b893a809f 0x10dc28a832d0a9a 0x1cf46a183510796 0x8f44c789dd0dc2) (w 0x2acc35886b31202 0x1004453815d121a 0x14c45d6853b114a 0x20ac45588a9112a)))) (q (q (q (w 0xe24070412b8692 0x1f2469a812b0fd2 0x21ac4408071009e 0x289c403816d116a) (w 0x2962027c3bd100e 0xefa038c6f50dce 0x16fc6a840e1809e 0xad4440838b19ea)) (q (w 0x5b62d388b48257 0x8f61c58bc70ce5 0x10ac13dc8ff13a1 0x5b4095823c862b) (w 0x22bc1e386f70f1a 0x214c2f488ad0bce 0x4ae44088b50716 0x10bc4c0810913f9))) (q (q (w 0x1ea46bb809308a6 0x7440e987e90f92 0x22b409581ad0396 0x270c45388530bd2) (w 0x4ae070804f1166 0x156c4908ae718b9 0x114c2d58c2482db 0x309c0498c33168a)) (q (w 0x7440e987c90f52 0x22bc45689e716ce 0x214c45585e70bd2 0x2204453812b0716) (w 0x4ae07088b5009e 0x2b9c628883f17ed 0x133c5bf423d8ab6 0x341431481ad0aaa)))))) (q (q (q (q (q (w 0xca645a88b31386 0x8f419489e71b41 0x17a445788ad1936 0x8f642988ab0bce) (w 0xca63028a0915fd 0xe2c070823d0255 0x38644088b5009e 0x28ba095c9d3065d)) (q (w 0x251c452423d922e 0xcae2d8842b0e72 0xa92196c1551711 0x13ec2aa42a581f6) (w 0x33d430243d98a72 0x17a445788ad0b9a 0x38402788530bce 0x323414b812a887f))) (q (q (w 0x220421f88b105c2 0x4ae027885310d6 0xa6414e89710789 0x4ac21f88b105c2) (w 0x13c429886b1102 0x17641f4412b9386 0x179c60c88ae88c7 0x183c052861288d3)) (q (w 0x1a343608777042a 0x11a445640a58d0a 0x13c42984698bd2 0x156c1be449f81c2) (w 0x4ae24f812a86fb 0x14f45d6858b0c91 0x22b42e6849f8cf6 0x22ac2f385e9115e)))) (q (q (q (w 0x3840278853087e 0x4ac1c487e90706 0x17a4456412b9102 0x214c234812a887f) (w 0x213a027c0e1009e 0x21434440e180fa 0x36c17c412b810e 0xaf461088ae88d3)) (q (w 0x34d440344e7856a 0xca625583288b0b 0x9ea2d3c3b9009d 0x17a4456855b0b62) (w 0xf1c37a899510a6 0x229c440838b0382 0x201a13dc8b50b4e 0x13c13d85b18776))) (q (q (w 0x18a60e08a2284f7 0x18ce40383bb009d 0x2204453838b0c52 0x22cc45a827b1a0a) (w 0xa7c195899284f7 0xcae2f488ad04a6 0xcac3d083151149 0x179c2f488ad0ab6)) (q (w 0x70444088a9112a 0x229c40385a710a6 0xcae02783bb116a 0xe2c3d0829710a9) (w 0x18a62f485e70382 0x153410a84dd17c5 0x1e5c4c386c10e3a 0x21543c587931606))))) (q (q (q (q (w 0x214c2f486290dde 0x22a444a81c10b4e 0x22041c588a71056 0x34142d888b11166) (w 0x22cc13d83530656 0xdca13dc8b5009e 0xa342dc432b8b46 0x177461545a38506)) (q (w 0x20b22eec6050c0e 0xc0a314c2d705aa 0xc0e1b9836f0196 0x192602783b910a5) (w 0x9ea34ec077016d 0x22bc44088b518c6 0x16c213dc6490bce 0x13c13d86ab8382))) (q (q (w 0x104c5d6427b914e 0x2f6a35ec6c31a52 0x1c562ad870185d2 0x26541b98b1f0a2d) (w 0xe241e486f50dce 0x2eb44528a970fd2 0xad452d88ab0a52 0x9ec4408c210b9a)) (q (w 0x1c6e2c6897484f7 0x9ee324827b1acd 0x195c32d849d0c61 0x192413d843e8c63) (w 0x1c7652d8bac84f7 0xd842c785070cd1 0x13c355827a8a0f 0xd4c172427b914e)))) (q (q (q (w 0x94c16d86d91b2a 0xdcc1b880c70256 0xe2c0ae890d12ae 0x31e37389010c12) (w 0x6640a585270fd1 0x240406388a501c2 0xc9c440882b112a 0x13c1dd880704f6)) (q (w 0x20fc6448604818f 0x1bd461f82b51aae 0x156c44088ab018e 0x192421f88b31ace) (w 0x1e3437740c7916a 0xb96458838b0dee 0x181c0f38b3919b5 0x1ea41ab87c90c0a))) (q (q (w 0x30fc64883c7056a 0x22bc21f838b05ca 0x22d413d80c70bce 0x31e32488b31102) (w 0x162452e8b4f186d 0x169c063827b1156 0x10fc2d388531ace 0xaf44b940c78c92)) (q (w 0xe2429d87e885cb 0x35b422946498792 0x24044ab807d0d57 0x192437a85b1132a) (w 0x31c13d804f09ce 0x10fc44085a710a6 0x9ea273c5a710a6 0x31c27388a50a4a))))))) (q (q (q (q (q (q (w 0x31c5138632818f 0x9ee1a583c6818f 0x28f2273c34b0fc5 0x1f7c17345a788d6) (w 0xe741d08b2c8b63 0x192615d8a4e8c67 0x34ea308c46b0c21 0x163430346d99382)) (q (w 0x1fc42f287f28eaf 0x1c2421e86728ec7 0x66215cc3430572 0xf4425e47779206) (w 0x32c2d84793879a 0x179445f45b183e2 0x134422d870a8f43 0x10f433647df89a6))) (q (q (w 0xd1c16183ca90ab 0x24ee13289ee91ff 0x2bca4a3c5e9003d 0x19fa4b8c10515c2) (w 0xe6a33fc6f5020a 0x20c4bd439b8de2 0x175e2eb85b88de3 0x262e2f489d90fe1)) (q (w 0x33124e0c7230b75 0x10ca147c28f0512 0x179446549d39556 0x1bc615d86f09453) (w 0x2e72517c4170091 0x5345564a9788d6 0x118426a88f295c3 0x15fa57fc54f0a9a)))) (q (q (q (w 0x274c0d84b1f8b22 0x104c28549d3899e 0x2dfe33386650956 0x2e262ca82d70c0d) (w 0x1f0a5d8c07907d1 0x1ef242fca4310be 0x2f1e2598d3501f2 0x7a5e4c2631941)) (q (w 0xa6c1e54be38772 0x5b62c4816c984b 0x199a615c00b1931 0x365a62ec64306c6) (w 0x2aac41d4c898ba6 0x2cee59d85b2991b 0x1c3c1f64c3b9876 0x27fe4ff88de9933))) (q (q (w 0x1e8a652c8df1949 0x23d267ac7b70696 0x22fa67dc7f3072e 0x2fd269ec7f3029a) (w 0xd043344d698d6e 0xdcc14b83c89adb 0x1ac448086e90dea 0x296450c8c789af3)) (q (w 0x13541a58bf29433 0x362663188189af7 0x255c14d829f1625 0x2c4e1c5815d1af2) (w 0xa6c6c6c29f1829 0x364e11f86009b1f 0x19a26cac3891af1 0x4144364d978b12))))) (q (q (q (q (w 0x1a343ef4da1914a 0x19c421e8b8a8fbf 0x26c469d4b8b8cda 0x1a7616a869c9b47) (w 0x368e0e08da30795 0x27ec35982991319 0xa846d1498d8336 0x32b26d3c29b1b4b)) (q (w 0xf408a80910452 0x5ae0b5834c995b 0xd36003800d1a6d 0x1d9a69bc31b0ef1) (w 0x5744334da98ab6 0x36b6075813c9b57 0x1d5a626c35d1899 0x1d405a4daf85ae))) (q (q (w 0x98c2e882909b63 0x74c3cd4db380ee 0x42c3964db58396 0xd8c31c86669b6f) (w 0xd2c26a865a9b73 0x36f61ce882c9b77 0x3402273c4e70fed 0x2fca6dfcb2d0696)) (q (w 0x343a54bf389aa 0x1d1a6e0c00b000e 0x370e0058007001a 0x3716170846b0c25) (w 0xa42135c16104d5 0x26bc3b8429180ee 0x371e14680b2935f 0x5860af81610d11)))) (q (q (q (w 0x30ca540c4cf1501 0xd842c48669168e 0x372e1418c2a9b93 0x346024dcd8492) (w 0x357c3d84dcf8ef2 0x30126afc88b1022 0x255c40c4dd18ef2 0x6d45644dd39126)) (q (w 0x357e6af88bc9bab 0x1f52646c1b51919 0x7443de4dd783a2 0x34346e84dd98382) (w 0x1c4184dd1801a 0x370a6edc00d0016 0x22ec6ed4dc391b6 0xd363d7834c9bb7))) (q (q (w 0x37764c9828717a9 0x71e3ea81c70fe5 0x2742285c6450a15 0x1de44eb4ddf8856) (w 0x378e2e686c49bc3 0x23126e9cdd31189 0x132a6f2c89302ba 0xf8c2874de78e86)) (q (w 0x47409081fa9bd3 0x23ec18c87f69bd7 0x2244450884511c2 0xfe463e8de68633) (w 0x2f046bf89a09bcf 0x31f43a1893f1682 0x15da49fccf307f2 0xfe42654d7f8ad2)))))) (q (q (q (q (q (w 0x2c0038d0e9bdb 0x1334206850e9a1f 0x1114548450f8992 0x37be1fc89a10c0a) (w 0x37c63f2814d1105 0xc663fb81b50631 0x22ba6e0c7ef1b81 0x22b26f9c7d509ae)) (q (w 0x135c4404cdd99ba 0x27c67c4df58f8a 0x18e0d2806299f3 0x2f1a0d2c5691a71) (w 0xb546d94bc7864e 0x192e107864a9a73 0x2d622b1c5630eb9 0x6f4378475d83c2))) (q (q (w 0x35360de8d4c8de3 0x1772515c1f11455 0x34403145dd8422 0x34e61d08d3880c7) (w 0xca26a8c38b1aa1 0xb542ee432999de 0x2b860da8ae08bbb 0x308e5d0802f1845)) (q (w 0x2b4a677c2871855 0xa0c1374db382a6 0x155459c850c84df 0x37de5f588808a1b) (w 0x14326fcc1530ff1 0x11b654a855508da 0x1f4a54ac7931129 0x22126fdc8ad09b6)))) (q (q (q (w 0x22d2440c88109aa 0x1ec26fec8d309aa 0x90c49f4dff8106 0x24fe6458c391bce) (w 0xe3c700c14b06e1 0x3816129836e9c07 0x20b468084d51a59 0x22bc26a88cc9c0f)) (q (w 0x22044484e0991e6 0x34bc69188089c17 0x383e0df8a9a9c1b 0x1f12708c1f719fd) (w 0x226c2e34e1383a2 0x2342f745c79072 0x35be0f08d6e9c2b 0x2c22088c1111b6d))) (q (q (w 0x2eb2584c51f08ca 0x7840c94db7808a 0x1bf448b8a9c9c2f 0x2d8254ec7490e82) (w 0x2a742a885f70be6 0x72c0e087dc8aa3 0x50451a813c8be7 0x2a760e0872c946b)) (q (w 0x317a5b0c0450169 0x7cc3094c5f85ea 0x1b459a41f383e2 0x386626a88b0966b) (w 0x1f4a59bc42f166d 0xa143254e1b8bd2 0x193a142cde314a2 0x7dc10381f914a2))))) (q (q (q (q (w 0x106c2274e1d83f6 0x388657e89569c3f 0x50a711c38b12fd 0x113a712c40d0822) (w 0x1f45fa4e27979e 0x332e66587489c53 0x38ae06b80d90c3d 0x38b60e981d10f31)) (q (w 0x203a717c1cb0e95 0x291462a4e318382 0x2a0a12dc25b148b 0x12460028c650922) (w 0xcfa611c0051845 0x30e430b857f0cc2 0x198603384548c2f 0x319617a84870c3d))) (q (q (w 0x11ee538847b14d9 0x29b62b4856b0bfd 0x17ba3a1cd7f0e85 0x7ec61c45ef812e) (w 0x18ee1fc863b1826 0x13a2510ca210cdd 0x108c2744a718842 0x16165e385849aff)) (q (w 0x18ea5e3c0f11595 0x38ce4a089a1085e 0x281415380270455 0x162c303857f0832) (w 0x2b965728876804f 0x1e622e0c5c10b8d 0x7343cd45c78392 0x25c0d54e35838a)))) (q (q (q (w 0x171e2e387ba9c6f 0x33ca708c2051c21 0x7ec64d81f50406 0x7ec7084cf39936) (w 0x2e4145807a9c23 0x68c427407b816a 0x23f663588fc8517 0x3392577ca6d15dd)) (q (w 0x349c2c48579047e 0x5c40ba874699cb 0x5d604b874682e3 0x22f25aec3d316b9) (w 0x38d42e347a18f42 0x37e66fc88c48b8f 0x38d63e985e50fa9 0xac2654e398692))) (q (q (w 0x6cc3cd4e3b805e 0x57428a4e3d837a 0x1cc648687311c7f 0x232a720c5e511ad) (w 0x74c3d84e438382 0x391e0e088089c8b 0x1faa721ce431021 0x1eea724c8090366)) (q (w 0x7443e94e4b8372 0x393e0ec85549c9b 0x2412728cb1317c5 0x232a729cd4301ea) (w 0x18e458a4e459c8a 0x1f340e687ac9cab 0x391c45b4e2d9c5a 0xb5c16a8dda9c8f)))))))) (q (q (q (q (q (q (q (w 0x39662ca8c489caf 0x1862200c4010a69 0x20745944e5b8ade 0x6cc725481d8382) (w 0x39761de801e9c97 0x2ca272fc26d0b71 0x1552568c1c115a2 0x15a401a4e6183ce)) (q (w 0x232a731c567041a 0x6cc4054e4d9c9a 0x187a2f9c5f30fda 0x39962648c2d01a6) (w 0x355a4dbc9b7032d 0x43409f4e6785a6 0xd4c3424e6981ca 0x39b60e587ea9cd7))) (q (q (w 0x39be1c48b6b1591 0x179c738c5e911d1 0x39d669783709ce7 0x1f7273bc85f0795) (w 0x39e672587bd038a 0x222a73dc1b30ff1 0x29b412b495d92ba 0x2c7e10e8b1e84af)) (q (w 0x89e1ff82270b01 0x1e721ffc1df0aa9 0x233273ec7dd0392 0x205a73fc7f30396) (w 0x2002740c8d10382 0x3782741c86f0382 0x38f473e4de19a1a 0x39f60d685549c7b)))) (q (q (q (w 0x292667e8a490ec9 0xad403e82170565 0x1b941e5819b0666 0x200267ec6fd0d6e) (w 0x373a2c2cd350b0a 0x181269acb5b0c72 0x12f26e7c5d10b46 0x26643f04e859376)) (q (w 0x65c4868d309d0f 0x3a263c485429a63 0x308a6b0cd610f51 0xc841b34c238056) (w 0x255c4818c3c9d17 0x1ce403e8d689d1b 0x119402d8b9d08a6 0x3a3e37a8c3e9ad3))) (q (q (w 0x1dde0a5877718a9 0x1152748c4f30aa9 0x79c7484e93811a 0x31860f08c609d2b) (w 0x49274bc14b0331 0x2b2a74cc0030012 0x176c5f64e9b890a 0x16341ae825097db)) (q (w 0x190458a42518442 0x2d141468abe9d3b 0xcb43498196851b 0x4b406081969d3f) (w 0x24c0d540c181e6 0x74c3da816301e7 0x20540d681cb0fea 0x22c39d4ea18382))))) (q (q (q (q (w 0x63c05a4ea3811e 0x245c2c18dba9d4b 0x179c4784ea78bfe 0x1cec01e8ea49d53) (w 0x3a8475181ab02ca 0x72c3fa81d30f6a 0x70440a81d10fae 0x3aa44304ea1835a)) (q (w 0x3ab609880b49d57 0x114a757cb611759 0x2d402283e90886 0x16fc7534eb191be) (w 0xd2c4b28d510df2 0xad409a866711ee 0x3ac425580b7016a 0x64c757867911f2))) (q (q (w 0xef44478eab1d5a 0x22c403a8165076e 0x43c0898ea30e76 0xeec43c8ea10212) (w 0x20543eb87f50f6a 0x7040e881cb03a6 0x2182750c1ad11be 0x39843da4ea38bce)) (q (w 0x269c3fa85030392 0x3a8446788df0a76 0x6f46aa88149d4f 0x237c0e487f50a6a) (w 0x3ac63da8ea1119e 0x3a8a6d8c08d1b61 0x1fd40d98815077a 0x3a8446788df0eba)))) (q (q (q (w 0xd2c6b24eb39d62 0x17fc43c82b50b06 0x2b0422483bb0c0a 0x133c1cb850511ee) (w 0x3a9c47c81ad0aaa 0x1d743fa81b3102a 0x3a844678eb311e2 0x196a6b2ceb111be)) (q (w 0x2e8e37c89171746 0x14d41ff840d15b9 0x205475088cf11be 0x1fd40e687b50372) (w 0x35966b287d7038a 0x22c2750c5e911d5 0x133c26a8ea79c66 0x90464b83e89d63))) (q (q (w 0x325e2c885791086 0x113a759c8df14f5 0x29f45ef4eb58ade 0x22c464688150bde) (w 0x2eb446089a10fea 0xf7446f84cf0a52 0x10342274a7d9912 0x97c7514bdf9d66)) (q (w 0x23c45ef8c8914fa 0x2a8253ec8791832 0x27c47514bdf881a 0x3acc53e8413081a) (w 0x13ec4678c1911e2 0xac475149f191be 0x23c42068c6708aa 0x237c4f88b3f1832)))))) (q (q (q (q (q (w 0x23c41dc8ea293e3 0x27c42118a7d1832 0x29f44d388ce94fb 0x27c646f89f107ba) (w 0x346431189bf1519 0x27264e484ba94fb 0x25c2546c2250b01 0x25c2759c2e10296)) (q (w 0x11ac28c4eb785c2 0x1d863b084bc9d73 0x2c5275dccc7102d 0x193252ec58914ba) (w 0x32745484ebd8416 0x3afe170888c993b 0x3b06170815d12e1 0x20ee0a68afd1075))) (q (q (w 0x1c92761c0af08a9 0xb8419a4d1b9a36 0x2e7e5cf85149d8b 0x602710c15d1c41) (w 0x2c00385d91086 0xa345a28d0d001a 0x3a74625856d0c86 0x1e043f6400b962a)) (q (w 0x6e460d4181910a 0x6e472945d981ea 0x2e1e26d8b869897 0x97620f86cf04b9) (w 0x184c3b787371c7d 0x394e0dc8ab08d9f 0x34a45fa89c316d5 0xe0c0c183b10366)))) (q (q (q (w 0x2dae1da801e8763 0x285c5b54e9d8bce 0x18a46cd86049d8f 0x35840cc4d9b9b5e) (w 0xedc4034ec9900e 0x31a513ca27018e 0x4544c24ecb876e 0x15344534985807e)) (q (w 0x22ac0a384cf17a2 0x240439e816b007e 0x3b2c40380f1032e 0x6340638a270292) (w 0x26dc14c8b6a97a3 0x1bd45e883410796 0x289c07881971202 0x21ac0a48ecb100e))) (q (q (w 0x181c4574bd1818e 0x9341da88530bce 0x2d644534ecd848a 0x289c45584cf0a9a) (w 0x63409e4ecf8e7a 0x5ac01f8ecd1da3 0x20b201fc0c717a2 0x2f46075818b1b8e)) (q (w 0x197e32f832106d1 0x1d2415a89c31225 0x14fc2a680bb1866 0xf451388ab031e) (w 0x63e26788a702d6 0x11cc117860b065d 0xd0438f86850796 0x41528499072a))))) (q (q (q (q (w 0xc3c3398bd1027a 0x3c407d80570cda 0x145c37e878d00fa 0x1d2439f8199032e) (w 0x2b4c4808837132a 0x63c45a8ecf0a9a 0x225441588a9099e 0x22940a48807144e)) (q (w 0x21ac765801102de 0x31c0b5803d007e 0x16fc455875d114e 0x3c45e8813e8003) (w 0x289c0cc819700fa 0xac09f40118292 0xf405d80b90316 0x2f42239c2b5031f))) (q (q (w 0xd040a281470056 0x240437a84730796 0x201c51380010022 0x5ac01e803f1d96) (w 0xac05a4001818e 0x66403e80b48023 0xd041e586f51202 0x289c0c58011028a)) (q (w 0x460b5803d0292 0xd0407889050795 0x289c0088147027e 0x460b5803d0292) (w 0x2eea239c9870a99 0x1c7e2678a270682 0x5ac01e802b1d49 0x1c7c7688913818e)))) (q (q (q (w 0xf476588070022 0x1d7445380c702d6 0x62c05d40119156 0x1c7e15a816b007a) (w 0x30cc11b865b1165 0xa941ca80790d0a 0x15c1e3830f0166 0x1bf43c6891700fa)) (q (w 0x1d040cc81970a2e 0x24044ca87490e7e 0x19ec45a8ecf0a9a 0x244c09e83410cbe) (w 0x225441588a9099e 0x22940a48807144e 0x5ac01e886b02de 0xad4455875d114e))) (q (q (w 0xfc00080110e3e 0x63c0638ecb06f6 0x31c0b58011056a 0xb5c6b388528003) (w 0x24540cc4011859e 0x2ce1d08dbc807f 0x20c7c8ab0eb9 0x2154385437b83c2)) (q (w 0xb9c27084dd0c46 0x1a3436a854d0a9e 0xc1413c839b0d0a 0x1e3437a873d078e) (w 0x4a43588901017a 0x22cc0cd8ab913f6 0xd041b280f10056 0x20ac4548147027e))))))) (q (q (q (q (q (q (w 0xdac4358a27112a 0x201c027822d0306 0x91405d43a180fa 0x80c0a280750cbf) (w 0x10c1d080e50252 0x1c7e0f0818f114e 0x93405d84191761 0xac0178145048a)) (q (w 0x22ac1d080ed0e3e 0x10c0c788a703c2 0x4f40768508805f 0x2ea1d0c24d0826) (w 0x3c4492441380f2 0x181c2c183a10cb6 0x104c61988b31386 0x63c0f08a271156))) (q (q (w 0xbc267807d0086 0x289c2a843a1900e 0x1e461988b31386 0x133c0c788a71156) (w 0x2ec1d088af005e 0x46008804303c2 0x78405c82cf1279 0x2e2017c0110086)) (q (w 0x78401788af0c52 0x3b2c00880430416 0xbe1da804e8023 0x1bc2218b6107d1) (w 0x3b4072898104c2 0x2cc45580770326 0x784000804f0022 0x153466580b880df)))) (q (q (q (w 0xa841994261899e 0xf2c4fd86f5106e 0xe8415a80b88743 0x270c130813f01e2) (w 0x229c4358a2719d2 0x112c4298ecb100e 0x441680eb0326 0x4405981e1031e)) (q (w 0xe86017806f009e 0x1294192813501b9 0xe8402283e9095e 0x112c03a898105d6) (w 0x1bc41680eb0326 0x13c00880b31156 0x28ec000c1e10002 0xc9603b80b480df))) (q (q (w 0xe860f080eb105a 0x4f409f834104c1 0x401e806f0742 0x63c00888a7144e) (w 0xa64164400183c2 0x1c24369845900df 0x9e411782010d72 0x13741e583c70666)) (q (w 0x270c2a6854f09c2 0x20b41808ce91166 0x64c22580770152 0x39437086f50e7a) (w 0x5ac09486b31202 0x22a4078802b0336 0x28c51388951056 0x63c45381e110d6))))) (q (q (q (q (w 0x440598ecb100e 0x986000807d009e 0xb9c2a8806f12c5 0xe6c36a86d30c46) (w 0x3ec11b86850d72 0xf1c0cd865b04f2 0x1adc37289170796 0x3a43a487410dfa)) (q (w 0x133c1a088b30a9a 0x4fc09e830119d2 0x112c03b80a9105a 0x289c41588a90326) (w 0x60c1b5886b0146 0x201c0c788a703c2 0x13c00880b31d96 0x46130800100fa))) (q (q (w 0x394048808d1301 0x6000837b0022 0x198a008c31d19ed 0xad4172406f8ade) (w 0x2ce00087c88153 0x19a207dcaed0a99 0x1b0a0c7c6631d16 0x7744d242619866)) (q (w 0x1fa41a480b28593 0x11542108bf68167 0xd244fd42e588a6 0x21ac51387c90b0a) (w 0x140c730437b900e 0x177a1d0c9a70737 0x24f2209c20f0c86 0x1d6226ec04f076a)))) (q (q (q (w 0x246c55d44e1846e 0x177e3288a271386 0x20b2369c1e316b1 0x19ec1cf83a30e36) (w 0x160c48e471f8b9a 0x22cc4e18759856a 0x18845a286050bfe 0x17340278a270e3e)) (q (w 0x1c7e26e88af0ab2 0x1d6630287590bfd 0x288242ac1491d91 0x22d4513834b1a0a) (w 0x1bf405483c89227 0x22cc3398a270f2a 0xe0c45a85bf1226 0x361c3268d96922b))) (q (q (w 0xa3c3148a1f0c9b 0x1d62147c8b3198a 0x2454147834b1a0a 0x282147c853144e) (w 0xa942298af9009a 0x1a1431487a91a9a 0xedc1168757100e 0x244c41683950722)) (q (w 0x1d642df85ab0ba2 0x20ac454834b1a0a 0x15644298a27112a 0x22bc017871f116a) (w 0x136027886b09ba 0x13c1c083b710a9 0x21560178853144e 0x98c2d68a1f1989)))))) (q (q (q (q (q (w 0x1e5c30782db10aa 0x1ea476386f51202 0x15642ab88b1144e 0x13c435802f051e) (w 0x1c7c02688b30c9a 0x15646cd84dd115e 0x3b1a147c4dd115e 0x133c6cd87a917e2)) (q (w 0x188452e8b15114e 0x22cc3268341051e 0x22bc4558a27009a 0x1c7c027855909ba) (w 0xb6426e8972809b 0xbc026820f0416 0x181c11e86f8851f 0x22cc4e18d050c92))) (q (q (w 0x289c3d482d9051e 0x22bc017885310d6 0x83c105871f09ba 0x1e34336423d809a) (w 0xad4147c3cb0dee 0x16fc2d58eb50c0e 0x22cc4e18d050eb2 0x13744578559144e)) (q (w 0x5aa326c71f116a 0xe5c1c087e915f2 0x1e34307866f05b6 0x5ae37a86f70f2e) (w 0xf241e583970165 0x1532059c86b144e 0x297458a88a7099e 0x1bec0b589870c42)))) (q (q (q (w 0x16fc2d685ab0166 0x22c44558a27168a 0x22d402785590aae 0x1624008823d0e3e) (w 0x13426e88af0c9a 0xbc429864d0152 0x13642b84548023 0x22cc68289c3051d)) (q (w 0x2c2a054c8b5144e 0x25d40548d27192e 0xad42f488ad15ce 0x22ac2ff86070b7e) (w 0xbc42984dd115e 0x35d433d40118022 0x289c3ac86211a0a 0x5ae2e6843e8167))) (q (q (w 0xedc2c2423d90a6 0xa643d483330002 0x1bf437280a90c92 0x177c32b87e90f0a) (w 0x16fc11e88b51a0a 0x289c02789c30166 0x160c017885310d6 0x442c488b30b1a)) (q (w 0x1d62008c4dd115e 0x2a63108a270cee 0x42059ca270eb1 0x270c059423d88e2) (w 0x31b465e86211166 0x137445783a30bb6 0x2ca147c04f0022 0x18d445989c302d6))))) (q (q (q (q (w 0x4426e88af0c42 0x2ce02783b510a6 0x2cc33d85cd1ab5 0x2ce26e88af009e) (w 0x128c3008a0908c5 0x34a44f2861d048a 0x10fa0b5c6350b2a 0x118e122843f9972)) (q (w 0x3bc09e852503d5 0x3c4452848908fa 0x35846a683b106f6 0xad431482470f52) (w 0x22bc30e8463087e 0xedc403801109ba 0x1fa41bb83b510a6 0xe7c416823d074a))) (q (q (w 0x1634059828f009e 0x8f40b588b30152 0x2cc1cf8377105a 0x137445788ab051e) (w 0x1b5a054c04f0022 0x1e7c45640b38e1a 0x167c28b40ef8bd2 0x3bc00841eb8ce6)) (q (w 0x432487a881df 0x177c3c287e90dfa 0x22d44358a270cae 0x3282000c5830152) (w 0x20b42f488ad0ab6 0x1884077837f05da 0x137445780110002 0x602783b510a6)))) (q (q (q (w 0x26dc0cf80cb05cd 0x2c0c36a82990536 0x16c2077cb011cee 0x195c029801b0c5a) (w 0x65c0cd83310666 0x1be44808837122e 0x1f242c280ef0dea 0xed440388530002)) (q (w 0x225441588a9076e 0x18241b5886b144e 0x13c05488b50022 0x64e188b30b06) (w 0x426e858d115d 0x3562000c4dd13ce 0xd2027c8ad005e 0xbc00080110ab6))) (q (q (w 0x8fc2bc402f809e 0x4008802f0ab6 0x22bc0008607009e 0x271c4bf400189ba) (w 0x194c63c401190de 0x1b9408285bb1a42 0x1ccc3b689b90e72 0x66c400402f88d6)) (q (w 0x1344269870a809f 0x1bd43bd8ac680a7 0x3be0a985168153 0x1cba11ec3891489) (w 0xc44516428f8c46 0x4b411a801304f2 0x66c09783cb0182 0xafc1618e6a8027))))))))) (q (q (q (q (q (q (q (q (w 0x272a060c3c9078e 0x2cfa11ac45b08be 0x114c22a8279881a 0x9409d80468623) (w 0x15fc22a8241015a 0xfc42aa86690832 0x2332012c5010b1e 0x6cc3c040478382)) (q (w 0xe7c1d18dc2815b 0xd641ae8dc28277 0x4e00983c686bb 0x1d1a1bbc905078d) (w 0x1552090c11d0242 0xe8e04a837b8622 0x282c25d8da11011 0xec61a58890874b))) (q (q (w 0x10662aa8503167d 0x10fe2aa839b14ed 0x23c4231c1b316ed 0x204c47a87f311e6) (w 0x2cec2b78c270bce 0xad44d28bd514d2 0x2ce41cd875d0832 0x155456084490a0a)) (q (w 0x11c61d18093003e 0x23b43f8846311d5 0x118e2f488ef1022 0x187a26ec1b30fed) (w 0x15bc0d982ef1ad2 0x22f4408874f001a 0x113c6d782d50bc2 0x118c4c587670bd2)))) (q (q (q (w 0xad44d2847104de 0xe6c3ae843f0832 0x155456084490a0a 0x24c00f808d0122) (w 0x9be20c84530746 0x21e440a8d650865 0x22fc0ae888c8747 0x11c64cd8e0288c7)) (q (w 0x12ec2d6c9b51a41 0x2a2d8c4db01f2 0x25463f45df976a 0xa1c2d782708c03) (w 0x11d2314c2b3166a 0x11d625d84bd092e 0x23ac4278b291181 0x106c35889dd0bca))) (q (q (w 0x1b4c4fa449788a6 0x13541e387d7119e 0xdac46f834b09b6 0xad455f464d9aca) (w 0x23dc00588f9187e 0x19366b284cf0c9a 0x153233bc3bd1d55 0x1f5c4c38bab1c32)) (q (w 0x27d43c08af10df6 0x359429e84a50fea 0x21e41a583b7111e 0x27d457846d78776) (w 0x2efc08985310fae 0xa1436b8baf0996 0x17341db8651077a 0x13545b146d78cee))))) (q (q (q (q (w 0x173436b88b10e1b 0xeec43c834b1aca 0xef400f8ea10cee 0x3594758854c8daf) (w 0x1bec2f4898711d6 0x359436b88f9187a 0xedc44783bd003e 0x1b5e1dd88790696)) (q (w 0xa2c20d80ef1181 0x26542aa81a308a6 0x393c3fa87810dea 0xd2c1db888f1aca) (w 0x1b5c46783bb10f2 0x3be1de801f1d42 0xef40d1cea1003d 0xe2c4998c3c8517))) (q (q (w 0x2d8c2df85cd11f2 0xd2c1db888f1aca 0x133c33b83bb10f2 0x23aa077c28b01de) (w 0xa2e2f4800b13e2 0x223c6b28c6311f1 0xa2c07788f7076e 0x3bc47b83bd003e)) (q (w 0x3be1de801f1d52 0x132a33bce1f1565 0x3d445887d709ee 0x21e433b80f1020a) (w 0x179c43083f10772 0x23e45d685311182 0x359446f89f50716 0x132e44780ef102a)))) (q (q (q (w 0x1f433bcc7f1161 0x20546b289571296 0x26441d146d781de 0x230421589a11162) (w 0x24041dc88790dae 0x179437a886111d6 0x359426583c90bce 0x7a265c88f01de)) (q (w 0x213c460471f8bce 0x1cbe077881502ba 0x22c4397849715e5 0x17944758601012a) (w 0x21843da83b910f2 0x359426582bd058e 0x125e44780ef102a 0x114c22a85730c51))) (q (q (w 0xb4c04a86070c0a 0x177c2b782848997 0x17a447585c512ea 0x2c4c47c88df08aa) (w 0x125c47884cb003e 0x35940778815111e 0x177e2e6871c8ae7 0x17a46bc88eb13ea)) (q (w 0x23e42b9807d12ae 0x359446f815d1626 0x7c44780ef102a 0x15ce24b88f10996) (w 0x1bdc1a0814b01bd 0x30fc6a887f5075a 0xad42df88f9182e 0x181c2ff8975194a)))))) (q (q (q (q (q (w 0xfc42b78dcf1b5e 0x237c6ef8aa10856 0x223c07788151aca 0x23047508d850996) (w 0x23c4265801f0ae6 0x30cc6cb40df892e 0xd241a587d711ee 0x19da1d6c8df0682)) (q (w 0x1a4447b4573820a 0x18a61a583ad11f2 0x15cc4bd89fb0716 0x19de07788151aca) (w 0x1a461a58abf11ed 0x160c2c4863111ed 0x18c635d85790ee6 0xf1c1998385042e))) (q (q (w 0x1b8437a8691187a 0x66c3598901122e 0x359442088dd0ae6 0xb0c15f80ef102a) (w 0x15644788677056a 0x30fc31483ca8cef 0x11d445846299aca 0x85c2c08c3907d6)) (q (w 0x1c8421083ad0666 0x23040aa868b08a6 0x20dc39186d7032e 0x3594420889f1202) (w 0xeb607788150ae6 0xe143718e9f0d09 0x1a4451583c70662 0x23fc31482b5057e)))) (q (q (q (w 0x1fc2b983ad0dea 0x237444f86770102 0x3bc40a8d651082 0x6621d6c55911e2) (w 0x18c2080c101065a 0x30f41e382bf070a 0x156442088dd0796 0x33f2210cd6511fe)) (q (w 0x1e1434286b70202 0xf1c21082bf070a 0x227c47f86910796 0x20546b2884111ba) (w 0x4061dc887901de 0x24041d18c391161 0xabc15881010dea 0x21e41d6807d0556))) (q (q (w 0x156447589470772 0x125c478888f01de 0x19ca080c0df0f6a 0x2f3c47c85bf0716) (w 0x1fd460b8531089e 0x664460814b0856 0x20546b288df12ae 0x1e3437a890101de)) (q (w 0x15cc43c43ad8dee 0x1cbc43081970772 0x24041d6807d0106 0x3bc40a8d650dea) (w 0x9a62178268875b 0x20546b28573032d 0x10861dc887901de 0x1f5c625835118b5))))) (q (q (q (q (w 0x1cec05e8a030cfa 0x210446e889f07f6 0xd4607788151aca 0x15ce082864d0975) (w 0x9a41a886319162 0x205446f8ae707d2 0x26e41dc887901de 0xfac39784210d66)) (q (w 0xad468382b286a3 0x21e42ba856f0c52 0xfbc31846298772 0x20541f5862906a2) (w 0x26e41dc887901de 0x115439784210d66 0x21841dc887911fe 0x3594040808300fe))) (q (q (w 0xd461d680ef102a 0x21e435989b90ae5 0x66422a83eb0772 0x359407788150e5e) (w 0x10841fc88b08843 0x1ed41a883ad08aa 0x40424b88f101be 0xa2c24f4421911e)) (q (w 0x23e41c189f50b9a 0x108400f8c911af2 0x237c39783510332 0xeb407788151aca) (w 0x23c406f87b50202 0x1fd2145c88f092e 0x32443bb88f90bbe 0x359446f801f0576)))) (q (q (q (w 0xd4644780ef102a 0x308447c86911879 0xd441dc82ab10f2 0x4041d6828b00fa) (w 0x223c6b280df0f6a 0x211a06fc49711e2 0x33c0a1410183c2 0xd2407a89fa8517)) (q (w 0xd240dc819e86a3 0x50420a8a7a875b 0x6247524421827a 0x190454386688313) (w 0x3a1421944978cca 0x290428f449f820a 0x177e16687788ae7 0x37643e681b91015))) (q (q (w 0x18c62f388cc8c53 0xf22326cdf31199 0x38c4464467799f6 0x99e13385b48d23) (w 0x361a36bc1e507b1 0x2c22397c35b0c72 0x3e425d479f8c9a 0x2b223e4c4d70f53)) (q (w 0x206c4d3447188e2 0x1fa653685550a4a 0x20ae71f860b0ce1 0xfe4243811d0999) (w 0x214e26a854c908f 0x17ca42ac56b19dd 0x11944e0486b8a62 0x44608a8110913f))))))) (q (q (q (q (q (q (w 0x942453c6350c31 0x79c137425185ae 0xd460dc835084df 0x3122f0ca6d0bc1) (w 0x7bc36540c59a9e 0x1b2e0d9877683df 0x16c2270c56109c1 0x12cc1d24561869e)) (q (w 0x16c630b8aca874b 0x3aba30bc1e11d59 0xf0415c477783c2 0x22b604984528573) (w 0x5aa2d8c3f90b61 0x24240cc416b841a 0x3a2459c0830576 0x112465e48b589aa))) (q (q (w 0x24261a58800920b 0x31cc489cc4718fd 0x246e0a987ec922b 0x247640485a7102d) (w 0x17fa492ce131109 0x2f842e786051b9a 0x1f2c07a886c9267 0x1f141ab8890927b)) (q (w 0x16346c9857892e7 0x200c43288189303 0x262e6a9826c90cb 0x27066928df10331) (w 0x270e24382f70c3d 0x205a4e5c0471025 0xec443349e79212 0x21dc1a588f28763)))) (q (q (q (w 0x27d61a58c3c93e3 0x1e72504c38b1895 0x21964328813058e 0x27cc3f283971125) (w 0x177e16885de9457 0x2a62247c48f0a3d 0x10dc5cb4a2d8716 0x1234018828a9483)) (q (w 0x16f2145c42b085e 0x155242ac5b310aa 0x291666088ad167e 0xb8428c899906e9) (w 0x26d425e4a7788d6 0x9408c49b5866a 0x4662c48c2714ba 0x1b4a52ec3bb12b5))) (q (q (w 0x48c4414a7b94da 0x208c43f888f110a 0x18ae255862a950f 0x36d43f681c90f59) (w 0x2ae627c84c89533 0x2b1e31c8b0f097d 0x2152576c2cb12b5 0x35c4bc4af1958e)) (q (w 0x9f43424b0181b2 0xf1c1198673061e 0x9d40f74b098792 0x9d61b8836f00b2) (w 0x2c2e3de8357102d 0x2d663ee83891ce9 0x29fa186c4070619 0x32aa330c3ef0cc2))))) (q (q (q (q (w 0x2442167c2cb059e 0x14e467344198832 0xcae1c7832a96c3 0x2eae3ee8e791575) (w 0xa343158c491955 0x203c49d872f0b12 0x16243158c36975f 0x2eee2f38be29763)) (q (w 0x269c5d78bb11026 0xd5c5d54baf901e 0xaec5bb4bab8f7a 0xee40d6879d003e) (w 0xb8a5bbce911d2a 0x32c2d282150166 0xa3c28a85130c1a 0x205c404846b123a))) (q (q (w 0x2cc5bb88068167 0x1e5c4ca832706a6 0xe5c40b86ef0f16 0x17d430388128167) (w 0x195c1e28583056a 0x245c5d580b30197 0x1bbc3ca87910dfa 0x20643ee83971466)) (q (w 0xee44a340b3902e 0x145640a8d1d05c7 0x269c29a8baf0166 0x1e22059c80f1516) (w 0x17a400f84431772 0x12bc72d45a59276 0x16941f48a91094a 0x24ec4d382650bc2)))) (q (q (q (w 0x9964078a8b1a3a 0x129402d89a10915 0x13c45a045a59516 0x1f844cc8a588beb) (w 0x24ee1c78d2f0f13 0x24a60d689291cf1 0x3a74235893b1005 0x17d63ee85f5100e)) (q (w 0x200a49dc2e11491 0x17d440b893b1d3a 0x1f7454588090b4a 0x99440a88010a6a) (w 0x203c4d388190166 0x28cc06545a59026 0x1e4448b87950dfa 0x2ec440b88150dde))) (q (q (w 0x269c40c85a504ca 0x11ac3fe40cb901e 0x279c1cb80ca8beb 0x2cc13285a51762) (w 0x14d43ee89a71032 0xd846c540b3901e 0x9961dc88768197 0x169640781b30fdd)) (q (w 0x24ee43a8a4f11d9 0x4fa524c34b0eb1 0xf2a18fc145063e 0x34bc3f24a4f8366) (w 0x1fbc4d34b77829a 0x2cc0d98bab8a76 0x348c5bb8882975f 0x26ee4dd8b8696ef)))))) (q (q (q (q (q (w 0x296a0d0c1a1032d 0x163c4d34b878bb6 0x2efe31a8aa29773 0x2a25e8c5051b2d) (w 0x350c3ec40a989b6 0x309e1a487ca97ef 0x21b2624c1bd0f45 0xb442ce4c6d9b56)) (q (w 0x230c49887ca8b3b 0x6cc3f948a5914a 0x136c3de49319026 0x1b243504c91902e) (w 0xc1c01c80e307da 0x1a8c096812f0936 0x66c5c286b3019a 0x1a8c097403989b6))) (q (q (w 0x66c01c86b3002e 0xd3c26d80f5033e 0xe60e08b12802f 0x268422a80670c75) (w 0xc342a640cd9282 0x1cf41e483c70a9e 0x1ac448086a90dea 0x156c715419f8712)) (q (w 0x129c5c08d3e860f 0x72c3e6430d88f2 0x7143f6449b8f76 0x21bc4b8880a8d47) (w 0x12ac5ef83e88d93 0xfe453489228f77 0xef44ad49419bda 0x2d0e5a183729703)))) (q (q (q (w 0x2e16610871b05b1 0x2a2a5d0c4831741 0x13ec5bf4bdf8736 0x98631a82610d86) (w 0x204a517c24f145d 0x20025bfc7b3037a 0x1ebc3694c499892 0x1ebe0dc81bd0f32)) (q (w 0x325e235802f1c7d 0xfa2650c62318f1 0xdba65ccb8d19a6 0x6aa660c7490d2a) (w 0x1462665c08f021e 0x1ebc71e4ce982ba 0x33be2ac83d68f5f 0x20544588e530fad))) (q (q (w 0x237468488a899ef 0x157e2b2855f1172 0x1ee22b2c4d5096d 0x169e3d587b70b4e) (w 0x22a63d980831025 0x34163ec81b9102d 0xd841dc8d870ecd 0x18541eb4d078846)) (q (w 0xcfc57c8d070c2b 0x1d9a683c11506c2 0x108c4e84d098772 0x348e2f3888c9a3b) (w 0x341c677842315f1 0xc6c30a82fe99df 0x146778c330cce 0xd8408a833f140e))))) (q (q (q (q (w 0x1f5217fc2290766 0xc6e40984631ca6 0x36a230ac5890849 0x281e30a83d70772) (w 0xff45038aa10ab1 0x16c42484cef87ae 0x8a40018deb1802 0xeec314422987ae)) (q (w 0x11ac07b8aa88923 0x22fc40987d50636 0xbfc5dd864d11e2 0xecc0638a070776) (w 0x8a630a8cef0452 0x14d425780cb03d1 0x29a46bb83e91672 0x281c2ac83bb0452))) (q (q (w 0x10941eb858f0ad2 0x240c48641e987fa 0xac51d4229987a 0x25545f3845085ff) (w 0x1a4401e809107f6 0x36b218dc1ad0776 0xfcc28443fb86b2 0x2614626803701da)) (q (w 0xfec1928007043e 0xc6c1dd85f30d22 0x6b452e8091007a 0xde248811503d2) (w 0x45606a80d114c9 0x39f210fc4490c05 0x17cc73c831b89e6 0x39e41cd85f2864b)))) (q (q (q (w 0x2ddc5cf43f39c7a 0xbc616d82f1147a 0x113404a8b790ecd 0x114673e85f287f7) (w 0x2dc2278da907f5 0x112422589110c0a 0x11441f98ac1167e 0x38f413783a1035a)) (q (w 0xfee2d28e790be6 0xbc406e83b302fd 0x392405d846b0272 0x2a2c225848b09ba) (w 0xfcc56084fd0a0a 0xc9451381ad08a2 0xe8473d826f0216 0x38f473c85a50be6))) (q (q (w 0x1d2a09cc3fb1aca 0x9bc05c417f8366 0x114a178c091007a 0x23413780b700c2) (w 0x6b409c82f102fe 0x169471e8e790be6 0x6b420c871e80c3 0x17cc7258e3d0fde)) (q (w 0x17442dc41398fba 0xfac03e849e82ff 0x105c127859887e7 0x12d43cb8a3c849f) (w 0x19ba20bc3c30dea 0x30721e2c3c50bf2 0x1872225c5f10bee 0x6aa228cb3d0aba)))))))) (q (q (q (q (q (q (q (w 0x31fa248c1650116 0x130c61644dd8126 0x262461e44fd98a2 0x169616387b08abb) (w 0x16c66878d0d1929 0x1361fc804d1871 0x33458e8cd3167d 0x31122fcc3f9089e)) (q (w 0x46c56545958b2a 0x26c04b81fb090e 0x75c248461598fe 0x1be03784c48e97) (w 0x2556262856f1cc9 0x18742b780d30999 0x15bc4e146198c32 0x186432e84c512aa))) (q (q (w 0x197639b85128c33 0x23b24aac2e91809 0x179447949858bca 0x65c040832c9313) (w 0x7945b04a078336 0x29761da80de9477 0x37a554c97d1515 0x337c75340df8766)) (q (w 0x20525b0c547099e 0xa6c4b480ef81de 0x1d2437e86b70796 0x17a44758b610a9a) (w 0x1f5c0e888610692 0x37e06f887896c3 0x3af416c4b6196c2 0xa346c38d9712ea)))) (q (q (q (w 0xd5c47b8abf0b12 0x21842f488eb0682 0x361c75e8d96973f 0xa344ba8a1f05b2) (w 0x285a5f3cabf0b12 0x29fc5454c0197e2 0x136c7534a7f8856 0x273a60ec7d7099e)) (q (w 0xe5c3ad87f50802 0x237442086731692 0x1bdc3c6886111be 0x2d8c2e688f90b7e) (w 0x1be448b865b045a 0x21843eb81cd142e 0x2d8446788f7183a 0x160c2e8860705b2))) (q (q (w 0x23dc60e865b16c6 0x285c37c891717ce 0x1f5c3da81cd10c2 0x218475487d7173e) (w 0x2b7413c85548803 0x270213cc1df115a 0x22c451d8a7f0766 0xd444fd887901ee)) (q (w 0x24042aa831100fa 0x20546b283cb0dea 0x33da420c8df04f2 0x2404460814d1c66) (w 0x103c30348c1902a 0x213c5508a8b015e 0x237c13c85531182 0x2d8446781e50fea))))) (q (q (q (q (w 0x1bd442082798802 0x10043eb8d650796 0x1bd2420cb61119e 0x7943fa8abb04f2) (w 0xad461088f91aca 0x10045b088cf1082 0x1006194855484f3 0xad45b088cf04f2)) (q (w 0x9e64308ea91082 0x1f5c13c834901bd 0x3a2213cc8611d42 0xe840f3843f1672) (w 0xaec47887b50da6 0x218446f82b5057a 0x9bc194443f84f2 0x16da3ebc1e70aaa))) (q (q (w 0x173c124856f189e 0xca459f89eb0c56 0x15544be8b391582 0x37b445842498fae) (w 0xd2c6a680f1020a 0x1b2c44783b310f2 0x7742a988150106 0x46421f88f70492)) (q (w 0x1b4c3fa85e911d6 0x179c47887d70f6a 0x92646f827910c2 0x37a21fc191028d) (w 0x3c44a088b1020a 0x17a4475827911be 0x4344a040df90c2 0x240439e88528aa7)))) (q (q (q (w 0x37c55f819b11ee 0x359446782b50536 0x35dc39d85531162 0x21842f488eb1c2a) (w 0x9e41248ea311e2 0x359442940df91be 0x21e22dbc249119e 0x30fc1a5888f0766)) (q (w 0x16dc3a486fd0796 0x1cec2a988b11aca 0x237c13c8e151aee 0x198c19086688b6f) (w 0xa342c48c33194a 0x17a44758b89168e 0x1fd646f827910c2 0x39c0a180b10281))) (q (q (w 0xb545b18ca50682 0x308438d8a130b9a 0x13546b285b711f2 0x154c45888cf11ee) (w 0x92470a8d770e76 0x27ea058c8df04f2 0x42c43c834b1b4a 0x1fd447b80b101e2)) (q (w 0x1cec2a988b101be 0x17a44758e151aee 0x3594467886111be 0x3a8c47882790492) (w 0x24035848e8163 0x10ac6c089a10142 0x68c0588195109e 0x1adc1d983a281bf)))))) (q (q (q (q (q (w 0x153462c8749150e 0x13542e688f901cf 0x268405088b1166e 0x6544678af908a6) (w 0x23dc2cd80830576 0x68c2f388f117ce 0x359405887b501be 0x233a1d1c8610492)) (q (w 0x20c15d819501ce 0x1ed406f81a30b36 0x21841248d650162 0x2e145f6864a81bf) (w 0x22c426a80de81cf 0x39c47c88f7119e 0x68c2f388f117ce 0x2c643082490162))) (q (q (w 0x2c41fc89230199 0x9e446f83a30846 0x2c652e80ef0346 0xcca06fc3eb1391) (w 0x1cc12e40ef869e 0xdcc28b827700a2 0x1aa437489dd030e 0x1ce26d87a880a3)) (q (w 0x12ea0d1c34b1b45 0x92635989b912a2 0x13a212ec46b0d9d 0x2d9213bc7d1098e) (w 0x9e61c58b4d02a6 0x9dc1d1c3f90199 0x154e5dc89e484ef 0x16de2ff85ab0af1)))) (q (q (q (w 0x16dc2b785fd0b69 0x8ac1db80b904da 0x1a741dd8daf0052 0x38546bb809308a6) (w 0x17a43ea87d315ba 0xa61de87c10bce 0x17f6267818f19a1 0x126a38dccaf0161)) (q (w 0x38b43e68dd90052 0x24140584029835a 0xfa41f78adc8937 0x31ec14a836e87df) (w 0x30c4058429585c2 0x1edc57f88d08e77 0x1f5407c88768f53 0x1f062928c9c8f6b))) (q (q (w 0x9da3fac4cf0aa9 0x15b469b481581ea 0x218607a87c49083 0x15e230fc61f0161) (w 0x2e743fb48799afa 0x22c6206857e911f 0x22c2460c9790161 0x205469548b18b1e)) (q (w 0x233e235883a902b 0x16c246ec5370f81 0x51a46fc28d1caa 0x9361278599049a) (w 0x6b4059c97d0165 0x1e340f548eb9cf2 0x3e401441eb93ba 0x23de0e9800e91e3))))) (q (q (q (q (w 0x200a167c1c1059d 0x1e6247cc81912ca 0x1ef23cec79d0372 0x1e763ce81cd037a) (w 0x24160ae838b06e1 0x18fe5e9863f1569 0x8cc170834304e9 0x25064ec80b084eb)) (q (w 0x2c24a8c55b158d 0xba405844838906 0xbb617680b085d3 0x2c2177c2ef0161) (w 0x18f405846398c72 0x186e30d80b08c7b 0x2c230ec61d0161 0x257c058455b8ab6))) (q (q (w 0x1566304855892bf 0x2c217ec60905f9 0x11e405846358c6a 0x11f623e80b088f3) (w 0x122a240c4810161 0x1824249448b8c12 0x122624480b08927 0xbea243c4870161)) (q (w 0x18dc05842fb8c12 0xbde17b80b08c6f 0x2c217ac2f50161 0x1824549497994ea) (w 0x273e54f80b09393 0x2c24eccb2b0161 0x2d4405849eb97a6 0x284e5eb80b093f7)))) (q (q (q (w 0x2c2490c9210161 0x129c058483f907e 0x29763048c36894f 0x2c253acc6f0161) (w 0x2f540584a7f969e 0x2a4e3048bc0950f 0x2c254fcb5b0161 0x2d2c05846258c4a)) (q (w 0x2bae57580b0958f 0x2c257ccb8d0161 0x12fc0584aff986a 0x2cae5bd80b0897f) (w 0x31259bcbe90161 0x182433c40c58c12 0x2d2e66980b08cf3 0x2c24b3c9670161))) (q (q (w 0x193c05849d793ae 0x2bd657a80b08c9f 0x3442325c6090c95 0x32f40584b4d8c12) (w 0x2d465ed80b0969f 0x2c25adcd290161 0x6940584b61985a 0x2a9655280b0834b)) (q (w 0x2c25b2cd410161 0x1af405846c38d86 0x1c5638a80b08d7b 0x2c2380c7010161) (w 0x30140584b0f961e 0xdf61be80b096f7 0x2c20b6c16d0161 0x364405849939326))))))) (q (q (q (q (q (w 0x2e366d480b0970b 0x24fa5cfcddd0161 0x2ad4058493f8c12 0x2ee663280b0956b) (w 0xa125e0cc5f0161 0x182461142858c12 0x2f5670e80b097a7 0x2c25ebce2b0161)) (q (w 0x23f40584bdb9cca 0x2f9e6e880b091fb 0x2c25f4cd350161 0x279405848a7914e) (w 0x5ae0b580b093cb 0x2c2602ccb10161 0x182427f472f8e5e 0x24e649c80b089ff))) (q (q (w 0x2c2423c8470161 0x18242474b07960e 0x2c0658080b0891f 0x2c260ecde10161) (w 0x270c0584bbf977e 0x2bc657880b09387 0x2c22fcc5f90161 0x18245d8426184c2)) (q (w 0x25564aa80b09763 0x2c2183c3070161 0x18540584c239972 0x114622880b08c2b) (w 0x157a073c60901cd 0x13f4058455f8c12 0xc3618680b089fb 0x2c2304c6190161)))) (q (q (q (w 0x154c05846199742 0x237e46f80b08aa7 0x2c25d0cdb90161 0x18fc05843fb87f6) (w 0x2c64a880b08c7f 0xcaa4a8c94f1119 0x3a1c3b2432b82a6 0x1bd441b8d20985b)) (q (w 0x22dc26a88c29863 0x30de3f087f6986b 0x26ee558846b1375 0x37a2622c5370e05) (w 0xe843d14c4d87ba 0x317e0ee885e989f 0x21bc29d81c50fc5 0x21ba632c7c303a2))) (q (q (w 0x21cc0e581c9189e 0x74c4374c4f98ca 0x31be62787e30a76 0x124408080e51041) (w 0x22c03a87768923 0x21cc5d6849119d6 0x43c0c681008923 0x21cc5d684911996)) (q (w 0x2d403a8cea821f 0x6c4087418d8356 0x14ec63787a31d06 0x6b46328c4f0fc6) (w 0x6b40d88554821f 0x1f8c0e5886f0923 0xf8c25884208eef 0x10fe560843e8963))))) (q (q (q (q (w 0x3a0a0c6c18d1d05 0x4f60d6813d19d6 0x10fc09e818b0319 0x21cc05a807900ea) (w 0x208209ec777035a 0x51a047c08b011e 0x2f720c6c1ad0362 0x4f43bb818d01ca)) (q (w 0x91418e8b2c827b 0x62c6658820831b 0x6b4675813f01ca 0x62e3bb80750362) (w 0x21cc0c5875d1d05 0x63405d418b8eee 0x3441ec8e17143a 0x21cc67588211d06))) (q (q (w 0x62c0998777035a 0x2d4015808d027a 0x2d205dc18b035a 0xda2099c1ad0316) (w 0x23c74183d90cbe 0x62c09e88730266 0x2ec09f80e5063e 0x23e3bb81b1035a)) (q (w 0x21cc29a80931d05 0x2ee04780450eee 0x4ce439875d0eed 0x2da09ec0450a69) (w 0x18741918b2d0512 0x333c4a9418b967a 0x199c43d88630dde 0x21b458b818b0cf2)))) (q (w 0x4240008075182e 0x4dc09a811319d6 0x3a0c42d81ab01e2 0x6b443983830c66) (w 0x1143bb810f10fa 0x2ec0478043007a 0x87c13310de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(5,139104932995288),(6,1026919682631073939),(7,657604719695413264),(8,41210611658976957585359223545498353696),(9,29233222134314316329596796922178171858345584148490),(11,20106338181686479762271913085130383374),(15,1425454),(17,130868802688602808906743815),(18,16711950537),(19,1085486270942593206),(20,123155503128600),(23,859166961513258265664530341919),(24,116009685147786),(26,1044959370579132584),(27,123157584338977),(28,4612122917622981713951),(31,2066251526631850197006),(32,65289410570967669760229511),(35,1080987063387693087),(38,124259243835569),(39,86444911428887246354432014),(40,69288159441029950166332294769729028113),(41,123314123386405015691821122),(45,125358487199944),(48,824245603696648223),(49,85222285762590),(52,129207784136843),(53,1269899),(55,9187577551825502134482),(56,11843327642267988451354),(57,12618117929805699014681),(61,61661120461090940959932552),(71,6715303973296984735777),(82,503638508511097502809284319162434658304034),(83,27381284963),(84,15201202550773159034905),(86,1441184320109928477),(88,136904969724018),(89,1013397887693037598),(93,6715303973297454497825),(96,960738189015586722443776229393),(98,1135044010866049139),(99,14362820694),(101,1121530462734835865),(102,14497276102),(111,1589880075775041558),(112,15772377103),(115,76473708761182569728442483),(116,4464634536726706454560),(119,11437526291493953937430),(121,720663361889681553),(125,4612208495364301062176),(126,1139547609419415733),(128,65289410557456870878118033),(135,6973688999116762693665),(136,824242854582894622),(138,129207314342035),(140,1121528814138851553),(144,8855405529915917942896),(145,2332739577028079428812985531121696),(149,122406174417886809864421391),(153,8301854572423850410017),(156,711654510615076892),(157,9335133469124001595504),(158,8412728693849645523081),(176,122407096840672632358789126),(181,9335174030107346280562),(182,75264524660125463102210162),(184,8855279415932480438384),(186,8855153307995283177584),(191,1085496716369961130),(192,96722330548270654896406560),(196,707150363380269192),(199,9187523502580377649304),(207,5821299173574772849331399951622170),(208,3357676734178849406998),(209,36573585103536239560409119),(210,1049459124130234482),(211,15089945614031377539106),(215,10551785325185745502233),(216,14564114486),(227,8855139800492855271457),(231,3357676734178849406990),(244,16711606407),(245,15385147566257166843930),(247,262473513392659557448776220682),(249,203417369329699),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(256,14905419600110310195234),(257,92918531571846),(258,95117554827398),(259,99515601338502),(266,23757406307),(269,1324083581899038726),(271,132506722082992),(275,124259243778183),(276,37782289436121743336136726),(277,819750800968704134),(282,117269494288329120636485649),(286,2176931996571531427857),(292,1292611164287197206),(294,614090803631881119930512515220),(295,136355549880457),(296,1085468126852882577),(299,138555177181418),(301,264937304471297597586343673873),(302,34760233285634434651275295),(304,76473745596112379133231218),(306,131953140301878),(307,1062978719843836079),(308,129207784300683),(309,2150160747557742128686809022087174),(310,837765199746654346),(311,1026944421978120337),(312,1053944578930204810),(314,52174531574135881641439197620817240110),(315,123709487775768),(316,72842392727668087144579101),(317,1441218405239021600),(322,626472622171607639805522198643),(325,39050453906558710195383569001162678408),(326,16712081581),(327,37783396492986989851140125),(328,71333560125763489681875089),(330,6369444173129812637842476311650351),(338,117570471175457090184601610),(348,4237311745521332736409722774931725399936589858),(356,1139536065151099033),(359,54408192818277211983061025),(369,1499243),(370,125359024144526),(371,11289920815357093109778),(372,100617462112370),(374,102816485367922),(375,99517816004722),(376,8412728695498912964743),(377,12987052816778589241376),(378,100617327632498),(379,102816350888050),(380,837769598330101906),(381,837769598330101875),(382,819754100241612915),(383,1237127),(385,52174511276858908223245567086349860904),(387,129203019341938),(390,8338896712343852466290),(391,1711543788650274848),(392,15302598798),(393,63140865398124028221031240494364557378),(394,1058470171944370350),(396,623996740063539188497021026335),(397,123709487783969),(399,7969808679346279465096),(402,118208104464417),(404,16175014064),(405,940939013525403961419945697309),(406,117570471193471488694116358),(418,123617129618052973334986786),(422,810742502202146832),(424,247724369865023502),(430,8855270421928506237040),(443,2213861508018545573910),(444,13557424263),(445,125359426371726),(446,1139547610694467698),(454,11585118260682304167978),(461,123708548259985),(464,1139536065151049873),(465,1769687),(466,846816880043695580120248672326),(470,247725469376651278),(471,4243161012353010024470),(472,1116994974383554617),(481,37783174879837282938126358),(482,940931148534666677370927677496),(491,15168102535),(492,1121521666641625245),(493,12618009843415447429145),(502,179225227747334),(503,8412683688093364248721),(505,60149335686491133622616095),(509,86871888511009),(511,123709554942097),(512,132506252083360),(513,93696068076206599713513494),(521,9335174029561348718773),(523,436943330768375441550184362326044099100704),(524,8412728703745720000657),(526,1486246157188956235),(527,1486246156249423882),(528,68916298818366239090589844),(530,15570755719),(537,10551929453568162258958),(549,4612194978515621650464),(552,74961149299900563212877938),(558,1860049874130239575),(561,8855419042361449373723),(564,950361788171845811),(566,74962034905763282190336152),(568,37781108803955435071840278),(569,235851754438688),(570,846853145309220564801958363154),(572,118211795902578),(573,8412728725738905321619),(574,120410819158130),(576,117112149532786),(577,120410953375858),(579,118211661160562),(580,120410684416114),(581,981902380739747955),(583,8080637785666051260531),(584,123707272380449),(585,981902380672106611),(587,76473745614134474224230584),(589,1139547608681250930),(591,26297162157928485549760526),(595,124259109585010),(596,65289853522526062886723734),(600,8412674665497993879702),(607,9187577556224219463794),(611,1761485),(613,132503634829457),(622,14429708433),(624,33853797089752859659304994),(627,1116992773615460380),(628,1026944424662982860),(629,1121521666105204940),(637,1121521666642092236),(638,4584356940863936239962730404036722),(639,981904029939548275),(643,136902688039065),(645,616568194535689516738900566168),(646,9150598488137263218840),(647,74961665925842512922214550),(650,100615918075934),(660,139103523528904),(666,125359426699421),(676,12618482721376321060879),(680,4464621025927824343072),(681,9335174022963675201650),(684,15705333875),(685,15772442738),(686,1589839391898402848),(687,1666451723256750181),(688,36574249186331140179812377),(689,277331515939561726010775109666),(690,12618117935304398225478),(697,76170591763467142023053466),(701,124255954870343),(706,963870386419859479),(707,113652309244507547402698829),(713,128657491943628),(714,136905372663977),(715,132506319397033),(716,1117024664621220008),(718,1139543212647899305),(721,129206173704365),(722,1053921485226065969),(723,7505115550092362133623752429551632),(726,12654984380961251581974),(728,9187564041573959565480),(731,1085496718383472806),(733,12617969311018801094687),(736,579393721486876025016562384936),(738,15772262542),(739,85772108693537),(741,13429734148749316948012),(747,1058458625931321514),(748,247724370334834713),(750,1121528812594897041),(751,8892357563211104788655),(752,138554640253160),(753,1135039063399170220),(757,215511796105262),(759,15771885707),(761,123155906789409),(762,36574286205931623916429337),(764,125358957060210),(765,1135039063265132763),(766,70125962498741015371522135),(768,14429839505),(772,75264229422138395597103218),(776,13651113095329869389874),(778,124808999460978),(779,47455983803686217311174796),(780,986406525491798130),(781,134155586650226),(782,134154512908402),(783,124258908258418),(786,972895729294139506),(788,123155906756641),(789,1085495068847710408),(791,13724918087124272185396),(792,131956428505135),(794,139104933027954),(795,136905641074802),(796,136905640812658),(797,118761685336198),(798,139104664068210),(799,76171477279253468796067954),(804,11806461172968749006865),(805,9335169526508390031475),(806,8855446079355061403737),(807,9298276030114096889970),(814,235851351736394),(816,14430052491),(827,96723363809133163582980128),(830,14351864145614343323654),(831,11843201539279130345503),(832,14499438098204019736582),(833,14647012050793696149510),(834,14315123789751604543522),(835,2312442300355490579888528234397714),(836,14942159955973048975366),(837,123615100291544634567647238),(838,15089887040847405711394),(839,14429675667),(840,125909115060257),(841,3514655),(842,3547451),(843,4612172457220426514492),(844,2271877479334687806636249575604240),(845,3318025),(846,8892109854235006476430),(849,1008892084880678937),(850,3514649),(851,3547417),(852,3416349),(853,1558323542503153695),(854,3547421),(855,37782916629910654881579022),(858,1117015865104793657),(859,3547423),(860,14647165183078376472610),(861,14794739135668052885538),(862,9335174022960923254898),(863,217710819360814),(864,3187043),(865,1139547609419415666),(866,8707921672960638042284),(868,4543710409148386094868209466605594),(869,2176931990524217401358),(871,34760233285631685872205855),(872,1085496716437094571),(873,125359426347161),(874,3186995),(875,1121521666641600657),(876,10588822942266880737311),(877,36272091640008663909163026),(878,2892087),(880,3449143),(882,3547447),(883,3383611),(884,3416379),(888,270241818246037521),(889,80273610948675),(894,3547457),(895,3219811),(896,1139534962821079154),(897,1117015867454570701),(898,1135039612953886923),(899,3252579),(900,14942313105852063088706),(901,15052993570294320398402),(902,72846488039973085749116960),(905,3187019),(906,1139539910623404146),(907,15772377303),(909,129205905178738),(910,1139543212715442333),(911,1425521),(913,3383639),(915,188572754444320),(916,3514711),(918,711649014735487006),(919,1121528810648805490),(920,3357676749022323531798),(922,1654985),(923,3514715),(925,1017933926738837618),(929,1117024664151597254),(930,194072191795260),(931,1080944184179867760),(933,716158662482206859),(934,1116972981198831736),(935,1053922586415644778),(936,14698602701),(939,16174678185),(940,8892393559568301883424),(942,1026944420635943057),(944,1670883296013762582),(945,131957100085276),(946,11585118278274758623261),(947,16108044462),(948,1670904189352304700),(949,3416435),(950,3449203),(955,100066027552801),(956,1026919683100868776),(958,4169401040611760668689),(959,1135039612953886924),(960,1441184320109936669),(963,1026944424797216983),(964,284753715123569972545816076314),(966,3416445),(967,136903694557337),(969,188022327369750),(971,3383667),(974,86871620321313),(975,2676394353216393258289127978241954412578996246),(976,131957100593242),(980,871584749913169861407821979680),(983,1013396787240902687),(986,8855256894083166822423),(989,1058471271456252108),(992,1139539363887849676),(996,12618009843414642122777),(1003,1085492869622603921),(1007,136129065463174158265326177157794008154129),(1008,1558295504352665629),(1012,139104395993248),(1018,15100805209),(1022,4464634531228745654297),(1023,972895730301067431),(1034,1013393482733314071),(1037,1139543211507392713),(1038,3579078221851175378975),(1040,819735405792378934),(1042,837749804301860922),(1044,1950089428668399638),(1045,7708172341677995268204855988477983),(1046,963869287847886934),(1048,981864992377716826),(1050,1008886590141939808),(1051,3383607),(1053,225331384312115152915699851293),(1055,15168348274),(1056,134702188298408),(1057,16711958729),(1059,118209782112370),(1061,1135006073687965820),(1063,15772377230),(1065,1585333595798167584),(1066,1058470170803470504),(1067,100067437764751),(1068,1163339),(1069,6715331001493094449206),(1070,136905573720233),(1071,136351656902713),(1072,6862873374452841963543),(1074,5111761487559958361145885770121246),(1077,1139533865725181985),(1084,1044959370579157166),(1088,8265105217604838694970),(1095,104581233684353502224728095),(1103,15237960912789815353375),(1106,113648177610738079072419930),(1107,1139547610090717298),(1108,8855148803294063091727),(1110,13557293201),(1112,136903761928358),(1113,2213820975621899239441),(1114,4464634536726639345696),(1120,1139547609016713330),(1127,284753715308100461477128036381),(1134,139103926255841),(1135,9187564041576375451762),(1141,1013396788046209054),(1144,8264825939997686505495),(1147,5387097863744826122273),(1148,96723363565939879458504734),(1150,68916852364833878982623346),(1151,1441182120080048145),(1152,3383583),(1153,2629919),(1154,11585118278274758623263),(1155,11437373169657520209951),(1156,819742001720664094),(1157,9150666047626010296409),(1158,10551947470165694996502),(1159,6420237140058287759494),(1160,13557424273),(1161,15168364679),(1162,124259243835566),(1163,3449209),(1164,3088705),(1165,8264843959346414444571),(1166,7505105637502890508614596360028190),(1167,8264979067335235330075),(1168,129208187142258),(1169,1026940026482163865),(1170,1008908581313396769),(1171,1544752266454679566),(1172,1121520012877856801),(1173,139104395591853),(1174,29319698112917294823981078),(1175,3088695),(1176,1080950782457413665),(1177,8892389114799929794740),(1178,1589803657770450970),(1179,8855148803293056737310),(1180,15369388146),(1181,96723216208173269390852128),(1182,8043600154838469697559),(1183,1117024664151580787),(1184,129758144053362),(1185,1026937276897755275),(1186,309521584070549424160954171448),(1187,1425515),(1188,15772434571),(1189,86441553801713007995387935),(1190,86441775180671684450902047),(1191,1080949679992578107),(1192,1080966175620202557),(1193,12618090910408166268950),(1194,68312352552513623454531698),(1195,10551947470165694996494),(1196,10551974509357457203214),(1197,123155906691105),(1198,131957100331066),(1199,842271545871089778),(1200,282280554095039643588122443794),(1201,1396182408629731366),(1202,1441220604195176496),(1203,9298276030114432434290),(1204,10551974489564368805902),(1205,837771247731761298),(1206,139104596893867),(1207,2629947),(1208,26296202859679909463449626),(1209,1116994972370288697),(1210,139104396075240),(1211,127558516924591),(1212,986406529451376754),(1213,2213825479221526577166),(1214,123708548317337),(1215,37783396492990288788684832),(1216,132506990690473),(1217,7969898772231695442056),(1218,136355146301553),(1219,3514721),(1220,136355548954731),(1221,56221766037669437796352171),(1222,16926990828139693249576974),(1223,3579028655864109285398),(1224,1654799),(1225,129206173646962),(1226,3383643),(1227,3579078226249758883872),(1228,2842939),(1229,2580767),(1230,4612208486017445126173),(1231,1134987379708313724),(1232,1761482),(1233,1139536065151533256),(1234,1139536065151107225),(1235,139103523578056),(1236,436897546393485344),(1237,9335065931070697578586),(1238,4464634531777025081376),(1239,203963433877536),(1240,2629943),(1241,1445686270402805782),(1242,26297162157928486757777430),(1243,16926990787607296603275286),(1244,3449175),(1245,299616249482075199291347124249),(1246,26599578080272879938953242),(1247,3088727),(1248,86446239720617418101612558),(1249,1017931725836279922),(1250,1693488165703065656),(1251,9150593984536427307062),(1252,9298280537014675341427),(1253,1080987066475348001),(1254,16980418748),(1255,124259512524914),(1256,8670987639222433071242),(1257,65590940765833457763082254),(1258,18136064257745605194104854),(1259,1139547610090455154),(1260,9298276030116244635762),(1261,74959267578856266007511130),(1262,3416411),(1263,2842967),(1264,1135044010932404336),(1265,1558308699096408090),(1266,1139547610493419634),(1267,1116992773749678110),(1268,891808394335355014),(1269,76171477279253468930523250),(1270,26599578080260235488051214),(1271,131957100101662),(1272,1117024661197946937),(1273,138548934582331),(1274,11806479223651947700256),(1275,15772377289),(1276,1135035759427665981),(1277,1121528812863660146),(1278,5903674262249538740366),(1279,15369650290),(1280,1058470171004756141),(1281,118211795427475),(1282,16174620839),(1283,7890565457472423925014783756255249),(1284,4611951761044053114905),(1285,12618090910408166268998),(1286,128657893621807),(1287,128657894260832),(1288,132505648308360),(1289,1139534964968824946),(1290,1163399),(1291,1441182670238515217),(1292,287236849089221411937397956634),(1293,3039553),(1294,136351858475181),(1295,833263249520951440),(1296,4612208495361817772064),(1297,563013729122713632),(1298,3039543),(1299,14362001441),(1300,128657893761120),(1301,138550948626493),(1302,563009331009028128),(1303,128102769434758),(1304,13872496542762679066649),(1305,9298275992726473170974),(1306,455612715245090992391564951686),(1307,26599578080260235488075790),(1308,1117021357562339383),(1309,1026944424528289937),(1310,13651153631026661179442),(1311,68311614263863674535338006),(1312,32040223946949318993838090),(1313,136349642858551),(1314,623990696873566398271783665809),(1315,3357699279667662995478),(1316,8892393559568301875232),(1317,129207314727054),(1318,129207784038539),(1319,1441182670305615901),(1320,1139543212648317098),(1321,1666466560019808306),(1322,13651108582383788974135),(1323,131953609588783),(1324,11585073225236054728730),(1325,16175169737),(1326,9298280541963283005555),(1327,16175136817),(1328,282280555275775397087943393298),(1329,37783396492985339107278880),(1330,129207314825370),(1331,131953073455153),(1332,15772262598),(1333,1646734),(1334,1974501),(1335,118761685852310),(1336,8412728727938801524939),(1337,123709554942105),(1338,1121525514261569650),(1339,284753715308100463677694885914),(1340,118211594215559),(1341,132506251927705),(1342,309521584070549423609117614102),(1343,9187564045424666198130),(1344,12618550336945597931607),(1345,118211594076295),(1346,29319698112917294823981070),(1347,129758144315506),(1348,14429569159),(1349,125359426855112),(1350,124258102993071),(1351,113643639274792352479641625),(1352,128657491853510),(1353,981903480452620403),(1354,188030850195478),(1355,12765664862997775114269),(1356,123155772473377),(1357,12987016787981636993041),(1358,5829828728713110102049),(1359,9003029041347177382002),(1360,15772377286),(1361,136905573990569),(1362,8412701704137785655410),(1363,6715263390866586460175),(1364,1026944424796749977),(1365,157786428866592),(1366,3579064684661128249366),(1367,120410617782426),(1368,10551929440923711389721),(1369,3357640720225304567830),(1370,134156190892146),(1371,1292566082363932698),(1372,1121514518809354390),(1373,1441220603993653277),(1374,12618482736770088370263),(1375,16712081584),(1376,1026944424662892697),(1377,16174096433),(1378,13873036977466138624049),(1379,986399381619105906),(1380,10551803340134145040406),(1381,14430126230),(1382,891808394939449488),(1383,13557260427),(1384,3579078226249221890079),(1385,3579078226249758539802),(1386,4280162592939940921418),(1387,32039338462675541940060166),(1388,1139539913509396685),(1389,139103993348301),(1390,13288857745),(1391,1396214294534086678),(1392,3579078226246335963158),(1393,16926990841650492131721238),(1394,131957100298294),(1395,132506923581645),(1396,132506319249577),(1397,972895730502099058),(1398,8264938578374802260001),(1399,9298280541963685626060),(1400,9187537018878160076914),(1401,10551929453568162258970),(1402,986407080079450226),(1403,1654855),(1404,129207180632178),(1405,128655074705455),(1406,1292583126337929242),(1407,68312389450507019835555954),(1408,1139547605325471858),(1409,14315123789751940145186),(1410,1441249195926708256),(1411,1121520566325100658),(1412,960756330244797695200460029984),(1413,1116979579207491614),(1414,136904365760681),(1415,1121520564311597170),(1416,15168036999),(1417,4612095878432226017311),(1418,136905574195416),(1419,119861130453138),(1420,1851527),(1421,1414199006430904362),(1422,15705260247),(1423,136902486646953),(1424,208923651973180),(1425,122407096840658888262115334),(1426,616561847416868611005405929655),(1427,129206375014545),(1428,1558295503815794719),(1429,9298240006266491060338),(1430,819754099772031030),(1431,1121530461929537689),(1432,136905372655821),(1433,13651153631026661310546),(1434,1400971),(1435,559615093345517799776568885302),(1436,15101239456),(1437,8707921674062834335944),(1439,125358889853128),(1440,14497276114),(1441,4612208468973471481882),(1442,16712081644),(1443,136905372819661),(1444,15089999657227509891106),(1445,129207180533874),(1446,9298239943588489093232),(1447,1139547610761625714),(1448,1139534962686836850),(1449,792356585258758941641344991264),(1450,7047012391),(1451,14429634643),(1452,94906506713487256041439262),(1453,1139547610493157490),(1454,3911155618682440335366),(1455,4612167944823229603866),(1456,8338874179505261527154),(1457,8892393559566422835232),(1458,1139534963089514610),(1459,1121528806755500064),(1460,127558516859049),(1461,1531950),(1462,36574249204354882658869273),(1463,1622031),(1464,1679558),(1465,12618482751613226860566),(1466,284744042757759830836367278102),(1467,8043618172539943247899),(1468,1135039063265132746),(1469,8338910223695174844530),(1470,9298240006267967594700),(1471,1080950781652107297),(1472,123157047541793),(1473,1666466567536140370),(1474,1121525511576952946),(1475,139104395796653),(1476,136905372278929),(1477,63140865388219903370051411937302478914),(1478,131956630470770),(1479,581647),(1480,284753715345052498618726211606),(1481,10589516532345838239769),(1482,32947139632030936394186758),(1483,32040223946946570214768650),(1484,11585037204685372932122),(1485,114859759901112008570265632),(1486,1558295504352436253),(1487,129206173671538),(1488,1121515066619011186),(1489,11843895192582221398072),(1490,981904030141407378),(1491,436897546326376477),(1492,37783396492985339040170016),(1493,139103322046492),(1494,139103523373213),(1495,1139534414205927457),(1496,9298280541963282874483),(1497,1666456664415027250),(1498,9335137998015148269772),(1499,190229135450194),(1500,1017931725567844466),(1501,1499249),(1502,940929335145937252125610827802),(1503,1139547609419292786),(1504,1017933924591100018),(1505,132506319397062),(1506,132506319511753),(1507,14430126103),(1508,1085496717980688557),(1509,136904366022857),(1510,27506309415048039130251290),(1511,132506990485703),(1512,1121528813467402393),(1513,981902925864427635),(1514,74962293205176722878677106),(1515,124255217016946),(1516,127557778874534),(1517,68312278770055771986509938),(1519,1026944424796692625),(1520,129207784546474),(1521,1499182),(1522,1085496717980950733),(1523,68916815462319288170643570),(1524,5050884560279532621497785340199026),(1525,9150422813659485626426),(1526,139104395698349),(1527,4612208489316382900256),(1528,176478126538784),(1529,4464548962834349228064),(1530,10551947455322220896270),(1531,96723215838844011999059999),(1532,1139536064748880071),(1533,1819479540909793286),(1534,14698463371),(1535,15168250022),(1536,3579064697856341573649),(1537,1139543212648243401),(1538,129208186880114),(1539,63475173277808086433841299),(1540,11806479223655571611689),(1541,921139219441970303187357958226),(1542,5050894460773731803735194545209366),(1543,123709488177312),(1544,138554640253129),(1545,972895730300936330),(1546,2213875027614258954266),(1547,125359024046237),(1548,139104932995307),(1549,2029358041783033077782),(1550,76473745596093685287944306),(1551,136903627710614),(1552,139104396075184),(1553,1058471271321927794),(1554,1441182670238515215),(1555,981868287690743863),(1556,98416425255046),(1557,1026919682631098536),(1558,4612095891077415190557),(1559,118761685704839),(1560,11843327641718031310870),(1561,1121521666105114777),(1562,9150593986729276547159),(1563,104581233684353502224728123),(1564,15168364710),(1565,9335110972568959090888),(1566,1441220604195176480),(1567,1441220604195110944),(1568,1121528813534773422),(1569,1139547610493149365),(1570,1139547059730956493),(1571,15167774855),(1572,819742003264143393),(1573,270246216292581401),(1574,1117015867454496920),(1576,1017922379652120710),(1577,1558357077607989274),(1578,1441184319573041169),(1579,896308694488260742),(1580,4612122915973714280480),(1581,117269494126185788209430562),(1582,1139547609419391129),(1583,9150598470542459920441),(1584,65288783368158364753354897),(1585,1121528806755491872),(1587,14564270246),(1588,9335174022963272556759),(1589,1026938926769209543),(1590,8043618185727237677083),(1592,614471),(1593,1017931725500956806),(1594,15772344525),(1595,226507784880188),(1596,111829918476942290041921591),(1597,11437499272096421175334),(1598,1876183),(1599,1761422),(1600,15571017894),(1601,129757943210096),(1602,1876080),(1603,128107534688406),(1604,139103993176234),(1605,15571108055),(1606,29319808829440772280672285),(1607,71032730726999372837544074),(1608,9150296712869919252510),(1609,963870386017198219),(1610,136905372745894),(1611,36574249204354884538130463),(1612,215509111463942),(1613,1302663),(1615,8855274911783164182555),(1616,916113412467674390415538610231),(1617,9150404799260976144438),(1619,26296202859679909463449614),(1620,837768498281513018),(1621,810742502202261534),(1622,100615582785671),(1625,1139539913509134509),(1626,1139539913509036205),(1627,9150566928848098377817),(1629,37783396492990288788652064),(1631,34760196392146838866886678),(1632,1589803657770450986),(1633,1085496717980590253),(1634,136905372827824),(1635,9335174030106943537182),(1636,128653464035358),(1638,1139544862318485692),(1642,136904365695145),(1643,1117015867252736089),(1644,131951998918686),(1645,1085497818096672980),(1646,8634085150470546735193),(1648,55617340012339222881157258),(1649,129203220398110),(1650,1121528813534494894),(1651,1026944424528674976),(1652,12765556771658043711519),(1653,716156463526002742),(1654,163421989087055435124835434502),(1656,60149298811020685395771418),(1657,1117024659654721674),(1658,1116992772810154000),(1660,96217066496030),(1661,1135039057962598461),(1662,1072108970797892674968132771862),(1663,9298240006267967209642),(1664,1116991675178483832),(1665,846818694760842776950768074774),(1666,1116979579208007713),(1668,16108044471),(1669,1026944424662982813),(1670,124806650757288),(1671,1026919682631073959),(1673,9150548930945954291766),(1674,1585329197751205905),(1675,1026938926634991766),(1676,103367622207080622914215958),(1677,1544798451580813362),(1678,8670987640871700512906),(1679,86869069873182),(1680,11437499272096421175318),(1681,131953878057007),(1686,1008905284121591904),(1688,86445058993852977741291542),(1689,7896044219949998620695),(1692,8892389092256384262289),(1693,11437373169657520111647),(1694,8855419025868774957083),(1697,1441184869798633497),(1698,777516413555760094553181634604),(1699,131956428595296),(1700,131957100642400),(1701,7564011834922329391252),(1702,252227419736555537),(1703,16711983320),(1706,123708548309145),(1707,16174882992),(1710,10551749296938616569873),(1711,5801348568476083368658189708288032),(1713,14905473674646081077292),(1717,1324083581899038743),(1718,136904768684089),(1719,56825306493165181198278795),(1720,837769598262911122),(1721,1288112508703596570),(1723,1187975),(1724,10588701346725672255514),(1725,4464548962834349219872),(1727,8670996659068152242379),(1728,15772377223),(1729,14698004619),(1730,14698029195),(1731,136905574195384),(1732,76171514199724720937762846),(1733,1121530462734844057),(1734,18136064226218758132416527),(1735,2213875027063832002575),(1738,10588696836527968460826),(1739,136905372663992),(1740,132506923409578),(1742,1855551774074495036),(1743,1085496717511073962),(1744,8043744286519219970071),(1745,29319661111355401872654367),(1747,29319661111355401805488143),(1751,16174620817),(1752,720662261773983880),(1753,29319808829438023770046493),(1755,9335079408334005215369),(1757,13872496536165609562167),(1759,9150404814659709632569),(1760,810742502202245148),(1761,1080962878159519856),(1762,111829881506892948957519927),(1764,9187564045425471578265),(1765,1026919682966642856),(1767,132506923385005),(1769,708177872841491411418101317646),(1770,10551974491763392094230),(1771,1080947480969617441),(1773,981883686357368922),(1775,8670987648568281907338),(1777,76473450479738993033724076),(1778,9298140900131283918875),(1779,1117024664151580822),(1781,1022435325195247754),(1782,14497276054),(1783,1085496167688233136),(1785,8855401009271242760281),(1786,7896044216647773003834),(1787,9150548933144977547322),(1788,9298140883638609731611),(1789,8634040080387332194393),(1790,9298167937122211668057),(1791,8633724803119682150415),(1792,11584825526706189361181),(1794,1414224295265525810),(1795,74961665921321318558793817),(1796,9150666047630171045977),(1797,9150593984536695742522),(1798,981871590654828571),(1799,12987016787981636984849),(1800,9298240006262598221958),(1802,15771771019),(1803,56825306493165181198278796),(1805,128653061382168),(1808,27506087995559712257204238),(1809,37783396492990288788676640),(1810,7416487435122425118868),(1811,132506990493897),(1812,10552181674938504306717),(1814,123155504037921),(1815,5756041752418271895585),(1817,15772352727),(1818,131957100052504),(1819,720663361889681547),(1820,1080992563630383159),(1821,118761685377159),(1822,86871888756769),(1824,15705350257),(1825,1053965468711075873),(1826,1053965467771551777),(1827,1008926173902356513),(1828,981871590655082529),(1830,1053965468308422689),(1832,6752071330962855952415),(1833,1288077324264357913),(1835,8892312527214696603738),(1836,1121528812863414441),(1838,1302574),(1839,71335294236807155785498762),(1841,15369420974),(1843,132504641462417),(1844,65289927079803932852248712),(1846,981870487184031777),(1847,2176968019871126495254),(1848,131957099724847),(1849,16108044335),(1851,11807033199947459985440),(1852,86871888822305),(1855,1080987066341130273),(1856,1117015863494377505),(1857,1008906382692761633),(1858,1292580927314640918),(1862,37782289436121743336136718),(1863,1855551769913196576),(1865,13288743051),(1867,10551803340134145040398),(1868,963857191877664907),(1869,120410952876179),(1870,1532017),(1881,284752505349182113926925770781),(1882,15638225098),(1883,284752505349182113926925770778),(1884,12765664862997775466522),(1885,9335137963375833579550),(1887,8855274888140710928435),(1888,284753715308032908034016804895),(1889,108863530737809),(1890,11437499272096353927190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac0988d6f19d5 0xf43bb81ad10b6 0x3a0c08780bb011e 0x355429a408f8266) (w 0x21cc62481d310de 0x23e04787a30eee 0x21ba05dc5051741 0x23c3e1849103a2)) (q (w 0x4c60f28554821f 0x43c5a941338362 0x4de0d883a2826b 0x16140c5cd4d16d5) (w 0x1aaa09bc801026e 0x3a3437a807d132a 0x200409b8867026a 0x21f4436855503b2))) (q (q (w 0x1e8c087853b0a4e 0x4ce42f81b10266 0x4d60788ded0b09 0x14d40f180250265) (w 0x4ce0d888730aaa 0x213209bc5f10cdd 0x63643b85e7076a 0x372c52888dd141d)) (q (w 0x18f42b68605059a 0x292447642459302 0x29445d68a990bd2 0xb346e58a5b003e) (w 0x15b4310860505aa 0x151c31a89810c7a 0x2fb45a74245848a 0x2e1c294431d8bb6)))) (q (q (q (w 0x2fb432543238422 0x1f940e5888486d3 0x12462f48e5c887f 0x1c722f8cbcf1785) (w 0x200a319c5db0422 0x220c4428881191a 0x192e19380010fca 0x54c3c0838900e1)) (q (w 0x197e45e87f11116 0x2d120c0c6b50301 0x246c45b46798bb6 0xda633c83688d57) (w 0x17fc2218eb50489 0x19ec257854106d2 0x176c49582890646 0x2e1c4d342458c66))) (q (q (w 0xcba122c2450422 0x2842144c3311ad6 0x2eb402285311036 0x17cc314895b0d22) (w 0xc6358c508bb7 0x19e61a48d208c67 0x210a377c1d11a05 0x22dc1f48dc50aae)) (q (w 0x1bbc26b8cd71192 0x1b8c36f87290ed6 0x19e651388f10cf2 0x19e4377c3bb021d) (w 0x14c429f8029124a 0x19e629d86290a7a 0x14ec33c83b70c51 0x74446483ee8cf3))))) (q (q (q (q (w 0x19e431480291c5a 0xfbe29d853d0a7e 0x19e601481d10d45 0x2d4649805f0355) (w 0x17e193809300f6 0x7163e881c50fdd 0x6b42aa841500bd 0x1bbc2e386791cf2)) (q (w 0x269c1ff84e91cf2 0x19e429b85c7038a 0x370202fc3ef1cf2 0x268a0e2c34d0392) (w 0x714106834d92fa 0x2a64299805f035a 0x71410989a4838b 0x7160d6805f1532))) (q (q (w 0x6b40e282110699 0x71654c853300be 0x71402f839b175d 0x7243fb434d8be6) (w 0x1494435439b8f6e 0x2f5c0698aa487df 0x23f233ccaff0e76 0x21cc2418aaf09d6)) (q (w 0x65c0788a828d47 0x5e44808801021e 0x2bd4267854d0e7a 0x1a8c0a4817d166e) (w 0x19e4241810f13b2 0x35ca351c83f10e6 0x14b43a48d170d6e 0x1e1c43786a30a9a)))) (q (q (q (w 0x2cdc4008af5099e 0x120c087817d02f2 0x15f20bcc8730cf2 0x2a940d28a790066) (w 0x18ca0bec48310e6 0x2abc0be8821076a 0x19e439d82f70906 0x5e20bec83f10e6)) (q (w 0x13a0bcc17d0292 0x2a940fd80f10236 0x1adc0bc851d085a 0x1e1c437854d0e92) (w 0x1f4267810f10e6 0x5cc400404f8c32 0x524035819903f6 0x1f430c804f12f2))) (q (q (w 0x1d2435b81790622 0x21cc3c3886f0a9a 0x2d02027c4cf021e 0x2afa027c04f0906) (w 0xc5c17d417985a6 0xc5e31187fc82fb 0x37122bec3631951 0x328230ccc7b144a)) (q (w 0x129424546338ed2 0x22346d987f28917 0x21dc4a887888d47 0x142239dc88d0fe6) (w 0xc842d84769957e 0xb441668d97162a 0xb4623583da859b 0x1794477844b1195)))))) (q (q (q (q (q (w 0x1bf43c58b9a8643 0x1e262f388da8eef 0xe2c1c48bab11cd 0x25dc00f43e187c2) (w 0x320c2b485670bce 0x1e223e8c56b0ad2 0x2a7a3c4c01f14da 0xf840ae89d505c2)) (q (w 0x15b42b382671112 0x41445d856b07ce 0x8341098211105a 0x235c2f28c8487c3) (w 0x1f444398c8b07c2 0x159c2b48579042e 0xd21f0c7d11cc6 0x1f442b38569077a))) (q (q (w 0xf861f0880f041a 0x235a1f3c3bd101d 0x159c46d85e516fa 0x149453683e587ca) (w 0x14c41d543e187c2 0x24e423489fe8757 0x25da234c7d10426 0x15422b6c5690ace)) (q (w 0x27323e8c34b09aa 0xeae10882130756 0x32aa3f7cc7d1155 0x133c1de8cbf020a) (w 0x8343e888e31a9e 0xf8446482110426 0x1a423feca6d11b6 0x15b443987fd077a)))) (q (q (q (w 0xeac45d846907c2 0x29b446d871f0fde 0x26d408283e68757 0x22ec63e882d08d6) (w 0x25dc43982e107ca 0x15dc10b83eb0f12 0x29b42b485670af2 0x84410683ab1112)) (q (w 0x3902106c4690426 0x236c2b5856704ce 0x236c38f820d14da 0x8461d0820d94da) (w 0x234109ca9d1069 0x123c249426792b6 0x19c03189471a3e 0x18e01580d50e5a))) (q (q (w 0x18c39680671341 0xae06a8cf90056 0x1cb408881e91921 0x354249851480c7) (w 0xeae4df865a8743 0x2c2c2c183e18972 0x18c0f48425102e 0x11940788e99024a)) (q (w 0x114a031c80701aa 0x4441d0842d0056 0xac22a406380c6 0x113a015c0630986) (w 0x18e10686611286 0x2bf2088c3b90141 0x442092c90d02ba 0x1304617845500ce))))) (q (q (q (q (w 0x30bc31d8e93089e 0xbfc0fd40678982 0xc406a85810223 0xe864a388bc8063) (w 0x1fc21f2c9471115 0xf9e4a3888b1b2a 0x2ff406a8067162d 0x1f449340318062)) (q (w 0xfac2328453097a 0x256a033c0c7085a 0x305c29384111b62 0x83403381ad00c2) (w 0x7c4a38dfe80cf 0x3c41d980668823 0xae01884c30056 0xf22033c41b0249))) (q (q (w 0xac58b442594ce 0xae01884c301aa 0x130c101849317cd 0xcc0158207040a) (w 0x11a610680d50062 0xee46ef89470e9d 0xac23481fb0766 0xae06a80310066)) (q (w 0x4a2018cdfd11f5 0xae01580d505fe 0xac019c4c10745 0x231409288928057) (w 0x124e1dd802a88d3 0x49a260c51b162d 0xef4628412785fe 0x124c06a812685ff)))) (q (q (q (w 0x44c26040338066 0xce06a802b0066 0xcc01581a908a5 0xce1de87668057) (w 0x195c32d86230061 0x124e1068932824f 0x26921f4c20d07d1 0x8344d34515841a)) (q (w 0x15a610689228acf 0x13a2294c20d0a51 0x83427d44e9841a 0x15ae1068ac089f7) (w 0x322b6c20d13d5 0x834003400d841a 0x16061068a5c800f 0x2ed2275c20d09d5))) (q (q (w 0x8346344661841a 0x1cb61068c168d23 0x2eb23c4c20d1865 0x8343bc47ef841a) (w 0x1ff61068bf88ef3 0x16a407c20d167d 0x83468b405b841a 0x21361068aa4905b)) (q (w 0x1c7235ec20d0d79 0x8340b6471d841a 0xf6610683d882db 0x2cea3aec20d0eb9) (w 0x834615485b841a 0x21ae1068dc890c7 0x29c223dc20d08f5 0x8346bf4873841a))))))) (q (q (q (q (q (q (w 0x222610688fc9103 0x342a455c20d1515 0x83429a48bb841a 0x23261068be68a6b) (w 0x1b4a46bc20d17d1 0x83418846d3841a 0x236e1068ce68623 0xb22137c20d04dd)) (q (w 0x8346e542c9841a 0x1086106842091c7 0x1b5a473c20d1875 0x83468746d7841a) (w 0x125e106849691e3 0x18aa47ec20d1839 0x834522462b841a 0x46610681189237))) (q (q (w 0xb922efc20d0bbd 0x83420c42e5841a 0x248e1068a3a8833 0x9822fcc20d0bf1) (w 0x8341bd4261841a 0x24961068bb086f7 0x16c2493c20d1845 0x8343eb45b1841a)) (q (w 0xbc610682f08faf 0x1eea495c20d1551 0x8342a947bb841a 0x24ce1068bde8aa7) (w 0x237a31fc20d0c7d 0x83446e48df841a 0x1f0610687c091bb 0x12c249cc20d1b6d)))) (q (q (q (w 0x83409e44b1841a 0x19e61068678827b 0xb323c3c20d0f0d 0x3e4077420d841a) (w 0xb364818ac881df 0x250e0d981051cdd 0x195a4bbc9471a3d 0x204a1e2c77b078a)) (q (w 0xe2c09b46579d3a 0x1e4437c866b11f2 0x204c31186571006 0x38341c78050826f) (w 0x41454a46578656 0xf4c59948f9912a 0xed44a3497d87a2 0x268e27583a29303))) (q (q (w 0xef440249a59662 0x1ca43c98105134f 0xf4c17086130ede 0xdb448349b587a2) (w 0x26fe1a48d431ca6 0x704579836d078d 0x241c3f386d31132 0xdb64df87c71286)) (q (w 0x228c0e08b050ed1 0x2d6c44c84ad1822 0x16245e88d871b2e 0xdb41a0834b1142) (w 0x1adc37289bf0f8e 0x4143c9872b0dfa 0x12cc4da8491100a 0x26044a3887f0b36))))) (q (q (q (q (w 0x1f4710889686db 0x226422a81c10ea2 0xf441e784f30ad2 0x2282248c3a307f2) (w 0x2afc27089170cb6 0xb7415a82bf0d66 0xeb41a889690f4e 0xf54413807d012a)) (q (w 0xe8c26789470bda 0x225424887c70692 0x11544c0887f06da 0xdb444a83f91132) (w 0xf54439844e87ab 0x6e407a8125112e 0xf441e784910f8e 0xe8c1fc898110fe))) (q (q (w 0x251c4d3836d112a 0xf561a48c2486db 0x3082248c3b510fd 0x1da61a583cb056a) (w 0x209e1e883d314a9 0x21ce2ad8ae7124d 0x25a61e883cf19d1 0x1f9c4c0c7350e59)) (q (w 0x1f9c0da8898936b 0x225439688ab093e 0x1f422789a107e2 0xf441e6842b109e) (w 0x291a0dac36d1136 0xf3c1e689cd820a 0x27660da889707a2 0x13a444c8629132d)))) (q (q (q (w 0x133c1e883cf0ad2 0x22541fc83a314d2 0x6541b6889b13b2 0x20120dac1b5112e) (w 0xfa24ecc1b5076e 0x83c24989eb907e 0x27642ad85f10d8a 0x20141b6889b077a)) (q (w 0x281460245f1836a 0x156c32787790b1a 0x225a2c6c5d10b9a 0xd466d847d0d2e) (w 0x29fc2c6820b0c7e 0x173c45189270716 0xef42f885bf0b9a 0x201419383d1079e))) (q (q (w 0xdb444d855b036a 0x225a23ec9d910fe 0x1b4c49587e70fc2 0x228a2c6c3d103ba) (w 0x31ec1b4829912ca 0xd041b185b110a2 0x22846cb878f077a 0x1f1c2c6889909aa)) (q (w 0x12dc3c984cf01f2 0x6d440283d1079a 0x1ca43b886e50dfa 0x11f4413876f0e6e) (w 0x1c5c289889686d3 0xf441e78369112a 0x1dbc39b836d1136 0x21fa1b4c47d104e)))))) (q (q (q (q (q (w 0x6d44028369076e 0xf441e78512836b 0x1cc39180a886d3 0x11f64b489a686db) (w 0xc522c6c2230e35 0x13c41d145f18ab6 0xf441e6856489e3 0x1e4e2ad89148acb)) (q (w 0x1f8644e85e710a1 0x277c47c4915836a 0x34c44b8acb08fa 0x277423e492b94ca) (w 0x122447c88970e4a 0x187a23ec915090e 0xef4402847d1256 0x9a458886f3060e))) (q (q (w 0x1dbc48a88270ab6 0x6d444e85e51136 0x226a23ec9150922 0x23e44d344918bca) (w 0x1bce23e8729122a 0x29a4274482798fe 0x20143d38e0f1132 0x2274413809f012a)) (q (w 0x11f44c38915036a 0x1bcc1d184cf07f2 0x6d60da889d0922 0x226a23ec9471135) (w 0x21a41dc89470be2 0x6d443483b3036a 0x6d41dd88688923 0x1e9e4398a7e8de7)))) (q (q (q (w 0x6d44348e5911bd 0x23e61dc8850904f 0x21a248ac2e31135 0x1592495c1b50766) (w 0x21a21b4c36913be 0x308248ac1b5122a 0x2ba438a8a5111c6 0x2c4c40247158ab6)) (q (w 0xee40d683bb10a2 0x228c1b488990aaa 0x2454495887f0e2a 0x209c45083a3112a) (w 0x124444b81b510d2 0xba44b38ce086d3 0x21cc1b44491841e 0xeec4024369922a))) (q (q (w 0x21a42f388f8904f 0xda61b4889d036a 0xd841dc8d970fc1 0x133c26b88a10f8e) (w 0xf3444a84b70aca 0x15960da886907a2 0x15923e3c3891c01 0x1ccc03e89b918fe)) (q (w 0xf441e789691c42 0x226437988050382 0x38474b89b48fc3 0x1c5c2b2872b0d6e) (w 0x7043f088970856 0x21fc44c86f3100a 0x23e4149847d1256 0x1f9a23ec1b510d2))))) (q (q (q (q (w 0x194c451853b015a 0x1bf43b6860d12fa 0x57439c8733179a 0xf4c1e783cd12d2) (w 0xda623e836907a2 0xf3655083f11155 0xda441343cf88fa 0x46445083cf112e)) (q (w 0x21a423e83b310fe 0x22044d04369836a 0xda444a83cf9c66 0x179c2f4889d1136) (w 0x21a41dc885108fa 0x156c58c41b5836a 0xf462ad883e86d3 0x11521e9c481160d))) (q (q (w 0x3144158c71b0562 0x187a23ec3690ab6 0x159638d855b0676 0x1c6c2ad833b094d) (w 0x1ffc246465388fa 0x2f8449385650ca6 0x2423e871b0ab6 0x16641ee8b2a8acb)) (q (w 0x2c3c38084a719b6 0x1b4543885505d2 0x2484121855b0aca 0x2292036c47d0e36) (w 0x2ddc35981cf122e 0x14ec671828b1382 0x15541dd8339035a 0x187c03e864f08ca)))) (q (q (q (w 0x188417a8455041e 0x2a7c0fa89d104da 0x1d0c1278c130766 0x8941b489210ab6) (w 0x93e036871b08fa 0x2bc419d805b0c3d 0x16e121855b0b1e 0xcec38a84910c9d)) (q (w 0x156c02d824f067a 0x1b423e89210e36 0x129c17a81f480b7 0x150c09889e8849f) (w 0x33454f83bb0cea 0x16c4a08be1124e 0x11f4112806d049e 0x16e2ad871b06d2))) (q (q (w 0x2f84036c3f107d1 0x156c41f805b0ab6 0x156c1f889ea819b 0xfa2098c05b0ba6) (w 0x2a1c112c3f10846 0x4c602d81310a66 0x20fc543822500b5 0x24136424f8ab6)) (q (w 0x210401a8b7b0766 0x181c54f823f0546 0x2ffc20783f51656 0x4c402d855b07ba) (w 0x33412782870b5e 0x11241f4405b87a2 0x16e1e8824f00b6 0x196c32c862709c1)))))))) (q (q (q (q (q (q (q (w 0x4c623b83e8819b 0x47e08f811b133d 0x20b211fc09b1511 0x2adc0cb41318262) (w 0xa1e5c2801e849f 0x23b2151c93710c9 0x74c3be42e99312 0xcee08e8e9a8673)) (q (w 0x285a19ec55b0c9d 0x5b447741cd839a 0x186a0b6c293128e 0x249c5374369938a) (w 0x156c48943d187d2 0x174c2118a86881f 0x11f62ad8a1307a2 0x24243830d0ad9))) (q (q (w 0x27d4446430d8ab6 0x124647a887711e6 0x249c1e884790991 0xc344a481f687a3) (w 0x156c1e88be1081e 0x156c5268c7e861b 0x8ac104898a88f3 0x187c60282ef055a)) (q (w 0x121c4e18bb90c12 0x103c186847903ee 0x11f42ad83d117c2 0x34ec63f8000855b) (w 0xa6c1e586f5106e 0x15a2186c07d0542 0x37b41fc83d194d2 0x3d408287d50002)))) (q (q (q (w 0xc344c6887701e2 0x27c443b82930ece 0x75e0eb89fc861b 0x101c268862f1715) (w 0x1e3439e854f0a9a 0x11e60da86b11202 0x11f631f863d1569 0xa42270c6210c35)) (q (w 0xe0c1b842918752 0x12cc3da879e8753 0x321c5ec4533919a 0x16be1fc87428acb) (w 0x18261d184f9127d 0x78c734824b0281 0x1aba313c0e509e6 0x23d4409893119f6))) (q (q (w 0x110622085628c5f 0x18bc31ec187061e 0x1e343548cfb107a 0x23d455d82330d62) (w 0x240437a86770fe6 0x18bc13e88130332 0x66448086f50cee 0x1a246b1462f9026)) (q (w 0x6421c80570502 0x145c0c386730192 0x1aa43c68197173a 0x1bd437b8901132a) (w 0x3245ca4019836a 0x18f202bcb9d0a2e 0x1ce44ca86ad0f16 0x10ec56b405780ae))))) (q (q (q (q (w 0x61c0c28517017e 0x1e543c586ad132a 0x19ca02bc0570ce6 0x1e340c3830f0882) (w 0x15c0cb86b10d52 0x7c15b8087010a 0x2aec33b8233076a 0x23d467d862f0032)) (q (w 0x1fcc409859b107a 0x25446254057917e 0x27c2064c813017f 0x2bcc05688af1572) (w 0x1bb437386930dea 0x3243ea89310f8e 0x204c06c80d10292 0xb840b487f302e6))) (q (q (w 0x2b643b817b111a 0x3a5a0c2caf3115d 0x204c0a48d791b1e 0x5ec4a887f3111a) (w 0x7c0b481731262 0x23cc4a8827a830f 0x21dc0b4817b1602 0xe3c5de42818772)) (q (w 0x1e3437a828111ea 0x2bcc35889010dd2 0xee4457862110ee 0x23a43b38e9b0c3a) (w 0x35c0688149060e 0x22340b9881301b2 0x3460b487f302f6 0x3440c383b90159)))) (q (q (q (w 0x2b60b981691262 0xf241e382330605 0x3a2068c6fd0d2a 0x23cc466834f0376) (w 0x2bac26784f50f0e 0x187431084af07d2 0x43406988130faa 0x2b4557884d0236)) (q (w 0x299401940d78912 0x1adc37e89be81b3 0x204a0b9c7490dca 0x37cc2a6817301b2) (w 0x223424480ad0faa 0x5ce43b80d7115e 0x76c0ea89510849 0x122405680d882f7))) (q (q (w 0x1f4535872c81b3 0x204c5798433193e 0x1fcc64f819e830f 0x233444688d9107a) (w 0xd0461e4233836a 0x78447a8045028e 0x8cc298872d01ca 0x1e2444689010dea)) (q (w 0x61c24480ad155e 0x2c22140c0d7115e 0x14c450388f50716 0x327c37e86b70f1a) (w 0x153c4c787490e7e 0x204c44688d9107a 0x23fc1004303836a 0x1c242d085c3071a)))))) (q (q (q (q (q (w 0x153447a84d10626 0x1e3437a873d0a62 0x1ac448082330dd2 0xc0c22f818708b6) (w 0xa043d98a6511d2 0x5cc06c8813020a 0x2b446c883d119a 0x35c457888d0912)) (q (w 0x5ce0da865110ee 0xb6c3c68b210c39 0x41456484710d62 0x35541b34187871e) (w 0x18743338aa305de 0x1bf41de84248467 0x8cc31086710f2a 0xe3c0c3881307fe))) (q (q (w 0x13ec45587f311ea 0x2abc0b985270a4a 0x22bc4468489015a 0x11a0b9c87701ae) (w 0x11e40989310a4e 0x23d206cc17301b2 0x14943f98931030e 0x5ce409888d0a4e)) (q (w 0x25441c5853111e9 0x5cc46681c11af6 0x22bc44684891026 0x25420b9c8f301ae) (w 0x12446bd81878a62 0x214c3a486fd10ee 0x2334457823391e6 0x39fc06c887701ae)))) (q (q (q (w 0x1d9a06bc5310a4a 0x35c1de8b8d0bf6 0x21dc06c8173064e 0x2f041dc8b8c81af) (w 0xed45c640d781ae 0x35c002895f0c3e 0x196206bc0090912 0x24c423840d993e2)) (q (w 0x30a474d41738fe6 0x3422140c0050012 0x5cc409430394ca 0x23340e0823282e7) (w 0x5cc39685271086 0x21dc4098105111a 0xdda0b9c8af0606 0x61c1f78c9f13e2))) (q (q (w 0x5cc47a85310826 0x7c1de8813020a 0x21dc0be82fb1ce2 0x29942ac82db0606) (w 0x22bc06b80db015a 0x70440941738502 0xe3c34a8e04830f 0x112447a87710b72)) (q (w 0xfa429486130fe6 0x377c4fb85570e5a 0x119406b888d0012 0x1d9c532851b08fe) (w 0x35c44682e1015a 0xd04712844e8467 0x1ecc0df8ca70a66 0x149c22988cd012a))))) (q (q (q (q (w 0xef4409851b0e5a 0x25417241bf864e 0x24c457b849e8503 0x33c232851b037e) (w 0xef44098485115e 0x114a067c0ad01aa 0x994067807d0a36 0xb841da888c819f)) (q (w 0x35c06783b910ee 0x213c1f98aa0819f 0x11c2328767037f 0x121445783b71026) (w 0x11e1d98877019e 0x33c1dd823310ed 0x1d9c42780a1008e 0x8ce0678009000a))) (q (q (w 0x18ba067c0cf0ecd 0xfc43968931193e 0x2a8403e80930ffa 0x8cc067859b109e) (w 0x1d9a023c47f008e 0x33e056804714ca 0x210c3964233877a 0x1b84181cd2113e2)) (q (w 0x11c53285590dd6 0x35c4468327015a 0x1b7c181430f81e2 0x2b40238a650ab2) (w 0x3c406b888d064e 0xe2c2d086728607 0x2994474853111ea 0xdbc181878d111a)))) (q (q (q (w 0xe2c06b82e1061e 0x2b4023853111ea 0x6e41e14303911a 0x1f54187c34901ea) (w 0x35c18180dd01ca 0x5cc1198813111a 0x2b4023853111ea 0x32664f80c882e7)) (q (w 0x1bb430486930309 0x327c06487d50f8e 0x204c0b987f31262 0x29942ac82e10466) (w 0x223406b80ad008e 0x1d9c1da80cf04ca 0x11e056804714ca 0x2b66ea899b0f8d))) (q (q (w 0x1cea064cc310f01 0xdac0ea87f302a6 0x5f46a58788819f 0x35e07280dd0282) (w 0x145a0b9c3b71119 0x1bd412c8995083e 0x299c212823d04b6 0x8d41de8713003e)) (q (w 0x54c46c87b308b6 0x3ca0a9c1b50396 0x13440a980f383b6 0x25440e5854f0a9a) (w 0x54e45f888d0fe6 0xef40bec05b0ecd 0x4240238153119a 0x140c29a4153876e))))))) (q (q (q (q (q (q (w 0x31420edc555030b 0x143b3855b191e 0x8d61db82338012 0xedc0d581ad02f5) (w 0x1bf408483bd046a 0x323c17f417b8e92 0x33c2ab81ab046b 0x23a41db888d1b8a)) (q (w 0x24002846b0bd2 0x21dc0848047117e 0x33e3cb801f115e 0x54c0ea82330355) (w 0x22bc084817b076e 0x27c424580d682a7 0x23340e98a170682 0x1bd462a87f303b6))) (q (q (w 0x6ac4468233019e 0x1ecc00f8047076e 0x35e08480f314ce 0x153c1a183930fbd) (w 0x285c21288ff0a9a 0x236441e86f50e7a 0x5ee0da87b3003e 0x23340bd80cf02a5)) (q (w 0x6b40ea81dd0fe6 0x21dc08480f301ae 0x37b2067c3bd115e 0x74c60040d78212) (w 0x13cc27c88cd13e2 0x3cc3d980d7099e 0x42406783bd003e 0x11ac61640cf8776)))) (q (q (q (w 0x1d9c18382e101af 0x54e4468047117e 0x54c0bdc68f115d 0x7741de851511ea) (w 0x58c3f9800502e2 0x8ce1dd8877019e 0x1cea0bdc17b019d 0x23d44798b0108d6)) (q (w 0xef44a881531af6 0x5c40a48047117e 0x21dc0b187f3000a 0x23340b18e7f02f6) (w 0x33e06783bb0466 0x1f220a9c11b0559 0x1462883eb0e4e 0xeec43b87d5115e))) (q (q (w 0x16c46681531be6 0x23346eb8047019e 0xef43b38b8d00b6 0x20a20b8c0cf008e) (w 0xf6c170872b0692 0xedc43b87b5111a 0x11ac06787d50776 0x11c45f8171115e)) (q (w 0x764049837a82f7 0x1bf41a481cc8467 0x133c4a9872b039b 0x11c45f87d50aaa) (w 0x33c1dd87b510ee 0x1ecc0ec83bd003e 0x22bc0bd88cd02e2 0x5ee0bd88cd0466))))) (q (q (q (q (w 0x22b456e8b390449 0x8ce0ef83bd0ece 0x19340e383b70d45 0x11ac0678233119a) (w 0x11c45f8171115e 0xd2406441c782f6 0x5cc43b87b30386 0x33c3ea83bb0f6a)) (q (w 0x5ec0e387f3115e 0x11945d9417382e2 0x1eca0bdcacb18e6 0x5ec26e8771039a) (w 0x223417083bd003e 0x46c1dd8877076e 0x1f54002817102e6 0x13cc26440cf819e))) (q (q (w 0x46e457810d090e 0x5c613d89030865 0x2e6137813d0171 0x23cc457801700e5) (w 0x6dc0c183d91176 0x6dc0cd86b31372 0x15540c287d5102a 0xdec03e80950f66)) (q (w 0x33c409804702fa 0xd5c07b8376802f 0x23d447988af0716 0x6e429d83d91176) (w 0x21dc1d98463111a 0x11c0678813002e 0x5e0ed87d50aaa 0x204c1c588b317c5)))) (q (q (q (w 0x14ec47a413d819e 0x2234231813d02e7 0x33c40980470766 0x5c0f287b3035a) (w 0x22342318a08827b 0x1f541a4818a82f7 0x21dc40a81e50f66 0x204c00b81e3027a)) (q (w 0x5ec0b94183819e 0x1f5409e88770306 0x204c023801703c6 0xecc4464017819e) (w 0x3944446413d8716 0x33c0bdc813117e 0xfa0c1c3b3008e 0x204c00f8a671152))) (q (q (w 0x60e0c18172830b 0x6e43ea875d16fd 0x60e06788130306 0x1dec29d8b4d01b1) (w 0x23cc23585bb0e46 0x133c2798505115e 0x33c4098047117e 0x155400b818310ee)) (q (w 0x303c02440d983c6 0x15520dbce690c4e 0xf6447941c39176 0x21dc29d88f5062e) (w 0x11ac06c87d50306 0x22fc00b81c3115e 0x118c5ba41c3808e 0x62c3d941c7911a)))))) (q (q (q (q (q (w 0x1f541a481c703ca 0x36440a81c3035a 0x204c00b818310ee 0x22fa00bc047019e) (w 0x65c35889dd13c6 0x204c02380171a7a 0x253c52c40d9819e 0x5c69e83b5111a)) (q (w 0x1ba402380cf1026 0x5c69e81970d62 0x60e0678813008e 0x22bc0c183cf0ecd) (w 0x33c00b893101b2 0x2054279863a81b3 0x36408288af0012 0x36600280cf1026))) (q (q (w 0x33c47a893102f5 0x36443b83b3008e 0x22a45f1417b802e 0x73c07b87d50422) (w 0x11ac49888130342 0x11c4098d3d117e 0x33c00b80d910ee 0x14dc23d418382f6)) (q (w 0x60c45780090242 0x5ee0bd80d910ee 0x2fd40c1c1eb0d61 0xc4402d807d11d2) (w 0x15ac62288f519f6 0x34f43f988bf0a0a 0xee44f8418b8966 0x23a40f586f71576)))) (q (q (q (w 0x70e67d88f50fe6 0x15c31780190921 0x33ec0e1859b0772 0x1fcc45f883d11ea) (w 0x661fd88131a7a 0x15e29b805b0f81 0x5ec023817d0032 0xdda00cc017019e)) (q (w 0x21dc1a081c3820a 0x114a065c0cb0cce 0x1e5422186b71c52 0x188431b86710a86) (w 0x22fc47a8cfb0196 0x7360c58d3d0fe6 0x32c0c283b512a1 0x84436186350682))) (q (q (w 0x62c69e8019039a 0x5c0bd811b07f6 0x6602380cf1026 0xee443b83b5017d) (w 0x643ea8d3d02fa 0x5c0bd80471026 0x27c40e14017819e 0x2e34270401990ee)) (q (w 0xa2a05fc1c1135a 0x274449383e9008a 0x1d9c68e861f094e 0xbd419f8009171a) (w 0x382405f83410216 0xecc47982f5108e 0xee400f88b30f66 0x204c00b88cd0382))))) (q (q (q (q (w 0xab47384045819e 0x275c2b88b5a817f 0x32c01c88f48197 0xecc1dc888d003e) (w 0x11c45f8361067e 0x5c46680cf1026 0x23d2065c10b05ea 0x2d2c548411b827a)) (q (w 0x4f62848703081a 0x7840508a6b0091 0x2fc09e81410286 0x14f41dc801f0442) (w 0x33c17a8009067e 0x39408d810b002e 0x11c0658045000a 0x64c5c68bd68093))) (q (q (w 0x7040c281e100ee 0x5c46680cf1026 0x32c022838301ca 0xee4024835d0682) (w 0x1241d989508093 0xdc2022c0cb008a 0x1d2424c86950db6 0x46c2a68bef15a6)) (q (w 0xecc44688c111ea 0x11c45f80bd0ca2 0x204c0e082f5064e 0x121c00b88cd019e) (w 0x3422024c625099e 0x1894024850f15f2 0x11400b8487023a 0x19345558e528093)))) (q (q (q (w 0x1143ea8049115e 0x233406788130382 0x1cc43434045802e 0x2304182822f08ca) (w 0x9cc16d83c70796 0xd046e18d3b12e2 0x20f45df86c318ba 0x1acc370810511b2)) (q (w 0x12657989010dea 0x1dd42e581ff08f1 0xc4c384859f0ebe 0x12447a8517086e) (w 0x133c32684d309a2 0x1e3439e854d131e 0x2bcc358890113ba 0x41446688bf11b2))) (q (q (w 0x1260da8651115e 0x233402380bd0382 0x204c0228877002e 0x2aac57940bf819e) (w 0x382443b81c10197 0x204c45780bf0237 0x11400b88cd019e 0x47603e8c7e817f)) (q (w 0x1d2435b8bc7032d 0x233406788130a9a 0x70405f8487002e 0x5c46680cf1026) (w 0x50e08684c8827b 0x5c09e84cf1216 0x145a09ec0bf090e 0x1ac453089dd086e))))))))) (q (q (q (q (q (q (q (q (w 0x138c0cb81a1131e 0x4343ea81bb09be 0x2f426784c901e2 0x33c40988bf11b2) (w 0x121c2598017119a 0x2ab20bdc047017e 0x50a0c5c1bb01ea 0x5ec0c587d509f2)) (q (w 0x21dc05f8487027a 0x23340678813008a 0x6d43414045802e 0x4f60da8688817f) (w 0x1c2a0a1c1b50e11 0x6d433e417b836a 0x65e0da86808317 0x48a0e1c1b51645))) (q (q (w 0x6d43454123836a 0x4ae0da812a839b 0xcb20edc1b50549 0x6d415c41ff836a) (w 0x5860da81608443 0x14a009c1b50025 0x6d46764053836a 0x67e0da819e845f)) (q (w 0x6ba0dac1b5140d 0x7a0d7c1c11556 0x185404c8813061a 0x31fc56584870e8e) (w 0x2643a342339bce 0x9661b580c6847b 0x2dda12dc3b50995 0x6540304265832a)))) (q (q (q (w 0xe8c27f8aca80c3 0xa9614d8c148517 0x1fc43d882bb0d95 0x7c4bb89471116) (w 0xecc4c983f10e5a 0x113c59a8d850776 0x10b4229809900fa 0xaee6bc8e968573)) (q (w 0x2ff2181c3b907c9 0x1ebc4ad430587f2 0x1ee445988188623 0xc14035848e8627) (w 0x1ae15c842d0012 0x22343f986cb0f65 0x38f420c8e788573 0x360a196c1ad0be6))) (q (q (w 0xb1c67a40998132 0x3a14579435d878e 0x4145724367820a 0x34543d1438d93de) (w 0x23b21c7c87710de 0x23bc43a888b13ea 0x2400182668727 0x38f42938d83012e)) (q (w 0xe6c18097011a 0x113c1f5849f15f5 0x360c03e8099003e 0xc1403580010006) (w 0x25dc216851f08ca 0x123c6c180970132 0xe21683050012 0x123c00180651325))))) (q (q (q (q (w 0x10b46c183050012 0x1962f4888a8007 0xe2168acf0005 0x1ae46981c11031) (w 0x23d2034c0690355 0x100c32c40998bce 0x27843bf43058696 0xed647785e511ea)) (q (w 0x1cac37e81d10795 0x23146c38a0b0682 0x1eec49384ad0fb6 0x46446984cf0f12) (w 0xfa41f58abf056a 0x191442543e587e2 0xfa41f28b150b2a 0x113a1f2c28d07e2))) (q (q (w 0x2d141f285770b56 0xed61da88f513c2 0x1661b7805906e1 0x6e4466875d0fa9) (w 0x204c4988b7f0382 0x1c603883c887cb 0xfce1a480f5038d 0x1ac409286e91731)) (q (w 0x100e63f80c687ff 0x118c44682e112e2 0x7be02a81ee8827 0xfcc3ea85590c11) (w 0xb842318971018e 0x1fc0ed43f3911a 0xcc423986e283b7 0x11ca198c0f50376)))) (q (q (q (w 0x182c56944198376 0x1b540c582e702b6 0x30c25080e30d42 0x6ec097812d002a) (w 0x1d242a640158612 0xccc00a86a70187 0x10643c186e31462 0x13940dd80f50662)) (q (w 0x38e14d801e802b 0x74c3d985e71cb9 0x315a096c54712b6 0x50409f82ff0496) (w 0x4be1dd88730ab6 0x6ee1db83bb0469 0x15bc6e78a1f0c0d 0x287c1944235889a))) (q (q (w 0x16245178a1d027e 0x8ac51a82350afe 0x9e1f88026846b 0x12941f48a0518ce) (w 0xbec13680dd1b32 0x6ec11a820b0412 0x58c07281ab025e 0xedc1dd800f0212)) (q (w 0x37142358760801f 0x1ec206ec5570ab6 0x256c5c089470bde 0x326c007412f8a8e) (w 0x2e044a387b1025e 0x256c0e88029035a 0x3e09685471532 0x3a034c09700d1)))))) (q (q (q (q (q (w 0x156c5b0400f83a6 0x38546bb8746825b 0xef400f85e7019e 0x1d9447d412f801e) (w 0x135414286950fee 0xb8475c8bcd0e72 0x16242b7830708d6 0x3cc21f81490b6e)) (q (w 0x8ac7178109076e 0x171403d8e6d0086 0xef470a83bb021e 0x151c0e88029035a) (w 0x106c1f5884f1936 0xfe4513809308a6 0x10e007812f15ba 0x2f5203dc10903ad))) (q (q (w 0x381c6df899f128a 0x7ec2d88d011bc6 0x1ec10388310406 0x289c021869d076e) (w 0x2b7442783eb07f2 0x4bc70a83bd1936 0x3c0d680930776 0x3e2a381d10052)) (q (w 0x2152021c1c11005 0x9f4068407b9a1a 0x196c2c18c8a825f 0x74e2ac88370ef6) (w 0x2b8a0ebcebf10ed 0xb841a7820381ea 0x29644b7827a846b 0xd6c1af8dda8497)))) (q (q (q (w 0x45c01e831e84fb 0xbee07683e885cf 0x103a13bc2770f99 0x130c38d42ff97a6) (w 0xc7e2ad80348613 0x10627b81170081 0xcc60fd81f90c9d 0x15a403c80910169)) (q (w 0x256c01e85f3035a 0x1c1fb898286b7 0x1e03c807707d2 0x6b401e8e3b0169) (w 0x1dc2aa895a80ef 0x18a203bc23f035a 0x6b403b80798aaa 0x6b403c4077847e))) (q (q (w 0x6440204079847e 0x3b400340418a6a 0xf41738145027e 0x1e408b804112b6) (w 0x1e11f81ad00ee 0x6b400385550be5 0x10c4424007847e 0x1c279835a8083)) (q (w 0x248c3ce4007847e 0x1c021ce790c52 0x17947214007847e 0x39e44998e3c80ef) (w 0x3b626e8a9880f3 0x12a09fc4cf0745 0x12e05a80b7048e 0x156205ac1651c6d))))) (q (q (q (q (w 0xe8c1fc848707a2 0x1c1938acb18e6 0xeec04740b79c5a 0xef40038835016e) (w 0x6b47168113016a 0x43c05b88f6811f 0xef405a808f0776 0x38b40898007035a)) (q (w 0x171a047c0ed09ba 0x6b42aa84f30a72 0x12941f440b5811e 0x6b405a88da816f) (w 0x111c02540b5811e 0x1c0d684ef09d2 0x6b404988ad0aaa 0x12e05a808f0636))) (q (q (w 0x1ec2047c0d90e8d 0x7a05acd1f037a 0x25400f40d98566 0x44e12d801e81db) (w 0x51650184c707d1 0x4340a284f70201 0x13cc0db410181ca 0x1c0d6810112b6)) (q (w 0x12c192810d0096 0x7c1dc810e8203 0x646167801e828b 0x26820dbc2d3003d) (w 0x404133423f901e 0x12c1d184f3000e 0x1e025804318fe 0x10e075839d0325)))) (q (q (q (w 0x279a025c2fd0701 0xcc2075ccf5037a 0x181c4744101840e 0x39120c9c2b5057a) (w 0x1142103c5471aee 0x106c3f78257075e 0x11542298e1707d6 0x289c3b38a6b0c2e)) (q (w 0xac0788075000e 0x1d2c04583bd117a 0xedc103874f02ca 0x72c3f88e430776) (w 0xc2a38e4d1c8a 0x3ca03ac2070e9e 0x1fc403a810902c6 0x390c7268e450396))) (q (q (w 0x6c19a40758a8e 0x41448088370866 0x3ce56f861c8117 0x22d43a486210dca) (w 0x2b1449d41098a9a 0x348441b86f50ef6 0x15444748651064e 0xee409a416380ea)) (q (w 0x5962c78528826b 0x2c7c00f41cb93ca 0x91e4a988c2840f 0x254a133ca8d128d) (w 0x15742a642b38b5a 0xb3e0ae8aac857b 0x1b844dc83050971 0x32fc44142d3922e))))))) (q (q (q (q (q (q (w 0x2ac40ad801285cf 0x1bf435b86a70692 0x1cac4338823110e 0xbf607b89531722) (w 0x1a9434986f50025 0x2b8c371883702b2 0x220c1a482e11a42 0xbf441788b910da)) (q (w 0x142c6cb401381ee 0x12ac4fd42fd9b0e 0xb9c44243058bba 0xc9648f88b68637) (w 0x9d669083c104e9 0x1c437a808b0399 0xe2c17081a7187e 0xcc6705831a834f))) (q (q (w 0x91e4dc82d3048d 0xd6e082846b0e61 0xd7e12c89c7186a 0x1be44fa87691189) (w 0x4145c882471186 0x9d461f425984b2 0x9d637e86e50d2a 0x160c32d892f18f5)) (q (w 0xef60828ec4875f 0x204a1e0c0470e8d 0xfde40b89e70aa2 0x222a20fc1051721) (w 0x10b645e8875129a 0x231443e894b1125 0x10ee0cb8c988873 0x4cc4368a970fc5)))) (q (q (q (w 0x92c09987e2887f 0x2862220c38b051e 0x9940d044478c46 0x1fdc26a82ce889b) (w 0xd2c4a14451820a 0x116e43687eb1186 0x135402e88e1172d 0x93c203843708ce)) (q (w 0x263c0d08ae11566 0x42444f873c80bb 0x93e1c58d7a8213 0x101e47a85e511dd) (w 0x301a21bc74510a5 0x122417a810b02d2 0xd761ae83c888bf 0x302233c6d90865))) (q (q (w 0xe2412540c18316 0x11e62e6871c88e7 0x21ec47d838b14b1 0x11fe36987ca88f7) (w 0x12160ca8e490372 0x1f4a243c38b0495 0xc245ed448b8da6 0x133c6fe8217055a)) (q (w 0x234c2ad8aad136e 0x41415680c68613 0x8a4184449981e2 0xc261a5815d0932) (w 0x50401e80d50251 0xd5c531403d828e 0x35646187cb196e 0x4a60ca84851c8d))))) (q (q (q (q (w 0xfe46f780af1599 0x8fa242cc7f1872 0x31a11fc3a31806 0x382c09144a1827e) (w 0x166c256c823110a 0x5740e744b3818e 0x12bc2e285408973 0x30541c18479199a)) (q (w 0x12e403e829b053e 0x12cc261c15d003e 0xee411f80c708d6 0x106c4dc8abc8993) (w 0x11ac4ab8e210d66 0x23b426a8ad28997 0x11ac1dc8a0f128e 0xc0c0ae8b1d018e))) (q (q (w 0x15bc76144c98992 0xa144ba8c2101ce 0xf9c6af44dd8772 0x26ec3e987d70da6) (w 0x222c47680c702ba 0xee400f8947090a 0x13243f484dd0ab2 0x1b4c6984485832a)) (q (w 0x91c4808e0b17d6 0x1da408286f50df2 0x1326063889110ce 0x21bc26fc9c70245) (w 0x1b3c0f882e109c3 0xa4c35f8707042a 0x130c235859b0bda 0x159a0f8c46b047e)))) (q (q (q (w 0x31c26481f114b6 0x7c624285cd047e 0xf2a026c04d1bdd 0xf8437c858314be) (w 0x4144488e0b05a6 0x31c23588dd018e 0x121443383b1009a 0x1321f0c1f10ab2)) (q (w 0x4141ff44c38ab2 0x21ec476894d05c2 0xffe235815d11a2 0x1354170834b0d91) (w 0x33c422a44c9938e 0x1396265807d09c7 0x11ac0ae81950992 0x31c46e83ff09d3))) (q (q (w 0x12140f883e10986 0x15a421a856283e3 0x3a41c8897306aa 0x221407d8bef04fe) (w 0x17b41d183cf099e 0x3ee2cd88911046 0x29f213fc4ad018d 0x1b4c3e289731a66)) (q (w 0x11ac4ce87e504fe 0x6542cd80fb018e 0xc0c07dc8910c46 0x23ea13fc1f11126) (w 0x2e4c6e943919ca2 0x11542b4807d0fb6 0xee400f8b1314d2 0xe8c26783f9032a)))))) (q (q (q (q (q (w 0x57426a84e487c3 0xc4c5f143ff88d6 0x1f6c3eb86d31456 0x5740ca8e5111a6) (w 0xf8406389bb07fe 0x3944477431382ba 0xc4c1ffc2e307c3 0x9fe0f8827f0722)) (q (w 0x1f143f286d30661 0x11ac2fa8105133a 0x188c2ac804d018e 0x2244433889301f6) (w 0x100a026c27f03e2 0x255c4a580fb80fa 0x21ec23d86ed0d26 0xf443ed431382ba))) (q (q (w 0x6c411a84870663 0x25c211ac3a307f2 0x110443e82e10696 0x31c235815d09d2) (w 0xd2c0e989628723 0x15641708c39042e 0xe8c11a84cf0362 0x1340ae83130722)) (q (w 0x17e4026c1f104fe 0x17a438a888a83a7 0x9a0f8c3b9003e 0x192a11ac7ef1036) (w 0x7c4433823500ae 0x1340ca889103a6 0x7c60fa8c3880af 0x2e9a13fcb711521)))) (q (q (q (w 0x1fc426a89590536 0x17a450783e711da 0x237413f83f10fde 0xee4063801f02ba) (w 0x13438a80570bf2 0x11541558dee8723 0xaae1d183f910e6 0x2f54177c2ef16a1)) (q (w 0x330c1348b111192 0xf9e155855b0b3a 0x21d446584d51379 0xe24228440391da) (w 0x1bd42d4818106e6 0x1ac44808ab30dd2 0x11460ae894b020a 0x16a43a482bf01a1))) (q (q (w 0x2b442a68389174e 0x21c44e387a30fc6 0xfac201845110de 0x57411a88dd04fe) (w 0xaac063825b00ae 0xe440ca83bf07ce 0x2e7c03d4057809a 0x156c004842f12aa)) (q (w 0xfc42c589208723 0x2f5417a84a707d2 0x2b9c49383a30722 0xe462ad8ae907ae) (w 0x15321f3c04d0606 0xf9a228c8851c16 0x13402b839107fe 0x114406f8a3e87cf))))) (q (q (q (q (w 0x31c02d855b1c16 0x8dc34340df9122 0xe541e589071b76 0x18b437e86e5122e) (w 0x1d243a08d7b02ae 0x382c22880cb116a 0x208c44380c7110a 0x28ac1bb42379122)) (q (w 0xdb43e243ff84ca 0x9fc1f583ff0da6 0xec408280df046e 0x134448889310ce) (w 0x37e1f380c700ae 0x8de47d830910f9 0x11f446485df0ead 0xfc41f48481094e))) (q (q (w 0x2f545738cc30562 0xac62ad8b1104d2 0xc446980cb10f9 0x1ac44ee8b288197) (w 0x113c03e841b12ae 0x60c4a5430988aa 0xdb60ae887b0307 0x21bc2a681eb0e7d)) (q (w 0x8a223dc15d138e 0xdb423d834b020a 0xfac20180cb0716 0x1f6a065c15d0612) (w 0x2a41ff83098da6 0x21f4480834b020a 0x9e21b6c8fb0872 0x21d409987e316be)))) (q (q (q (w 0x7ac51c42798716 0x252c08286b10452 0x5741b6838b04f2 0xf9c06380570196) (w 0x1340e982b101be 0x1361f38195077e 0x8fc2ac82671179 0x42c258405787f2)) (q (w 0x11543e583e9015e 0x20c41a0835714d2 0x296c5b1856f1aee 0x25d461080e71c2a) (w 0x2be61a85cd1186 0x2bc065c4dd0fd1 0x31c1dc83a1050a 0xe8202bc04d00ae))) (q (q (w 0x15c38a80df8772 0xf4406a4057809a 0xe8c1fc83cf116e 0x30fc48c865481ab) (w 0x18142ff82b50b06 0x245c32a41d38c46 0x19bc2bb87910b06 0x7ae31185bf0b56)) (q (w 0x245c61f8ac30ca9 0x19bc3ca87910dfa 0x188c1c581d30b7e 0x3540638c3503a7) (w 0x99e441838b1186 0x9943d58d791ab9 0x15543e581e30fae 0x99c0e984cf09b6)))))))) (q (q (q (q (q (q (w 0xe2c46180d5018e 0xee41d0801f1106 0xe4406f40d5918a 0x15e026805701aa) (w 0x30d426d847f08b5 0x220c11f8259018e 0x13402b886d1186 0x133c10b83ae81ab)) (q (w 0x37e1d18c391916 0x36ec17984090199 0xd2c41788b7186a 0x2a43e540cd9186) (w 0xf2c1c380cd0da6 0x261c37a877b04f6 0x116c48386e3106e 0x3542ac80df018e))) (q (q (w 0xb84461834b0bda 0x134441805710da 0x298c09f8da08153 0x2a4462838b0786) (w 0x15c436834b1106 0x116a054c04d1186 0xefc15580c7046a 0x13402b8883032a)) (q (w 0xaa430140cd8152 0x164c4d08455088a 0x22f42c189471902 0xfe426788730cb6) (w 0xfac23a40d58746 0x73402d827f0e42 0x93c0aa801b116e 0x36840b88af31a76)))) (q (q (q (w 0x1c8c48b80d5018e 0x1bd437c8901106e 0x334462838b13ea 0x15c436834b0152) (w 0x13441788831186 0x6b43f485da809b 0x1f1202bc04d032a 0x278a054c0410da6)) (q (w 0x160c093877b132a 0x342e882d50c06 0x133c0a0834106b2 0x7ac227400d8216) (w 0x5043818420819b 0x314a06ac0e50216 0xfac3bd844f132a 0x3541a089450cb2))) (q (q (w 0x385410980e5001a 0x289c2358d77035a 0x188c3148251000e 0xee45078e8100d6) (w 0xfc40668a5a801b 0x11b428684cf0716 0x1b4c2aa8d050fb6 0x15c054815d001a)) (q (w 0x1c0d681c10372 0x1840ca83110252 0x1b4c236400d809a 0x6b40e08391141e) (w 0x341dc8061000e 0x106c488400d809a 0xc941c5844680c3 0x6540208e8100d6))))) (q (q (q (q (w 0x2a60e08007144e 0x1f5c6828c970f89 0x289c0dc80570152 0x6541888129000e) (w 0x15e026800d021e 0x31444e8883f0449 0x35dc2ad82b11c2a 0x2a412d8a0e8153)) (q (w 0x1f5c23640a9800e 0x70405440cd80b6 0xc4402b80cd001a 0x1340ca81ad000e) (w 0x13612d8946801b 0x15e26783a31c15 0x2a60068bbb1119 0x3222066cbbb11e5))) (q (q (w 0xe8c17f8569121e 0x31c70484ca81ab 0x42c06a8c7e8217 0x61404183570faa) (w 0x1ecc1dc801f0ece 0x268206ac15d032a 0x277423285190836 0x48435883f9099a)) (q (w 0x1f404689570216 0x3824091410b82ba 0x251c0858c7f018e 0x20f447a80d50772) (w 0x31a06ace51119a 0x42e26784d50746 0x2eec06a41218aa2 0x336054800d019a)))) (q (q (q (w 0x33406acbbb117d 0x1b4c3ea40cd801a 0x299c04183570572 0x1ecc1dc801f030a) (w 0x49e479815d032a 0x35dc3b38e150e8d 0x2eec00b81270772 0x35400680cd0152)) (q (w 0xb0c35c4017801a 0x166c3d9803f0d7e 0xe1c1c2809500fa 0x92c00f841307e6) (w 0x118c18688f313e2 0x21dc446883d11b2 0x2212054c017001a 0x15c44883b10aa2))) (q (q (w 0x255c0ed890c819b 0x1a1405287710d6e 0x3ec01f40d585c2 0xe1406a834712e2) (w 0x5741638071070e 0xd7c20f40d585c2 0x25463f887b018e 0xc4c33580d50f6e)) (q (w 0x1794470884510f6 0x2a406685e7003e 0x137c06340fb802e 0x1ad440f81b10746) (w 0x12842a841278696 0x1e8c3d687d1027f 0x414707886e8283 0x243463f80c70992)))))) (q (q (q (q (w 0x1bec03e8901130e 0xb1c1e5803f0dea 0x5740ca81270282 0x11ac2714127819a) (w 0xd2c63f80c7138e 0x1544437414182ba 0x31fc06384c9083e 0x3ec09380950282)) (q (w 0x179400f80cd02ba 0x5c0ca80a90bce 0x1f441a5813e81f7 0x230c45f88b710da) (w 0x3ee00b800d01f6 0x211447085e501a9 0x2b8a093c87b1122 0x84442f813f902a))) (q (q (w 0xb8433581270f6e 0x224443d831302ba 0x8426c843a824f 0x16ec0ad8157097a) (w 0x11ac57981051a76 0x20dc39183cf018e 0xf2c4ae86f51202 0x2732010c823058e)) (q (w 0x106c1f580c708d6 0x254488845518fe 0x179c00f80210f4a 0x49c00688670762) (w 0x8600b80fb0152 0x3154028c0510ded 0x4cc16387e30712 0x574093834b19ea)))) (q (q (q (w 0x4fa0a0c5e50bce 0xe8c0d884f305c2 0xe240288a4e827f 0x4cc3d187e3058e) (w 0x4fc0638eb702ba 0x5742f385e50282 0x328c108887c80a3 0x11ac27183670882)) (q (w 0x31fc22a80c707d6 0x1442f3801f012a 0x2a4093802102ba 0x3482010c0fb002e) (w 0x1bd41e788371b42 0x22fc16383cb0f42 0x26ac3e5405190da 0xf0c2b081e5118a))) (q (w 0x31c6d083eb08b6 0x1eac04a8c7f08aa 0xd2c2f3801f00a2 0x220c46188bf10da) (w 0x3400b80fb0042 0x2f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(1,1794187),(3,1761313),(5,139104932995288),(6,1117025213370286111),(7,129203287367713),(8,41210611658976957585359223545498353696),(9,4422025862301046253849942012715033),(10,20106541055301025430307879753542238233),(11,9150566947541003534367),(12,5030631847934728502655163365056538),(15,1425454),(17,130868802688602808906743815),(18,16711950537),(19,132505648308406),(20,123155503128600),(21,1728663),(23,859166961513258265664530341919),(24,9298276029016866521177),(25,16108044447),(26,1044959370579132584),(27,123157584338977),(28,4612122917622981713951),(30,35893496844314223907341769931154948241),(31,2066251526631850197006),(32,1008908581716049953),(33,56523960509000859153277068),(34,1080944732324888602),(35,131956093378672),(36,2776769485512112659190157602347036366623424530),(37,465521978768795551508016021619),(38,16174424171),(39,986406528108871734),(41,15052993577442018517068),(43,1117015865373171770),(44,1414163272303001611),(45,129207717544050),(46,2765436700460107111044677697419507902477189142),(47,139098422403105),(48,11745239115),(49,118211728687243),(50,128655343173679),(51,61356343022191452939870230),(52,8670987616130876752011),(53,1135030262003892257),(54,14228750535),(55,9187577551825502134482),(56,34758831188952051725107226),(57,12618117929805699014681),(58,128649974784033),(59,1053965468711133217),(60,1013430323286081569),(61,1058456975187476648),(69,124824800856404757194203143),(71,72543850833281343355224119),(76,138554572242991),(82,503638508511097502809284319162434658304034),(83,27381284963),(86,3578934090167539179542),(87,23112760260770772580187820588590202158768154402848),(88,136904969724018),(89,1013397887693037598),(90,8633787874409683173409),(91,14161641672),(92,8301755495431609131150),(93,1121520014421336178),(95,1787947744971800582),(96,53171574250564819767166576543135776774),(97,237501021880352),(98,1135044010866049139),(99,14362820694),(100,34758794281953104350126102),(101,626472622171607639255766458483),(102,74961665795221624543723552),(103,131952066846832),(104,8782565638935489725668479102959648),(106,139193051902187121782106036227463742666614704869466129),(107,37783175023969513712795677),(108,792727004046802990),(110,581900428362091132477839433750),(111,68312241453177024268402743),(112,15772377103),(113,11677343759),(115,76473708761182569728442483),(116,4464634536726706454560),(117,9150404802563201769505),(118,9731956782),(119,11437526309087280939033),(121,93700753977060328970051606),(126,1139547609419415733),(128,9298275986130812846194),(132,480498808978236239046352425101245687259158),(133,102262702350425),(135,12214255649),(136,124804704387210),(137,16174424110),(138,129207314342035),(140,136905372819681),(141,41210936202299090307238811345348714522),(142,1761295),(143,9298127374490807648380),(144,6862733793103782019104),(145,284758249148935477150022385696),(146,27506087995559712257204246),(148,119852807495711),(149,14942074387581001416719),(150,8670915572832033456242),(151,71946777736454541834925183694960672800),(152,986406529585971350),(153,123707273224246),(154,972873737383903255),(155,1039942174378630452439557799966),(156,711654510615076892),(157,9335133469124001595504),(158,1823976541990764550),(161,1824012830304206920),(162,3624255521),(169,1058464120603566194),(176,14942272559708702466054),(177,38882373333029080283479604536747155478),(178,139104932929755),(181,9335174030107346280562),(182,76171514199737919440044079),(184,36573216047057574356574222),(185,1080987616164151408),(186,8855153307995283177584),(188,136905372328081),(189,1837523629186318408),(190,1080987620258201714),(191,1085496716369961130),(192,792356586808438597562869219360),(193,20771357877298284743248207350837010458),(195,1080950779504500769),(196,707150363380269192),(197,1751918947952836614),(198,131953946181686),(199,9187523502580377649304),(200,54408192741708868270538785),(201,1053969863267459119),(203,1769933346462318598),(207,710607809274232724892978225178),(208,3357676734178849406998),(209,36573585103536239560409119),(210,1049459124130234482),(211,4560672553392917500983468556426638774195453983),(215,29319698000326754249687065),(216,14564114486),(218,963203790936997240536834424849),(219,132503030603822),(221,71032730614394536665890950),(223,71032471968122000046817311),(225,14942272545964605792262),(226,1139496477296320545),(227,39881261899389527615064919489227513878),(229,1139547609621004402),(230,15089702383366206349318),(231,3357676734178849406990),(233,72842392862798617900441632),(235,8855274924974552252467),(244,16711606407),(247,262473513392659557448776220687),(248,1017931723084742790),(249,203417369329699),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(255,14351832620417824284678),(256,14905419600110310195234),(257,16926990841650492131721241),(258,95117554827398),(259,136902486597678),(262,1121528812863365295),(264,139103321661585),(265,8264852994036614610977),(266,23757406307),(269,1324083581899038726),(271,132506722082992),(272,517249968935709562550014946640786325102626),(275,124259243778183),(276,37782289436121743336136726),(277,819750800968704134),(279,13903901385238838151036934),(281,5030631857910949342413637351768096),(282,1139543211507105949),(283,2810231494173460183291083224948481002993614879),(286,8855225365589321105520),(287,139104396075223),(290,139104395567159),(291,1042420474522404676952757035030),(292,1292611164287197206),(293,36574249064727902658232346),(294,614090803631881119930512515220),(299,138555177181418),(301,16174669969),(302,34760233285634434651275295),(304,9335174015265684258930),(308,129207784300683),(309,2150160747557742128686809022087174),(310,837765199746654346),(311,123706937647249),(312,1053944578930204810),(314,71947000857817277339193358803594903574),(315,118207701319704),(317,1441218405239021600),(318,9187460435143231373402),(319,15705260230),(320,120410751754385),(323,1121525511173849134),(324,93702597957880921314410536),(325,981902926334279795),(326,16712081581),(327,37783396492986989851140125),(328,76473265746556739791331473),(330,6369444173129812637842476311650351),(337,623994322211908979632065740830),(338,18136064221712409725976591),(342,129207045898354),(345,284753715345052498620337020950),(349,148570638104223023929372131342),(350,4612122915973714346016),(356,139103321710745),(358,11843075425293813653526),(359,29319808829425377574379542),(360,103367400765086945107173401),(361,127243907144467899847467030),(369,1499243),(370,14698578062),(371,4422025842050874692518251537367062),(372,136355549888632),(374,102816485367922),(375,1139534962686582898),(376,1013397887357427847),(377,12987052816778589241376),(378,100617327632498),(379,102816350888050),(380,837769598330101906),(381,918844285683703957),(382,616566985609856383613188612248),(385,128655344197690),(386,1121528809977421938),(387,129203019341938),(388,1135030811692597272),(390,74962256072979097403523103),(391,4612203964823819771929),(392,86871082541087),(394,1058470171944370350),(395,37783396492984790827851801),(396,623996740063539188497021026335),(397,4543799549294396360345849983926294),(398,1139547611097047154),(399,8671014649824275660914),(400,76170960720816577041539104),(401,139104395944109),(402,8265123232001669980187),(404,16175014064),(405,940939013525403961419945697309),(406,96217871908897),(408,76170997582835611423703064),(412,508960087965302801),(413,120410953146515),(414,9298276035061899214962),(418,123617129618052973334986786),(422,1139497577613254689),(424,247724369865023502),(429,34759975013187610776698911),(430,96723215973965198516518944),(436,113647624244424871515144248),(443,2213861508018545573910),(444,13557424263),(445,15100805262),(446,1139547610694467698),(454,8855491097759551512599),(455,106394327572149129712156704),(457,792357796619918102712984354848),(461,1116978479159509025),(465,1769687),(466,846816880043695580120248672326),(468,1414234190802993178),(469,1544801199621603384),(470,247725469376651278),(472,1116994974383554617),(474,9298280521615337717847),(478,93695994163116321102151711),(480,1080984316354281584),(481,37783174879837282938126358),(482,8357293687853022903863286398681144),(486,15772426459),(487,15772426455),(489,1121520566324584562),(490,11806163930994289352719),(491,15168102535),(492,136904298463389),(493,12618009843415447429145),(496,623992508712264876925814833183),(498,131951999451169),(500,14228750536),(502,179225227747334),(503,139102919049249),(507,614090801750051959004069101598),(509,86871888511009),(511,623987673119892043589476409366),(512,132506252083360),(515,138554573144188),(519,129207045775474),(520,1053937979980242959),(523,436943330768375441550184362326044099100704),(524,1932097572361723929),(526,1486246157188956235),(527,284753715345052498620269723679),(530,11806997166751857737760),(534,5801348568476083476723689440600095),(537,10551929453568162258958),(539,37783396461465091329982496),(543,856722517306436607618574630943),(549,4612194978515621650464),(550,539798077934831903758237294614),(552,106394622720071904069632032),(558,1860049874130239575),(559,8080498149338524049522),(561,8855419042361449373723),(563,26296202859673312393682958),(564,5111707018196975146580953457221654),(568,37781108803955435071840278),(569,36574249060222102464077850),(570,846853145309220564801958363154),(572,139104396075165),(576,117112149532786),(577,120410953375858),(580,120410684416114),(581,1053966018399780888),(583,8080637785666051260531),(584,792357796619945124310748626976),(585,1085496717980836020),(587,9335174025161289031864),(588,8670807446850034196503),(589,1139547608681250930),(591,26297162157928485549760526),(595,124259109585010),(596,65289853522526062886723734),(601,5030619481231820336483661095845920),(604,3357676749022323531790),(607,9187577556224219463794),(608,117661905805458),(611,1761485),(624,337597330710339233516394699854390640263200),(627,1116992773615460380),(629,136903762043084),(632,16711950551),(637,136904298930380),(638,4584356940863936239962730404036722),(643,136902688039065),(646,9150598488137263218840),(650,139103321718937),(660,16980336840),(666,15101132957),(676,12618482721376321060879),(680,4464621025927824343072),(681,1139547610023657586),(684,15705333875),(685,15772442738),(687,1666451723256750181),(689,277331515939561726010775109666),(690,118210990227606),(691,16980385992),(692,119311441690777),(693,123709622419609),(694,9298276035064046960754),(697,76170591763467142023053466),(701,124255954870343),(702,75262495293066586417733690),(704,1135044011470028915),(706,963870386419859479),(707,113652309244507547402698829),(710,1058454775425720434),(713,128657491943628),(714,136905372663977),(715,132506319397033),(716,1117024664621220008),(721,129206173704365),(722,1053921485226065969),(723,7505115550092362133623752429551632),(726,12654984380961251581974),(727,1117024664151597271),(728,1121528810447405224),(733,12617969311018801094687),(736,579393721486876025016562384936),(738,15772262542),(747,1058458625931321514),(748,247724370334834713),(749,1139543211909562401),(752,138554640253160),(753,1135039063399170220),(757,215511796105262),(759,15771885707),(760,1058466321438982258),(761,123155906789409),(762,36574286205931623916429337),(765,1135039063265132763),(766,70125962498741015371522135),(768,14429839505),(772,1080988169812516979),(776,13651113095329869389874),(780,284755831075917288663650066470),(781,134155586650226),(782,134154512908402),(783,124258908258418),(788,123155906756641),(789,132506722181320),(792,131956428505135),(793,309521584070549423609386328119),(794,139104933027954),(795,136905641074802),(796,136905640812658),(804,11806461172968749006865),(806,8855446079355061403737),(811,312071160099040055815785258366232608255925964108963857),(814,235851351736394),(815,4746623645332425819207001845456928),(816,1139543212648243404),(828,8338914727845095194738),(831,11843201539279130345503),(834,14315123789751604543522),(838,15089887040847405711394),(839,14429675667),(840,1139547609621012695),(841,3514655),(842,3547451),(843,4612172457220426514492),(844,2271877479334687806636249575604240),(845,3318025),(853,8265123215508995792923),(858,1117015865104793657),(859,3547423),(861,14794739135668052885538),(862,1139547607271710834),(864,3187043),(866,8707921672960638042284),(869,2176931990524217401358),(871,34760233285631685872205855),(872,1085496716437094571),(873,15100780697),(875,136904298438801),(878,2892087),(880,3449143),(882,3547447),(883,3383611),(884,3416379),(887,10670751777),(888,270241818246037521),(894,3547457),(895,3219811),(898,1135039612953886923),(902,72846488039973085749116960),(907,15772377303),(909,129205905178738),(911,1425521),(913,3383639),(916,3514711),(918,14698479773),(919,1121528810648805490),(922,1654985),(923,3514715),(931,1080944184179867760),(934,1116972981198831736),(935,1053922586415644778),(936,14698602701),(940,8892393559568301883424),(945,131957100085276),(947,16108044462),(948,96723400707168341942788128),(949,3416435),(950,3449203),(955,130881421211915407692619808),(956,98968060395688),(960,1441184320109936669),(963,123709756743895),(964,136903761952921),(966,3416445),(967,136903694557337),(969,1058464122147291250),(971,3383667),(974,86871620321313),(976,131957100593242),(979,1121528814138409074),(980,871584749913169861407821979680),(986,8855256894083166822423),(989,129207314882764),(1000,4464621025927757226016),(1003,132506251894929),(1012,139104395993248),(1015,16980181149),(1018,15100805209),(1031,14564286664),(1037,1139543211507392713),(1038,3579078221851175378975),(1040,819735405792378934),(1042,837749804301860922),(1044,1950089428668399638),(1045,7708172341677995268204855988477983),(1050,1008886590141939808),(1051,3383607),(1053,225331384312115152915699851293),(1057,16711958729),(1063,15772377230),(1065,1585333595798167584),(1066,1058470170803470504),(1067,100067437764751),(1068,1163339),(1069,1062978719844040904),(1070,136905573720233),(1071,136351656902713),(1072,6862873374452841963543),(1073,98967590625448),(1077,1121528814138482841),(1084,1044959370579157166),(1092,8080646800016024371314),(1095,104581233684353502224728095),(1107,1139547610090717298),(1108,8855148803294063091727),(1109,15101288648),(1112,136903761928358),(1113,2213820975621899239441),(1114,4464634536726639345696),(1120,1139547609016713330),(1124,8043744285425212391538),(1127,284753715308100461477128036381),(1131,616562451916671906465533198450),(1134,16980459745),(1135,1121528812863291506),(1139,1139539913509339336),(1141,1013396788046209054),(1144,98967590600871),(1150,9335173996571838972018),(1152,3383583),(1154,11585118278274758623263),(1155,11437373169657520209951),(1156,819742001720664094),(1158,10551947470165694996502),(1160,13557424273),(1163,3449209),(1165,76170628652427497673293969),(1166,7505105637502890508614596360028190),(1168,129208187142258),(1170,1135044011469897843),(1171,129207180558450),(1172,1121520012877856801),(1174,29319698112917294823981078),(1176,1080950782457413665),(1178,1589803657770450970),(1180,1139497027656360073),(1182,8043600154838469697559),(1183,1117024664151580787),(1185,3209999211993493659677),(1187,1425515),(1188,15772434571),(1189,86441553801713007995387935),(1191,1080949679992578107),(1192,1080966175620202557),(1193,12618090910408166268950),(1195,10551947470165694996494),(1197,123155906691105),(1198,131957100331066),(1199,842271545871089778),(1200,282280554095039643588122443794),(1201,1396182408629731366),(1202,1441220604195176496),(1205,837771247731761298),(1206,139104596893867),(1208,26296202859679909463449626),(1211,95668115750942),(1212,986406529451376754),(1213,2213825479221526577166),(1215,37783396492990288788684832),(1216,14698496157),(1218,136355146301553),(1219,3514721),(1222,16926990828139693249576974),(1223,3579028655864109285398),(1224,1654799),(1225,129206173646962),(1226,3383643),(1227,3579078226249758883872),(1228,2842939),(1229,2580767),(1230,4612208486017445126173),(1233,16711868620),(1234,16712081623),(1236,436897546393485344),(1239,203963433877536),(1240,2629943),(1241,1445686270402805782),(1243,16926990787607296603275286),(1244,3449175),(1249,1017931725836279922),(1251,9150593984536427307062),(1252,9298280537014675341427),(1253,1080987066475348001),(1255,124259512524914),(1257,65590940765833457763082254),(1258,18136064257745605194104854),(1261,74959267578856266007511130),(1262,3416411),(1265,1558308699096408090),(1266,1139547610493419634),(1267,1116992773749678110),(1270,26599578080260235488051214),(1271,131957100101662),(1272,1117024661197946937),(1273,138548934582331),(1274,11806479223651947700256),(1276,1135035759427665981),(1277,1121528812863660146),(1280,1058470171004756141),(1282,16174620839),(1286,128657893621807),(1287,128657894260832),(1290,1163399),(1293,3039553),(1296,4612208495361817772064),(1297,563013729122713632),(1298,3039543),(1299,14362001441),(1300,128657893761120),(1301,138550948626493),(1302,563009331009028128),(1305,9298275992726473170974),(1307,26599578080260235488075790),(1308,1117021357562339383),(1310,13651153631026661179442),(1311,68311614263863674535338006),(1312,32040223946949318993838090),(1313,136349642858551),(1315,3357699279667662995478),(1317,129207314727054),(1320,1139543212648317098),(1321,1666466560019808306),(1323,131953609588783),(1325,16175169737),(1330,129207314825370),(1332,15772262598),(1333,1646734),(1337,123709554942105),(1338,1121525514261569650),(1339,284753715308100463677694885914),(1341,132506251927705),(1344,12618550336945597931607),(1346,29319698112917294823981070),(1351,113643639274792352479641625),(1353,981903480452620403),(1357,12987016787981636993041),(1360,15772377286),(1361,136905573990569),(1363,6715263390866586460175),(1369,3357640720225304567830),(1370,134156190892146),(1375,16712081584),(1379,986399381619105906),(1380,10551803340134145040406),(1381,14430126230),(1386,4280162592939940921418),(1388,1139539913509396685),(1389,139103993348301),(1390,13288857745),(1392,3579078226246335963158),(1393,16926990841650492131721238),(1394,131957100298294),(1395,132506923581645),(1398,8264938578374802260001),(1399,9298280541963685626060),(1400,9187537018878160076914),(1401,10551929453568162258970),(1405,128655074705455),(1409,14315123789751940145186),(1413,1116979579207491614),(1414,136904365760681),(1415,1121520564311597170),(1416,15168036999),(1417,4612095878432226017311),(1418,136905574195416),(1421,1414199006430904362),(1422,15705260247),(1426,616561847416868611005405929655),(1427,129206375014545),(1430,819754099772031030),(1431,1121530461929537689),(1441,4612208468973471481882),(1442,16712081644),(1443,136905372819661),(1444,15089999657227509891106),(1446,9298239943588489093232),(1448,1139534962686836850),(1450,7047012391),(1451,14429634643),(1452,94906506713487256041439262),(1453,1139547610493157490),(1454,3911155618682440335366),(1456,8338874179505261527154),(1457,8892393559566422835232),(1458,1139534963089514610),(1459,1121528806755500064),(1460,127558516859049),(1461,1531950),(1462,36574249204354882658869273),(1463,1622031),(1465,12618482751613226860566),(1468,1135039063265132746),(1469,8338910223695174844530),(1471,1080950781652107297),(1473,1666466567536140370),(1476,136905372278929),(1479,581647),(1480,284753715345052498618726211606),(1483,32040223946946570214768650),(1486,1558295504352436253),(1489,11843895192582221398072),(1490,981904030141407378),(1491,436897546326376477),(1492,37783396492985339040170016),(1499,190229135450194),(1501,1499249),(1506,132506319511753),(1508,1085496717980688557),(1509,136904366022857),(1520,129207784546474),(1521,1499182),(1522,1085496717980950733),(1527,4612208489316382900256),(1528,176478126538784),(1529,4464548962834349228064),(1531,96723215838844011999059999),(1533,1819479540909793286),(1535,15168250022),(1538,129208186880114),(1540,11806479223655571611689),(1541,921139219441970303187357958226),(1542,5050894460773731803735194545209366),(1544,138554640253129),(1548,139104932995307),(1549,2029358041783033077782),(1551,136903627710614),(1552,139104396075184),(1555,981868287690743863),(1556,98416425255046),(1558,4612095891077415190557),(1562,9150593986729276547159),(1563,104581233684353502224728123),(1564,15168364710),(1566,1441220604195176480),(1567,1441220604195110944),(1568,1121528813534773422),(1569,1139547610493149365),(1571,15167774855),(1573,270246216292581401),(1574,1117015867454496920),(1576,1017922379652120710),(1580,4612122915973714280480),(1581,117269494126185788209430562),(1582,1139547609419391129),(1583,9150598470542459920441),(1584,65288783368158364753354897),(1585,1121528806755491872),(1587,14564270246),(1590,8043618185727237677083),(1592,614471),(1593,1017931725500956806),(1594,15772344525),(1595,226507784880188),(1596,111829918476942290041921591),(1599,1761422),(1600,15571017894),(1604,139103993176234),(1608,9150296712869919252510),(1610,136905372745894),(1613,1302663),(1616,916113412467674390415538610231),(1619,26296202859679909463449614),(1620,837768498281513018),(1621,810742502202261534),(1622,100615582785671),(1625,1139539913509134509),(1626,1139539913509036205),(1629,37783396492990288788652064),(1632,1589803657770450986),(1634,136905372827824),(1635,9335174030106943537182),(1636,128653464035358),(1638,1139544862318485692),(1642,136904365695145),(1643,1117015867252736089),(1644,131951998918686),(1646,8634085150470546735193),(1649,129203220398110),(1650,1121528813534494894),(1657,1117024659654721674),(1658,1116992772810154000),(1661,1135039057962598461),(1662,1072108970797892674968132771862),(1663,9298240006267967209642),(1664,1116991675178483832),(1668,16108044471),(1670,124806650757288),(1673,9150548930945954291766),(1674,1585329197751205905),(1676,103367622207080622914215958),(1677,1544798451580813362),(1678,8670987640871700512906),(1679,86869069873182),(1680,11437499272096421175318),(1681,131953878057007),(1686,1008905284121591904),(1689,7896044219949998620695),(1692,8892389092256384262289),(1693,11437373169657520111647),(1694,8855419025868774957083),(1698,777516413555760094553181634604),(1699,131956428595296),(1700,131957100642400),(1707,16174882992),(1718,136904768684089),(1720,837769598262911122),(1723,1187975),(1725,4464548962834349219872),(1728,15772377223),(1732,76171514199724720937762846),(1733,1121530462734844057),(1734,18136064226218758132416527),(1739,136905372663992),(1742,1855551774074495036),(1743,1085496717511073962),(1744,8043744286519219970071),(1745,29319661111355401872654367),(1747,29319661111355401805488143),(1751,16174620817),(1757,13872496536165609562167),(1761,1080962878159519856),(1762,111829881506892948957519927),(1767,132506923385005),(1770,10551974491763392094230),(1773,981883686357368922),(1777,76473450479738993033724076),(1778,9298140900131283918875),(1781,1022435325195247754),(1785,8855401009271242760281),(1786,7896044216647773003834),(1787,9150548933144977547322),(1788,9298140883638609731611),(1789,8634040080387332194393),(1796,9150666047630171045977),(1798,981871590654828571),(1800,9298240006262598221958),(1802,15771771019),(1805,128653061382168),(1809,37783396492990288788676640),(1811,132506990493897),(1814,123155504037921),(1818,131957100052504),(1820,1080992563630383159),(1825,1053965468711075873),(1827,1008926173902356513),(1832,6752071330962855952415),(1835,8892312527214696603738),(1838,1302574),(1839,71335294236807155785498762),(1843,132504641462417),(1849,16108044335),(1851,11807033199947459985440),(1852,86871888822305),(1856,1117015863494377505),(1863,1855551769913196576),(1867,10551803340134145040398),(1869,120410952876179),(1881,284752505349182113926925770781),(1885,9335137963375833579550),(1888,284753715308032908034016804895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563851 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c006819507c9 0x2eec46640219776 0x2545b940518382 0x1b8c00f841b0e52) (w 0xbc69085e70a32 0x14408786b5020a 0x256c19288cd08d6 0x6540208e811c8e)) (q (w 0x1c0e08a27001a 0x234047402f802e 0x24c43ea80b905e2 0x1c7a028c1ad16fe) (w 0x1e943e280b9012a 0x348451285a6811b 0x6b43ce80eb0a2a 0x43c1708007144e))) (q (q (w 0x11541f88534811f 0x179c00f808f012a 0x4140288139011a 0x340ca8021021e) (w 0x6cc0de8a27035a 0xbc00b80070372 0x862d783a2802f 0x156c1eb89490e8d)) (q (w 0x2eec2318d09008a 0x2232017c017001a 0x16c017800d019a 0xab4704408d802e) (w 0x2d8424c802b059e 0x3402288cd10ee 0x5c2ad805b005e 0xab2047c08d02ba)))) (q (q (q (w 0x1a3402940a9821a 0x78449c814680a7 0xe2411b84e701ca 0x33642f83410716) (w 0x3940f0803d0c3d 0x1741b884e705b6 0x1ea45938927019a 0xd0442f80a9018e)) (q (w 0x5742cd800d032a 0x1ac4374805b11a2 0x1d3448689010e7a 0x179c00f8b1104d2) (w 0x234017887b0932 0xf600b855b011e 0x129c3db8b2707d1 0x85c16d82c717fe))) (q (q (w 0xf44db8ae30796 0x24042f386f5003e 0x156c43d8499121a 0x2340ae8017005e) (w 0x25467a403d811e 0x2434496824908c2 0x316c1ae405d82ba 0x1d2403f86fd0316)) (q (w 0x1e8c2308a9b150a 0x24d203fc81f10e2 0x17dc16082f312c2 0x2e9c63087e281cb) (w 0x40c03f80cd01ca 0x271c0d8805d01e2 0x208405480bd018e 0x1ad41a9835510e2))))) (q (q (q (q (w 0x16c1a0834b10be 0x23c046815d005e 0x156c1348b11007a 0x271c2a8405d802e) (w 0x245c1b4407f90de 0x85c35982db180a 0x12644db894b12e2 0x31c0ae855b00fe)) (q (w 0x2a402e871e8153 0x234047803d0042 0x5c006805b0ab6 0x344ae403d805e) (w 0x274119405d807a 0x133c167845501e2 0x7c46683a307f2 0x46c063408d861a))) (q (q (w 0x5c00688cd011a 0x23602e815d005e 0x28a2047c34b15c9 0xe8c267808f0aa2) (w 0x1fc3e88a288153 0x261405480c7011e 0xf4017800d011a 0x23604e823c80ff)) (q (w 0x644a7838b02e5 0x7c0468c7f018e 0x5c0068045061a 0x1fc02e815d005e) (w 0x179430085a48033 0x1f42f3803f003e 0xfe0ae8c7f011e 0x8a43b1853b11dd)))) (q (q (q (w 0x2b9408289430bca 0x261401f80c7011e 0xf402e807f0032 0x31a00cc02f001a) (w 0x156c45b80210fa2 0x1e8446188bf00b6 0x34017801910da 0xbec1264019802e)) (q (w 0x249c2ad8c0517fe 0xf603b88cc8043 0x156c65a82ef1191 0xb0416e81ee807f) (w 0x30244b2890506e6 0x67401f806b0716 0x20dc34986e90dea 0x87469d86e30dbe))) (q (q (w 0x9a40108213042e 0x179c00f8b271622 0x233419288c70d6a 0x1047408e4712b6) (w 0x166c02d855b0c52 0x6541fd81ad001a 0x43c08281c1002e 0x640038a27005e)) (q (w 0x7040ca803c8043 0x2e404a817c805f 0xfec0d68b7f0faa 0x2e201ec1b9032a) (w 0x5f405a87d3012a 0x84017803d0bca 0xfec0d6800d0372 0x3600b81950032)))))) (q (q (q (q (q (w 0x17341dc8dcf1cbd 0xc6200bc0030856 0x454396833f05b6 0x113c3a683f10aea) (w 0xc5400b842b195a 0x28200cc0030772 0x524427848f000a 0x10ac0ca87b71166)) (q (w 0x28da010c01f0006 0x335c3ec807d07d6 0x8400c884f089e 0x31c468842b0772) (w 0x5c47d838b0e2e 0x1cb43fb40199122 0x1f41f88e970043 0x1bd4480884f089e))) (q (q (w 0x23ec00c8341187a 0x662158891002e 0xbe3968a2b12fd 0x67c0cc83b901c5) (w 0x1cb43fc814b174e 0xbc449884911ca 0x1c5c00b80c709aa 0xaea017c42b0e6a)) (q (w 0x1fb40a58b43053e 0x1cb431188850716 0xbc46983b9003e 0x10ac00c8735002e) (w 0x36041e04019801a 0xee400f85e70006 0x8200cc00d0032 0xb840638105015a)))) (q (q (q (w 0x224443d88d10e2e 0x3421587350032 0xbe3968a2a8043 0x13544bf8d7b10f9) (w 0x1c5c29480c7005e 0x3421587350032 0x4141e140218042 0x14a4063802f91a6)) (q (w 0x221443786b50e2e 0x3421587350042 0x11940df40198032 0xf608282d28043) (w 0x299201fc5e70619 0x2c440fb8489060e 0x642ad8993062a 0x66006842b0006))) (q (q (w 0x1763ec86d30fed 0x14845bc84c10ad9 0x156c4e740778ab6 0x341e6801880ff) (w 0x23e21589808033 0x65400c85f3001a 0x27604785f2812b 0x640ca852700f1)) (q (w 0x221200cc095001a 0x7d203cc89110a6 0xf5c0018c390676 0x6c41a580de812b) (w 0xb8c47640a18746 0x24046c68e968153 0x2d60a583c90dea 0x7fa05cc74910a5))))) (q (q (q (q (w 0xa6c0cc819b0206 0x14c43f840cd9606 0x1adc06683c90712 0x23ba06fc0b90dfa) (w 0x7c4a380df1c46 0x31c26a83530772 0x33206fc559012a 0x1adc1e383cb070a)) (q (w 0xee400f80b90dfa 0x254063830301be 0x235205cc0a90ab2 0xb8c41c40df85c6) (w 0x283a05cc0df0172 0x2e605c80df8772 0x14a442f83c311f5 0x7d474d80f1021a))) (q (q (w 0xc5e28c39044e 0x2fec1de40e390f6 0x56441b808b027a 0xb841e480710dea) (w 0x10f42e180528117 0x1e543a4854f0ce6 0xafc12d87b680a7 0x1cf4029854c81cb)) (q (w 0x1a640da89010d6e 0x23842f680e50d0a 0xe2c08288ed108a 0x21ec1a1834711f6) (w 0x1c40aa808a80a7 0x21ec422834700a6 0x23ec1e188fb0716 0x41405687f70a62)))) (q (q (q (w 0x251c17080e3018e 0x2344476887b0bd2 0x6405c85591122 0x218451f4071801a) (w 0x38e1d183f90ad2 0x31c01e874100f1 0x15c2ac852d01c6 0x38e65d889280f3)) (q (w 0x15c43383b100f2 0x3400c80b9110a 0x14c43f1407980e2 0x30411740e58712) (w 0x3a5c1b9810300aa 0x1bf435b86951baa 0x1f8c0a588530e92 0xc41080bd0a62))) (q (q (w 0x2c441a5881f10e2 0x21d42f4894701ca 0x28406386b50696 0x156403880b900f2) (w 0x58a02ac00d0032 0x232c43a84d5020a 0x31c0728bf28183 0x214a072c5590142)) (q (w 0x39401ec03d0e82 0x156405080c709aa 0x3ae29887ec81cb 0x154072886f1d66) (w 0x2e403c80a1018e 0x642ac8071001a 0x21f426a81d280ab 0x28406386b50696))))))) (q (q (q (q (q (q (w 0x1c400680b900f2 0x39602a80190ab2 0x13545d4803d10f9 0xf4017886e807b) (w 0x284063805501ca 0x2e42ac807100f2 0xf02017c00d0032 0xba41a580c10bca)) (q (w 0x25743b380c71622 0x2e40178ae5127e 0x3400180190ab2 0x390c026895a805f) (w 0x64026c195007b 0x390c0e08d47005e 0xbe00c8195005e 0x2b2a02ac7510ad1))) (q (q (w 0xc24180951bd6 0x1e600c80a880e3 0x52c0d780550fb1 0x2fda04ac3a3099e) (w 0x153427b87490dfa 0x23ec1c584cf0e5a 0xe8c04a87f70a62 0x25643d800d1122)) (q (w 0x4140a5819f1ba9 0x119c029897a8153 0x15fc22a821700fa 0x21ec08283f10b16) (w 0x251c39688fb0716 0x2a43fb85310bd2 0x21144708095018e 0x21ec00c88ed1122)))) (q (q (q (w 0x234403c82e9001a 0x14e00c81951d02 0x1e60cd8b8f0975 0x162c1c481930169) (w 0x251c29885290fe2 0x33204ac3b9003e 0x26a43a4862d0d6e 0xe2c26a885317de)) (q (w 0x251c46a883911de 0xc0c04a83b9003e 0x3403880c70032 0x14c017801901be) (w 0x1c400c8d0880e3 0xdc22f821280e3 0x65403886290be6 0xde0068003005e))) (q (q (w 0x3c4038ccfd0185 0xd2c1918acb04e2 0xe8c0278483099e 0x9c403840958006) (w 0x14a2038c323020a 0x1c2013c1b1004e 0x31c26a80270696 0x65400c83bf012a)) (q (w 0x4ba013c00d0006 0x10dc4d487490b42 0x21f4063838b10a6 0x219c4388875138e) (w 0x1a3c0884071809e 0x25e4608880e812b 0xe8c2418acb012a 0x214a05ac0030cf2))))) (q (q (q (q (w 0x31c08284d50212 0x9c038834b016a 0xbc02980370032 0x3c41664027801a) (w 0x14c456581810fda 0xdc017800d0906 0x3aa038c027110a 0x3403880c71286)) (q (w 0x9c35a886f110a 0x18840794071806e 0x133c565865901e2 0x196a05ac3a30906) (w 0x86c1f6823109b2 0x1c4439086c708ea 0x5640aa81cd027a 0x5c45798d3b0036))) (q (q (w 0x245c05a80c7020a 0x1be448088370e46 0x234c1c589f50dea 0x21bc35a80710bd2) (w 0x9c46588851066 0x14c01b80190a22 0xcca013c00d005e 0x320410b854d0dba)) (q (w 0x2b2c0788095034a 0x13c24184cf0696 0x1c600186790746 0x9c04ac01915c9) (w 0x23450a40b5806e 0x1d9c3e880470e8e 0x6403880c7016a 0xbc02980370006)))) (q (q (q (w 0x9c6a48027001a 0x1346a340278032 0x640138e430382 0x1e1c4444027832a) (w 0x22aa017c5210a46 0x149401340379822 0x6401b404d801a 0x14e013800d009a)) (q (w 0x254038c0191a12 0x14c4ae409580a6 0xd2c4c240b58032 0xf0c20340b993e2) (w 0x25408280b50172 0x1564029893f018e 0x14e00c804d00e2 0xddc4ae814b0ec5))) (q (q (w 0x2e429380b59456 0x25401780c7020a 0x340268053006e 0x13603880270032) (w 0xe2c3c686f50789 0x101c36f88370c46 0x1444c2895d1a42 0x4140ca81b90172)) (q (w 0x1c40878007144e 0x9c0268525006e 0xfea029c00d0032 0x14c0ca80718a4e) (w 0x360068027009a 0x1a12013c2c70671 0x20ac482404d83fe 0x1bdc37389950f1a)))))) (q (q (q (q (q (w 0x2882029c38b0dea 0x389c29440958b7e 0x10ca05cc42b0b9a 0x1f5c18840c181c2) (w 0xa9c16c40c3832a 0x3361468abf140a 0x33406fcc670c55 0x237a072c58913ca)) (q (w 0xd8c33240eb8b2a 0x19041f440f38c72 0x40e3f7895081f7 0x4261a382c50795) (w 0x18d418e885d0b61 0x1a440e541118e5e 0x378c1418c20822b 0x254662411b94a2))) (q (q (w 0x8341c583410c42 0x6c443e8d97162a 0x85c2328c0c812b 0x307c2bf84c501e2) (w 0x14a2093c58f07ea 0x12bc037412f9796 0x163c1f4413988ee 0x20e209cc1391392)) (q (w 0x11245a2413f8bca 0x51e11188f08283 0x1f120a4c1fb03e1 0x13e403e893d12ae) (w 0x3d406383a318fe 0x18dc5974163820a 0x162c2cb831e82e3 0x43408b814882e7)))) (q (q (q (w 0x231431188c2821b 0x30a430f41178c1e 0x34c09641498056 0x5f446640d38056) (w 0x21d20bec01f0bce 0x1ec20c0c86f00b6 0x195c1958ab300c2 0x1e8414981950ec6)) (q (w 0x1863c689dd0dd2 0xc540238d8103f5 0xc00f87670bce 0x10ac39a8924830b) (w 0x1fcc06b88f4832b 0x14c41a640d7917e 0x251c03a8a0e8333 0x1d603a88ca834b))) (q (q (w 0x5ca0d7c341120d 0x2f941f441738ab6 0x2220d9c55b00fe 0x22605f869f1a2a) (w 0x37dc1a783ab00e5 0x2fe06388910f8a 0x6d60838b5d1b89 0x22320dec4af0c39)) (q (w 0x48a0dfc7a51a2a 0x10c424741cd89aa 0x45a0bbc00902ee 0x1d1a08bc2e11b8a) (w 0xb4446241db9622 0x1cc3e941e18fb6 0xa4c11541e391da 0x7ae12f801e83cb))))) (q (q (q (q (w 0xb620f7c29304d9 0xa4c1df41f18526 0x7fe157801e83ef 0x7a04fc09f003d) (w 0x280400f420d8596 0x876488801e8437 0x7a01ac2930069 0xa4c6204223964e)) (q (w 0x89e1498c50844b 0x1b12115c29318e5 0xa4c18a422f8526 0x46e149811a8463) (w 0x7a119c29319c9 0x335400f423799fa 0x926733801e847b 0x7a126ccb5003d))) (q (q (w 0x2da400f424f84d2 0x39e14980e684a3 0x347212cc29309f9 0xa4c43c425b8526) (w 0x996149842484bf 0x7a133cb11003d 0xa4c208417982f2 0x9b6149897684d3)) (q (w 0x1e9a138c2930f25 0xcb400f42798526 0xa16576801e8507 0x7a14fc293063d) (w 0xa4c0dd4135826a 0xa9e14985f08377 0x692057c293015d 0xa4c0be41a58526)))) (q (q (q (w 0x236046801e82fb 0x5ca0c2c2930309 0x76c00f41738526 0xa4e1bc801e83b7) (w 0x7a04ac095003d 0x18400f42818502 0x1860038a26803f 0x199a154ca3318f1)) (q (w 0x156a155c58f01f6 0x2157c5571b8a 0xac626784d70746 0x2752077cb5501dd) (w 0x58410042b9842e 0x288c319806082c3 0xaee40c838b1012 0x35ea15fc09b109d))) (q (q (w 0xd341fd42c393e6 0x27c1bd42c58a76 0x6c0f6804c8597 0x6e21983bd15e6) (w 0xf62026c1ad07b1 0x8453241d983b2 0x179c58988be8043 0xb361a482bc83db)) (q (w 0x2902167c64d0faa 0x16ac22942d182b6 0x80e1a4820285ab 0xb664a5899b1209) (w 0x16d420d85bf0d2d 0x3e418d42dd8b7a 0xc9c00087c51bea 0x3e441442e3910a)))))))) (q (q (q (q (q (q (q (w 0x7843ed872b0692 0xbbe72e895a83c3 0xe0c66642f18226 0xd2407c83c285e7) (w 0xbfe33f83c685f7 0x1ef2181c10508e1 0x13541fb43138da6 0x472e88171016)) (q (w 0x39741fb880a862b 0xc5218cc3a3099e 0xc9c18c83270032 0xc661e783158032) (w 0x20641548a1b13e9 0x429388090a76 0x1f7218dc817064e 0xc6c1e68e0d08e6))) (q (q (w 0xc5400c88171006 0x346218ace5d0632 0x28cc15d43198b5a 0x29ac3f742bb902e) (w 0x3b404782bb0637 0x242418a895b0be6 0x644018327102e 0xaa43b68136863b)) (q (w 0x202429d88171032 0x205c48480610a4e 0x200c18e8283064e 0x4de72e83150032) (w 0x20e2c2110389 0x20642e6823f0e1a 0x205c484810b1752 0xaa600c8803064e)))) (q (q (q (w 0x28cc18ac38b1445 0x242423c831d9032 0x1c3218fc327102e 0x13545d488190b9a) (w 0x15946cf81308647 0x258c1b7821704a6 0x3c470688370dce 0x1e04064824b0dea)) (q (w 0x418f87dd0712 0xc9c40b89090646 0x1cb2098c80b05c2 0x6dc2ed82bb1aae) (w 0x2424098895b0be6 0xc72098c327102e 0x7f46a241b78a76 0x4f436386cd0512))) (q (q (w 0x20dc3738963003a 0x92c37a8151029e 0x1f741c487810192 0x1fec40b859b036e) (w 0x924286401d85c2 0x53e00381ad0f3a 0x4c400e81ad0166 0xc9c40b89091006)) (q (w 0x2ea200ec1370032 0x3e418c40b3882e 0x1ee2098c309118a 0x7209bc7f90392) (w 0x546691801d9cba 0xfe422a809719e5 0x179c00c8cd9019e 0x85c2bd4097803a))))) (q (q (q (q (w 0x258c25b82af1b76 0x20dc3918797122e 0x18620dbc6f50df2 0x2c0c36082150532) (w 0x6dc13d83cb070a 0xd2c170859b08d6 0x7f615f8746836f 0x38240db88bf02ee)) (q (w 0x33c46680970002 0xc9c2f3883d11b2 0x54400c801d19b2 0x9ee2f388f2812f) (w 0x1ed204bc01d012e 0x14ec3f980c90592 0x3262f3834b064e 0x32447a80b30921))) (q (q (w 0xd2c2f383cf0002 0x6400e8cd9064e 0x9ec04b815105c2 0x14ec0e24097803a) (w 0x32600786308167 0x25c00c801d19b2 0x2ce059805e838b 0x2592144c42b091d)) (q (w 0x1bf43728695052a 0x155c11842958716 0x184430788bf0593 0x23d45a682950ee2) (w 0x54417085e70166 0x18400e834b038a 0x25e00e827b012e 0x8fc05c84b31105)))) (q (q (q (w 0xec4442805701c6 0xbcc1b740579122 0x258c307829d0c42 0x1bd441b86e70f2e) (w 0x30da059c2e10ed2 0x37143b7873708f2 0x2e400088c308d6 0x46c2ab80b3047e)) (q (w 0xc9c00e809700ae 0x64154880a81c7 0x184c08f8b5682a3 0x192437a87970bde) (w 0x47c56e87b8823f 0x28426785571752 0xb8419383a307f2 0x23c46240a18696))) (q (q (w 0x239401882c3036e 0xc9c00088d31092 0x12d43b88a3c823f 0x47c5d483c3052a) (w 0xc9c1a580a10002 0x28600e815105c2 0x31642a682971981 0x47e1c583a3099e)) (q (w 0x367c10f85a303dd 0x276c55085730ade 0x8c439a872d057e 0x6de28880030856) (w 0x1dc437380590369 0xf0c14a86f501fe 0x1661c582e1187a 0x1a3458185c91459)))))) (q (q (q (q (q (w 0x1d4c3aa86c10286 0x50e110854e81ff 0x1bf44c3878b187e 0x45c3b8876f0f2e) (w 0xd1c1a180ff042a 0x48c26884d300b2 0x47c00081b71186 0x211447088d111f6)) (q (w 0xb8407181510142 0x25c2cd832700ae 0x77c0734057803a 0x15ac53940a18fd2) (w 0xc5c3ac87c50b9e 0x11ac05088930c46 0xf3c1e680011106 0x7400c83271006))) (q (q (w 0x38e1a5809700ae 0x2ce08d85570165 0x4c45158df90495 0x188c18a40ff8696) (w 0xf3c1e6800101fe 0xc9c1a580e30166 0x2ce02b8097003a 0x11ac17d8c2d00b9)) (q (w 0x28400088c311f6 0x205c17083cf079a 0xc9c02b80b31122 0x15e04b801d0032) (w 0x176020800f1109 0x2ce08382190669 0xa741ba84790d55 0x2e445b82e10c32)))) (q (q (q (w 0xabc3b886950d6a 0x176c00780b9116e 0x18400e811b0aae 0xc9c04b805700ba) (w 0x17cc04782ba81c7 0x183c16488b681ff 0x188c14a87711942 0xd2c07f800f11a6)) (q (w 0x17407182e100c2 0x17600c8057003a 0x17440b800f11a1 0x1dea02ec0570032) (w 0x3fe32c80e388ba 0x220c44984cf0c46 0x200c1e680a10aaa 0x6419388910762))) (q (q (w 0x15c03081ad003a 0x1552083c09700ba 0x247208bc5370cc2 0x206414a83cd0ee2) (w 0x47e17083271212 0xdec0988093026d 0x4c61a58061035a 0xa543c287f50cb1)) (q (w 0xd2c1e681310c46 0x6b408b8061023e 0x1b4c42f8964823f 0x24c22e839b0dea) (w 0xdec46182b5099e 0x23ec1e684010aaa 0x41c08b811f102e 0x15c0d6806100ba))))) (q (q (q (q (w 0x7400c8327012e 0x6472e8ce2803b 0x54c12c4057803a 0x1762ad840f055a) (w 0xf7c1058599053d 0x4b45bd848d05f2 0x156c2f380cf0462 0x25e00c8ce300ba)) (q (w 0x7402b855b0236 0x25c72e4057864e 0x6400e8ce3064e 0x82c17c833c812f) (w 0x15b42c58489006a 0x39742ad807f0366 0x35c2083c01919c6 0x2ad430d803501b6))) (q (q (w 0x22d432d86210b06 0x89a06dc4d50ab6 0x45e1f48c9b07e2 0x11443a0891701b5) (w 0x397402e8001110a 0xbe206dc01919c6 0xd455a820b0902 0x36ec32c85830c42)) (q (w 0x17400084d50696 0x129c193801919c6 0xcba08fc01d0ab6 0x1bf437283cb0532) (w 0x129c16d811f0f0a 0x646718e5d0ab6 0x45a08fc34b003a 0x156c08f811795ce)))) (q (q (q (w 0x6467183271cba 0xa74197411f803a 0xb6c41b86e706de 0xe2c4fa84a70dea) (w 0x36c08f88d3022e 0x338c72e855b0696 0xc9c00e80970032 0x120408040db80ae)) (q (w 0x188464d85ef156a 0xf2208fc38b1446 0x1bd439e878b0286 0xdc412a81608263) (w 0x20dc37380b306de 0x4c4269854c826f 0xd1c1a181370e7a 0x125425382db023e))) (q (q (w 0x234447d838b022e 0x230c448884511c2 0x156c04b810701b6 0x15c72e805d0002) (w 0xc9c00e801919c6 0x36c153805a81b7 0x7400c8ce31cba 0x4b44b584a881b7)) (q (w 0x6aa08fc55b094e 0x1a400283070376 0x20d20a1c55b035a 0x34c03481431936) (w 0x156c0078117094e 0x646718e5d035a 0xc9c00e809701b6 0x15b424480768033))))))) (q (q (q (q (q (q (w 0x6402d807f020e 0x7406d800700ae 0x13e41d14019864e 0x15e12e8000803b) (w 0x3172034c42b00f5 0x5940c740778f12 0x8f403480770f76 0x6456c81f7049a)) (q (w 0x2b6c4d1407f864e 0x376a069c019012f 0x1da06dcca91d82 0x45e00c810795b6) (w 0x46fa80130f89 0x50e08480a48027 0x1dac37a88b9105e 0x1b7c41b838702ba))) (q (q (w 0xb8469082ff12e2 0x36c18081170026 0x34c0008105038e 0x19ac328859b064e) (w 0x36e1268019047a 0x1ef42c284d70565 0x2b6c04b80770002 0x36c4018cab1012)) (q (w 0x7dc126823d00fe 0x3f203fc3270032 0x2b6400c80690f76 0x640fb824d047a) (w 0x11ac0334069864e 0x19e6548ddb00f6 0x133c613841f0025 0x41403380fd022e)))) (q (q (q (w 0x8f419380d30002 0x19e1a0824d0032 0x19c65581070f79 0x1fc1a0834900d2) (w 0x640fb823d049a 0x49c2944067864e 0x14a2034c01909d6 0x1ba03dc42b0e6a)) (q (w 0x190c2758a93016e 0x2de00c807f898e 0xfa432084a500dd 0x7ac64484eb1526) (w 0x81a069c01900df 0x41e00c80db87f2 0x2dc08380d31a19 0x1f416a867a816f))) (q (q (w 0x34e17f8ca70706 0x11ac03b853f0899 0x41e00088830026 0x163c20f87ef0fd5) (w 0xd0407e8665099e 0x41c17080ad01a6 0x2dc00081050c86 0x640fb806700f6)) (q (w 0x11ac28940fd864e 0x294c06941079106 0x1ce43b8810705c2 0x40828557046e) (w 0x7ac2ea85b90836 0x7dc03d8067016e 0x127430640d3864e 0x26e43b68c0b12a6))))) (q (q (q (q (w 0x1aec23587330ee6 0x208c4438883020e 0x19a2083c2730cd6 0x492093c7890556) (w 0x32240938c2708d6 0xd041a38343020e 0x7ac2dc841b01a6 0x4142ab86510baa)) (q (w 0x19c03d80b70002 0x34e193801903ee 0x49c24f84231321 0x220c009846b06ca) (w 0x4e19380010032 0xe1c1c2876b0149 0xbfc36f88b9105e 0x4c1708d2101ba))) (q (q (w 0x41433586510b36 0x8b419380b70002 0x29600c820707d6 0x4c1d282e11a35) (w 0x19943348621099e 0x81c1f580a50682 0x3f40698d0d0b22 0x640fb80b70002)) (q (w 0x1ec0338557064e 0x36c0378d0c8027 0x174c33d406f80fe 0x1fe32183a700ee) (w 0x2961038a810f1d 0x7ac05bcbb70b71 0x1fc0528d0d0baa 0x1cdc5ac83db0f7a)))) (q (q (q (w 0x1dc43b786950e52 0x1bc00082af08d6 0x4c401880905c2 0x640fb806700f6) (w 0x45c6964013864e 0x1f3400c823d049a 0x221417083250406 0x1f3400e801880cf)) (q (w 0x221417083250406 0x22dc033855700ae 0x221440582e100f6 0x306419381f70026) (w 0x155c03440138032 0x7f202bc019025e 0x19e0bb85e7019e 0x4c72e852d00ae))) (q (q (w 0x15dc120849680af 0xaca034c5910af2 0x1f546f987b50692 0x22346e188bf00ee) (w 0x8bc2e980690bce 0x1be19380010032 0x110c2c780fb12d9 0x175442a80350b6a)) (q (w 0x25c037820f0412 0x640098e5d064e 0x6a4145403580ae 0x39742f380cf18fe) (w 0x144c0af826a80df 0x261c059854f13c6 0x1dc43b786e50e6e 0x75c45f846b1b8a)))))) (q (q (q (q (q (w 0x42f3883d111a 0x15c01a855700de 0x4c72e859b064e 0x30640098e5d0c62) (w 0x3c0fb40138032 0x1fc0e08caa806b 0x8f412686290be6 0xc9c01a40579cba)) (q (w 0x15e009801900ae 0x34342ea81eb0521 0xabc3b78729014a 0x1fc0c881991c8e) (w 0x1044ad86290be6 0x4c03080191cba 0x1fe03b805e80df 0xc9c02b803500dd))) (q (q (w 0x2b6c03f40358026 0x1a656d806880af 0x1a469685e70499 0x2334009801900ae) (w 0x19c72e4057806a 0x19e00980070332 0x179c72e86cf1015 0x155c03388b708d6)) (q (w 0x221446682e100ae 0x30640098061006a 0x942b340138032 0x4e00c8013006b) (w 0x4c00c81950bf6 0x200c02080c080af 0x10ac0f785b880cf 0x17dc1e440698006)))) (q (q (q (w 0x1cf40b4854f1456 0x10448080210dea 0x19e44280671006 0x312037c4eb0271) (w 0x16e40ff8a4b0ade 0x15c2f1842b0f76 0x178c03480190026 0x334458407f8026)) (q (w 0x16242c0862b0492 0x645a2807e812f 0x624002848e814b 0x7c442b854503ca) (w 0x12ac4588415140a 0x16ac2c0862b0652 0x16240378097014a 0x4c00c832700fe))) (q (q (w 0x7fc229405780ae 0x112402b84270b72 0x15c224806900ae 0x5ec5a483c880af) (w 0x134c26884590bee 0x1a608481230a9e 0x1cf4034800f0081 0x144c39c89950dfa)) (q (w 0x2214449888308d6 0x166c4118887111a 0x379453b406f8026 0x1a203fc819118a) (w 0x1a640988090ff6 0x2bcc23182c10035 0x6c034880a8037 0x157c61e8c3f068e))))) (q (q (q (q (w 0x261c370876d0dea 0x1bb437586e70d26 0x166c03f838b06de 0x403782e10026) (w 0x218c1808e5d064e 0x6467f823d04a6 0x231200dc0570026 0x22a034c81904ba)) (q (w 0x1dc4309846f0896 0x368417f8275068e 0x22fc45c8809105e 0xe2c17083270002) (w 0x204c22589ae80ff 0x166c03f82d9055e 0x155c17083270002 0xb6445b40978716))) (q (q (w 0x403480971016 0x25e2ab82e1064e 0x1bc009801b1cba 0x15c19380010836) (w 0x144c4cc836e814b 0x2ce23582e10716 0x16d4157865d0edd 0x1ac23580b304a6)) (q (w 0x1bc0528e5d1c8e 0x402b80130836 0x152421940a5864e 0x1d2439e86b70e46) (w 0x56c5cb84590a9e 0x200a059c1050342 0x134405980c19cba 0x208c2cd812309a6)))) (q (q (q (w 0x11ac442888d110e 0x644d180011106 0x397402040c5864e 0x403780c50083) (w 0x31619380191346 0xabc3b886951635 0x397403480971c8e 0x155c12980c505c2)) (q (w 0x405285b30b72 0x15c00c83271346 0x11a2052c0130bc6 0x2064462810508d6) (w 0x3360f088d2818b 0x263c0cd80810385 0x3974100880302c6 0x1bf435b83c9072a))) (q (q (w 0xb1c3a48343068e 0x1e940df8461004e 0x223444288931106 0x641938823110e) (w 0x10740d3871881a7 0x22e44628809105e 0xa8c40540db917e 0xfac235849e81bb)) (q (w 0xc04534807d01b6 0x8f400d885508a6 0xc9c63a8001012e 0x108c21a80190b36) (w 0x29411180dd01a6 0x29a00dc01300ae 0x22dc417807f034e 0x445f88b9118a))))))))) (q (q (q (q (q (q (q (q (w 0x397400d407f864e 0x6e052822305de 0x23d445f8b131025 0x29e69180a58bce) (w 0x4dc09840db8026 0x1642698343068e 0xe2c170812309a2 0x31fc04d817480b3)) (q (w 0x23d445f80590002 0x179c41e88d9019e 0xc9c31880db1a46 0x272a04dc0130b36) (w 0x26c06480db8bce 0x6e02b801b0137 0x1e246cb878f0af9 0x26945a3805705c6))) (q (q (w 0x1a2064c0190036 0x17ac37f821518c6 0x17b402b80130b36 0x6c00c89a50002) (w 0x397406482e1064e 0x6400d817905de 0x1e3c1b185b080d3 0x16206ec7891b2e)) (q (w 0x1f2c3e687cf0f7e 0xb8406e80cd05f6 0x26945a380c90002 0x15c009859b064e) (w 0x15e03480190036 0x24c12f82d51689 0x3743148e2d0c0e 0x1a402b8589168e)))) (q (q (q (w 0x6e00c83270036 0x1fe202bc01300cd 0x840828169015a 0xe2c22540219032) (w 0x1e52010c021145a 0xe2c082867304ea 0x8446388d31016 0x4023805705c2)) (q (w 0x16fc4d18e5d040a 0x10ac2dc85d70526 0x642cd83270006 0x8600d81eb0026) (w 0x6402bcc751345 0x134420d80b280b3 0x11ac091806f09a6 0x39744d188030002))) (q (q (w 0x221444180d30446 0xc9c4118887111a 0x8400980190b36 0x23141ad881880cf) (w 0xbfc1a1807e80d3 0xc9c00082e105b2 0x11ac16e406f8716 0x1a41c5806f1012)) (q (w 0xc9c000801b03d6 0x164033859b012e 0x8672e80130042 0xa3401081850135) (w 0x272010c01b0032 0x3c66c40599cba 0x640ca80590382 0x16431880130042))))) (q (q (q (q (w 0x840098019032a 0x15c46b6861880b3 0x36410b82dd0aae 0x88c076838b0f12) (w 0x256c035828508d6 0xa40f580611c8e 0x362007c00f03a2 0x3b408283250572)) (q (w 0x1844ad82851016 0xe2c72e804103d6 0x104170800f11a6 0x8400d80130032) (w 0xa3404d400f80b2 0x16400d8019001e 0x18844ce87e4801f 0xd243e28d8b0da6))) (q (q (w 0xffa00dc0190682 0x94082801b0a6a 0x220c23580131126 0x3c2788001079a) (w 0x6e06083270032 0x35420d821d0f71 0x23d44628819018a 0x19442cd884911ca)) (q (w 0xf3427880010026 0x6c1938019001e 0x1f2c36987ea8043 0x1f72014c2d90606) (w 0x1ef423586d3185a 0x8417d80291012 0x3c1e684f10002 0x6c17083270032)))) (q (q (q (w 0x86691801b9cba 0x3c1e680130149 0x35a014c0210036 0xb8401481d90bce) (w 0x4009801b0042 0x6400783cd09e2 0x134141401b864e 0xa61f285e70043)) (q (w 0x246c3f981c90f65 0xa472e81d90bce 0xf34009801b035a 0x6408c8019001e) (w 0xf4c1f4400f801e 0x93c06988250446 0xc9c1be85fb04ce 0x3c2ad80191086))) (q (q (w 0xfa2009c88d0bce 0xab41e988d70436 0x99c1278e110292 0x156c42185fb050e) (w 0x6c0f680988037 0x156c1be85fb0026 0x166c68f83270032 0x7543f94013801e)) (q (w 0x2e9416d8c2d023e 0x2dec232802b091a 0x22fc06782cf025a 0x18c469185e711ea) (w 0xdf42fd801b00ba 0x3c19380190ab6 0x17ec02d40138026 0x642ad837d0026)))))) (q (q (q (q (q (w 0xfa2009c00f064e 0x2600483d304b6 0x83c1f185e3045d 0x4b45bd82f9091a) (w 0x17ec421801b0012 0x3c003855b06fa 0x4e0098019064e 0x2c4249892701d5)) (q (w 0x64007855b0026 0x4e0068a32801f 0x27ba00cc41b0439 0x3c00680299cba) (w 0x27bc1d68e348057 0x182463f807d013e 0x1bd40a140418ab2 0x20dc1c283870ed6))) (q (q (w 0xb8448382ff0dbe 0x49400c87b080b3 0x14b43d0846b01aa 0xe344f786510cd6) (w 0xb8401580410002 0x20e446a832712ba 0x1f4a00cc00f0bca 0xd0400c8349024e)) (q (w 0x179446a883900b2 0x10400086510cd6 0xc9c4ae82e10056 0x1d8a00cc00f13de) (w 0x6446680ad0fde 0x156442189ef071a 0xb8401580410002 0x3974193800f12ba)))) (q (q (q (w 0x156442185668033 0x6600c800f0056 0x27bc0e082c51a91 0x6600780191cba) (w 0x1d3c05e83210115 0xbfc1a3813f0bca 0x76a02cc2e10716 0x16202ec003008e)) (q (w 0xc02e85e50916 0xc0c16c87630f42 0x99c020830f0002 0x101c2ac832713de) (w 0x3c4ae82e10032 0x39740c340199cba 0x10603a85e5119a 0x1044f780210019))) (q (q (w 0x3c00c8e5d0043 0x200cc00f1ce6 0x126c4d18261035e 0x27c63f4059864e) (w 0x19e007895c80bb 0x17941a581211195 0x204a034c00f05d2 0x39cc006806f9cba)) (q (w 0xc6a034c00f00d2 0x179403a407f81da 0x204a034c00f00d2 0x3400780690066) (w 0x9c1a086bc8067 0x3c03f85e50f62 0x67c57940278032 0x312c3e9801d0002))))) (q (q (q (q (w 0x235441c814b0712 0xc9c01385e50ec6 0x28a4019800f00ce 0x9e0078029001e) (w 0x31fc23180450119 0xa672e8813022a 0x1ba437083a900b1 0x12435886b305be)) (q (w 0x19c3d084631296 0x397440980290002 0x64019800f004e 0x2a43f94045864e) (w 0x20f403380450a62 0x2334014800111b2 0xcc0138e5d1026 0x3c02083270032))) (q (q (w 0xa02013c00f1ce6 0x9c20340298a56 0x8a43d04045801e 0x1d44408834901ea) (w 0x744d1805d0fa6 0x10cc04080888093 0xa448089870f62 0x1bd437d815502b2)) (q (w 0xe2c61e8377016a 0x40828027027e 0xcc02285e50092 0x9e193800f00ce) (w 0xa6076817105c9 0x170401485a51459 0x13440138341068e 0x1794024800109a6)))) (q (q (q (w 0x640338033008a 0x316202cc327001e 0xaf41a080290b4a 0x1641a180268053) (w 0xcc02285e50052 0x9e007801900ce 0x10b4480844b1d1d 0x17941c5800f064e)) (q (w 0x337416687d28053 0x1240008029004e 0x19c01980450bca 0x347a013c327001e) (w 0x642f280271cba 0x23450a8746804f 0x60a014c0470006 0x401487a108c6))) (q (q (w 0xe2c0198327003a 0x9c4748067008a 0xac415e4029801e 0xc9c01487d50692) (w 0x1bc013804500ce 0x39cc0078d49004e 0x39cc0204027801e 0x159a013c00f004e)) (q (w 0x6401585530a02 0x3bc32d4019804e 0x46fd87d303c6 0x22ac00f4029864e) (w 0x1b4c3b18ac90d62 0x14d200fc025080e 0xce013802b004a 0x7c0198e390169))))))) (q (q (q (q (q (q (w 0x27bc2788001071a 0x640138067064e 0x39cc72e802b001e 0x660078021001e) (w 0x7e3d881c90fe1 0x3c7398e5d0031 0x8600680c08033 0x9e19385310469)) (q (w 0x1f74015cbf10f01 0x279c40b810b004e 0x3419388031016 0x641788e5d0032) (w 0x1fc2019c00f11ba 0x23b408580270056 0x17a4506888b1472 0x6940198019001e))) (q (q (w 0x3c46e8033001e 0x2c54206862a804f 0x15dc12885b10c86 0x3c19385590466) (w 0x640138589048a 0xac08980e48057 0x37a019c0270032 0x279469d8041842e)) (q (w 0x42c48b5b0682 0x2792022c327134a 0x23f2020c5890082 0xb6c3e9816b06c6) (w 0x914199832f01f2 0x64c1e540498682 0x10402488370dea 0x269400080330bd2)))) (q (q (q (w 0x16240158b5b0682 0x9c00c800f064e 0x1061ee862a8067 0x13ec0d28e5d0c51) (w 0xac4f2804101ba 0x91401380330b12 0x2062013c019001e 0x397401e402b9cba)) (q (w 0x9c0154033834a 0x42c5f8402b801a 0x205c4058c3d007b 0xac006832713ce) (w 0x23b2010ce5d0042 0x17a45068393007a 0x9c00783270042 0x8600c800f0066))) (q (q (w 0x7743828583017d 0xb2c63f845307d6 0x3c401809f08aa 0x64010800d004e) (w 0x1f7403983128057 0xfac1fc832b0002 0x1b9c39189950f1a 0x1bd437b880904fe)) (q (w 0x204440c8c3d006e 0x9c19389e7102e 0x3c010800d0032 0x197a015ce5d0056) (w 0x3c00c8c111156 0xbc58e4033804e 0x15ac2248ba2805f 0xbc0148a73099e))))) (q (q (q (q (w 0x20dc39189170066 0x28e437a86f90a6a 0x17a41c9881111da 0x304400683270056) (w 0x6400780270042 0x53c36982828053 0xa401080191cba 0x1434137801e8057)) (q (w 0xac2f484010a6a 0x304401481ad000e 0x64013800f0042 0x1c1442b8452803f) (w 0x3252010c589157e 0x95a014c1fb03ea 0x6400f800f004e 0x3c5f18800801f))) (q (q (w 0x21f200cce5d001a 0x1f8c37e8531187e 0xe3c16386cb0e92 0x213c03e80ed0f46) (w 0x68200fcae510ee 0x362013c363026a 0x7ac126820d0ae2 0x198c5518027165a)) (q (w 0x29ac1f486410cce 0x219a013c8010446 0x3c4368801103a 0x9c3d1846110b2) (w 0x21bc636800108d6 0xe8c4368ae510ee 0x6c44338801003e 0x73a013c00f0032)))) (q (q (q (w 0x11ac636802700fa 0x6c41d1886d0002 0x3c4338801003e 0x112c0298c3e804f) (w 0x21b4013887d0716 0x21dc4378801003e 0x39745f1800f10ce 0x2b941be801a803f)) (q (w 0x2f8c0078019003e 0x3200cc00f028a 0x3c00c8801006a 0x1ce44ca87768037) (w 0x6c400d887d087e 0x20041e6800d00b6 0x641e780c710ce 0x3c5728e5d001e))) (q (q (w 0x66007814517c6 0x6e0068e5d1001 0x6c0d8800b0129 0x2f8c00788670032) (w 0x206200cc00f028a 0x338c11f801b9c46 0x5c09180ae803f 0x42c00f80c70236)) (q (w 0x338c2f388131016 0x643fd88010b36 0x3440b8803001e 0x338c405810b0036) (w 0x5e00688171006 0x338c00780cb1001 0x29ec3ee401b801a 0x20640e9828f1922)))))) (q (q (q (q (q (w 0x31c404846b0036 0x179c40983cf079a 0x6440b880319c6 0x646648017001a) (w 0x179c00c4017801a 0xe2c22e8c76803f 0x20242ed88190026 0x17cc405808f0216)) (q (w 0x5c0308803102e 0x3400f881319c6 0xe2c22e8d9c8027 0xf3440c84cf1012) (w 0x204c009801b0aaa 0x200c40b8ce3003e 0x5c03081ad001a 0x3600680191992))) (q (q (w 0x4e007801f10ed 0x3200bcd230031 0x9e009801b8776 0x219c05c8e2310f9) (w 0xae007887b0216 0x31c015812310d9 0x207c2cd81b10746 0xae007887b0216)) (q (w 0xadc14b80d10e91 0x21f41c58c590a9a 0x64015855b0236 0x21ec085887110ce) (w 0x9c007886f001e 0x17a400c40278036 0x6c013800f10ea 0x21f46898ba88037)))) (q (q (q (w 0x15540508a7318be 0x640d885e710ee 0x6c1e78867001a 0xa9c0c04027801e) (w 0x64007859b004e 0x3c57d801b0a8e 0x19400c401b8032 0x341dd801a804f)) (q (w 0x6c1dd887a8037 0x34377800d001e 0x7dc00c400d801e 0xae1b081268037) (w 0x19343ea80f71721 0x40c15284b8805f 0x141c0158c8904a6 0x22fc231846b005e))) (q (q (w 0x31c00b801f1026 0x6c00c807b00ae 0x179c1e0402b801a 0x6c0f480190006) (w 0xe445f402f801a 0x6400f88cd11ea 0x336400b802f0056 0x7e45bd40178032)) (q (w 0x2154211842f1346 0x2c344218b0f0012 0x6400b855b054e 0x26006801b03d2) (w 0x29c00480350019 0x2600483cd0032 0x2400c81c10c61 0x24a200bc01919b2))))) (q (q (q (q (w 0x2400b801f809a 0x12244604009801a 0x7e430d401785ea 0x7a4001801703f6) (w 0x15bc13f40178c6a 0x229c460833716b6 0x247394017802e 0xa3447840098032)) (q (w 0x30642ac8c95161a 0x2492015c5891886 0xac0ca85591086 0xbe006801b0012) (w 0x22146998df505cd 0x17b41da4033818e 0xd600689a5018e 0x25ec17e807d14d5))) (q (q (w 0xa3415a8e5704fa 0x3dc37887ab0c0e 0xd4728838b0f96 0x16244358b470066) (w 0x6401589a5018e 0xbc006801b0012 0x17a41f088bc8067 0xbc0198027804e)) (q (w 0x6400d800d0056 0x504577402f8012 0xbd4244861d0c6e 0x7a400180290222) (w 0x206c2518b248053 0x1624005801716b6 0x9c00bc029134a 0xbc13c801b0052)))) (q (q (q (w 0x66004800d0032 0x3622013c70508a5 0x5c6c440298056 0x64401802919c6) (w 0x5e004801b001a 0x162408c802b0bc1 0x2400b800d0036 0x9431580ea8033)) (q (w 0x5c00680190b12 0x18ac6cb40178012 0x18a41b085890a0e 0x5c00680090036) (w 0x260068017003e 0x4e00483bb0025 0x3c00681b10015 0x5c631887c802f))) (q (q (w 0x4c0078867001a 0x341dd8008801b 0x2600780090dde 0x22006c28d198d) (w 0xbac004400f86d6 0x5e17680088027 0x2200cc39f0011 0x98c004401b873a)) (q (w 0xa64af8008804b 0x22015c16f0011 0xe04004402f82ce 0xd61d980088067) (w 0x2201bcb6b0011 0xdfc0044039876e 0x12617b8008807b 0x22026cac70011)))))))) (q (q (q (q (q (w 0x34e4004405396ca 0x176659800880b3 0x22032cbc90011 0x63400440679386) (w 0x1be09d800880d3 0x22021c0430011 0x3c00a40098096 0x21ec008887c801f)) (q (w 0xd4414c83328023 0x232a00ac0f50692 0x28e400087d71b46 0x176411983f90fa6) (w 0xa6c7398b6f04d2 0x156401b85e90542 0x1ce73980368097 0x31fc61c802d0455))) (q (q (w 0x26340828001005b 0x1cc11985e91472 0x156401b804b8096 0xdc57d80371992) (w 0x2d8c1378c9080eb 0x1c344058c2101ce 0x173401b823f100e 0x9146638ebb13ce)) (q (w 0x1fe01b8cd900ea 0x1754004851d0b71 0x1e3c0378dc3004a 0x14b4023878900ee) (w 0x942ea80b68013 0x133c62e878f1b86 0x2445f846b12a6 0x26e42f380150faa)))) (q (q (q (w 0x1ac435989dd0dc2 0x408280370866 0xd046d188cc8013 0x17643ea81270422) (w 0x22a42e282a10536 0x3064004807d0bce 0x1d401b80570002 0x8fc01f400980fe)) (q (w 0x2403f8075006e 0xfe01f803680df 0x20ea03bc07f0012 0x11ac3fb849f18e2) (w 0x1bd43b488c308f2 0x39da040c4331202 0xa8414d83331362 0x191c66640899486))) (q (q (w 0x296c68083e90032 0x17343db85c51b5e 0xd2c4d987688033 0x1f404182a10032) (w 0x1dc12280b90102 0x240378001020a 0x2603a803700fe 0x6c401b800b14ad)) (q (w 0x179c01b40198012 0x440f84e080df 0x21dc2e68a5b0ace 0xe8c03d886d00de) (w 0x166c00481b10032 0x26401b400980ea 0x115c04882648033 0x7ec01583fd19f6))))) (q (q (q (q (w 0xc2fd80470512 0xb442a7402b8856 0x1be26881a10a26 0x101403786d31199) (w 0x254c5ce849f0fe6 0x1f5401588bf08d6 0x26e437a873d002a 0x1acc48089dd0dc2)) (q (w 0x408284330d62 0x179c46c830d00ae 0xdc73980370b36 0x292c1fe81fa802b) (w 0xae00185fb008e 0xe5425e87230261 0x134c268868507da 0x368c09183470686))) (q (q (w 0x62c0cb88cd0e1e 0x21469e81570dae 0x20f446c8037010e 0x68445f846b020a) (w 0x41401588bf08d6 0x22a41868c7f0002 0x166c2f382a10536 0x5403e8019006e)) (q (w 0x5601b8e730012 0xd2407a8ae1001d 0xcc446288d311f6 0x1f62007c4cf1092) (w 0x263407a82771976 0x3c53485691486 0xfe41d189a5099e 0x5401b8717079e)))) (q (w 0x2e0c58a400f8012 0x11ac4a984cf044a 0x309c3c486688033 0x65400c898d0682) (w 0x41401b8589168e 0x1acc4dc86b10ed6 0x198866 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362787926),(1,1794187),(3,1761313),(4,1139510771887005728),(5,139104932995288),(6,1139547611096924190),(7,4766898626086989744682926208180238),(8,5111781306087448420052196888330272),(9,12148170899),(10,72542264503352547493543967),(11,12148170866),(12,41875732783974286833004117589288542222),(13,12685058205),(14,16711868569),(15,136904298446881),(16,9298280541963685380263),(17,130868802688602808906743815),(18,15772000427),(19,1135039612953886862),(20,98415552807026),(22,124259243835439),(23,10537361555),(24,9298276029016866521177),(25,103366039781530),(26,183),(27,46),(28,159),(30,1466539),(31,1117024661197291551),(32,132506722181325),(33,6678442016945235763340),(34,93701086194163864090107935),(36,12013690994),(37,579424249409498982228309573663),(38,120410080436338),(39,986406528108871734),(40,594279226764024957668365180952),(41,139103388999794),(42,120411087626393),(44,1085496714423672977),(45,129207717544050),(46,139103993348269),(47,139098422403105),(48,704545),(49,118211728687243),(50,132506923581613),(51,124259243548786),(52,16107618358),(53,1135030262003892257),(54,14228750535),(55,32156894194495550890328835499073085300287901786134),(56,1013430323285737505),(57,1966314),(60,103373709511025554413051926),(68,614073271218399004205294731279),(71,15772377245),(93,1121520014421336178),(97,1085491215522340895),(109,1080987066474815521),(110,1121528812058017945),(112,15772377103),(113,1697920287544901719),(116,4464634536726706454560),(117,136905372663922),(121,1121523862712033394),(127,36574286205931623983800376),(128,9298275986130812846194),(134,118207768879242),(135,12214255649),(140,136905372819681),(142,1761295),(145,284758249148935477150022385696),(148,119852807495711),(149,14942074387581001416719),(152,4594123668698086385426781753360963263044796448),(153,123707273224246),(158,1823976541990764550),(163,98967590592647),(182,76171514199737919440044079),(185,8892389099953569284143),(190,1080983764987543599),(191,1085496716369961130),(202,9298280541963752792179),(209,36573585103536239560409119),(210,128657893220385),(216,14564114486),(222,117112082677874),(229,1139547609621004402),(230,299616250035522589938258559008),(231,3357676734178849406990),(249,203417369329699),(265,8264852994036614610977),(266,23757406307),(274,1121528813534773295),(275,1017922379651792943),(281,1121528813534494767),(291,1042420474522404676952757035030),(308,1053921480796266511),(310,86869069389854),(312,1058464122146799663),(316,1121528814137917487),(326,16712081581),(344,100062068416537),(354,139103321702433),(361,127243907144467899847467030),(370,14698578062),(386,1121528809977421938),(390,74962256072979097403523103),(392,86871082541087),(418,123617129618052973334986786),(445,15100805262),(446,1139547610694467698),(465,1769687),(486,15772426459),(487,15772426455),(490,11806163930994289352719),(492,136904298463389),(500,14228750536),(503,139102919049249),(509,86871888511009),(519,129207045775474),(524,1932097572361723929),(537,10551929453568162258958),(572,139104396075165),(577,120410953375858),(580,120410684416114),(591,26297162157928485549760526),(595,124259109585010),(607,9187577556224219463794),(627,1116992773615460380),(646,9150598488137263218840),(684,15705333875),(685,15772442738),(687,1666451723256750181),(689,277331515939561726010775109666),(706,963870386419859479),(707,113652309244507547402698829),(710,1058454775425720434),(713,128657491943628),(733,12617969311018801094687),(748,247724370334834713),(761,123155906789409),(762,36574286205931623916429337),(765,1135039063265132763),(766,70125962498741015371522135),(783,124258908258418),(788,123155906756641),(795,136905641074802),(806,8855446079355061403737),(841,3514655),(845,3318025),(858,1117015865104793657),(859,3547423),(872,1085496716437094571),(873,15100780697),(882,3547447),(907,15772377303),(909,129205905178738),(913,3383639),(916,3514711),(918,14698479773),(922,1654985),(934,1116972981198831736),(940,8892393559568301883424),(949,3416435),(956,98968060395688),(964,136903761952921),(966,3416445),(967,136903694557337),(1003,132506251894929),(1057,16711958729),(1063,15772377230),(1065,1585333595798167584),(1069,1062978719844040904),(1071,136351656902713),(1095,104581233684353502224728095),(1124,8043744285425212391538),(1127,284753715308100461477128036381),(1134,16980459745),(1139,1139539913509339336),(1141,1013396788046209054),(1152,3383583),(1163,3449209),(1168,129208187142258),(1188,15772434571),(1197,123155906691105),(1215,37783396492990288788684832),(1222,16926990828139693249576974),(1227,3579078226249758883872),(1234,16712081623),(1244,3449175),(1255,124259512524914),(1257,65590940765833457763082254),(1262,3416411),(1267,1116992773749678110),(1270,26599578080260235488051214),(1276,1135035759427665981),(1277,1121528812863660146),(1286,128657893621807),(1296,4612208495361817772064),(1305,9298275992726473170974),(1308,1117021357562339383),(1313,136349642858551),(1315,3357699279667662995478),(1323,131953609588783),(1338,1121525514261569650),(1351,113643639274792352479641625),(1363,6715263390866586460175),(1375,16712081584),(1381,14430126230),(1386,4280162592939940921418),(1395,132506923581645),(1399,9298280541963685626060),(1400,9187537018878160076914),(1405,128655074705455),(1413,1116979579207491614),(1418,136905574195416),(1442,16712081644),(1443,136905372819661),(1448,1139534962686836850),(1459,1121528806755500064),(1462,36574249204354882658869273),(1463,1622031),(1469,8338910223695174844530),(1476,136905372278929),(1520,129207784546474),(1522,1085496717980950733),(1535,15168250022),(1542,5050894460773731803735194545209366),(1544,138554640253129),(1549,2029358041783033077782),(1562,9150593986729276547159),(1571,15167774855),(1574,1117015867454496920),(1608,9150296712869919252510),(1636,128653464035358),(1644,131951998918686),(1649,129203220398110),(1670,124806650757288),(1686,1008905284121591904),(1693,11437373169657520111647),(1723,1187975),(1739,136905372663992),(1745,29319661111355401872654367),(1747,29319661111355401805488143),(1751,16174620817),(1800,9298240006262598221958),(1802,15771771019),(1805,128653061382168),(1849,16108044335),(1852,86871888822305),(1856,1117015863494377505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563851 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xae01882d311f5 0xe5c26984d10261 0x139c42288e10a9a 0xac4c6834b0d6a) (w 0x10ac1e687350e5a 0x1cf43598105006e 0x400c84331202 0x1bc35a898c8057)) (q (w 0x30d4235849f080a 0x157c480873d13ba 0x41412386b10ed6 0xc600084330d66) (w 0x230c369846b111d 0xc44c6834b1486 0x1ac44ee80190056 0x3c00081050866))) (q (q (w 0x2400a859b006e 0x1f2c14680dc801f 0x2e242fe81228033 0xae3e687990f7e) (w 0x1e2403285571819 0x64235802b01ba 0x16245a381950bb2 0x4082859b0232)) (q (w 0x22dc0d188c28033 0x106c1f58a468057 0x11ac03e845308aa 0x1e6a015c1050056) (w 0x79c36987ab119e 0x114c1bd841b0112 0x41400c80e10056 0xa8414d811d0002)))) (q (q (q (w 0xdc007807d0106 0x1d32007c009002a 0x263200ac7b71aee 0x368a00cc5e91472) (w 0xa8414d8a0d1472 0x408280190bd2 0x3c2ac804a8057 0x336401b400f806e)) (q (w 0x161a023c00f0063 0x8ec1a285630eb6 0x19b432a830b0732 0x1e3448b897f01d2) (w 0x214c3ee873f0e82 0x28cc40b872d09aa 0x65439a88071016 0x1fec2158717079a))) (q (q (w 0x3c0048819101a 0x12e02385ed0b36 0x28cc40b89e701d1 0xe8c4d2880b099e) (w 0x11c0078009079e 0x2b5420d817e80af 0x3742ab8621004a 0x89458a87bd004b)) (q (w 0x205c26782b1168e 0xdc40581cd0246 0x11ac023859b0ff6 0x12c4048057100e) (w 0xe5c510406f801e 0x205c4f387590b7e 0x17d43de86d30fba 0x1bc08c8a33102e))))) (q (q (q (q (w 0x12c4048057100e 0x3c0048819008e 0x3e01b800f1992 0xe5c008404780d2) (w 0x65439a872d0fc6 0x6c41d1887d0856 0x2c5401287c28023 0x21ec1588b47044a)) (q (w 0x21b40e6846b0246 0x207c01b886f0022 0x166c0d883a30002 0x73c3eb8aa68023) (w 0x2db40a6846b0f86 0xf3443d87e310da 0xdc00881190266 0x2bec0d883a30002))) (q (q (w 0x240078801008e 0xfbc004c035006e 0x4639685f2801f 0x24012c0db006d) (w 0x179c0dc8050808f 0x11c0048037021e 0x112406e4047806a 0x42025cb45051a)) (q (w 0x3e007808f1822 0x4600485f3008e 0xec26a840b0a95 0x8c69d82390d6a) (w 0x1d4c34d813d0432 0x1cf40f9860d042a 0x1c9439186e50ed6 0x41423584bd0e56)))) (q (q (q (w 0x1b42011c6230bd2 0x10c00980330156 0x1646d78d2d0036 0x7042278455005e) (w 0x56c0114013835a 0x8543a9812b033a 0x1adc3b581f30c1a 0xfac25e872b0e4a)) (q (w 0x11e403586230026 0x69470a8213017a 0xdc08781050bd2 0x3a046bb81b90146) (w 0xc442f986290096 0x11c008812908d6 0x4601a800900c2 0x26e42dd80350361))) (q (q (w 0x11ac20d85130e66 0x149c2068129089e 0x7c73c850d099e 0x6b400880c30aaa) (w 0x11c0048061000e 0x17ca008c031000f 0x3e0048011001e 0x69423c8a3301fd)) (q (w 0x13544f3800f1012 0x18a401b804b102e 0x2403080110be6 0x3e01a80071016) (w 0x205c3de8b0b151d 0x324402f881901c6 0x149c1ec86d31012 0x1840d6800f11d6)))))) (q (q (q (q (q (w 0xda003c0070012 0xe400340098466 0x1c038805a800f 0x2ffc0a38226801f) (w 0x129c02e88e707e2 0xd401b855b16a2 0xff42c64011800e 0x252402e80290ef2)) (q (w 0x1c2ad801100a6 0x2632009c0730023 0x2b2c078826d16de 0xd401b804f0906) (w 0x31342c983f9000e 0xd44d2885f0022 0x4446e80130746 0x1a4c39480788037))) (q (q (w 0x6c200fc4cf0dc6 0x401a801f008a 0x2c0068007006a 0x4c01a801b0b0a) (w 0x28346d3898c8017 0xd401b8afb006e 0x4008803704da 0x6c005885f0b0a)) (q (w 0x4446e8007006a 0x2c16286288017 0xdc1388e728017 0x17ea006c007006a) (w 0xdc73980138ab6 0xf5200dc0070016 0xd2420c898d0df6 0x179c0be87d50c9a)))) (q (q (q (w 0xdc671805b14ae 0xd4006801b0b0a 0x3601b8e73000e 0x133c03e83eb13d9) (w 0x8407580270afe 0xd44d280010b12 0x9b4003803704f2 0xdc00689a50b0a)) (q (w 0x360058007006a 0x263414d82a11835 0x13462381008037 0x1c2ad842b109e) (w 0x129c036401f8006 0xd401b8029044e 0x90c3bc4021800e 0x2dec490871b002e))) (q (q (w 0x16010800507fa 0x263200bc06515ce 0x1f4c43a8b6f01ea 0x1c01a827107f2) (w 0x21d2011c0370bd2 0x6e2f487d30036 0x156c00f8949002d 0xc3401185850036)) (q (w 0x217c00580370bce 0x9b40038035001a 0x386a005c007006e 0x6e43148037001e) (w 0x1c01b826d0016 0x44009400b8072 0x5cc1f4400d800e 0x156c4e7803717ca))))) (q (q (q (q (w 0x3601a800d000e 0xfa4708842915e1 0x29d420780670f1e 0x1c2ad800b09f2) (w 0x119424f8068801f 0xf403e83eb0c3e 0x11145f08453089e 0x4421885b07d2)) (q (w 0xdf425f8637001e 0xfc0038ce30ab6 0x3e01a800719c6 0xb457389490009) (w 0x1c01b855b00ca 0x1601a800f001a 0x35dc010400d804a 0x156c0068e1515ce))) (q (q (w 0x1b4c002895b000e 0x2c003800507f6 0x72c0208788800b 0x362c4800b000e) (w 0x17a40b689f916cd 0x1cc0068007006e 0x1e244fd8aee801f 0x3400580070a5e)) (q (w 0x36002800f00e6 0x2afc18282d71a19 0x1c2c480f30012 0x1403940098016) (w 0x4600e800a801f 0x26344e983411b2d 0x4140048a0d04d2 0xdc00780110002)))) (q (q (q (w 0x17a401b4009800a 0x9b4002800910ea 0xe8a004c007006e 0x6f2007c00b00aa) (w 0x5417280490912 0xda001c003000e 0xc506834b1b4e 0x41400c807d0106)) (q (w 0x1401b800f0002 0x1401b8afb0012 0x17a44cb88bc8007 0x4345658465141a) (w 0x13b422780630836 0xdc1d183f9099e 0xac00280030016 0x2bec0028009006e))) (q (q (w 0xdc1368005006e 0xdc0d28035000e 0x13cc1d14003800a 0x39ca004c0030016) (w 0x3400888c9051a 0xdc28280bb0f1e 0x1c00180050016 0x21d40828018801b)) (q (w 0x39ca007c5e904d2 0x1400580370fae 0x24000800f0006 0x9b40028037001a) (w 0xfea000c007006e 0x2c00380010da6 0x1c80350006 0x0))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h95 h96 h97 h103 h104 h110 h115
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u46 := (R u110 Z2329 110)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563851 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3964,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),Z1799,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z305,Z4054,Z305,Z305⟩,(R u18 Z1095 18),Z2100,Z3319⟩,⟨Z529,Z1288,Z2266,Z3632⟩,⟨Z668,(R Z1498 u125 125),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u115 Z952 115),(R u103 Z1880 103),Z2965⟩,⟨⟨Z347,Z4099,Z347,Z347⟩,(R u55 Z1148 55),(R u34 Z2137 34),Z3412⟩,⟨Z558,(R u82 Z1329 82),(R u110 Z2356 110),Z3706⟩,⟨(R u95 Z756 95),Z1534,(R u55 Z2704 55),Z3900⟩⟩,⟨⟨⟨Z176,Z4011,Z176,Z176⟩,(R u82 Z998 82),(R u34 Z1924 34),Z3003⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1197 32),Z2200,Z3495⟩,⟨Z614,Z1394,(R u110 Z2377 110),Z3760⟩,⟨(R u32 Z787 32),(R u32 Z1617 32),Z2755,Z3922⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4031,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1057,Z2031,Z3117⟩,⟨⟨(R Z483 u2 2),Z4149,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1248,Z2240,Z3575⟩,⟨Z638,Z1430,(R u34 (R u18 Z2557 18) 34),Z3820⟩,⟨Z814,(R u98 Z1737 98),Z2804,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3971,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z906 82),(R u34 Z1811 34),Z2912⟩,⟨⟨(R Z323 u39 39),Z4058,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1113 82),Z2109,Z3325⟩,⟨Z539,(R u18 Z1297 18),Z2270,Z3639⟩,⟨(R u110 Z701 110),(R u32 Z1503 32),(R u115 Z2678 115),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u115 Z963 115),Z1888,Z2971⟩,⟨⟨Z380,Z4116,Z380,Z380⟩,Z1161,(R u98 Z2152 98),Z3452⟩,⟨Z564,Z1344,(R u110 Z2361 110),Z3722⟩,⟨(R u95 Z767 95),Z1546,(R u55 Z2716 55),Z3907⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4015,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),(R u110 (R u98 Z1948 98) 110),Z3012⟩,⟨⟨(R u1 Z421 1),Z4134,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1205,(R (R Z2219 u111 111) u123 123),Z3510⟩,⟨Z618,(R u32 Z1400 32),Z2453,Z3764⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2773,Z3929⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1065,Z2070,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z489,Z4158,Z489,Z489⟩,Z1265,Z2250,Z3591⟩,⟨Z651,(R Z1442 u96 96),(R u98 (R u82 Z2583 82) 98),Z3833⟩,⟨(R Z824 u96 96),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2821 55) 63),Z3950⟩⟩⟩,⟨⟨⟨⟨Z88,Z3976,Z88,Z88⟩,(R u82 Z912 82),(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u103 Z333 103),Z4063,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1126,(R Z2115 u97 97),Z3335⟩,⟨Z544,(R u18 Z1305 18),Z2276,Z3651⟩,⟨(R u110 Z715 110),(R u32 Z1513 32),(R u115 Z2682 115),Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z974 18),Z1898,Z2990⟩,⟨⟨Z396,Z4121,Z396,Z396⟩,(R u95 Z1172 95),(R u110 (R u98 Z2161 98) 110),Z3462⟩,⟨Z593,(R (R Z1364 u31 31) u59 59),(R u110 Z2365 110),Z3735⟩,⟨Z779,(R Z1552 u96 96),Z2745,Z3913⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1021,(R (R (R u103 Z2006 103) u104 104) u111 111),Z3071⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,Z2224,Z3546⟩,⟨Z626,(R u32 Z1406 32),(R (R Z2460 u47 47) u64 64),Z3771⟩,⟨(R u32 Z796 32),(R u34 (R u1 Z1668 1) 34),Z2783,Z3933⟩⟩,⟨⟨⟨Z247,Z4042,Z247,Z247⟩,Z1074,Z2086,(R (R (R Z3200 u46 46) u61 61) u64 64)⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,Z1273,Z2255,Z3602⟩,⟨Z656,(R (R Z1470 u31 31) u61 61),(R u115 Z2624 115),Z3841⟩,⟨(R u18 (R u1 Z838 1) 18),(R u115 (R u103 Z1778 103) 115),(R u55 Z2863 55),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3980,(R u1 Z99 1),(R u1 Z99 1)⟩,Z934,(R Z1850 u104 104),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u103 Z342 103),Z4085,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u55 Z1136 55),(R u34 Z2125 34),Z3349⟩,⟨Z548,(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3670⟩,⟨(R (R Z748 u31 31) u47 47),Z1520,Z2699,Z3895⟩⟩,⟨⟨⟨Z159,Z4007,Z159,Z159⟩,(R u18 Z984 18),(R u34 Z1911 34),Z2995⟩,⟨⟨(R Z404 u104 104),Z4125,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u32 Z1187 32),(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨Z606,(R u95 Z1372 95),(R u110 Z2370 110),Z3741⟩,⟨(R u32 Z783 32),(R u127 (R u95 Z1597 95) 127),(R (R Z2750 u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4026,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1037,Z2025,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1229 u96 96),Z2231,Z3560⟩,⟨Z632,Z1423,(R Z2511 u51 51),Z3794⟩,⟨Z807,(R u34 Z1720 34),Z2793,Z3938⟩⟩,⟨⟨⟨Z288,Z4047,Z288,Z288⟩,(R u18 Z1087 18),Z2093,(R u110 Z3222 110)⟩,⟨⟨Z522,Z4166,Z522,Z522⟩,Z1282,Z2259,Z3616⟩,⟨Z660,(R u95 Z1475 95),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),(R u115 (R u103 Z1789 103) 115),Z2872,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3965,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z901 82),(R u34 Z1800 34),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z308,Z4055,Z308,Z308⟩,(R u82 Z1103 82),Z2102,Z3321⟩,⟨Z530,(R u18 Z1290 18),Z2267,Z3633⟩,⟨Z671,Z1500,Z2647,Z3863⟩⟩,⟨⟨⟨Z113,Z3985,Z113,Z113⟩,(R u115 Z953 115),(R u103 Z1881 103),Z2966⟩,⟨⟨Z353,Z4101,Z353,Z353⟩,Z1156,(R u98 Z2145 98),Z3434⟩,⟨Z559,(R u82 Z1332 82),(R u110 Z2357 110),Z3716⟩,⟨(R u95 Z758 95),Z1535,Z2710,Z3901⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,(R u82 Z1000 82),(R u110 (R u98 Z1936 98) 110),Z3004⟩,⟨⟨(R u1 Z414 1),Z4131,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1199 32),Z2211,Z3496⟩,⟨Z615,(R u32 Z1395 32),(R u110 Z2380 110),Z3761⟩,⟨Z788,(R u32 Z1620 32),Z2762,Z3923⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4032,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1058,(R Z2034 u39 39),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4150,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1256,Z2241,Z3578⟩,⟨Z645,Z1436,(R u34 (R u18 Z2560 18) 34),Z3821⟩,⟨Z816,(R u98 Z1739 98),Z2805,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3972,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z907 82),(R u34 Z1812 34),Z2922⟩,⟨⟨Z328,Z4060,Z328,Z328⟩,(R u82 Z1114 82),(R Z2111 u97 97),Z3327⟩,⟨Z541,(R u18 Z1299 18),Z2271,Z3641⟩,⟨Z702,(R u32 Z1504 32),(R u115 Z2679 115),Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,Z964,(R u103 Z1892 103),Z2972⟩,⟨⟨Z382,Z4117,Z382,Z382⟩,(R u95 Z1163 95),(R u110 (R u98 Z2154 98) 110),Z3456⟩,⟨Z565,Z1355,(R u110 Z2362 110),Z3724⟩,⟨(R Z772 u111 111),(R Z1547 u96 96),Z2732,Z3908⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4016,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),(R u110 (R u98 Z1949 98) 110),Z3015⟩,⟨⟨(R u1 Z423 1),Z4136,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1211,(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨Z621,(R u32 Z1401 32),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3765⟩,⟨(R u32 Z793 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2776,Z3930⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4039,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1069,Z2076,Z3177⟩,⟨⟨Z497,Z4159,Z497,Z497⟩,Z1267,Z2252,Z3593⟩,⟨Z652,Z1447,(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨(R Z827 u96 96),Z1746,(R u55 (R (R Z2829 u39 39) u51 51) 55),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3977,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z914 82),(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u103 Z335 103),Z4064,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1129,(R Z2116 u97 97),Z3337⟩,⟨Z545,(R u18 Z1306 18),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3661⟩,⟨Z718,(R u32 Z1514 32),Z2690,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z981 18),(R Z1903 u97 97),Z2991⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,(R Z1178 u119 119),Z2170,Z3463⟩,⟨Z594,(R (R Z1366 u31 31) u59 59),(R u110 Z2367 110),Z3737⟩,⟨(R u32 Z780 32),(R u127 (R u95 Z1592 95) 127),(R (R Z2747 u119 119) u125 125),Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4023,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1023,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3087⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,Z2228,Z3547⟩,⟨Z628,(R u32 Z1407 32),(R u110 Z2474 110),Z3773⟩,⟨(R u32 Z797 32),(R u34 (R u1 Z1669 1) 34),Z2787,Z3935⟩⟩,⟨⟨⟨Z262,Z4043,Z262,Z262⟩,Z1076,Z2088,(R (R (R Z3201 u46 46) u61 61) u64 64)⟩,⟨⟨Z513,Z4163,Z513,Z513⟩,Z1274,Z2256,Z3613⟩,⟨Z657,(R (R Z1471 u31 31) u61 61),(R u115 Z2630 115),Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1779 103),(R u55 Z2865 55),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3981,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z940 u51 51),Z1852,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u103 Z344 103),Z4093,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u55 Z1139 55),(R u34 Z2126 34),Z3357⟩,⟨Z551,(R u82 Z1323 82),(R u110 Z2307 110),Z3690⟩,⟨(R (R Z749 u31 31) u47 47),Z1525,Z2700,Z3896⟩⟩,⟨⟨⟨(R Z167 u2 2),Z4008,(R Z167 u2 2),(R Z167 u2 2)⟩,(R u18 Z985 18),(R u34 Z1912 34),Z2997⟩,⟨⟨(R Z405 u104 104),Z4126,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u32 Z1190 32),(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨Z608,(R u95 Z1378 95),(R u110 Z2371 110),Z3756⟩,⟨Z784,(R u127 (R u95 Z1598 95) 127),(R Z2751 u125 125),Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4027,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1038,Z2026,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4146,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1235,Z2233,Z3561⟩,⟨Z633,Z1424,(R u115 Z2525 115),Z3800⟩,⟨Z808,(R u34 (R Z1729 u2 2) 34),Z2794,Z3939⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4048,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1088 18),Z2094,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z524,Z4167,Z524,Z524⟩,Z1283,Z2261,Z3618⟩,⟨Z663,(R u95 Z1476 95),(R (R u115 Z2643 115) u119 119),Z3858⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1790 103),(R Z2885 u64 64),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z902 82),(R u34 Z1801 34),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z314,Z4056,Z314,Z314⟩,(R u82 Z1107 82),Z2103,Z3323⟩,⟨Z531,(R u18 Z1293 18),Z2268,Z3635⟩,⟨(R Z694 u46 46),(R u32 Z1501 32),(R Z2668 u51 51),Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3986,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u115 Z961 115),(R u103 Z1882 103),Z2968⟩,⟨⟨Z354,Z4114,Z354,Z354⟩,(R u95 Z1157 95),(R u110 (R u98 Z2148 98) 110),Z3437⟩,⟨Z560,Z1337,(R u110 Z2358 110),Z3718⟩,⟨Z761,Z1536,(R u55 Z2712 55),Z3902⟩⟩,⟨⟨⟨Z185,Z4013,Z185,Z185⟩,(R u82 Z1007 82),(R u98 Z1937 98),Z3007⟩,⟨⟨(R u1 Z417 1),Z4132,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1200 32),(R (R Z2217 u111 111) u123 123),Z3500⟩,⟨Z616,Z1398,(R u110 Z2381 110),Z3762⟩,⟨(R u32 Z789 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2767,Z3924⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4033,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1059,Z2064,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z486,Z4151,Z486,Z486⟩,Z1259,Z2242,Z3579⟩,⟨Z646,Z1440,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z818,(R u98 Z1740 98),(R u63 (R u55 Z2808 55) 63),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3973,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u103 Z330 103),Z4061,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1115 82),(R Z2112 u97 97),Z3328⟩,⟨Z542,(R u18 Z1302 18),Z2273,Z3642⟩,⟨(R u110 Z704 110),Z1507,(R u115 Z2680 115),Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,Z970,(R u103 Z1893 103),Z2978⟩,⟨⟨Z384,Z4119,Z384,Z384⟩,(R u95 Z1166 95),(R u98 Z2157 98),Z3458⟩,⟨Z588,(R Z1362 u31 31),(R u110 Z2363 110),Z3730⟩,⟨Z777,(R Z1549 u96 96),Z2733,Z3909⟩⟩,⟨⟨⟨Z194,Z4017,Z194,Z194⟩,(R u82 Z1011 82),(R u103 Z1997 103),Z3016⟩,⟨⟨(R u1 Z426 1),Z4137,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,(R (R Z2222 u111 111) u123 123),Z3524⟩,⟨Z622,Z1403,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3767⟩,⟨(R u32 Z794 32),(R u34 (R u1 Z1663 1) 34),Z2781,Z3931⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4040,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1070,Z2077,(R (R (R Z3198 u46 46) u61 61) u64 64)⟩,⟨⟨Z498,Z4160,Z498,Z498⟩,Z1268,Z2253,Z3595⟩,⟨Z653,Z1453,(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1769 u39 39) u51 51),Z2859,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3978,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),Z2947⟩,⟨⟨(R u103 Z336 103),Z4081,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1130,Z2117,Z3339⟩,⟨Z546,(R u82 Z1316 82),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3663⟩,⟨Z724,(R u32 Z1515 32),Z2691,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z982 18),Z1905,Z2992⟩,⟨⟨(R Z401 u104 104),Z4123,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1182,Z2174,Z3465⟩,⟨Z599,(R (R Z1367 u31 31) u59 59),(R u110 Z2368 110),Z3738⟩,⟨Z781,(R u127 (R u95 Z1594 95) 127),(R (R Z2748 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1025,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1224,Z2229,Z3553⟩,⟨Z630,(R u32 Z1412 32),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3774⟩,⟨Z804,(R u34 Z1714 34),Z2788,Z3936⟩⟩,⟨⟨⟨Z275,Z4045,Z275,Z275⟩,(R u18 Z1077 18),Z2089,(R u110 Z3220 110)⟩,⟨⟨Z518,Z4164,Z518,Z518⟩,Z1277,Z2257,Z3614⟩,⟨Z658,(R (R Z1473 u31 31) u61 61),(R u115 Z2636 115),Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),(R u115 Z1780 115),(R u55 Z2866 55),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 Z950 115),(R Z1873 u39 39),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u103 Z345 103),Z4095,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u55 Z1142 55),(R u34 Z2131 34),Z3384⟩,⟨Z554,(R u82 Z1325 82),(R u110 Z2311 110),Z3697⟩,⟨(R (R Z750 u31 31) u47 47),Z1532,(R u55 Z2701 55),Z3897⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,Z995,(R u34 Z1917 34),Z2998⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,(R u32 Z1191 32),(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨Z612,(R u95 Z1384 95),(R u110 Z2374 110),Z3758⟩,⟨(R u32 Z785 32),(R u127 (R u95 Z1599 95) 127),(R (R Z2752 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4029,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1046,Z2028,Z3111⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,Z1236,Z2235,Z3572⟩,⟨Z634,Z1428,(R Z2539 u97 97),Z3813⟩,⟨Z810,(R u98 Z1735 98),Z2795,Z3940⟩⟩,⟨⟨⟨Z300,Z4049,Z300,Z300⟩,(R u18 Z1089 18),Z2096,Z3317⟩,⟨Z525,Z1285,Z2262,Z3619⟩,⟨Z664,Z1478,(R (R u115 Z2644 115) u123 123),Z3859⟩,⟨(R u18 Z890 18),(R u115 (R u103 Z1791 103) 115),Z2898,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z903 82),(R u34 Z1810 34),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z317,Z4057,Z317,Z317⟩,(R u82 Z1109 82),Z2106,Z3324⟩,⟨Z532,(R u18 Z1296 18),Z2269,Z3637⟩,⟨(R Z695 u46 46),(R u32 Z1502 32),(R Z2670 u51 51),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3989,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u115 Z962 115),Z1886,Z2969⟩,⟨⟨Z363,Z4115,Z363,Z363⟩,(R u95 Z1160 95),(R u98 Z2151 98),Z3439⟩,⟨Z562,Z1341,(R u110 Z2359 110),Z3719⟩,⟨(R u95 Z764 95),Z1545,(R u55 Z2713 55),Z3904⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4014,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1008 82),(R u98 Z1938 98),Z3010⟩,⟨⟨(R u1 Z420 1),Z4133,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1202 32),(R Z2218 u111 111),Z3505⟩,⟨Z617,(R u32 Z1399 32),Z2435,Z3763⟩,⟨Z790,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2768,Z3926⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1064,Z2065,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z488,Z4152,Z488,Z488⟩,Z1260,Z2247,Z3589⟩,⟨Z650,(R Z1441 u96 96),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z821,(R u98 Z1742 98),(R u63 (R u55 Z2815 55) 63),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3974,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z910 82),(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z331,Z4062,Z331,Z331⟩,(R u82 Z1120 82),(R Z2114 u97 97),Z3333⟩,⟨Z543,(R u18 Z1303 18),Z2275,Z3644⟩,⟨(R u110 Z706 110),Z1510,(R u115 Z2681 115),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z971 18),(R u103 Z1894 103),Z2989⟩,⟨⟨Z387,Z4120,Z387,Z387⟩,(R u95 Z1169 95),(R u110 (R u98 Z2160 98) 110),Z3460⟩,⟨Z590,(R (R Z1363 u31 31) u59 59),(R u110 Z2364 110),Z3733⟩,⟨Z778,(R Z1550 u96 96),Z2736,Z3911⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4018,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1012 82),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3017⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,Z2223,Z3525⟩,⟨Z624,Z1404,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3769⟩,⟨Z795,(R u34 (R u1 Z1666 1) 34),Z2782,Z3932⟩⟩,⟨⟨⟨Z244,Z4041,Z244,Z244⟩,Z1072,Z2080,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4161,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1271,Z2254,Z3596⟩,⟨Z654,(R (R Z1469 u31 31) u61 61),(R u115 Z2623 115),Z3840⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1777 103),(R u55 Z2862 55),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3979,(R u1 Z92 1),(R u1 Z92 1)⟩,Z917,(R u98 Z1841 98),Z2958⟩,⟨⟨(R u103 Z341 103),Z4083,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u55 Z1133 55),(R u34 Z2119 34),Z3341⟩,⟨Z547,(R u82 Z1319 82),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3665⟩,⟨(R (R Z747 u31 31) u47 47),(R u32 Z1516 32),Z2692,Z3881⟩⟩,⟨⟨⟨Z139,Z4004,Z139,Z139⟩,(R u18 Z983 18),(R u34 Z1906 34),Z2994⟩,⟨⟨(R Z403 u104 104),Z4124,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u32 Z1184 32),(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨Z600,(R u95 Z1368 95),(R u110 Z2369 110),Z3739⟩,⟨Z782,(R u127 (R u95 Z1595 95) 127),(R Z2749 u119 119),Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4025,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1032,(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4144,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1227,Z2230,Z3559⟩,⟨Z631,(R u32 Z1413 32),Z2488,Z3793⟩,⟨Z805,(R u34 Z1719 34),Z2789,Z3937⟩⟩,⟨⟨⟨Z287,Z4046,Z287,Z287⟩,(R u18 Z1082 18),Z2091,Z3221⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,Z1280,Z2258,Z3615⟩,⟨Z659,(R u95 Z1474 95),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,(R u55 Z2869 55),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,(R Z1875 u39 39),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u103 Z346 103),Z4097,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u55 Z1145 55),(R u34 Z2132 34),Z3385⟩,⟨Z556,(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3703⟩,⟨Z755,Z1533,(R u55 Z2703 55),Z3899⟩⟩,⟨⟨⟨Z175,Z4010,Z175,Z175⟩,(R u82 Z997 82),(R u34 Z1918 34),Z3001⟩,⟨⟨(R u1 Z408 1),Z4129,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1196 32),Z2198,Z3493⟩,⟨Z613,(R Z1391 u123 123),(R u110 Z2375 110),Z3759⟩,⟨Z786,(R (R u95 Z1600 95) u96 96),Z2753,Z3920⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4030,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1053,Z2029,Z3113⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,Z1247,Z2236,Z3574⟩,⟨Z637,Z1429,(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨Z812,(R u98 Z1736 98),Z2802,Z3942⟩⟩,⟨⟨⟨Z302,Z4051,Z302,Z302⟩,(R u18 Z1094 18),Z2097,Z3318⟩,⟨Z528,Z1286,Z2265,Z3620⟩,⟨Z667,(R u95 Z1484 95),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3860⟩,⟨(R u18 Z894 18),(R u115 Z1792 115),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
