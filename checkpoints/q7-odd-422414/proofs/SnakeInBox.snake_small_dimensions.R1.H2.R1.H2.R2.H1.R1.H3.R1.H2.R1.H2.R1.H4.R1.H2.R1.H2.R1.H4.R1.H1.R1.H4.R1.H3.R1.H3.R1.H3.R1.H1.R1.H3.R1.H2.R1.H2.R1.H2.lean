import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2519689 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12886392896) (lf 90119) (lf 90119)) (lf 106113677861009) (lf 15638077641) (lf 7852417075)) (node (node (lf 43433863553039) (lf 16912449637) (lf 43433863553039) (lf 43433863553039)) (lf 102816082649227) (lf 123709085573265) (lf 3522841)) (node (lf 1237015) (lf 132504104607889) (lf 1810525) (lf 3473761)) (node (lf 85837127663781805736230924) (lf 139101174472891) (lf 136905372803241) (lf 12215091228))) (node (node (node (lf 9597689991) (lf 12483076154) (lf 9597689991) (lf 9597689991)) (lf 1482915) (lf 129207314800843) (lf 16980599019)) (node (lf 113810124955787) (lf 12684992683) (lf 6107586579) (lf 3162407)) (node (lf 10671546503) (lf 3825639475) (lf 139103053766861) (lf 3457393)) (node (lf 1288047087694594070) (lf 1581121) (lf 68727060930667) (lf 102265185058846))) (node (node (node (lf 5033271307) (lf 13825065027) (lf 5033271307) (lf 5033271307)) (lf 12282355879) (lf 14027432077) (lf 139104127525053)) (node (lf 114909770817679) (lf 97318524477583) (lf 14094483606) (lf 3506491)) (node (lf 32437539397643) (lf 35737953542169) (lf 193520556802128) (lf 10939924496)) (node (lf 53328528793629) (lf 630851) (lf 9298240007368016167116) (lf 12482723875))) (node (node (node (lf 9887797121270329483274) (lf 15369715802) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15637749897) (lf 62127843434573) (lf 3350935)) (node (lf 14161191059) (lf 62126769446957) (lf 1117015867118911640) (lf 3342663)) (node (lf 120407060603019) (lf 1126003273486385306) (lf 15637995687) (lf 95667712540696)) (node (lf 53330676293649) (lf 1695943) (lf 1657386792527921232) (lf 2031779)))) (node (node (node (node (lf 1204359) (lf 15033876576) (lf 1204359) (lf 1204359)) (lf 8265006124671624741008) (lf 15638012041) (lf 6644457523)) (node (node (lf 43432789794823) (lf 138554169589866) (lf 43432789794823) (lf 43432789794823)) (lf 6862972516324592599178) (lf 132505178579089) (lf 3522845)) (node (lf 87421443301523) (lf 8855301943827497320592) (lf 53332555816989) (lf 3178857)) (node (lf 121508719763613) (lf 139100906021037) (lf 1630362445917470794) (lf 113260167282716))) (node (node (node (lf 11208351879) (lf 16644522042) (lf 11208351879) (lf 11208351879)) (lf 1482925) (lf 981897982156300426) (lf 16846250171)) (node (lf 113811198697607) (lf 15906250925) (lf 1745107) (lf 3162411)) (node (lf 31337759301653) (lf 12148170901) (lf 123709890928797) (lf 3252619)) (node (lf 88521357615247) (lf 106115557105825) (lf 110016382146554406048989228) (lf 119857371365406))) (node (node (node (lf 5033385995) (lf 16107044931) (lf 5033385995) (lf 5033385995)) (lf 1384489) (lf 8707854109071898132620) (lf 1139548160517701820)) (node (lf 6493974569610265067656) (lf 1071953480082866342) (lf 1843401) (lf 3375425)) (node (lf 32437673615371) (lf 1414163272303001642) (lf 1585320401323032608) (lf 105562780467216)) (node (lf 35736342749201) (lf 1745097) (lf 9298240007367613317292) (lf 548899))) (node (node (node (lf 95118293049483) (lf 138553095848026) (lf 95118293049483) (lf 95118293049483)) (lf 58827026571307) (lf 53331750412305) (lf 3547567)) (node (lf 12013756563) (lf 132503030849709) (lf 1558296054712647706) (lf 3408207)) (node (lf 102815008776331) (lf 35738222026797) (lf 130857454813350) (lf 113259898847256)) (node (lf 123705863954589) (lf 1646665) (lf 132507057856721) (lf 105564793733166)))) (node (node (node (node (lf 1335443) (lf 16107618416) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 58829174300683) (lf 139104933028053)) (node (lf 113809185431691) (lf 3288703019) (lf 132506252353681) (lf 3490079)) (node (lf 10671562903) (lf 3959840787) (lf 68725987057741) (lf 3359083)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 138004616012003) (lf 128653330300956))) (node (node (node (lf 13356032135) (lf 119859653066816) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 7315628109) (lf 1711436585663037532)) (node (lf 7600842263877932630150) (lf 8707709976289488486540) (lf 2007253) (lf 3408175)) (node (lf 84122774184073) (lf 16443154581) (lf 139103053717661) (lf 3375485)) (node (lf 87971601793174) (lf 106115489988768) (lf 132507057873069) (lf 128653464518686))) (node (node (node (lf 13624254603) (lf 123159127523406) (lf 13624254603) (lf 13624254603)) (lf 7046832169) (lf 1504246261309030414) (lf 2048238)) (node (lf 7674638256168252850312) (lf 1450033) (lf 1646745) (lf 3522881)) (node (lf 85232590957988797898440714) (lf 103916399648939) (lf 860261) (lf 123154966773776)) (node (lf 35736342732825) (lf 1876181) (lf 16175194287) (lf 14630469667))) (node (node (node (lf 112710479126669) (lf 131956428636256) (lf 112710479126669) (lf 112710479126669)) (lf 58827831861259) (lf 62128917192721) (lf 3244301)) (node (lf 10182981059645284720658) (lf 132504104607919) (lf 121510733439131) (lf 3359067)) (node (lf 120409073868939) (lf 68723570860061) (lf 1908841) (lf 128653061865496)) (node (lf 106113677910161) (lf 7047094345) (lf 1085498367919587536) (lf 123156980039726)))) (node (node (node (node (lf 2617368583) (lf 12482797626) (lf 2617368583) (lf 2617368583)) (lf 368681) (lf 113813212455051) (lf 1117027413064843444)) (node (lf 96217938927759) (lf 7315267629) (lf 8855446076609906933904) (lf 3227941)) (node (lf 100615985488019) (lf 819754100241744018) (lf 139103322218715) (lf 3342701)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 9224444023324234498218) (lf 10603487262))) (node (node (node (lf 900812294652502150) (lf 128655746220096) (lf 900812294652502150) (lf 900812294652502150)) (lf 100616656707719) (lf 15906480331) (lf 139105067245757)) (node (lf 82209907429036952849072136) (lf 1360113478899417102) (lf 1728711) (lf 3211577)) (node (lf 720660063086346376) (lf 12282380438) (lf 9298167940976811278492) (lf 3383707)) (node (lf 1318945) (lf 614467) (lf 139104396091597) (lf 11677319203))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (lf 11342766217) (lf 1071971074416623758) (lf 3227907)) (node (lf 5570256915) (lf 62125695688745) (lf 16711852185) (lf 3227973)) (node (lf 120407194837147) (lf 138001260044443) (lf 1941733) (lf 138548129792016)) (node (lf 53330676293661) (lf 1468213065706651654) (lf 1958095) (lf 15704809578))) (node (node (node (lf 1171471) (lf 16107044965) (lf 1171471) (lf 1171471)) (lf 102816082665643) (lf 123709085573321) (lf 3522833)) (node (lf 99516339658901) (lf 132503030833297) (lf 990912328639266970) (lf 3318163)) (node (lf 33537051025421) (lf 95509714816837451367415836) (lf 16175145161) (lf 86871887822876)) (node (lf 106113677893785) (lf 1646791) (lf 958563) (lf 131953073193006))))) (node (node (node (node (node (lf 548871) (lf 1491011) (lf 548871) (lf 548871)) (lf 123708011454609) (lf 14027399305) (lf 811091)) (node (node (lf 25840603750411) (lf 16913309820) (lf 25840603750411) (lf 25840603750411)) (lf 129205167055019) (lf 132505178595473) (lf 3244315)) (node (lf 17044108140563) (lf 7084346957107568115856) (lf 53332555817045) (lf 3490145)) (node (lf 121506840682651) (lf 103916399665309) (lf 9150666052578913616040) (lf 102265050841116))) (node (node (node (lf 11208302727) (lf 15369453626) (lf 11208302727) (lf 11208302727)) (lf 1417385) (lf 120410416439435) (lf 16980599003)) (node (lf 113811198697611) (lf 15906218155) (lf 14698586323) (lf 3211559)) (node (lf 12282224791) (lf 4094107701) (lf 121510733389981) (lf 3482023)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 62129722712109) (lf 105563719991326))) (node (node (node (lf 1812062219) (lf 14630469699) (lf 1812062219) (lf 1812062219)) (lf 11745419399) (lf 15906611405) (lf 1139548161054703836)) (node (lf 114910844559503) (lf 131403519221927) (lf 1843413) (lf 3522875)) (node (lf 50031738724379) (lf 35737953443865) (lf 193520556802080) (lf 95667175669776)) (node (lf 18144022437905) (lf 696387) (lf 9298240007368016167084) (lf 12483584058))) (node (node (node (lf 9887797121271134789642) (lf 128657491050586) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1044931881915957384) (lf 53331750412361) (lf 3416479)) (node (lf 10403111059) (lf 62126769446953) (lf 1794139) (lf 3424585)) (node (lf 120409073885339) (lf 1126002723126591642) (lf 15235342503) (lf 12215058456)) (node (lf 88521357631641) (lf 13893165191) (lf 1657386792527921200) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 1491045) (lf 1335431) (lf 1335431)) (lf 8265006124671490523280) (lf 1663051) (lf 2007157)) (node (node (lf 43433863667727) (lf 16644964464) (lf 43433863667727) (lf 43433863667727)) (lf 8633859947400709554314) (lf 132506252353737) (lf 3359007)) (node (lf 10268893331) (lf 8855301943827497287824) (lf 68725718605853) (lf 3211625)) (node (lf 103914386137229) (lf 139100906021021) (lf 1630362445917470762) (lf 119857237147676))) (node (node (node (lf 13355835527) (lf 138550948364346) (lf 13355835527) (lf 13355835527)) (lf 1876141) (lf 1053955576194228362) (lf 16846119099)) (node (lf 113811198828687) (lf 12684992653) (lf 14832804051) (lf 3244331)) (node (lf 31337759301641) (lf 16443154611) (lf 139103322218701) (lf 3449251)) (node (lf 88521357582479) (lf 106115489988768) (lf 110016824868412175078228012) (lf 123155906297886))) (node (node (node (lf 9597722763) (lf 2031683) (lf 9597722763) (lf 9597722763)) (lf 3825541159) (lf 1695823) (lf 9335178535360133824700)) (node (lf 7674566190327676371080) (lf 1071953480082866318) (lf 2040033) (lf 3408193)) (node (lf 50029859659787) (lf 1414163272303001626) (lf 15101206689) (lf 9664225296)) (node (lf 53328528793617) (lf 1876169) (lf 16175194347) (lf 1335363))) (node (node (node (lf 112710479093899) (lf 15033213024) (lf 112710479093899) (lf 112710479093899)) (lf 58827831877675) (lf 62127843434513) (lf 3383707)) (node (lf 14161240211) (lf 106114751783081) (lf 1558296054712582170) (lf 3457359)) (node (lf 120407194820747) (lf 35738222026781) (lf 127558517047462) (lf 119856968712216)) (node (lf 88521357598865) (lf 5436416071) (lf 132507057856689) (lf 11677491246)))) (node (node (node (node (lf 89070240874630) (lf 2031798) (lf 89070240874630) (lf 89070240874630)) (lf 1400995) (lf 99739700883462732043010058) (lf 139104933028021)) (node (lf 87420906365063) (lf 4094009387) (lf 8855446076609906966728) (lf 3522847)) (node (lf 100615582834823) (lf 102816619602099) (lf 68725987057693) (lf 3391851)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 138004481728715) (lf 131951865233436))) (node (node (node (lf 40133852209159) (lf 123158187999296) (lf 40133852209159) (lf 40133852209159)) (lf 1324080283297005574) (lf 7315496973) (lf 1711436585663037500)) (node (lf 7600842271574514024582) (lf 1433647) (lf 1745045) (lf 3457327)) (node (lf 10805780631) (lf 1098981675319574676) (lf 139103053652125) (lf 3391869)) (node (lf 87971601793166) (lf 12953452704) (lf 139104127639757) (lf 131951999451166))) (node (node (node (lf 10403045515) (lf 13825253454) (lf 10403045515) (lf 10403045515)) (lf 3825541129) (lf 1504245711217672206) (lf 3162371)) (node (lf 7674638256168252833928) (lf 35737416622125) (lf 2039961) (lf 3547567)) (node (lf 87421711769747) (lf 103916399648923) (lf 893029) (lf 128652524994576)) (node (lf 53328528777241) (lf 125358554317000) (lf 1958123) (lf 14631067738))) (node (node (node (lf 112711552868493) (lf 16644833376) (lf 112711552868493) (lf 112711552868493)) (lf 90067113590792198824411146) (lf 123709085573325) (lf 3293453)) (node (lf 10182981059645553156114) (lf 132503030849681) (lf 138003407855819) (lf 3391835)) (node (lf 6862900449933387776138) (lf 68723839311925) (lf 62129453998121) (lf 131951596797976)) (node (lf 123705863954577) (lf 7047028745) (lf 1085498367919587504) (lf 11677769774)))) (node (node (node (node (lf 4764852231) (lf 113262180548666) (lf 4764852231) (lf 4764852231)) (lf 10773348927599370633250) (lf 129207314784459) (lf 1135041811574325428)) (node (lf 113810124972175) (lf 7315365933) (lf 8855446076609772716176) (lf 3260709)) (node (lf 10671546515) (lf 837768498751226002) (lf 123709890977949) (lf 3285391)) (node (lf 1302559) (lf 7084401006900703232156) (lf 9224444023324234301610) (lf 10940039198))) (node (node (node (lf 1138699) (lf 131954281152576) (lf 1138699) (lf 1138699)) (lf 12282306727) (lf 13758980237) (lf 139105067180221)) (node (lf 97316511015053) (lf 1360113478899384334) (lf 1728663) (lf 3359035)) (node (lf 1269787) (lf 100617260679318) (lf 9298154428528259072156) (lf 83572547584016)) (node (lf 18144022470681) (lf 680003) (lf 139104396091565) (lf 11678277678))) (node (node (node (lf 13624369291) (lf 16644685902) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 1071970524325265550) (lf 3260675)) (node (lf 10134659219) (lf 35737416622097) (lf 16711950537) (lf 3293509)) (node (lf 102814874558611) (lf 846779546229620890) (lf 2007269) (lf 85772107743256)) (node (lf 35736342700049) (lf 13893181639) (lf 1958063) (lf 16107044899))) (node (node (node (lf 43431850270727) (lf 16108003440) (lf 43431850270727) (lf 43431850270727)) (lf 129204361732267) (lf 132505178595529) (lf 3277077)) (node (lf 117108525703317) (lf 106114751733905) (lf 1126020867820241050) (lf 3375457)) (node (lf 51129237069837) (lf 106115557187765) (lf 16175145129) (lf 10469269532)) (node (lf 106113677893777) (lf 15638012103) (lf 958547) (lf 16644423726))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825917006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8264866511433774596240) (lf 1908937) (lf 811059)) (node (node (lf 43432789794827) (lf 131957099724906) (lf 43432789794827) (lf 43432789794827)) (lf 129204361715851) (lf 132506252353741) (lf 3293467)) (node (lf 17044108140551) (lf 8855301943827497320616) (lf 53332555817037) (lf 3514795)) (node (lf 86322065875085) (lf 139100906021045) (lf 1925227) (lf 105563585773596))) (node (node (node (lf 13355786375) (lf 128655343566906) (lf 13355786375) (lf 13355786375)) (lf 1482921) (lf 129206509461643) (lf 16980598971)) (node (lf 96217938911367) (lf 12685025453) (lf 14698569875) (lf 3309863)) (node (lf 12282159239) (lf 7852204085) (lf 139103053766813) (lf 3506545)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 68727060930637) (lf 10603749406))) (node (node (node (lf 2885804043) (lf 15033172035) (lf 2885804043) (lf 2885804043)) (lf 12282290311) (lf 14832738445) (lf 1139548161054703804)) (node (lf 114910844559501) (lf 96218744414351) (lf 2040021) (lf 3277117)) (node (lf 32437673615379) (lf 1405154423310975000) (lf 1585320401323032608) (lf 12214992912)) (node (lf 35736342749209) (lf 11953940565911115726914) (lf 8855504637150434525356) (lf 12885426211))) (node (node (node (lf 86321394720907) (lf 131956025983066) (lf 86321394720907) (lf 86321394720907)) (lf 1400875) (lf 62127843434569) (lf 3482023)) (node (lf 12013723795) (lf 62126769446929) (lf 50033349713947) (lf 3162443)) (node (lf 102815008776339) (lf 1548349) (lf 16040648871) (lf 102264782405656)) (node (lf 88521357631633) (lf 13893165191) (lf 1657386792527724592) (lf 12215238702)))) (node (node (node (node (lf 1204363) (lf 1876150) (lf 1204363) (lf 1204363)) (lf 319523) (lf 58829979639883) (lf 8389566549)) (node (node (lf 87420906365067) (lf 138554572243056) (lf 87420906365067) (lf 87420906365067)) (lf 8633913990596238000266) (lf 123709085524113) (lf 3408159)) (node (lf 87421443301511) (lf 8855301943827363070096) (lf 68725987057749) (lf 3309929)) (node (lf 121508719730829) (lf 106115557138589) (lf 1630362445917274154) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (lf 1876149) (lf 1053962173263995018) (lf 1135045110511911098)) (node (lf 6420178585566483398790) (lf 15906349229) (lf 16443416787) (lf 3309867)) (node (lf 10330320810210796666888) (lf 12685058197) (lf 123709890863261) (lf 3187075)) (node (lf 87421577519247) (lf 12953551024) (lf 139104396091627) (lf 10604027934))) (node (node (node (lf 10403029131) (lf 16912449603) (lf 10403029131) (lf 10403029131)) (lf 7046766631) (lf 1504246261309063238) (lf 1139544861982818492)) (node (lf 7674638247921714299016) (lf 1071953480082833550) (lf 1843353) (lf 3473729)) (node (lf 50031738740763) (lf 1414163272302936090) (lf 123709823778976) (lf 113259361976336)) (node (lf 53330676293663) (lf 1745101) (lf 1974511) (lf 13825064995))) (node (node (node (lf 112711552835723) (lf 15369764960) (lf 112711552835723) (lf 112711552835723)) (lf 58827831894059) (lf 62128917192781) (lf 3178765)) (node (lf 14161436819) (lf 132503030849705) (lf 1558295504352788506) (lf 3490127)) (node (lf 120409073901723) (lf 68723839311931) (lf 130857454583974) (lf 123155503644696)) (node (lf 106113677910169) (lf 7047028807) (lf 132507057660081) (lf 113261375242286)))) (node (node (node (node (lf 4764803079) (lf 16912924796) (lf 4764803079) (lf 4764803079)) (lf 1466531) (lf 120410416455883) (lf 136905641074869)) (node (lf 96216999387271) (lf 7315234859) (lf 8265082710607389065360) (lf 3178789)) (node (lf 10268893319) (lf 100617462112403) (lf 123709890978005) (lf 3539307)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 138004481728683) (lf 16644276252))) (node (node (node (lf 84122371432583) (lf 12885729344) (lf 84122371432583) (lf 84122371432583)) (lf 100617059377319) (lf 14027432139) (lf 1711436585662906428)) (node (lf 1187857) (lf 26941189349391) (lf 16443482325) (lf 3506479)) (node (lf 10805780629) (lf 100617327796375) (lf 8265136760400524181660) (lf 3416479)) (node (lf 87971601760398) (lf 106115489988768) (lf 139104127639725) (lf 16644292638))) (node (node (node (lf 11476787339) (lf 15369617486) (lf 11476787339) (lf 11476787339)) (lf 7046897705) (lf 1071971074416656582) (lf 3187075)) (node (lf 1204243) (lf 62125695688749) (lf 16711950549) (lf 3178821)) (node (lf 87421711769739) (lf 138001394393267) (lf 1876195) (lf 131951059927056)) (node (lf 35736342732817) (lf 1630279) (lf 16040943823) (lf 15033172003))) (node (node (node (lf 112711552966797) (lf 138553498501216) (lf 112711552966797) (lf 112711552966797)) (lf 90068884478223274941366282) (lf 132505178595533) (lf 3457297)) (node (lf 86321931657363) (lf 106114751766673) (lf 120410684874907) (lf 3490139)) (node (lf 8043618172539877081226) (lf 68723839311917) (lf 1621353596925313064) (lf 16644243480)) (node (lf 123708011454623) (lf 12101532530700077023240) (lf 1085498367919390896) (lf 15369355310)))) (node (node (node (node (lf 2617434119) (lf 119859250413626) (lf 2617434119) (lf 2617434119)) (lf 1384611) (lf 120410282221707) (lf 16712114409)) (node (lf 113811198713999) (lf 7315234829) (lf 1728595) (lf 3309861)) (node (lf 12282159251) (lf 837769598262853778) (lf 139103053766869) (lf 3375473)) (node (lf 18144022454287) (lf 9298010295745849426076) (lf 9224444022773874507946) (lf 95668115193886))) (node (node (node (lf 1812045835) (lf 16644571200) (lf 1812045835) (lf 1812045835)) (lf 11342766215) (lf 14832771277) (lf 139104664527037)) (node (lf 97316511015049) (lf 1360112928808026126) (lf 1630359) (lf 3391803)) (node (lf 32437673631771) (lf 12282282134) (lf 9298167940976408625308) (lf 85771570872336)) (node (lf 18144022470673) (lf 811075) (lf 132507057627309) (lf 1490979))) (node (node (node (lf 13624500363) (lf 138552290541646) (lf 13624500363) (lf 13624500363)) (lf 11879653513) (lf 1712209) (lf 3293443)) (node (lf 10403094675) (lf 62126769446959) (lf 15101141145) (lf 3342661)) (node (lf 120407060603027) (lf 1126003273486450858) (lf 15638225063) (lf 86871619387416)) (node (lf 53328528744465) (lf 13893181639) (lf 16040714415) (lf 16107462768))) (node (node (node (lf 25840603766799) (lf 2031717) (lf 25840603766799) (lf 25840603766799)) (lf 102815948431499) (lf 114912858284177) (lf 3293461)) (node (lf 954848893111279762) (lf 132504104607913) (lf 1126020867820175514) (lf 3408225)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 16712016073) (lf 10940022812)) (node (lf 123705863938193) (lf 13490512009) (lf 958515) (lf 138550143057966))))) (node (node (node (node (node (lf 1138823) (lf 14631223386) (lf 1138823) (lf 1138823)) (lf 8265006124671624773784) (lf 1646729) (lf 679987)) (node (node (lf 25840603750407) (lf 16644915306) (lf 25840603750407) (lf 25840603750407)) (lf 129205167022219) (lf 123709085556881) (lf 3391773)) (node (lf 1252013892092182534) (lf 8855234388183685070992) (lf 68725987057755) (lf 3539297)) (node (lf 103914386186389) (lf 103916399599773) (lf 59930564976683) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 131953878499386) (lf 10134610055) (lf 10134610055)) (lf 1876137) (lf 129207314768011) (lf 16846250203)) (node (lf 113810124955783) (lf 11879686285) (lf 119860996235410) (lf 3326247)) (node (lf 1253401) (lf 12685058227) (lf 139103322218709) (lf 3539313)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 68727060930605) (lf 113260301500446))) (node (node (node (lf 2885902347) (lf 15704342595) (lf 2885902347) (lf 2885902347)) (lf 6715398561535624495238) (lf 15906480269) (lf 1139548161054572732)) (node (lf 114910844690577) (lf 131403384971407) (lf 1745049) (lf 3350935)) (node (lf 50029859659795) (lf 1531963) (lf 193520556703776) (lf 102264245534736)) (node (lf 53328528793625) (lf 1679561) (lf 9298226494919463764140) (lf 12886237248))) (node (node (node (lf 112709673787531) (lf 16644784218) (lf 112709673787531) (lf 112709673787531)) (lf 32438747504683) (lf 62128917192783) (lf 3514795)) (node (lf 14161207443) (lf 106114751783085) (lf 1558296054712647754) (lf 3359055)) (node (lf 120407194820755) (lf 35738222026805) (lf 130857454813382) (lf 105563317338136)) (node (lf 106113677910173) (lf 1630343) (lf 1657386792259289136) (lf 102266258800686)))) (node (node (node (node (lf 1335435) (lf 15704965226) (lf 1335435) (lf 1335435)) (lf 352291) (lf 50033081278475) (lf 8389566517)) (node (node (lf 96216999387275) (lf 16913465468) (lf 96216999387275) (lf 96216999387275)) (lf 1417261) (lf 132505178546321) (lf 3473695)) (node (lf 100615985504407) (lf 1466419) (lf 53332555767837) (lf 3342697)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 1630361895557480490) (lf 15369207836))) (node (node (node (lf 13355901063) (lf 113262583201856) (lf 13355901063) (lf 13355901063)) (lf 1026919682631073954) (lf 1679437) (lf 2072701)) (node (lf 7600770206283894702214) (lf 15906218125) (lf 1810645) (lf 3359023)) (node (lf 10330428900450345598984) (lf 16443220149) (lf 139103322218653) (lf 3219847)) (node (lf 720663361889681550) (lf 12953551008) (lf 132507057873101) (lf 15369224222))) (node (node (node (lf 11476770955) (lf 119860592590926) (lf 11476770955) (lf 11476770955)) (lf 3825606697) (lf 1504246261309063182) (lf 2056431)) (node (lf 7674638256168252850316) (lf 1071952929991475342) (lf 2040009) (lf 3506497)) (node (lf 85231410240267290920763402) (lf 1414162721943142426) (lf 128658163130530) (lf 119856431841296)) (node (lf 18143888220177) (lf 1876173) (lf 16175194319) (lf 13825761358))) (node (node (node (lf 95118293082253) (lf 128657893703776) (lf 95118293082253) (lf 95118293082253)) (lf 58827026554891) (lf 62128917192777) (lf 3195149)) (node (lf 1220629) (lf 106114751783057) (lf 138003542139091) (lf 3539279)) (node (lf 120409073868947) (lf 68723570860085) (lf 130857051930790) (lf 15369175064)) (node (lf 123705863954585) (lf 4899528713) (lf 132506789224625) (lf 119858445107246)))) (node (node (node (node (lf 1543626759) (lf 105565599039546) (lf 1543626759) (lf 1543626759)) (lf 1859747) (lf 129206509478091) (lf 1135043461982748852)) (node (lf 113809185431687) (lf 4094042157) (lf 8855446076609906966672) (lf 3195173)) (node (lf 12282175639) (lf 102816619585683) (lf 123709890977997) (lf 3244397)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 9224444023324234498250) (lf 138548935098396))) (node (node (node (lf 92919001391241) (lf 15369502784) (lf 92919001391241) (lf 92919001391241)) (lf 11745435815) (lf 14832738507) (lf 1711436585126035516)) (node (lf 82209907429036952849072140) (lf 1360113478899417126) (lf 14832803989) (lf 3522863)) (node (lf 10268876937) (lf 12282380454) (lf 9298167940976811344028) (lf 3539325)) (node (lf 87421510402190) (lf 581699) (lf 130307900154029) (lf 138549069316126))) (node (node (node (lf 13624270987) (lf 128656685744206) (lf 13624270987) (lf 13624270987)) (lf 11879653543) (lf 1071971074416656526) (lf 3195139)) (node (lf 1812127763) (lf 35737416622121) (lf 15101239449) (lf 3195205)) (node (lf 102815008792731) (lf 138001260109979) (lf 1908965) (lf 16644177936)) (node (lf 53328528777233) (lf 43435608825863) (lf 16040943791) (lf 15033720928))) (node (node (node (lf 918828891648401546) (lf 15705350250) (lf 918828891648401546) (lf 918828891648401546)) (lf 90068884532266470469812234) (lf 114912858316945) (lf 3490065)) (node (lf 99516339626131) (lf 132504104607917) (lf 1126020867820241098) (lf 3539291)) (node (lf 1286173) (lf 68723839311901) (lf 16712081641) (lf 138548666662936)) (node (lf 88521223381137) (lf 14027399367) (lf 1085498367650955440) (lf 128654538260526)))) (node (node (node (node (lf 4764917767) (lf 123157785346106) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 129206375243915) (lf 16712106216)) (node (lf 96217938911371) (lf 11879686315) (lf 6107603027) (lf 3326245)) (node (lf 100615985488007) (lf 1482805) (lf 121510733455517) (lf 3408241)) (node (lf 17044242358287) (lf 9298023808193998979228) (lf 1941613) (lf 12215107614))) (node (node (node (lf 2885787659) (lf 138551351017536) (lf 2885787659) (lf 2885787659)) (lf 100617059360903) (lf 15906513101) (lf 139104664395965)) (node (lf 97317584773263) (lf 97318524510351) (lf 14161600663) (lf 3473723)) (node (lf 50029859676187) (lf 100617260679318) (lf 1843297) (lf 86871082516496)) (node (lf 35736342749213) (lf 598083) (lf 139104127393965) (lf 1491107))) (node (node (node (lf 7453250302387237781643) (lf 123159932829786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637815465) (lf 53331750412365) (lf 3326211)) (node (lf 12013707411) (lf 62125695688721) (lf 16711950489) (lf 3162439)) (node (lf 102814874558603) (lf 1126003273486450842) (lf 16040927399) (lf 10939990040)) (node (lf 53330676293657) (lf 1646791) (lf 1974385) (lf 2031651))) (node (node (node (lf 43432789811215) (lf 2031845) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 132506252353743) (lf 3293463)) (node (lf 954862087250813074) (lf 132503030800529) (lf 1126020317460381850) (lf 3440993)) (node (lf 85837127663781805736280076) (lf 106115557187741) (lf 16712016041) (lf 95667980976156)) (node (lf 123708011454621) (lf 1712329) (lf 7852548147) (lf 12483739706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22463a882df0fe1 0x1fa2449c5530b55 0x1d2244ac2df05ca 0x225e44a874305ba) (w 0xf4a44cc4670899 0x1f415c489b87fe 0x227e39c868a913b 0x1ce436448a18d92)) (q (w 0x229645083a49147 0x734453c14d0341 0x22a643387b51052 0x1b42455c0550159) (w 0x199c36746d18cd2 0x207a456c691074e 0xffc27048af829a 0x22ce26883d29163))) (q (q (w 0x151a45ac7390d5d 0x227c37d48b7839a 0x1aea45dc1a51173 0x22f637d86bb8e72) (w 0x13da357c8a30d5d 0x96c2c148a38842 0x226e21a889a917f 0x1ce438e48c188b2)) (q (w 0x11dc23e83d29187 0x231620c83d288fb 0x1c5a349c6690d25 0xf142d586d90e52) (w 0x19de38286768b57 0xcf2463c283059d 0x22d438e48c9847e 0x233616e83a69197)))) (q (q (q (w 0x233e43285090f25 0x234635987230d1d 0x6d2469c36b0f25 0x7742a348d5821a) (w 0x5340d148d788e2 0x2306460845a91b3 0xae246dc23b1021 0x1e743d088dd84da)) (q (w 0x7340e4875091bf 0x238e09181b691c3 0x17ca20cc41908a9 0x239632785f7087e) (w 0x1062011c0230071 0x23440d144198c9e 0x23a635d86c891cf 0x17c2475c1f50369))) (q (q (w 0x1acc15d48ed8b5a 0x23c634788ef8cca 0x12a444d48f3834a 0x23de120856891eb) (w 0x23e61d288a10349 0x1bf247dc8bb0a89 0x6c247ec7330e6a 0x4440da48ff8222)) (q (w 0x240e47f879c9203 0x2012482c0ab0365 0x1cc2483c7e50156 0xe543db49098cd6) (w 0x1c14381490b8f46 0x1514487c6cf121b 0x1baa489c3a51223 0xbf41d946eb8e46))))) (q (q (q (q (w 0x1bb638286ec922b 0x242434549178d6a 0x242645c85448d17 0x246639987350d95) (w 0x246e33387030a89 0x1c0c33386cf0749 0x1bc639c86f0923b 0x199c360491f8df6)) (q (w 0x248e39a86bc9243 0x248437a49258d1a 0x1f4e3e980129243 0x4a493c6f10e61) (w 0x1f1c00949298fc6 0x1f5e3eb80128f8f 0xe723e1c7c30025 0x24ae1d783b3054a))) (q (q (w 0x1a7c1e286610db9 0x24be1f08454925b 0x149e295852707a5 0xec2498c26d0f61) (w 0x24ce1c986490552 0x188c290841509f9 0x22ce26388b2926b 0x1b32359c6650d65)) (q (w 0x11cc1e948ef91de 0x24e621f8642926f 0x24ee2f386690e4d 0x1ada3dfc7bf0025) (w 0x90419f493d8cd2 0x250629083d2927f 0x1a42399c7350e65 0x1cbc34b46678cce)))) (q (q (q (w 0x204a348c21b0d72 0x2840d9469789a6 0xb9c11746b982d2 0x251636a83c49287) (w 0x251e2ac855b0c89 0x1f8e44187e3045d 0x198610d86610d3d 0x6ca34fc6250ca1)) (q (w 0x4240d84883813e 0x250e17589429293 0xdf41d6829f06b9 0x25361c0835e9297) (w 0x253e1c0862506c1 0xaec4a8c8b50df5 0x255605087c692a7 0x255e1088215067d))) (q (q (w 0x20ba4acc5b90be1 0x1b9c228495592aa 0xa0c2cd466b8cd6 0x19ac37d495b8c52) (w 0x257605581b68cd7 0x15224afc2f10759 0x188c328454991fa 0x258e47783a492c3)) (q (w 0x259608c81670361 0x1bec4b3c7390dcd 0x25ae39a86f292d3 0x11624b6c5771119) (w 0x1bac347496f87c2 0xec24b9c45112e3 0x25de1c9897585ee 0x25e61088215066d)))))) (q (q (q (q (q (w 0x116422a80570159 0x115421b83d292f7 0xc9c19b497d8a9a 0x2606239897c92ff) (w 0x25e4120897f1285 0x9042ed856c9287 0x260e12082ce92f3 0x26161b6836b0f2d)) (q (w 0x261e3bf83770ff9 0xd124c4c8ad0349 0x4a1a2c87d0d22 0x255c00946918f76) (w 0x1f3e3e7801292af 0x65a4c5c2810595 0xc6a4c6c5330732 0xc4c1ae498f8656))) (q (q (w 0x156c30f499186f6 0x10142fb49938aae 0x10d424d499587fe 0x265e22c845b07fe) (w 0x217a4ccc6650e41 0x266e3c688750a16 0x267615082ad0b35 0x267e1e483cd0935)) (q (w 0xd32388c7390e21 0x178a39cc37104da 0x10d421649a19196 0x4440f181b09347) (w 0x13fc21b842a934b 0x26a605589a789f6 0x4a4d5c9190745 0x171a4d6c1210236)))) (q (q (q (w 0x1cb432949af8ab2 0x86c00286951363 0x9a6134826f1367 0xe924dac26d0579) (w 0x124dbc2b90d5e 0x1c7a329c6550ca6 0x59c3eb46558e66 0xa3614f828c8e3f)) (q (w 0x26e635e87350d61 0x1fea474c8e90699 0xf4a4ddc82904da 0x19a436149bd88f6) (w 0x1b0e35d87308cd3 0x1cc602c805b0b39 0x16724dfc42108b5 0x1b9a4e0c05500ae))) (q (q (w 0x199436646e79186 0x16b432146658e42 0x230e28e89408e43 0x268415c494189ee) (w 0x270e25886189343 0x190a4e2c16f09f5 0x1c4a4e3c649065e 0x17b42e247138e6a)) (q (w 0xd9435e834c9393 0x167c32446638cc6 0x19a41a446bd86ca 0x27362bc85f09397) (w 0x1922465c8cb0571 0x1cb437249cf896a 0x104e1e284130daa 0x1a42372c1f50361))))) (q (q (q (q (w 0x17924e8c0a70156 0xb6c3aa49d385a2 0xacc16e89d58ff2 0x275644b89d493af) (w 0x17924ecc5a10c6d 0xf8422d49db8b42 0x176449749dd8bb2 0x277e28b83d2925f)) (q (w 0x13024f0c3710f09 0xf4a4f1c02d0062 0x10f41ff89e5895e 0x27a61ed845493cf) (w 0x255641780a712a9 0xc324f5c167036d 0x13241e949ed8452 0xa941cd49ef8986))) (q (q (w 0x27ce1f184c093e3 0xf4a4fac1e90a99 0xc3c19f44db89b6 0x27e6136881693ef) (w 0xc224efc51513bd 0x129a184c30b0446 0xa14167430b8956 0x11e623c893693f7)) (q (w 0x24de35f86b30571 0x27f62e7847f08a9 0xce235bc93b0d6d 0x4640d8893b81d2) (w 0x1d7e3af801293ff 0x33c17d80390195 0x26c436a4a01811a 0x4a36ac3c5000a)))) (q (q (q (w 0x122c1e9421d843a 0x26c604681b28917 0x193c501c37d06c1 0x24b6496821a940b) (w 0x190a503c3650c91 0x7cc0d94a098962 0x24742a14a0b811a 0x14dc1e68538941b)) (q (w 0x14e623885468a6f 0x1c92507c05b08b5 0x108422a4a118e0a 0xfe42604a138baa) (w 0x10f422280cc942b 0x286645c8542942f 0x4ec2808a1b8342 0x10dc27d4a1d89ee))) (q (q (w 0xc5419c4a1f89fe 0x288e39a868c9443 0x13ec27b805b0855 0x289e1bb83a2944b) (w 0x17ca2e3c4430b8d 0x25a42a04a2985fa 0x1622515c467089e 0xff401c4a2d8b42)) (q (w 0x15dc2fb4025804a 0x28be0fc83ae87fb 0xf4a379ca230de5 0x136a26bc4dd09ae) (w 0x121424544db89aa 0x103409f84ea890b 0x17c415485c68917 0x189c2534a238bee))))))) (q (q (q (q (q (q (w 0xcac197835c9463 0x28d645c85469467 0x1fc2348a378346 0x28ee09e81a09473) (w 0x28f61e984a30851 0x28fe39d81bd0eb5 0x34c06780210071 0x290e1f084c09483)) (q (w 0x25ea522c50709d5 0x115a523c4590052 0x150a02dc05b00a6 0x1c0a524c4e9123e) (w 0x5640d947039422 0x151c4b4844c9423 0x29361b283609497 0x1782527ca350341))) (q (q (w 0x15ec2b44a5188ce 0xbec1d94a538476 0x295e1ca83ae94ab 0x28ba52cc1c70ec1) (w 0x1b741e24a5b86fe 0x246648c86368dbb 0x297638386d1144d 0x115252fc1b90365)) (q (w 0xd2a530c4570056 0x1c0c2a04a6386e2 0x1b9c2f04a658bc2 0xeb2533c4671132) (w 0x26c3ce4a6985fa 0x22e40d14a6b8e86 0x29b623385e49173 0x15a2073c0e70671)))) (q (q (q (w 0xf12537c57f0476 0x195431846d98db2 0xf942b74a718bc2 0x159c45f856e94e7) (w 0x296652c879c917f 0x1eec00989ad0216 0x1eee0a6834e8217 0x26b6260811709c1)) (q (w 0x29aa36dc6db0789 0x1512535c1cd03c2 0x1fc53ac44f12d2 0x19ae335854694ef) (w 0x13fa37ac7050de9 0x22f41a7470582e2 0x297652e8542917b 0x16642cb805d0851))) (q (q (w 0x29ee361863494f3 0x68a53ec5770be1 0xf542284a7f80fe 0x1fc4b981a29503) (w 0x8e12c802292e7 0x91a12cc2150635 0x156c30c42478422 0x18662ad861a8637)) (q (w 0xc622a7c2170a9d 0x84c1444319842a 0xa2e109828a8513 0x185a18ec2150639) (w 0x15642e246178ab6 0x160e2ab85828b8b 0x17022e4c5590b91 0x15642e145c18ab2))))) (q (q (q (q (w 0x186e10a898e8b87 0x27424c7c3a113a9 0x156c4e149d18142 0xa36109828c9387) (w 0xf6213ac20f04e9 0x83c13b43d9876e 0x15d62a8857484ef 0x9ca2d4c5530b51)) (q (w 0x8341194273841e 0x263603a898c8467 0x27ea4e4c5591391 0x1f7c1a249d5813e) (w 0x9a61078268868b 0x229a4c0c3c71301 0x19740024a838386 0x197e32f80048cbb))) (q (q (w 0x1232bc6570009 0x196c00246598cb2 0x196e34a821a800b 0x86a34ac6990435) (w 0x1a7410d46998d36 0xf1636b83c48437 0x1a1a1fac6e307e9 0x1cac1fa46878e6a)) (q (w 0x19d6391867487eb 0x1a0233cc6d30cf1 0x1b4c34446818da6 0x1a6e39686de8d13) (w 0x1aa234ec72d0d41 0x1cbc33746a18e5a 0x195e39786568cdf 0x19621e2c72f0789)))) (q (q (q (w 0x1ca434a46598e52 0x1aa639486d88d2b 0x1a62002c71b0009 0x1be433946998e36) (w 0x19f637c867c8ce7 0x1a1233fc6f90cfd 0x1be432e46858df2 0x1b4e37c86da8cbb)) (q (w 0x197a353c6c70d4d 0x844009465f8d8e 0x88611080128423 0x4a10bc2170025) (w 0x85400942138426 0x87e10f8012842b 0x4a363c7cb0025 0x1f7400946d78f36))) (q (q (w 0x1b6e3be80128db3 0x4a36fc7e10025 0x1d0400946e38fb2 0x2e005822e8027) (w 0x8ba007c00f045d 0x15542a740118022 0x153e21f89c8845f 0x228a37cc5d713a9)) (q (w 0x72c51c471b8c4e 0xf3e1e789808e47 0x2a0a394c14314c5 0x852395c7270d26) (w 0xe8a396c00f0016 0x164145472f86d6 0xd7c150828a8e6b 0x34075874186c6)))))) (q (q (q (q (q (w 0x1e6e33285e48efb 0x68a3e5c6f30345 0x1f7622987d992e2 0x19423f0c5d90ca1) (w 0x68c3ce48a38b9a 0x115402b842c9303 0xaa44d7442d88b2 0x1e724e4c5f10bee)) (q (w 0xab42e249d5914e 0xdd43304a398c8e 0x6cc025819094c7 0x46410b4a8382aa) (w 0x19941d24a85823e 0x142c2454a8786da 0x246648c83a49513 0x65406d832d01fd))) (q (q (w 0x1532545c1b10322 0x2a36296848703fa 0x1a423cdc79b0749 0x2a3e00780110016) (w 0x11ac3ecc7d9089d 0x15dc5114a9180fe 0x2a4e18783389447 0x17dc2cf82d11231)) (q (w 0x192248cc5770be2 0x4943484a958702 0xf9c2604a97823a 0x2a6e1ea844c9533) (w 0x1942493c92709d1 0x249c31a4a9d8ba6 0x13a2493c3710286 0x2a7e31a87290c02)))) (q (q (q (w 0x1e724e9c59f13a5 0xa8c2e44aa18342 0x190c2cf85e09547 0x2a9e0148210954b) (w 0x6d2554c5ad14f1 0x29843484aab8126 0x249a02dc4f500b6 0xa9418344f58a16)) (q (w 0x1a42493c3b3075e 0xec2530c16b02ce 0x1782556c2f706fa 0x29ec3944aaf8b42) (w 0x2ac628586070bf6 0x28e63088a390c85 0x2ace205813b09f9 0x2a7a55ac40b09ed))) (q (q (w 0x13a254fc50b0286 0x39a55bc13f0a16 0xcbc32440e781da 0x2aee197831a9573) (w 0x6640ca80dd01fd 0x190c55d8648957b 0x2afe52b87e89577 0x165a560c1c70f39)) (q (w 0x1fd45474ac3886e 0x2b160ec8a0c951f 0x113c44c801b07b1 0x8c42b44ac788ce) (w 0x1b5604486d49593 0x10c00d865f0dc1 0x22642278ac70942 0x2b1e23384e709d6))))) (q (q (q (q (w 0x14c6298853307a5 0x1b443774acb8c92 0x28262578a08959b 0x16a2567c5a10c61) (w 0x15e42b345a98e2e 0x1942568c3df0b9a 0x8bc2b34ad38c52 0x2b5e1ef856695ab)) (q (w 0x2b662fa84010be5 0x2a3a56dc3010bed 0xebc1d9838f05f6 0x75c3f487431266) (w 0x1a42499c1b903b2 0x13f42528add82c2 0xe340074adf89ee 0x2b8e18083b295c3))) (q (q (w 0x172c4764ae583f6 0x48408a8a5891db 0x49454c410b8216 0x2966330870e822b) (w 0x18d4573c8fd0a85 0x2bae150828895d3 0x5c4576c42709f9 0x2bc61958a8e95df)) (q (w 0x15a2131c03704c5 0xa2a1fdc56f07f6 0x682579c3630712 0x2b1257ac1010d26) (w 0xc9c18c4af786d6 0x2bee1b18af986c2 0x23b257ec9090341 0xd8257fc3ff080a)))) (q (q (q (w 0x1532580c28702be 0x3b43be4b03890a 0xdf413f83608efb 0x2c1e2618b02960b) (w 0xf1c2e685791391 0x2c2e31386509613 0x2c36291851f07a5 0x2a8a587c6271539)) (q (w 0x2a8e2cb859d0886 0x18d4588c60b0c3d 0x11742a286fd0e66 0x1aac13a49199232) (w 0x172c3284b138d2a 0x24662bb8918962b 0x2c5e278811514c1 0x1d8404681dd0e85))) (q (q (w 0x6c448181b30216 0x1fba085c1b90f3a 0x1b9c2f24903961e 0x1e444b8b19889e) (w 0x6dc20581e703ca 0x2c6e0ac84fd0362 0xd944c383ad0fd1 0x1ccc2f2863705a2)) (q (w 0x151438086fd1332 0x48c58d877f0a26 0x1fe423385a10fca 0x1fbc3fe87f71146) (w 0x12e427c49878f3a 0x17c44e484391637 0x8bc32785770ace 0x2c402b8b1a9393)))))))) (q (q (q (q (q (q (q (w 0x48c0d881b70182 0xc453089c90fca 0x112c2bb85690ace 0x2c6e327822f0ff6) (w 0x1fa444b836d0f35 0x18da58ec1e703ca 0x144c1b8854511fa 0x56458e81b091fb)) (q (w 0x1f9409188fd0efe 0x2c6c3fc84670b42 0x1f9c3fe87f70fe2 0x1fc43f789870c56) (w 0xcf24c3c9030f3a 0x6c40da8a610052 0x6e43ce87e50246 0x261e3f789871637))) (q (q (w 0x1fe258ec031048d 0x2c7e31184671146 0x2c762b48b1d0acd 0x47c590c2450679) (w 0x1bac38085469647 0x102c03c8b25889e 0x2982593c4fd036e 0x1f940918b271646)) (q (w 0x1fbc58f87ef0c46 0x1e743f889871636 0x173451149878fde 0x11742338a618ff2) (w 0x2c343bf4b1b8fea 0x15d413983e911fa 0x162c38786ab0822 0x17e43308695145a)))) (q (q (q (w 0x18dc12882970c1e 0x16842f085e50c62 0x1c443dc87f30fea 0x1ccc38089990df6) (w 0x94628085450dfa 0x10462e689e71445 0x1fe41288b170215 0x1fd458d87e50822)) (q (w 0x1ff43fb879d0ff6 0x230c26787fa8823 0x1fd448189870822 0xf4a208c7ef0fe2) (w 0x159a4c3c4cf098a 0x15f456b4a238afa 0x1b5604286d495af 0x17c258bc6271629))) (q (q (w 0x26743244b1f8b5e 0xdb41d1499d8b6a 0x2ca62b0833c964f 0x1a44252815d09f5) (w 0x2b72595cadf083a 0x27243bf8add82ba 0x151c2a1845d0a26 0xdb41d249c98ffa)) (q (w 0x187c5788338965b 0x1b4459687e905ee 0x1f9c16889c90e0e 0x29bc451862b11ca) (w 0x12f43b081c70fca 0x159c4c384d307ce 0x1ff43fa85cd0aee 0x292a472c22f0ff6))))) (q (q (q (q (w 0x27261ea84b9156a 0x1dfc2898b110c61 0x27242b582451656 0x1f942f089870ae2) (w 0x1c0437e89990e66 0x1fec3fe87f50a8e 0x134c3b04ab588ce 0x13e2578c7fb038e)) (q (w 0xf9c525840b15ba 0x1dfc2b383d50972 0x1f9c2f088fd0ae2 0x1c04327862b1332) (w 0x16845788547156a 0x8bc47287f908ce 0x1fc43f787fd0fee 0x26ca472c9030822))) (q (q (w 0xd2c19080890622 0x1a4c33483a30346 0x226c2f843218da2 0x261c26284f70b72) (w 0x17342bb85670972 0x2bc42a3489b8c46 0x18745524ab588ce 0x184c30f4aa58ae2)) (q (w 0xb8c138832095bb 0x1f9c09e834d074a 0xd941c983890fd2 0x2a3c14785bf0c92) (w 0x8ec595877f15ba 0x2724552856b048a 0x261c2698761038e 0x1b4433489990fca)))) (q (q (q (w 0x119c55a87070e02 0x1fcc3fa889b0ff2 0x188c3fd87b90fd6 0x10443f887ef11ca) (w 0xc8648187f7045e 0x1d840e3825114c1 0x1fdc3fd8b1b09a6 0x9463fa89e70ffa)) (q (w 0x94444dc521130d 0x1fec3fa89030642 0x94620887f10fde 0xc8630983850c8d) (w 0xd741b080e90631 0x239603c80cc8823 0x240e3f488971659 0x9463fd84cb04a1))) (q (q (w 0x272608e8317067d 0x1922530c32f0c31 0x2a9631085b50732 0x179a55ac6211539) (w 0x1c445164a87950e 0x1784538871d0bf2 0x15dc3fc84670b42 0x1fdc20687fb0ae2)) (q (w 0x246a538c2510a0e 0xe64547491b88ba 0x5341394af1872e 0x117454d42738f3a) (w 0x2a6e2e685f10ace 0x4bc096832301e5 0x48c3ce813f033a 0x19ec26080f38202)))))) (q (q (q (q (q (w 0xf541f78635000a 0x12742fd849f0942 0x1134563801b0086 0x1fac5158a4509ce) (w 0x1c1c34087e50f72 0x1ccc37d86f112ce 0x141c23385410dfa 0x4040918aa0825b)) (q (w 0x67659484c0825f 0x6740918ac1025d 0x129a550c49d09ca 0x48c19c819d01da) (w 0x2b4c3f3814d0f3a 0x174c2718aa109d2 0x2a862ae833c833b 0x1a4c378819d0259))) (q (q (w 0x119c2a087070df6 0x141c53885770ff2 0x1d8426287e504a2 0x3ca096c7fb09a6) (w 0x18d433d894507de 0x128400286530982 0x10c24e85fb093e 0x291427383d50036)) (q (w 0x1bc4399844d089e 0x1bec37e868112ce 0x1fac3f985410e0e 0x163f285070f72) (w 0x12f4079c3130671 0x28341b685670fce 0xb4417f8a8f045e 0x17c42fb82f90b5e)))) (q (q (q (w 0x1fa40ef87f5130e 0x134c3b085cd15b6 0x119c23487f90e86 0x15cc1fa43ef88ba) (w 0x1aa434a803307ae 0xdbc13a86ab0cb2 0x18c431a834f0b4e 0x127c250860709ca)) (q (w 0x1ee43f587f30bf6 0x2832019c40f081a 0x1fa444b836f86da 0x6c408581e703ca) (w 0x5343bf879d0246 0xcc274813b0286 0x1fd44c3842f0fca 0x1bfc3fd84d30ec2))) (q (q (w 0x1bec37887070cd2 0x141c2a086fd0e66 0x48c4ea403384a2 0x2a3c19583390202) (w 0x1fa451482f70c3e 0x12243a181dd165a 0x16bc2f985f105a2 0x2b4c3f380330ff2)) (q (w 0x150438386930da2 0x1420687f70ba6 0x4b428387e507de 0x261c21784d30ec2) (w 0x1612887fb0fea 0x9ca019c6210ca1 0x13042c786ad0246 0x127425086030cba))))) (q (q (q (q (w 0x139c1ea801b0086 0x1bc4388844d09d6 0x15042d186fb12ce 0x1ee43f58a2b14ca) (w 0x32a085c4670fca 0x151c03c87430372 0x2434011844f11ae 0x1c74392856f12ce)) (q (w 0x193c53385e107aa 0x191c2cf8447087e 0x14243bf8af10c9a 0x1fdc117810b0a02) (w 0x15fc3fc8467156a 0x9442b8861d0aee 0x261c3f880050ffa 0x134c3b084cf0fea))) (q (q (w 0x2ad43fe412d8ff6 0xfb45634273800a 0x1bec4b386f1089a 0x1ee43f585410216) (w 0x1e740a980fe8217 0x6e40e381950332 0x2a3c5788a4b00ea 0x1d842b38a6f07aa)) (q (w 0xf5452543d795ba 0x1fa411d81df0ad6 0xcf21f7c39515e2 0x8ec2b583f5897a) (w 0x19242df8a8f081f 0x1dfc1eb864f07de 0x1fd44c385010a12 0x2b742698761098a)))) (q (q (q (w 0x259c2dc8a9a87af 0x150408586fb0ff2 0x1fd44c387e507ae 0x1fe42e689588217) (w 0x8bc085845d08ce 0x94409682730fee 0x261c3f880050ffa 0x1fda085c7f50ff6)) (q (w 0x944085840d156a 0x163f880050ffa 0x12085c485163d 0x18d2002c7fb0996) (w 0x1684532412d9356 0x9ce1b6891884a3 0xf4a1ebc59f0c89 0x119c55743ef887a))) (q (q (w 0x15ce2dd864489cb 0x13a22d1c37d0759 0x79c3ce419f833e 0x5341d9877f0cf7) (w 0x291416888950286 0x1bc44cc819d0bce 0x1c1c37d87010d26 0x117423b85410e86)) (q (w 0x1d8422a87f90fce 0xf842bb8ad3082e 0x1f944c384d3098a 0x1fb42ea85710fea) (w 0xdc454f419d800a 0x26c0f281b28d03 0x1aae58587ee8d53 0x143f685d5033a))))))) (q (q (q (q (q (q (w 0x3b4348419d8ffa 0x2a5c1228a430672 0x1f941f084190ade 0x1f8411784198c9e) (w 0x1fe237fc0050fda 0x1bfc22e847504a2 0x143f687f5130e 0x6743fb85710ffa)) (q (w 0x105c497419d8fe2 0x249a128c7f5130e 0x240c46c877f0cf6 0x8ec3f380790d02) (w 0xf842b68ad308b6 0x19a437887330fca 0x1bf40ee86d10d26 0x1fe43a187070df6))) (q (q (w 0x117423a84770a82 0x134c20b876104a2 0x1fb42ea87f5130e 0x16bc1e94251800a) (w 0x175412886aa8cf7 0x159a128c0050fda 0x1fb4355c5d907c2 0x26c0d946ff800a)) (q (w 0x1e743bf874302b2 0x6e40e381d303ba 0x94411786fe8f73 0x6763f8819d0ffa) (w 0x190a128c4a90e35 0x24bc20c84370872 0xd2c3038a488833 0x19a43bf87e70286)))) (q (q (q (w 0xd9457881dd0c4a 0x19343a186430e0e 0x279c23b843f0a82 0x2ad4117841908ba) (w 0x1fc400287ed0afe 0x1d843fa8987033a 0x267237fc61d09a6 0x8ec4978a8f13ce)) (q (w 0x8bc2b68621082e 0x176435583e115ba 0x1f9e3fa89870fca 0x67400287ed0dfe) (w 0x187449c892e8dff 0x261c3f38521082a 0x26023f9c6230fea 0x1fba44ac07913a2))) (q (q (w 0x143f686ff0fe6 0xa8c144419d833a 0x1fce51c83d28dff 0x2252481c5d51615) (w 0x1c0c2f248958276 0x256658684fc9273 0x18841e985b31575 0x94625782509303)) (q (w 0x1c6c27e84a51129 0x3ac02d499d8842 0x10842ea871b09fa 0x128c08e8a4280b7) (w 0xa41e98691048e 0x116420284150846 0xf842ec87f5125e 0x127426049ab84b6))))) (q (q (q (q (w 0xb84171866093a3 0x6760ce87fa93ab 0x178a515c029048d 0x187c1d6857105a2) (w 0x29160fd83ae9473 0x17c2532c43713c9 0x173c2bb892f0872 0x105c22a4a6788ea)) (q (w 0x26f623a89bc94e3 0xf4a4f4c47b13d1 0x2a3e2d68aff1412 0x28a254bc3e10859) (w 0x1c0c2a34a298af6 0x117454fc5e11537 0x1aac2b785711356 0x1fb43f88ac187c2))) (q (q (w 0x1fe42d0864f000a 0x141c3f786270fee 0x1aaa563c7f1033a 0x1fb43fd8adb8aee) (w 0x8bc5638b1b800a 0x67428387ef0c4e 0x2672563c7fd0fe2 0xf8c383845b0d26)) (q (w 0x108422e8adf0a8e 0x1dfc28085d500b6 0x67428387ef0a26 0x2b7e00287ed0fe2) (w 0x8bc2d085d91581 0x143f68adf0fee 0x1fc40ce85070fde 0x1fde56387fd0ff2)))) (q (q (q (w 0x11d423d84a307a5 0x14043fa805b0e36 0x1fc40ce85070fde 0x2c6a23ac0050fda) (w 0x2b1c3fb8475045e 0x91453944758ffa 0x9141f2856c88f7 0x193421f84188fef)) (q (w 0x15fc55a8af1045e 0x1fec3f389870c3a 0x12a425344198fea 0x3ac0718a428fcf) (w 0x1420c87ec8ff3 0x1dfc23a84198a02 0x1fc40ce87ef0a12 0x159c20288be94e7))) (q (q (w 0xf342dc8aba917f 0x116c51a899c9583 0x1fc402d842108ba 0x11d4311819d0a02) (w 0x143f683e10bb2 0x4ec097824680b7 0x4be27d8a4313c6 0x105449a889508b5)) (q (w 0x4bc25184a507a6 0xf842ec86230fea 0x96c22e8401146a 0x8bc355856f1356) (w 0x14043f883e100b6 0x176423a8a73033a 0x288a02dc0050fda 0x26ca097c5d907ba)))))) (q (q (q (q (q (w 0x95c123427184e2 0x11d61e685c487bb 0x14e43fac7030bcd 0x134c3fd489588e2) (w 0x1fbc02d87b90ec2 0x1fc40ce87fd0a0e 0x10643dcc0050fda 0x6743f785090efe)) (q (w 0x10663dc89610fe2 0x5543488a6b11a9 0x1d843ce86a902a6 0x295c3f481df039a) (w 0x1a46499877f0372 0x1a443a181e1157d 0x106432789330efe 0x140402d81b90f72))) (q (q (w 0x143f687f1033a 0x1426587fa800b 0x16e08c81b0800b 0x26020cec9210699) (w 0xc3c19b44198a4e 0xfe457f842c8d23 0x110c2f846a9878e 0x173c354474387a6)) (q (w 0x1d862bb85668d53 0x16e4321861d0be1 0x1ee615486448eff 0x18623f6c2d10759) (w 0x1fc630f87ef8962 0x1ff623889390a71 0x235628981d715d1 0x6d2499c10f0369)))) (q (q (q (w 0x10ec03b49398136 0x26060a184e880ef 0x1efa1b7c50706dd 0x144c52e499d82a6) (w 0xddc2898a0c9357 0x141c4888b2c9447 0xf8c25488c09223 0x5544ce43e393e6)) (q (w 0x28d61438362933b 0xae252ec11b0f7d 0x52432f4a6b8d5e 0xc9431a4a73828a) (w 0x196a192c3730746 0x197255fc2d305ae 0xf4a0a3c1470296 0x2bda0a5c52d0a52))) (q (q (w 0xd041d14ac78a12 0xb5c10d4adf86ce 0xc9c1b14af185a6 0x3c3df4af786c2) (w 0xf7257fc80d0022 0x29221eec0290582 0x2c57f4b1b8a12 0x2c7e04a82cc95ff)) (q (w 0x2ca6314828306c1 0xa36166828d059d 0x13da4e2c62b1389 0x136a595c4fd01d6) (w 0xb32085c4d50216 0x247c2734b2f85e6 0x5943df4b318a86 0x203457f4b3382d2))))) (q (q (q (q (w 0x1206240854c95ff 0xeba59ac15b0325 0x9740124b37871a 0x2bfa59cc0cb019e) (w 0x2cd259dc391071a 0x3740cc40f781ee 0x102452040dd832a 0xeca59ac0d304c2)) (q (w 0x8dc1644b3d83e2 0xdf41bd8afe967f 0xd84074835c9683 0x2d1609f81a29687) (w 0x1de25a3c22f0add 0x188c4a04b4983ae 0x1ce436189d89283 0x230c27d46c386e2))) (q (q (w 0x8c415d4b4b8c46 0x279c02984f8969b 0x2d3e211845508b6 0x1526238854913b1) (w 0x17925a8c32b0631 0x18ac3824b538b3e 0x1ade35b82ba8e0b 0x232e4ed826d1195)) (q (w 0x10ac257862709f5 0x46c4f54b5587a6 0x23a647483a493d7 0x8525abc327073d) (w 0x12ac1f74b5981ca 0x11621f7c4ff09fa 0x23d422c49a39346 0x26ce14989b291eb)))) (q (q (q (w 0x2d525adc28115f5 0xcf25aec4ff143e 0x8441674b5f8482 0x17744b74b618426) (w 0x15bc12d824696c7 0x77c3b54b658ace 0xdac0ea83a496cf 0x2dae25489f296d3)) (q (w 0xc6238fc16b0e3d 0x18ac1b0836306f6 0x26e64dc834896db 0x1bfe2ce86ff0b2d) (w 0x15b25b7c11b0361 0xf842b74b71880a 0x115c1fb83ee96e7 0x5ac0d94b7588b6))) (q (q (w 0x2d961f08b6496ef 0x13025bcc2590671 0x110c29a4b7b8fce 0x2b4a5bec6470c8a) (w 0x264c43f4b7f8baa 0x2e0e49e82b69703 0x2e162aa85570d55 0x290a5c3c425045d)) (q (w 0x23d61f089dd11ea 0x168a357c6af056d 0x19c40304b8985ee 0xdc43c946718cb2) (w 0x18fe31f8a609717 0x15ba4dcc9b90579 0xd825c6c0290056 0xf7c5ae4b8f8c56))))))))) (q (q (q (q (q (q (q (q (w 0x149427e4b5d8982 0xd7a5c8c62302b2 0x17fc3194af395e6 0x2e4e15485c48bff) (w 0xadc1a482310d21 0x2d62348c93d0cd2 0x2e5619e8337023e 0x15a25cbc5cf0ca1)) (q (w 0x16fc3244b998aee 0x19ee4ca867a9737 0x9624cac23113ed 0x5540d94b9d864e) (w 0x166421c859c973f 0x268616e89a09743 0x2e8e040808b0e7d 0x2e8c3d3807d0e99))) (q (q (w 0x2e9e23585e6974b 0x2c9254fc467153d 0x72c3a44b2588ce 0x6c25d4c8330f46) (w 0x4f43c44bab82ae 0x1e4a5d6c81b0f4e 0x2ebe41387b3027a 0x20ba5d8c5130a85)) (q (w 0x178c2338bb385ba 0x22c3d14bb58bc2 0x175c4fd4bb7905e 0x2a563128a9493f7) (w 0x2ee617582e70e59 0x208c007800b0f85 0x5b431583629777 0x43405281b4977b)))) (q (q (q (w 0x2f062ed82ca977f 0x2c10982110591 0x14c5534bc3801e 0x2eea553c2cb0592) (w 0xc641ad4bbb8022 0x2f1e1408212978b 0x2a9a5e4c16906c1 0x445e14b439686)) (q (w 0x2d0e5a183609787 0x1b5a185c4f10615 0x443d7800b001e 0x443e344f18f5e) (w 0x2f2e41b800b001e 0xb225e6c0a50f8d 0x10fc4d74bcf8ba2 0x2f325e8c5f30bee))) (q (q (w 0x5a43e34bcd813e 0x3b427f4bd382ca 0x11a42068a7497ab 0x2f662ed8b4697af) (w 0xc6a5edc1eb1555 0x3a419f49cf939e 0x15ac2e9822e97bb 0x2f862b88bdf8ada)) (q (w 0x14045f1c62b09f9 0x185e4e7861697cb 0x273e234847110b1 0x2f9e28385090f2d) (w 0x15a25f4c0ed04b1 0x259c2274beb845e 0x2fbe2d685f297db 0x113a5f8c40d0899))))) (q (q (q (q (w 0x54c5b74bf3881a 0x2dbe0b28b6e97eb 0x6da4f1c7e713c5 0x27aa5fbc121014a) (w 0x2fdc10984a51352 0xa0c140816d0c56 0x27ae09189569353 0x255a5fcc23f067d)) (q (w 0x2fee091808d0126 0x5b44ab87e70229 0x5b45c74bfd82d2 0x2ffe29b8448971f) (w 0x6da600c5d30ad9 0x2c40db4c038056 0x300a603cb59180b 0xac5bd4c038242))) (q (q (w 0xf1c1e684e08057 0xf2c1e884e09813 0x1e2c28988689817 0x12bc29a4c0d97ce) (w 0xd6c0728bc4981f 0x14ee257853a9823 0xeba609c0810e89 0xd641674c1586f6)) (q (w 0x110c2e243598ca2 0x231e2eb88c6982f 0x1ec24cdcc0d1335 0x305c3234c0d8b42) (w 0xb3260cc645182f 0x2faa60dcb8d0486 0x12341e94c1d8c52 0xb4166448d890e)))) (q (q (q (w 0x230c29a4c1f804e 0x12d4298843d0a4e 0x109c0b084fc8a6b 0x125c1e384989843) (w 0x12661e68494892f 0x308e04880970dad 0x13c2612c4670a89 0xeb2613c2f905fe)) (q (w 0x12145844c298702 0x95c2784b098792 0x30ae2f885f70b76 0x2b621dac2570769) (w 0xed427885bb05ee 0x7843bc87a31216 0xed631781b903ae 0xf64191869b0cb5))) (q (q (w 0xe9c1d28253002a 0x1bb436480b908a2 0xaec35a88b50cee 0x11744de87a7174a) (w 0xf241f485791856 0x8c43d687990f5e 0x1c8200ac5cd0e7e 0x2732129c5ad1572)) (q (w 0x19de2dd83e98b9a 0xbdc3ce80150f45 0x2b641da82d105d2 0x123c39f85cd0ada) (w 0x8a433b840107ee 0x192200ac5bb051e 0x17ca1dac6450a6a 0x1ed41fbc5770b9a)))))) (q (q (q (q (q (w 0x1ebc1da8535854a 0x16ec29a469b8b76 0x1e9c5d28bd68a6b 0x166c49781d50f62) (w 0xa7c39f879d0f46 0x17d461382e905ee 0x1ea43bc85cd086e 0x230c29883d30f56)) (q (w 0x192428084b50a4e 0x1ebc34d85350c8a 0x1eaa29ac5bb0452 0xf2433b8015090a) (w 0x17d200ac7af0a6a 0x16b432245358b9a 0x1a6e2dc89868cef 0x8bc2e68c2b0ad1))) (q (q (w 0x24742a346ed91da 0xd9424287ab03c2 0x11743d783b51412 0x18845f5472187fe) (w 0x17b439f87a30e42 0xb44613825705fa 0x1a6c2f945ed8dda 0x13c42e687af0bda)) (q (w 0x17b62bb8add0aee 0xf4a34dc40d09d5 0x18ac27d46ed891e 0x10142c1472182c6) (w 0xae4021834c8f3b 0x242e13688b50d76 0x1ea248ec26d0b15 0x15fc2b449cd8a0e)))) (q (q (q (w 0x2ae62e785f69413 0x2f5e29883990c99 0x16a5f5c4010b05 0x2fa25eec11917ba) (w 0x5ac1084be98656 0xcac19b4c2782ce 0x260e2ed89829857 0xeb2616c00f0421)) (q (w 0xb22617c2e70726 0x12b42534c3180aa 0xcdc07282589867 0x17143264c35867a) (w 0x30e62eb8032986f 0x30ee1c8838d09e1 0xb325b1c0a316c5 0x12445d24c319862))) (q (q (w 0x12c433d449188fe 0xcda33dcbd10c3e 0xb3261ecc3506aa 0x255a61fc25f04b6) (w 0x48c471816902ca 0x310e2c08bd09883 0x2d62622c09f1315 0x311e1af83610502)) (q (w 0x1a741e280030465 0x9342ba87090e16 0xdfc1d740038aa2 0x1cfc0f087aa878b) (w 0xbdc57f470991c2 0xbec57f48e185fa 0x22c4024c4985ea 0xc3c30583329897))))) (q (q (q (q (w 0x5f41a5863501de 0xdc434389230e66 0xdac0ec891281df 0x42408687be9227) (w 0x1c41cd8648989b 0xaa42a74c4f888e 0x12d625a863e8a9f 0x1da185c0eb0615)) (q (w 0x15642e3407780a2 0x18fe3148b048b8f 0x256a190c6250641 0x173453e495b8bae) (w 0x1c263848ba894fb 0x308a514c5cd1451 0x43c6264b058136 0x2bbe3148aee9753))) (q (q (w 0x29c2580c6291601 0xe0c07b4a718baa 0xce2e5803281ef 0x2cfa396c0110e59) (w 0x4345ed4b3f8bb6 0x2fbe2e58bee97b7 0x3072129c62104a5 0x17645b94c1d8c9e)) (q (w 0x2fe60928bf896e7 0xf3a354c3ff0d51 0x188454743cf879a 0x42e2e5810a951f) (w 0x288a5b2c5d916c9 0x8ac5eb4a2383b2 0x308e1118c4297af 0x2a72500c0071401)))) (q (q (q (w 0x1cc6274c438c52 0x2d765218b5c80e7 0x27a248cc5cd1231 0x18ac5bd49e98b9e) (w 0x2a5e2ec8a96989b 0x2d6a47ac5d911e9 0x7c45004b5b801a 0x2ac61b88ab09403)) (q (w 0x10a2039c44500e5 0xa8c2e2442996aa 0x208e4118bba96ab 0x2eee003800902e5) (w 0x2dd2096c3770259 0x24342a14c4f8842 0x314e1c783ac98a3 0x288262ac62309f9))) (q (q (w 0xc9c19c4a218232 0x155c2ac85f298af 0x1bf439989d898b3 0x31760a9805a98b7) (w 0xcf419b80e51739 0x31860ac883098bf 0x8ba631c1d30f09 0xfec2c14c658b2a)) (q (w 0x80c39f43fb8ad2 0x28840084c678f56 0x2e7e04f8b9e9443 0x30d2634c10f0361) (w 0x79c52b4c6b8476 0x296652c857494af 0x2cda636c2571869 0xcbc30f4c6f83ce))))))) (q (q (q (q (q (q (w 0x1d44235885098e3 0x187c195833898e7 0x16645d085c898eb 0x3c00886de98ef) (w 0x24ea63cc87f0016 0x10342c74c7b8232 0x30c401380ae98fb 0x9ec5e74c7f859a)) (q (w 0x1026204803884f7 0x3206241847f0409 0x320e1be837b1785 0x8a44c8873506bd) (w 0x45c19c499186f6 0x16ec30b8572990b 0x321e29689ee8ae7 0x2c0078011042d))) (q (q (w 0xc4c3964c898aaa 0x323600882109917 0xb9c2d14c8f801e 0x1e5428588669923) (w 0x325631586509927 0xeb234cc6990d89 0x2f541af46c585d6 0x17743284bd582de)) (q (w 0x16844ad880e992f 0x175c5a14c998b3e 0x203c64dc6290506 0x327e2ed8650993b) (w 0x13f2650c1050cbd 0x276a651c62b02c6 0x322a32ac9d90caa 0x32961b18361070e)))) (q (q (q (w 0x329e1c1831306b5 0x166a654c095059d 0x32b62058cab8ba6 0x32be17a82fb1915) (w 0xb411c8c8b0671 0x32c64ea86dc8473 0x1912659c94b09e1 0x32d630b86458c4a)) (q (w 0x279626083f913c9 0x305e3128c170c89 0x189465a84750635 0x9c19e4475982e) (w 0xc4c30c4c178052 0x8fe11f82ce996f 0xc5c1ad80e30671 0x32ee23586549973))) (q (q (w 0x32d623a82a91969 0x32f663b82a90b31 0xce265fc2df0e7d 0x90419b4cc1823a) (w 0xcf411d8c8a9987 0x11742284cc58672 0x33262c087f0998f 0x1fc2665c1250679)) (q (w 0xbac59f4ccd8afe 0x48c5af4ccf8506 0x1d86327876099a3 0x334e312838506bd) (w 0x1dbc00780110ebd 0x191a66ac76f0016 0x2c3714cd78c46 0x21de43b8011001e))))) (q (q (q (q (w 0x3366008800b0425 0x44007800b0f9d 0xc5419b4cdb90aa 0x337e09e878a99bb) (w 0x187a670c1a311b2 0xcdc4704ce38aee 0x339e312835c99cb 0x3c005821119c9)) (q (w 0x156c309872d0022 0xeb417b8a6919c6 0x33962b88b1094d3 0x2c108833715fd) (w 0x2e04007872d0022 0x33a6534838f0726 0x160430f863d1451 0x217a514cce914d2))) (q (q (w 0x337a534c851081a 0x173458e4ce9829a 0x33ae1c08ce6963b 0xb2258ec5771639) (w 0x9b44074ced84ca 0x14243e94cef8ffe 0x4400586db0fae 0x2c3eb4cf1801e)) (q (w 0x1cea679c00f0022 0x1de20ebc1d703a6 0x1e0a67ac143029a 0x2fcc4024cf7827e) (w 0x18ec2f94cf9901e 0x70c0e3875099f7 0xae446888d899fb 0x340603e875699ff)))) (q (q (q (w 0xeb2436c86d19e5 0xeba679c64f19f6 0x24dc1a64cfb871e 0x24de1368cf50922) (w 0x245e15c8917089d 0x2d12681ca291025 0x1e843c1807d11e2 0xebc0dc81f503fe)) (q (w 0x34163a38823071e 0x199c1a788d91261 0xaec35886b51246 0x24c41f08ba49263) (w 0x159c0dc81ff19ea 0x8bc2b482311a0a 0xbc4002864f0c42 0xb4417e830105ee))) (q (q (w 0x17c2498c62519e6 0xe3c31d8877126e 0x24c41d78365072a 0x8bc2b482311a0a) (w 0xbc4002864f0c42 0xb4417e830105ee 0xce231dc62519e6 0xe3c12c8877897a)) (q (w 0x18940fa83af13fe 0x1884117864f0ace 0x18ec18788769263 0x8bc32785671262) (w 0x337c1a6463b8c42 0x338243bc365072a 0x21dc1d781b903fe 0x1ac435a89230cce)))))) (q (q (q (q (q (w 0x24c43d4807d11ba 0x218c40e874f04da 0x188c31280050c76 0xbc418082d10c42) (w 0x1f467f463b99e6 0x340c31d887290ef 0x48c19e463b9452 0xadc49bc2311263)) (q (w 0x1afe13686bf0d66 0xc3c66fc1230671 0x9b435f834f1a07 0x1afc0a187948d7f) (w 0x188451488871026 0x33cc178800505a2 0x1894514882914ae 0x1afe3118a2910ce))) (q (q (w 0x1ed413681cb10ed 0xc0416888870eae 0x1435f88671052 0x188c67982f10c76) (w 0x18ee51486210c4a 0x2ae235fc5cd0ad1 0x22c45d4a578906 0x7c41d84ab9984a)) (q (w 0x341601381b099e7 0x15d2683c2dd0749 0x22c4284d09849a 0x343604588f29a17) (w 0x225e4eb88971075 0xec2687c5a11239 0x6742754d1185ea 0xabc15480ce833b)))) (q (q (q (w 0x344e2808194855f 0x34560a6807d0345 0x21da68bc1f50365 0x1434369487784da) (w 0x298e1b98a629a33 0x346e288850d0db9 0x346268ec4270b39 0x44c19e4d198a22)) (q (w 0x641194113848a 0x151a00cc2b70572 0x119c2094d1f88de 0x347c28385110a1a) (w 0x266448689d913b6 0x1b2c36686cf0e66 0x1940c74413874a 0x347e0a989488a23))) (q (q (w 0x6632d869d0031 0x6ca690c1010341 0x10c42d54d238132 0x16ae66e8c348863) (w 0x22e62a2813b1171 0x15124c5c08f1315 0x1b841ec4cdd8a0e 0x5544d843d98cbe)) (q (w 0xd34559858e8dc3 0x194a4d8c6bb0e22 0x8dc5044ab38292 0x16a634a85a89413) (w 0x2e9a692ca8d09ad 0x17443284d2785ca 0x34ae1c68a2e9a53 0x3372696c925034d))))) (q (q (q (q (w 0x31443604cdd88e2 0xdc409e85130696 0x5342838afc9a5f 0x2fbe2bd8bee9a63) (w 0x122a658c46d1961 0x16b41fb4d338de6 0x34de26a8b029a6b 0x153a135c26b04e1)) (q (w 0x1534323864d0c42 0x153e0f683b284e3 0x2aca52bc30114ad 0x141c31a4ab3828a) (w 0x153429684da9a73 0x34f616882ba9a77 0x15d269fc8c30c8d 0xa6c2f285e307e2))) (q (q (w 0x172c2fa4297852e 0x80c24045758b5a 0x350646882b88903 0x16744e0805916e9) (w 0xa7c154859a9383 0x242c209858c96eb 0x1b24388826d0b42 0x104e1b682dd074a)) (q (w 0xcf22c6c4890dd9 0x9b41a446ed969a 0x350e03780ce9217 0xcdc6188c1f16b1) (w 0xfa260fc24116be 0x2aca1f4cacb091e 0x8d461a448f803a 0x2b2e04588d89567)))) (q (q (q (w 0x1942085c5770215 0x40419e4d458c5a 0x35261148c349a8f 0x351a6a5c6131869) (w 0x34ea6a3c1a50462 0x3452242c529090a 0x17ca294c5071432 0xa74338467b8cf6)) (q (w 0x40c0828433007e 0x28ec0bf834d0c6e 0x1a4c34486690e66 0x4f41b887070dfa) (w 0x223c2838866807f 0xe0c1c38afe8ce3 0x353645d85469a77 0x15b26a7c15f1949))) (q (q (w 0x234415e4d5187aa 0x22840d14d53834a 0xde634c83789143 0x32a234cc3770f11) (w 0xa941fb4ca98506 0x15dc4084d55855a 0x1d3423387549aaf 0x4fc50d49cf939e)) (q (w 0x35662bf856c9437 0x213a6adc087028d 0x150c2a3850708d2 0x312e625879e9abb) (w 0x32da6a8c2311aa1 0x69265bcce30962 0x3c66c4d5f8116 0x156c2ac864499b3)))))))) (q (q (q (q (q (q (q (w 0xf4c2dc86488ab7 0xe1443646458a62 0x142450d4d618712 0x8c45c187069437) (w 0xb6c04089b69707 0x29b616e8a6c9ac7 0x3c6b2c211066d 0x2043a44d678016)) (q (w 0x1c0c6124d69905e 0x1c0c5284d6b94da 0xb745db4a51984a 0x119c3fa8c249adb) (w 0x1d64283874e8feb 0x35c616e87f49adf 0x1eda6b9c43d0929 0xddc44649cd939a))) (q (q (w 0x34cc5a24d758f26 0x35de28085449a67 0x331a6bcc6931689 0x50c3c44cc787aa) (w 0x1ccc3404d7b909e 0xcf26bfc6f11afb 0xad41a64d818462 0x360e36786c1074a)) (q (w 0x35d26a1c2f91a85 0x334a6c2c3a3119a 0x1f3a669c00f1916 0x6426c3c17102de) (w 0x3ec0c84d8980e2 0xb6c43b451f8a3e 0x359e3968d669b17 0x221a6b2c2151ac9)))) (q (q (q (w 0xf9c60049bb9376 0xedc1dc87dc9b1b 0x9fc2d882b09b1f 0x1a0c0a7427f80de) (w 0x216206cc0d90cb2 0x1b6a0a7c8570b42 0x16c6007800b0022 0x1b6232cc5250c91)) (q (w 0x1a0e007800b0022 0x1f6c43c88491259 0x17cc1568bd0925b 0x36460e0878497a3) (w 0x29f23ddc26d0f75 0x14242454d938b72 0x365615685f28917 0x97c6cbc29f19b1))) (q (q (w 0x366e1c985729b33 0x1bda6cec13d0345 0x122c0e08d799af2 0x221451488869b3f) (w 0x4fc5484da19112 0x7046704a91881a 0x213c3d4878b0116 0x9b44434da3903a)) (q (w 0x24245a24da59052 0x72c39e4da78a12 0xe3c63c4da98382 0xe3c60c4dab8726) (w 0x32fc3d94dad8452 0x1ed409e8738997f 0x36be414888f0f2a 0x215a6d8cb451b45))))) (q (q (q (q (w 0x22126d9c81b11ba 0x2a226dac82704da 0x446b34d799af2 0x89411483069acf) (w 0x36e61008ae29b6f 0x2d266d48b490e7d 0x1ec43c881c11a19 0x22c3d04dbb90ae)) (q (w 0x95c19e4dbd9036 0x26e613689b89b7f 0x1d326e0c5131571 0x219a3a6c85905be) (w 0x70451d4da79b4e 0x36c66d887829b87 0x97c3f84dc599c2 0x1e326e4c2251b8f))) (q (q (w 0x23440d34dcb837a 0x69e045813d0576 0x30a26e6c8770ead 0x72c2944dcf85fa) (w 0x374617b83ac8a53 0x1a34491896b1af9 0x1f40de8d7d968a 0x7340e387669ba7)) (q (w 0x7340ef875c9bab 0x1d94565875c9baf 0x1f4a6ecc7690ed6 0x46008800f0016) (w 0x1f4e0e381c10eb5 0x1f4c3ae81d30ef1 0xeb418082049bb7 0x21ec3414ddd875e)))) (q (q (q (w 0x119c09e8a368d07 0x1dcc3b487650116 0x119c6d34ddf8eb6 0x1e54445885b0116) (w 0x37860fd8d109b4f 0x378e3a38acb0e9d 0x37964138acb10c9 0xaea008c8610021)) (q (w 0x351e49e86931a8e 0x151442d84690ead 0x37a617a8cf29bcf 0x75c3ad81dd0e79) (w 0x33540e985b083af 0x37a61c98de89bd7 0x36c63d08dbd1b61 0x21726f6c5130f29))) (q (q (w 0x1e4a6f7c7890a26 0xfa6f8c88d0a26 0x2b2c3c4885d0f9a 0x13c201fc7070d26) (w 0xfc3db877901de 0x36c467a84e90776 0x1bf42718be71bb2 0x1bec37887070d26)) (q (w 0x379c283888e97cf 0x37b66f6888e9bb3 0x359a640cc810be9 0xe4463c4df39702) (w 0x37de0fd83b29beb 0x96c3f84df985f6 0x37f646c88289bf7 0x37fe42d84671115)))))) (q (q (q (q (q (w 0x7743ae4e018a8a 0x71c39d4e038396 0x359a702ce030e7e 0x15244434e078722) (w 0x1d3a2a4c7571116 0x2172704c84f0102 0x74c3c94e0b829e 0x74c3c74e0d8ee6)) (q (w 0x18da6f5cdeb19aa 0x3482707c85d029e 0x4f407783390d1a 0x1a6a690c30f01df) (w 0x3fa708c1a30de6 0x12de0c78195096e 0x384e2838a19114d 0x4270acb810e59))) (q (q (w 0x213a70bc391071a 0x3532709c81b1c26 0x291270ccba5139e 0x19641024e1b872a) (w 0xebc1d682f50552 0x366e1148d9a8cb3 0x94c1d781831bb9 0x339c1af8cd91322)) (q (w 0x18945148d9b1916 0x1302673c3810ab6 0x387619e8d9b8aca 0x6940d0808b1759) (w 0x11c416f88ca9c3f 0xbec1024e2180fa 0x8941ce83af075a 0x229c6d14e238446)))) (q (q (q (w 0x389638386931b62 0xe441d682a7032d 0x33415583ac854f 0xa9c1024e2785ea) (w 0x266c7128e009c53 0xb7c6f24e258a7e 0x67c6d14de39bc6 0x1bec34986f11b8a)) (q (w 0x266c7128e010e0e 0x34c4433419f8a7e 0x368a6f2c829111e 0x1c1c3498db1007e) (w 0x266c0cf8e010776 0x67e6ec8866807f 0x37826d8cba51176 0xe443f64dd98722))) (q (q (w 0x249c5d2820511e6 0x18742b347ed8566 0x38ae2b084c09bc3 0x193c17b8d950759) (w 0x38b65f4861e9b2b 0x388e17d8df71c45 0x1a4c15d8de30e99 0x2e940cf8707127a)) (q (w 0x20ac0a688688e9b 0x221c71087569bc7 0x38be414888f1116 0x17d2698cd311045) (w 0xc0454b892f0872 0xe346164e318906 0x37640fd83af1c67 0x38de09d81969c6b))))) (q (q (q (q (w 0x463f18d310021 0x1d1a3f1c0791175 0x68403e874f029a 0x49410b48bb834a) (w 0x384c42e4d31823a 0xeb41688d0d1c27 0x15dc67187f1065e 0x8141c683ac9c73)) (q (w 0x38ee1148927060e 0x34e2709c1c71c25 0xdc469787330bfa 0x219441387930d1a) (w 0x22c55c8dc5111a 0x71c29f899b1c26 0x1fb471d80109c27 0x38e47098e35139e))) (q (q (w 0x71c093853f0566 0x261a008c2311326 0x10f41534e1394ce 0x267c102800f01fe) (w 0x14c4938e3b0936 0x109449789dd0122 0x442678e130422 0x14fc54e86271982)) (q (w 0xacc19b8993024e 0x37bc07787888023 0xb44686881b10ba 0x38ec1978e35075a) (w 0x157c3f8861f1982 0x14fc32887e11146 0xcdc11882b31326 0xa9e25e876081df)))) (q (q (q (w 0x1b8c136808b1aa5 0x3a71cc7c30f9e 0x38f61598e3b0fda 0x37bc5d686c30f11) (w 0x38fe40d885d10b2 0x1e426ddcdbb1a1a 0x222442b88851b82 0x117409d8a4e9b83)) (q (w 0x150a720c44909f2 0x39042808a170fc6 0x12ec4c3841d00ce 0x1f8e08082290b86) (w 0x36d413684e51055 0x1a3c4cc86b3057a 0x15c471f808b034a 0xb446e087e30fe2))) (q (q (w 0x38e471e8e351b76 0x330456b8039054e 0x8bc11889930a7e 0xb4077862d0c9e) (w 0x2d3a3f1c101066e 0x285e01682110976 0x36ee289813d0d85 0x24a436c86e30db6)) (q (w 0xf8450b46db8f86 0x193c31687e31982 0xcdc016801101de 0x264c08081c7024e) (w 0x31c0fd8bfe8023 0x164c2c88e3b00ce 0x15bc6718221130e 0x2a74313864f1326))))))) (q (q (q (q (q (q (w 0x14fc1598125097a 0x287c20e8a1c81df 0x2f9c3498da28dc7 0x266c2a187e38e0e) (w 0x7ec36d89870dc6 0x2dcc3278e3b016a 0x14fc159856f19c6 0x12f41d782291326)) (q (w 0x3bc11781250976 0xc9c19583ad075e 0x44072833504b2 0x4608081c7024e) (w 0x219c077c6810f29 0x1ccc36dc829111e 0x694346892312d6 0x36c442d8ae50116))) (q (q (w 0x11746f24929838e 0x8442128a17925e 0x38941688df6943b 0x36c442d89291a1a) (w 0x174c3288627143a 0x49408e83370462 0x28760e381010022 0x189c5b98593142d)) (q (w 0x8141c88ae0942f 0xb4462c83ad0766 0x221a50fcba511e6 0x1a344918ae19b5e) (w 0x287c5728be79c3e 0x49c29f811d1c72 0x38ca50fc101038e 0xeb41d98c810722)))) (q (q (q (w 0x2e144bd85ef0bd2 0xacc08e83e10d56 0x1734016822f024e 0x26bc20a84548bd3) (w 0x17d41d68561055a 0x17a4241830114ae 0x228c2e6862d143e 0x17a601682310022)) (q (w 0xacc71d87ed18f1 0x1fb60e381270a7e 0x1fb45c08e3517cd 0x4408081c7023a) (w 0x22fa3f6c02d0462 0x17644d7c3e1170a 0xcdc2f487ed143f 0x17a650e822f0022))) (q (q (w 0x6923f6c22f16e5 0x285c4944a1d9a02 0x4040e38b150c4e 0x71c5878e24942f) (w 0x115c212821494af 0x2fc0fd8a570baa 0x49450b8e3b018e 0x404093853f0566)) (q (w 0x25fc1d783ad0022 0x17a40728259066a 0x114c20584f888af 0x8541ea84bf02c2) (w 0x140407285cd0ade 0x1bac37d8db31bce 0x694347889f0d66 0x71c4948ba5024a))))) (q (q (q (q (w 0x24a611783350202 0x287250bc16109f1 0x24a250ec7070d26 0x14fc6ee83010fda) (w 0x25fc1d682d1024e 0x24a60728259066a 0x7ec5b981c717cd 0x115c11789291c76)) (q (w 0xcd412c897f075e 0x40400885e901ca 0x46093853f0566 0x338a22bc5770fe1) (w 0x3b426045e98656 0x1fc412c89298ac2 0xcf419c8e3b14af 0x131451884c097cf))) (q (q (w 0xcf418a8c750ac2 0xcf452b8a9d0672 0x31d43f84a578672 0xebc063844897ff) (w 0x8a419385c3075a 0x261c12c895700ce 0x130407684f309de 0x1584328862d0672)) (q (w 0x15dc5f382450abe 0x264c19e8a5717fe 0x385a277c53f0566 0xaec16883ad1bfa) (w 0x1c1c49e86931b8a 0x295e0e38ba5033e 0xc545f3c7e71485 0x3b45214c818672)))) (q (q (q (w 0x189c19c8c8104b2 0x49c2778a57162a 0x189c008833d0462 0x24a46ca4c81962a) (w 0x3164193872d04b2 0x172c6408301075a 0x4419c833d162a 0x88403583d29253)) (q (w 0x128c116824515a2 0x14040cb807709f2 0x24340d18de70276 0xb4415d86b50cce) (w 0xc5419483ad1bba 0xce429f8229064e 0x2e94117833d0462 0x36541e8872c80ef))) (q (q (w 0x1304568856109c2 0x3425280e9134e 0x14fc52b807704b2 0xce409381c709de) (w 0x8bc008833d0462 0x17bc35540779252 0x9144ab8423125e 0x8bc1938315075a)) (q (w 0x32062528a4294af 0x295e52b8d0184b2 0xce419e8b970c5a 0x38742b085f2972f) (w 0xe7407682ad0982 0x2b941d6832704b2 0x24a45cb80770602 0x1de0088339067a)))))) (q (q (q (q (q (w 0x2e1452384a91379 0xfa2f9ca4307c2 0x34bc3ca403f9bb2 0x1d5a494c829111e) (w 0x20a444788670a52 0x368e008833c972f 0x7ec4cd87e31c01 0x14fc1148c57075e)) (q (w 0x124c71347e3816a 0x13841e883cd0e5a 0x2cc260802507be 0xce412c800d01da) (w 0x1f8c01f8c78804b 0x8c429f874d016a 0x71c00884ef00ee 0x22c4497403f824e))) (q (q (w 0x2e1445f84a90b26 0x189c01f8a4307c2 0x13bc29f85d30ca2 0x368c03b81270022) (w 0x151c2338dee807f 0x22c592474d8a86 0x1dc01f8e2e8fc7 0x22c6093801109de)) (q (w 0x8b418a8e351251 0xcf41878245004a 0x1dc159853f0672 0x49c0e3801109de) (w 0xfc1178a1f1162 0x49c00884ef00ee 0xfe1128c6a8023 0x4203bc43909f9)))) (q (q (q (w 0xa9c19c4011807e 0xf544e8422d996e 0x114c27388b18202 0x1a4c4b386f1034a) (w 0x22c2a187070df6 0x223c42d8507081a 0x71c45fc88710ce 0x310c117822d0c56)) (q (w 0x28724e8c0111146 0x38c42a185f30202 0x219c447850716e6 0x274411785cd0566) (w 0x8bc116862b038e 0x17ce00888a31886 0x274604584671a99 0x168a4c8c3131321))) (q (q (w 0x1fc250ecc8b195e 0x310c32889910abe 0x1e2409f884e98d7 0x1a4c0d281a10116) (w 0x18ac4cd85430e0e 0x287419b8e3518d6 0x40470c8125023a 0x32de4c9853f0566)) (q (w 0x158418b8c4d18d5 0x35365ff8339067a 0x3fc21e84411c6d 0x267c24d837f149e) (w 0x38ec523820508ba 0x261a4cfc53f124e 0x1e422c847788ee 0x150c3838693034a))))) (q (q (q (q (w 0x4744cf8e351336 0x18ac1f08b73024a 0x32dc09785d90fc2 0x310c1178d4d0202) (w 0x267e29f82b31326 0x287419b894b1859 0x22fa616c9911297 0xacc5c08c2d0c56)) (q (w 0x40470c8125023a 0x17cc09381c7133e 0xeb245fc0111886 0xdfc49e8c2d9a7a) (w 0x249c2a382050e0e 0x14fc1598ba5139e 0x32dc5c08a1c996f 0x353619c833d0462))) (q (q (w 0x49c0e38011117e 0x8bc4d748bf8be6 0x267c45f85d91886 0x17cc00881c7024e) (w 0x8ec61e88a28be7 0x22fe17e83ad044a 0x357a61ec2251991 0x1d34383885b0d26)) (q (w 0xbec1d6837f1116 0x4041178b731c32 0x8ec6668cc51886 0x1d361138223044a) (w 0x316e2898c5b0a85 0x17cc3a6c8bf0e99 0x2fb2008c1c70022 0x37422f9c6fb08d2)))) (q (q (q (w 0x2c6464bed8726 0x17ac31d400b801e 0xeb419586470c9a 0x373c67345eb871e) (w 0x386c1688dcc991b 0x219c5148ddd075a 0x228c45f86231b56 0xcc51488870a7e)) (q (w 0xacc6468a291052 0x440e381270a7e 0x213c50d87889993 0x213a673c8cf08ce) (w 0x6840458dbd029a 0xe4c6784da3834a 0xe4c32c4cf1872a 0x1ee63dc8c189b5f))) (q (q (w 0x138626083f909c1 0x261c5a586e302e5 0x40431184cf0976 0x339c6ff8993023a) (w 0x227c37d85430a8e 0x40470c8e1b1c3e 0x1b8e6648011038e 0x38ec1998e1b01f9)) (q (w 0x17644604ce7871e 0x33c42a14db187c2 0x227c16886fb075a 0x36c403c81a511e6) (w 0xcd46f084c519ce 0xf8408e8b730462 0x2584080853f1326 0x188411782b30bb2)))))))))) (q (q (q (q (q (w 0x17644d7803f0fc2 0x1b8c3f08621045e 0x332400881c7024e 0x3b426284a68dc7) (w 0x263417a820499cf 0x3a406f83ad075e 0x187c12c872d0c72 0x13044c3856115ba)) (q (w 0xfc4b0865119ce 0x18e64c9833d0672 0x18e470e855f1c59 0xce400881270a7e) (w 0x19324c6c6e3067a 0x8a41c785c50956 0x2fa412c8c09094e 0xe3c61b44ab81da))) (q (q (w 0x38a449345c58452 0x964396802501d2 0x12c425984af0b8a 0x2ad427083d1079a) (w 0xcf41228339007e 0x13863dc83ac804b 0x12ac12c86231b59 0x263401280ed17d2)) (q (w 0x49c29f82b30672 0x33240088ab50dc6 0x8bc31c89ae804b 0x1b8c01285d9156a) (w 0x332400881270a7e 0x16fc2568a24804b 0x188c32386490636 0x386417d894a8957)))) (q (q (q (w 0x26440808125023a 0x129a256c2b31886 0xce470e8659062e 0x1ee430884ad198a) (w 0x156c312853f075a 0x12b634f8c430702 0xe042568cb51851 0xacc3128c431322)) (q (w 0x8c412b8cb6895b 0x171619c833d195e 0xce419e82571915 0x156e1c0855b1852) (w 0x33240e381270959 0x1f82308c011004a 0x4430880250c4a 0xaec4a88d5c8023))) (q (q (w 0x8c4313873f174a 0x15b411782d10602 0x365425e82a70cf6 0x228c2e6857717fe) (w 0x1ed400887b70f5e 0x37dc3bc40258022 0x276c47e82d1197e 0x1fc2308c7b30b42)) (q (w 0x179c71d86398ae2 0xeb41d782d103f6 0x1ea434087791876 0x1ec454e803f0c4e) (w 0x49c29f82b30c22 0x1ecc23387b70f42 0x1ccc3da80110f4e 0x1bf433486f11332))))) (q (w 0x151c38386fb0e02 0x1e9c01287b308ce 0x37e461d40258022 0x380c39f8611875e) (w 0x9432cc1b91bb6 0x12c011024e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,472924145463132199),(2,1425454),(5,1026919682631073959),(7,1026919682631073931),(8,58337423016358905968320537),(9,657604719695413264),(10,9335178533706638016542),(12,6125535304028468298201679662481442),(17,109962371203209),(18,5111677309753940332954843133370393),(21,981867191937917063),(25,16980517099),(31,12483748009),(45,824246703410593939),(57,626473225306158197038409457805),(59,9224439510927440191642),(108,1683603422718953213516427619811334),(110,8117414157133615882380),(115,14161469587),(119,940939013525957931114429112379),(121,102816619602070),(123,8117409665079062012051),(133,1121528814138851553),(137,12282175623),(138,14094360711),(150,37783211921949165929889821),(151,136904365957321),(163,122407096840658888262115334),(165,1026944424931295389),(167,8855491110951476633678),(206,27808651491857247890653210),(207,871585959134110393705056444448),(211,195612359634028520365793452054),(235,702645114417979425),(264,91819019944070),(265,94018043199622),(266,98416089710726),(267,124804368777350),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,99515601338502),(278,76171588022775453735936183),(279,1917155),(281,161630893957126),(284,8412557571358731853959),(287,8781474434036232470663),(291,819750800968704134),(296,129207314849999),(297,1139543212648267957),(300,102266662445202),(305,8560081976655523029137),(308,2170465435547780508135207559380998),(309,17780452848009533727295386665674227718),(312,76473561115164140616687776),(313,5050916750343899878843975983390752),(314,10994736874783114616842),(315,10994736881380184383498),(317,8892389086209204658342),(319,596758130264273693579135918225),(324,837765199746654346),(325,1053937981860438154),(326,71939720181062681064751242),(331,13578424996242584346664),(339,1130540411842740375),(343,8744693534779314937998),(388,1080969475564880016),(389,14832787611),(396,100067639189650),(397,136355885252788),(398,102266796662930),(400,1139547609687875765),(402,114859759342597481028821024),(418,9149841794328953159704),(428,8781492448434473623694),(439,37782510941170765541015584),(444,2515266397298923014271456770277404),(474,76473782525637020488368316),(482,106115422748829),(487,8781663602815117344928),(491,1139548161054310509),(492,21763284487978060213207046),(494,100067437764751),(497,8781677113610308010119),(500,626473226634521951819382628497),(503,75566276427615165891543194),(506,13356163238),(507,136905372827824),(509,9150666055327558205606),(510,1121528814340014256),(516,1049431082355728518),(519,127558516924585),(520,9224218816401273946282),(521,20771479611373918284407259527203119136),(524,76473708734157127096631496),(532,564564134120640577691844821130),(534,71939720325196013834436806),(536,2515288693821595332952751874785324),(555,138555177181364),(570,626472622134709627167821955244),(571,1121521665568268433),(572,1026944424327389391),(573,1071980970021150855),(574,1026937277300465809),(576,1013430876330533009),(578,75264524628598619060306077),(581,104576031436796394391986205),(582,1026944424327389329),(583,963137300016940955029874106391),(584,8892344068353730928655),(587,1080987069898670224),(588,8265100726655300206736),(597,5132063718713636167124824173740205),(598,2821370972917903787889170579613325711768813599),(602,16443482301),(603,465519862336850895076083253388),(619,125359426732185),(621,136904500322508),(624,76473782561672416254763196),(626,111225787599529900205940815),(631,343046001992640399191567353600420782809135),(632,810742502202261534),(634,4612208486017445355549),(648,56825417187140972093513867),(655,66196547657538609962229900),(659,1139536065151606984),(660,37782510941167466200686609),(664,1139536064882999453),(666,132506990543024),(667,1135030266232520860),(668,1585329197751205905),(669,1135028616763637916),(676,5030631863651944920423190879502368),(679,106114684543129),(685,9334921798841735151766),(697,76473782579687361432944813),(698,1139543212648169648),(705,1117024664621220008),(710,1085492868750647441),(721,106115422879917),(724,2271899778577775211286597128749090),(725,102266863665299),(728,8412526040113757782044),(736,1135039063399416012),(737,1135039063399415980),(738,21925067125340918025608747989920000240152450818080),(739,1135037413930541228),(740,1135039063399170220),(756,136905372377267),(757,9335137989766461956275),(758,9335174030106943537182),(761,13023838208638473871374),(767,14020088505352952709171),(776,7121163875264222076958),(779,9224489064268377325748),(780,138554908508340),(781,134702658117778),(796,138555176681577),(797,1139548710609158337),(799,1058452027854921882),(802,626473226634485914227076202653),(809,14351864145614343323654),(810,37783101309053563100954672),(811,14499438098204019736582),(812,7121154864762405003294),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,1878104952422088730),(818,3023169),(819,3514655),(820,3547451),(821,3579028681705249832974),(823,3219725),(824,1135043460169736285),(825,3318029),(826,3481873),(827,9335178535360469491900),(828,3547409),(829,623997044324505297013253210284),(830,3318037),(831,3318039),(832,114860719424487787185266717),(833,1080962878159519856),(834,3318043),(835,3416349),(836,3547421),(837,3121439),(840,130872971751863002314694698),(841,3547423),(842,14647165183078376472610),(843,1491097),(844,7600761188634916823101),(845,12765628834750780792858),(846,3186983),(847,16980492475),(848,3186987),(851,3350823),(852,1139543211507310793),(853,15571108047),(855,1445681871819456550),(857,3481903),(859,34155991687194967395319822),(860,932347937941610635),(861,3383611),(862,1139548159443050557),(863,132506722255014),(865,309519165923766777377276010522),(866,106115489980585),(867,80273610948675),(872,3547457),(873,14942313105852063088706),(874,16617053865335653605904364094353457167),(875,711649014735487006),(876,1080944184179867760),(877,940939013525975996096715374748),(878,15052993570294320398402),(879,136349240868998),(880,720663362090967179),(882,1013416029702013078),(883,3023183),(885,3481935),(886,11142657661718971670542),(888,3383643),(889,2842911),(890,3514715),(892,1058442130840871051),(895,619041959399944847107890200714),(897,3023201),(898,986403780672577675),(900,1008911880251637793),(904,3383659),(905,3416427),(909,1058466873409683663),(911,8265127720761850642528),(912,990912328639144093),(913,436892596644823057),(916,11585118278274758623261),(917,111526764432600378628030481),(918,1026919683100868776),(919,11806208973589243494429),(920,9224444022773874122891),(921,3416445),(922,1053937981860438171),(924,94905289007684416478355482),(928,75566497644411818020651146),(929,596759038582136555363808968904),(934,41874596835323244053552455299765633055),(943,684627416971264024),(944,1130540411842740422),(958,9224425995178608017555),(959,626473226929692380496578347213),(973,34156139261156903793066016),(974,136355549880488),(988,76473782561672416254722225),(989,94904624852840169098043423),(991,100065357152390),(993,837749804301860922),(995,864771402066083904),(997,1562766664964194318),(999,927821796849270862),(1001,702645111263338527),(1003,1008886590141939808),(1004,24181431311140196295327758),(1006,23879015370781403396653070),(1008,2048207),(1009,34155733428288629485338655),(1011,14631461010),(1014,15705170086),(1015,16913440948),(1016,138555177107636),(1017,5132068675008003069529822743593160),(1018,34155991763780352463994912),(1019,1071984268556034183),(1020,13892804755),(1022,4169450602747650113553),(1041,837768498281513018),(1078,1008905284121591904),(1083,264946673646399610962649014289),(1089,788217906391629963),(1096,8264925050529462878257),(1097,13429788191944845393964),(1098,4169432588349140631569),(1099,8855301942176215605295),(1100,12322934001327489499206),(1101,1139547610225025243),(1102,11142049619144025038865),(1103,3383583),(1104,1445673074652561422),(1105,2048241),(1106,1292568831210160160),(1107,10551947470165694996502),(1108,708176663915671796787114942486),(1109,6420237140058287759494),(1110,1292568830941724704),(1111,8264979067335235330075),(1112,5570617367),(1113,15302492313),(1114,3383599),(1115,1585320400517603359),(1116,46849454592792328503812110),(1117,708167595791243854139286085654),(1118,1589803107410591770),(1119,132504104657065),(1120,8781677116362912743566),(1121,1139536064883155144),(1122,8412670174545636294795),(1123,1058448728514674830),(1124,100617059221639),(1125,309519165923712734181814820878),(1126,11806425149669892284448),(1127,8855419025868775497821),(1128,2482463),(1129,8855139778499468304443),(1130,4612208489314503598097),(1131,1585329197751148561),(1132,10551947470165694996494),(1133,131952738099312),(1134,11142315338119512449038),(1135,747772005199160331514836926478),(1136,1085473625283657905),(1137,100615985512590),(1138,7674638247921580048399),(1139,1364608281359892494),(1140,19647258443765338347929626),(1141,1013416029701980302),(1142,1139543212648366288),(1143,1445681871819423758),(1144,1292559484488826894),(1145,14508844000472858901004302),(1146,125358218330254),(1147,1071984269831102639),(1148,19647258394216945615552526),(1149,29319845686869884500361230),(1150,37782916796570231252451357),(1151,87971601793177),(1152,87971601784974),(1153,15772377295),(1154,932341340871843994),(1155,819742552953045038),(1156,1292586425543950368),(1157,11585037196439035723823),(1158,3514721),(1159,2892097),(1160,309514329630138468605683433504),(1161,29319845686888028321480733),(1162,132504104542368),(1163,24181431311148993462222862),(1164,616566981956874076480680198176),(1165,1932159145617358880),(1166,13355929156955920621615),(1167,2892123),(1168,2842939),(1169,3416379),(1170,2580767),(1171,8855306445777454497936),(1172,623996740063539175849483042847),(1173,9298028310144358809756),(1174,594245071879327059109264850984),(1175,13960339658),(1176,12282282143),(1177,824246703410585742),(1178,1139531116141191322),(1179,12282224679),(1180,932333094467453073),(1181,100615717044371),(1182,3547439),(1183,100617260753046),(1184,9335079442422691348680),(1185,8412584596255769239727),(1186,14315123807345938333762),(1187,139105000005820),(1188,720663361889706131),(1190,9335178507319298637978),(1191,1139516821147566234),(1193,1589797059895279630),(1194,7084265876919165763648),(1195,824241204979908742),(1196,75566276427611317466275994),(1197,1062978718233223343),(1198,932341340804694166),(1199,132504104698031),(1200,16980492507),(1201,19647258394225192422604814),(1202,986388934446801043),(1203,3383631),(1204,2892111),(1205,3416411),(1206,1135044010932404336),(1207,130855844044942),(1208,2744607),(1209,24181431293125797785845777),(1210,1085473625686253728),(1211,1139543209829310624),(1212,127556637876399),(1213,589322330480304826479157575814),(1214,4827778054336911403977479103758496),(1215,103916131229862),(1216,12765561280206010277917),(1217,100617059385486),(1218,1134992872366907451),(1219,16711975116),(1220,19647110820264355939139598),(1221,8781492448984833335435),(1223,1080959577744744497),(1224,75566497671438364191400110),(1225,2040037),(1226,100615380688935),(1227,72544330835976965502140558),(1228,3481969),(1229,1135030266030686301),(1230,819742553893200006),(1231,23021427557442081687052126050434927761354632986655),(1232,34156139369243293977493518),(1233,589330188904001239532652576906),(1234,87421711761561),(1235,75566497788544600430035082),(1236,986391134476787871),(1237,4612122903329129103389),(1238,74961665912330613857763511),(1239,1117024664956977359),(1240,8377254202826782809875593961103402),(1241,16616688737389691836617105506075492358),(1242,11142315338119445266446),(1243,19647258394225192691040270),(1244,32340979549720044529565710),(1245,1117021362932006955),(1246,1085492868750647503),(1247,8781708645408595034254),(1248,5071191731404422082588666576322699),(1249,16645005492),(1250,990912328639144083),(1251,1139548160517701813),(1252,102816619479187),(1253,1950091627960090666),(1254,9298140884736309698590),(1255,1080977169931051089),(1256,34155733428273785071722518),(1257,1657454966879428688),(1258,123616834470152191827386402),(1259,1080943079768596527),(1260,14020088508102268911676),(1261,13577366650333239574576),(1262,13893189774),(1263,1026944424931451080),(1264,7084252354570109820987),(1265,119857975804039),(1266,1026942225169875094),(1267,15302631633),(1268,132505044336841),(1269,824246152782233734),(1270,8855301946026721869968),(1271,15302664396),(1272,7084401006900703273116),(1273,115462613680263),(1274,1013430876397363357),(1275,100616455241779),(1276,7084387452663326171179),(1277,1058442130840731787),(1278,1085491219147604166),(1279,100616052662419),(1280,515043509754858294182025461899),(1281,9224241334398806737050),(1282,8818412964777196601498),(1283,1139548160517701693),(1284,1121527164266995881),(1285,1013397337668722827),(1286,3579082717203525926944),(1287,8781582533070666449035),(1288,986376289995956366),(1289,1058466322915647686),(1290,14094508182),(1291,8117553796212875042955),(1292,157786428899360),(1293,3579078195460010385430),(1294,68915893003520062491263121),(1295,136355549823183),(1296,8412539550912639918227),(1297,563003284097728541),(1298,75566497793053148128592076),(1299,11806479192865420607517),(1300,139104932995265),(1301,819750800968704143),(1302,13356005721448725102666),(1303,106115489833113),(1304,1130532713315066002),(1305,1126034609567867050),(1306,9224430485583491711115),(1307,3579028655864109285390),(1308,111230362982079015997546604),(1309,10551803340134145040406),(1310,68916557171886655438127242),(1311,5756068777307792465944),(1312,515043509127709532471063355532),(1313,14094557334),(1314,106115489833105),(1315,589322330480304826479761670288),(1316,3579082731498653351962),(1317,3579028681705518579744),(1318,1126002722589589565),(1319,3579028655864109285398),(1320,34156139369260889183739936),(1321,1085498367248097449),(1322,106114214789265),(1323,40047739999148151401548991413259395222),(1324,31737992437986521172475938),(1325,106115422724249),(1326,819742553490407558),(1327,87421510336545),(1328,138554908508349),(1329,123617277192009961460531234),(1330,125359158288584),(1331,136905372590285),(1332,8265123242997524987979),(1333,1445681871819456526),(1334,111225344855148633803726895),(1335,1121527164267061417),(1336,1058460275534569670),(1337,123615100291544634567647238),(1338,29319845686895725909377038),(1339,240188175867049786649616834577),(1340,619041959436878880848242917580),(1341,1418702609883824188),(1342,136905372827856),(1343,10551893412126692425745),(1344,1504311682318065678),(1345,8117288055794293702795),(1346,1022417731398590602),(1347,309519165813032273038830600224),(1348,104576695564619044209549341),(1349,544757696257681158551681302668),(1350,123708816728209),(1351,1139543212648333516),(1352,279806791001833856837592784913),(1353,12282150963),(1354,1139540462862344379),(1355,1053962173532463308),(1356,14094090375),(1357,202866405539872),(1358,2048235),(1359,4169450606599229530144),(1360,128108339847318),(1361,623997346519066714172261376202),(1362,1139539913106366621),(1363,8781442908838840983698),(1364,5132068672590077647826769537515724),(1365,720663361621205127),(1366,1085473625619144864),(1367,13577366650333239771216),(1368,562999986770894877),(1369,837770148085883049),(1370,2072811),(1371,12765709898993713274909),(1372,279803768724178316658479456278),(1373,9335178537559157080276),(1374,544757697290793403921059741836),(1375,117269494144196338226946082),(1376,9335178537559492624589),(1377,75566645439072129009819853),(1378,3579082717203525926941),(1379,3579078213603831447581),(1380,130857454813223),(1381,86441553765684210439553055),(1382,2744641),(1383,14020088509751939129436),(1384,16175087817),(1385,15973834939),(1386,130857589080262),(1387,136905171419337),(1388,1085498367919333552),(1389,136905372745935),(1390,139104932921525),(1391,11806208973589042167833),(1392,777502516148493539412584661039),(1393,132504104468625),(1394,132504104444049),(1395,209463475404832),(1396,4612208489316651335712),(1397,851282595832750218),(1398,9224430503728185032843),(1399,1058466873409495179),(1400,122105197422654854925770786),(1401,626473226376046830916977508490),(1402,1950141653927059482),(1403,1126002723327918234),(1404,75564763627951440673325202),(1405,9224214310052061986962),(1406,29319845686869884500394006),(1407,100067639132328),(1408,1058449279075721355),(1409,8892357587952868163744),(1410,932325396946477086),(1411,1085492869623152800),(1412,9298244509317973418185),(1413,15973834971),(1414,1026942225773822109),(1415,1925339),(1416,16712007797),(1417,2150183021712667094620374800023562),(1418,16779190507),(1419,16175161563),(1420,34156139261164601313984526),(1421,3579078222947868188698),(1422,9187564040474582171816),(1423,8781442908838572466311),(1424,12282151047),(1425,12282224775),(1426,4169401053257889218574),(1427,11806479192865622130720),(1428,1058449279075868826),(1429,1126020867820175507),(1430,11806479192865622065184),(1431,8892402596457726746766),(1432,3579082731498653696032),(1433,842273196547989638),(1434,70427603630808318149271692),(1435,106115020095645),(1436,62871485144761566481203340),(1437,869298644146520221),(1438,106114684543121),(1439,96768768688297),(1440,869298644482179240),(1441,75566645222872955261149354),(1442,10551947455322220896270),(1443,130857588801702),(1444,711654512695975969),(1445,9335079442422691332250),(1446,1360178899908419598),(1447,71939498968771828458766475),(1448,134702389682322),(1449,1657454962584191024),(1450,1080994218401956011),(1451,9298023808193931870364),(1452,98416425255046),(1453,9224214310052397531275),(1454,75566276427615712425721994),(1455,12282355862),(1456,8781438389294415822982),(1457,114363102257291),(1458,1017927327454445702),(1459,8043465016613079097377),(1460,11806208973588706598929),(1461,117111881121927),(1462,66195809909386596488265874),(1463,102815075917971),(1464,130855374209190),(1465,15168299174),(1466,9224444022772263690413),(1467,986376289995833483),(1468,837770148085678226),(1469,119860056211602),(1470,626473226745148367570164220060),(1471,15772278971),(1472,229),(1473,1589862480904314922),(1474,1876175),(1475,124808462950539),(1476,132504104689837),(1477,8855139785649448001595),(1478,130857051480199),(1479,986391685037899935),(1480,1139531115805270173),(1481,1080994218401956017),(1482,100616455315594),(1483,623996741244265930397392953375),(1484,1121528814340161702),(1485,9335178522163913654445),(1486,103916332540050),(1487,788217906391654539),(1488,9224444022773874532522),(1489,711647911263723535),(1490,927828394320977935),(1491,13577312602188029493265),(1492,87421443301514),(1493,842261101920100502),(1494,7600896314770914394139),(1495,8855274911783164182555),(1496,1585335794820972573),(1497,7600923311624432263215),(1498,911186135677808726171221499951),(1499,7600923336362504347663),(1500,68915892971992665942253714),(1501,837756402579759239),(1502,986391134678106271),(1503,788217906391621767),(1504,96768768688270),(1505,71939498793112749145948328),(1506,56826413423925238221193362),(1507,842269349062525062),(1508,9224218816400468467851),(1509,864790096045736000),(1510,7084337941660231131200),(1511,1085464278964977830),(1512,76171219038350535755800752),(1513,7084391984856363483200),(1514,9224358436236462350483),(1515,9335151509361906786461),(1516,128656149438630),(1517,87421443252359),(1518,824250002012627091),(1519,15570878630),(1520,13288915049),(1521,990912328102273178),(1522,986399381619163229),(1523,119860660191378),(1524,134704335896755),(1525,1117024664621293736),(1526,139104395731117),(1527,1139543212647907497),(1528,12322906976431257542726),(1529,12322906976431257542670),(1530,87971601817747),(1531,96217939001479),(1532,100617260753031),(1533,824246152782291087),(1534,6899906529720758616210),(1535,1135044010865778838),(1536,129208187142310),(1537,109412078534791),(1538,510083890325488161882828259462),(1539,510085402036187522577743298694),(1540,136354475909272),(1541,136354811609240),(1542,8633787863964255625246),(1543,1008927827197264028),(1544,56826413423925238221193367),(1545,819734302320615439),(1546,106115422920864),(1547,12282093703),(1548,76473782561672416254722220),(1549,1071980967940710535),(1550,138004280074406),(1551,130854166069423),(1552,9224430503728185057419),(1553,76171514199768713148104873),(1554,12987016787981905813536),(1555,986380138286637190),(1556,139101174456496),(1557,134702456807590),(1558,11142702718605899120654),(1559,139101174358189),(1560,1071953480082833547),(1561,134704805863570),(1562,102266863780006),(1564,16980467887),(1566,138555177181353),(1567,1071984816164249742),(1568,842273746303697030),(1569,1925307),(1570,8781492448984833450123),(1571,75564800543955386132258950),(1572,869294795721678993),(1573,927841589400035343),(1574,1130512370671730834),(1575,619041959399953863654402900110),(1576,235851754471456),(1577,139101174407344),(1578,1139531666702287002),(1579,103916131229846),(1580,132507124932784),(1581,37783101309056310537617437),(1582,824246703410618515),(1583,103916332572838),(1584,7084265882967285121088),(1585,7084252339176946802713),(1586,16846184619),(1587,7121168378859754864656),(1588,824246703410593945),(1589,623997346850905419124636500135),(1590,837770148085899433),(1591,106115020087453),(1592,136904768463029),(1593,8265069165717538734161),(1594,1121523862846480534),(1595,623997346519066714172260974762),(1596,136351522848936),(1597,100615985520787),(1598,13355924648408021327914),(1599,589321724873593299405102047376),(1600,120410416005267),(1601,589328374592853540312551121064),(1602,12282380441),(1603,125359426871453),(1604,124806650757288),(1605,8412557571359201657000),(1606,5132046384529775354456588934168728),(1607,8412526040113757872262),(1608,106115422871725),(1609,1117012564825317469),(1610,15973703867),(1611,16778911919),(1612,61057653792573688533360749),(1613,1058449279075877039),(1614,6936818044912480411754),(1615,2048175),(1616,1012654900665982928595003260938),(1617,990912328102273181),(1618,619038935314314707081465405594),(1619,6899906541816393212058),(1620,71939757079054428111249543),(1621,1126029664986939562),(1622,1126029664986677323),(1623,68915893003520062491336849),(1624,153824247165813226898073070772647151149090),(1625,619028357213379572675351134238),(1626,5132068674705771614604173002571953),(1628,846779546565165203),(1629,309519165923766788373264859153),(1630,623997346519066714172261015722),(1631,8855148803289835233310),(1632,12282380435),(1633,12282380463),(1634,1026923531660001430),(1635,1504317187862159374),(1637,12282282119),(1638,138555176681641),(1639,1058452027854938281),(1640,12282355871),(1641,626466575550026989830371754123),(1642,810742502202212376),(1643,1139544860909068476),(1644,1026919682631098536),(1645,927840490828922958),(1646,106390084321065885076029457),(1647,12282380447),(1648,86446239585456102966550542),(1649,16712106225),(1650,16711065705),(1651,136903829119155),(1652,981870484633411611),(1653,1139516821147631786),(1654,1071953480082833451),(1655,1053944579600277547),(1657,869298093987979409),(1658,711654509138894875),(1659,6862891406993494630427),(1660,100953939941889617062133774),(1661,139101174407328),(1662,1008885483583037465),(1663,225322920576877649162462814222),(1664,8080606251674311745686),(1665,12282224691),(1666,720663361889624199),(1667,11806425149670160719904),(1668,197919140020263),(1669,8265069139324829949967),(1670,23878056036510077672480790),(1671,109412398870107956040917039),(1672,869298093786661009),(1673,6936696433977169379421),(1674,86441553675605619815735313),(1675,1013416029702013070),(1676,122408351372412926619615298),(1677,123315045737123898500644930),(1678,75566645434563581109944459),(1679,720663362091032723),(1680,31240570030075067816564314919032578077),(1681,788217906391629969),(1682,1026944420635943057),(1683,13577312602188029632529),(1684,16779190447),(1685,106115020071065),(1686,1418650926796947470),(1687,37782510797047329315872797),(1688,124806851911818),(1689,264946977058585738679398146062),(1690,1139547611097555120),(1691,9187564041576979857568),(1692,14020088509750865256508),(1693,851283146125410461),(1694,1360184397399375886),(1695,76473782561665818178420924),(1696,1292559484488859662),(1697,72845455256526777952116878),(1698,1135037963686330554),(1699,130872971697813208642609166),(1700,102266863722662),(1701,9335174032306906521766),(1702,2676369848565436292321993402296702566855467040),(1703,619038935314314707081465405579),(1704,130857453543463),(1705,14206428078128464511811598),(1706,136905372442797),(1707,136904835514480),(1708,1121527162387898534),(1709,1002758937318736161087940681743),(1711,10551893420373096783894),(1712,9335061411529963667552),(1713,23878683284360327426474001),(1714,100615112966278),(1715,1026921332435419304),(1716,7600923328665922953231),(1717,279807093454708262015361998880),(1718,62266763971508573785415695),(1719,9298140877039728304144),(1720,279805884528888647386187292704),(1721,8265136755452319170704),(1722,9298239962829606625341),(1723,1585388571379499040),(1724,309517351944682983435171766286),(1725,8043708243427744768027),(1726,37782289436108549129478158),(1727,126045755119628984131215389),(1728,12282150951),(1729,1059696320886729280101571313679),(1730,792357796324418850233786949664),(1731,8080601748622762098766),(1732,66498483964537087903039633),(1733,264946673867810079443064709137),(1734,129208186880135),(1735,2914887322415409610766),(1736,7084252339176946802719),(1737,1139547611097333965),(1739,1026919682966642856),(1740,1049464069583937707),(1741,131405733748886),(1742,10551803340134145040398),(1743,32342344752912628957028366),(1744,1053948423999193194),(1745,5801308950768048777592174132060182),(1746,1117021362930966571),(1747,5030631858818529177841399593435167),(1748,702640713216827423),(1749,1139547058120138920),(1750,76473782561672416254763189),(1751,626473226007256072877132464280),(1752,125358554341518),(1754,8855491099955487432747),(1755,1080963428250927248),(1756,132504104411281),(1757,309519165923789295375412879389),(1758,7600896314764337471503),(1759,100617193595030),(1761,10551974491763392094230),(1763,1135044007376068777),(1764,138555176657065),(1765,8264843959342521901073),(1769,37782289436116795466686481),(1770,864774697848676383),(1771,711652310518341665),(1772,106114483200145),(1773,711654513232846881),(1775,39881018510486676760595051154692628504),(1777,9298140900131283918875),(1779,106394622638968621897580576),(1780,1139516820207952017),(1781,54408008319310178454085665),(1782,1135043456008986717),(1783,9298086840441269624910),(1784,9298239962829606887517),(1785,100617394946216),(1786,9150454359203949904029),(1788,106114214764689),(1789,1135044007376003239),(1792,106394622792125094088638496),(1794,711652313672720417),(1795,68915893012527261813112989),(1796,8043708236831480209423),(1797,9298240005716868702286),(1798,8855139800492855271457),(1799,940910601039015841510602686524),(1800,264946977058585738679398121486),(1801,136905372762319),(1802,98968060395688),(1805,139101174210705),(1806,131405733879958),(1807,5801279234161443803717103689916438),(1808,309519165923789295375412879377),(1809,623989486767011052684856983697),(1813,128107198865558),(1815,5111781310923889586304005880274975),(1818,564558994783788007437322297478),(1821,4868332960351350053589740397199504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2519689,get4 s2519689 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2519689 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x384a308c1fb0c21 0x1b8e01280110f5e 0x1cfc71d86391129 0x49c29f82b3197e) (w 0x1ea231cc0110f66 0x276434087b11206 0x1bf433486f10e66 0xdc42a187070df6)) (q (w 0x18e430887790a26 0x943db87a1007e 0x9600886e30f66 0x1ecc65f87fd0e7d) (w 0x49c32c80248c73 0x10e421640258022 0xf842e7892f0a6a 0x14d65238b72885b))) (q (q (w 0x9600880250f69 0xacc65f8ba511bd 0xe3c3098d3e8dc7 0x188c6d784f1099e) (w 0x13aa46fc03f0f5e 0x1ea4206850919ea 0x1b8c70d877911be 0x1c1c37d893d0de2)) (q (w 0x1e843d384670a8e 0x1ec451487b30cb2 0x14fc0938025156a 0x2e0c61a46e38022) (w 0x32fc39f8e3b11ae 0x1ecc093853f0566 0x150c30388bc91af 0x1de467a85091492)))) (q (q (q (w 0x25843d488d71c36 0x28a432c86e30bb2 0x1e8455a87b104da 0x49c012803f0022) (w 0x1ed2012c0110f6a 0x28e2116c8a3045a 0x18c44ec860b06ca 0x1c0437e89990e66)) (q (w 0x18443bc85130a86 0x168431c87b50b42 0x8bc3db822d0f66 0x440128c430f62) (w 0x6e41e28dda845b 0x8b60128127045a 0x15ac19a823b1965 0x32d430e85c5097a))) (q (q (w 0x1f844c887b9045e 0x30a431287af156a 0x32341c083af0372 0x14fc0938025045a) (w 0x381a008c0110566 0xe346ed40259a56 0x14a43b5422d99aa 0x1cec711822c8b8b)) (q (w 0xebc1d982a50a7e 0xb7c4a9422d8372 0xc1a308c07d0a72 0x34bc3c946398552) (w 0x1dda32cc88d104e 0x4cc39d87650b8a 0xcbc1d683af0602 0x15dc67187f117fe))))) (q (q (q (q (w 0x13bc57a87068b8b 0x14a40a6822d0a86 0x1d943bb876b0a0e 0x34bc39e44ef8022) (w 0x196430887590e8e 0xce419e830f0462 0x1c1c34988bb0202 0x249c0fc899b0a86)) (q (w 0x23020fcc53f0566 0x15840d28e1f00f2 0x187c349810109b2 0xcbc4bf87070672) (w 0x266c1ce8543064e 0xebc1d98025054a 0x264c29f81f90402 0x189c00885c509de))) (q (q (w 0x136601f85d30ca2 0x16c42e2c3271909 0xebc1d98025054a 0x13bc26c81b90382) (w 0x1944313803f1326 0x19a46bf40258ba6 0x1c1c37d86fd0eb6 0x8b439d854315ca)) (q (w 0x1ddc3b585070a52 0x4fc40e422d8eca 0x945cb44d98f06 0x36e42e986510c4e) (w 0x19443138011045a 0x34ac63c422d8ba6 0x14a62e2839c89df 0xebc1d982a509de)))) (q (q (q (w 0x443ba81f90402 0xa94277879483f3 0x6e40e083af0766 0x94116877503f2) (w 0x442e986510c4e 0x12f45ff4025807e 0x8b63b0857703f3 0x8bc3ba84ef9146)) (q (w 0xcbc09983ae8b8b 0x15dc67187f117fe 0x34ac6fa8a2e8cb3 0x1e5469089288dc7) (w 0x223c4148c791bda 0x23523d7c2f70752 0x1d5c3ca89290bfa 0xeb445dc365111e))) (q (q (w 0x1ebe3718db90f5e 0x36e43d788bb075d 0x19643718b490dc6 0xfc00885c51b72) (w 0x2cdc66a45c5804a 0x1cec3ad8dd903f6 0x1dcc3b88e211b76 0x14a232cc7650eee)) (q (w 0x1962294c3b305ea 0xfc01285c509a6 0x14a41d747af8022 0x1ebc3718e2f0402) (w 0x9400885c50cb2 0x18443ab4025807e 0x57436f45299116 0x1a3433183ac8b8b)))))) (q (q (q (q (q (w 0x72c43b8d1505a2 0x219a32cc14d04da 0x20a43ab87951ba6 0x443ba4663911e) (w 0x36dc19783ac8dc7 0x21de23889da8f5f 0x443ae84d30f69 0x1b8a012c0251177)) (q (w 0x1842371c0251452 0x1cec6db8c350462 0xebc1d68e1b0372 0x1b8c3b9875d0566) (w 0x440128395145e 0x13146d88dde8c23 0xebc1d68205017e 0x1d743e9876f0a7e))) (q (q (w 0x1b8e00886e30c22 0x1b8c1c9838f19a9 0x1dd40088025007e 0xb7c44a46e38022) (w 0xe3c17d85b08edf 0x22f631188a2912b 0x20a43ab865910ce 0x28a46dc80331b42)) (q (w 0x369a32cc62f0bbe 0x8bc4b084d3135e 0x138246bc659156a 0x134c70e8dab17d2) (w 0x235c3278117190a 0x138632c8ab5007e 0x196651d88a70f15 0x9430884e10dc5)))) (q (q (q (w 0x1e3c1c9889489c3 0x7046d483af0766 0x184401284e10372 0x1ed426986e2804b) (w 0x1ff439d4025804a 0xebc1d681fb05a2 0x13bc3b985a106fe 0x946218771045e)) (q (w 0x3532270c0110eee 0x1da455c81010e9a 0x310c11784ef0ee6 0x13843ad8513004a) (w 0x267a270c0110eee 0x13bc27085d914de 0x1dd40128c43045e 0x322c64244e18022))) (q (q (w 0x13be5c08b89117e 0x88c1188a1d0a51 0x45c6428cc5067a 0x13bc26980251702) (w 0x1f4a270c02509c2 0x16c21e2c1b9078a 0xecc1bd837d1b92 0x13be52d8993075e)) (q (w 0xf142778a5b0f29 0x9427081b90382 0x8ec12f8568878b 0x13be109859c89c3) (w 0x253a294c8e70571 0x18e414f8a950306 0x8146148c8d060e 0x12b20c1c381075e))))) (q (q (q (q (w 0xebc0dc86250fc2 0xbf401283c50702 0x30a429f82b30306 0x22e20c1c025078a) (w 0xa7c54a894f0a02 0xc1c31c89cf174a 0x189415988a30fc2 0xe041d781b91852)) (q (w 0x156a256c025078a 0x12b40c18223022e 0x26420c1c3c5004a 0xbec66a84ad9886) (w 0xebc0c1820105ea 0x189400882b31852 0x22ec1e280250702 0x31bc12c8cde8023))) (q (q (w 0x2ffa012c1e718ba 0x1cf20c1c5770246 0x38243a387590e52 0x31ec60342fb8102) (w 0xeb462b8259001a 0x19a417d82bb05a2 0x379c42d8707127a 0x75c0088b230566)) (q (w 0xce4187853f1336 0x28c217dc33d0462 0xbec52184a901da 0x9417dc1230672) (w 0x4445181830c4e 0x56409181b0804b 0x8bc11643c583ce 0x24f41938c2c8b3b)))) (q (q (q (w 0x379c006870704b2 0x37b403c82b30162 0x8c461381b714ae 0x2c8c0918339067a) (w 0x4431683c503ae 0x9645180250b3a 0xb7c2f38ce511a9 0x22143a9879106e2)) (q (w 0x2e2a1e2c8251112 0x16c6136869113b6 0x22143a984710789 0x1cf42388792878b) (w 0x1e4c16f85b08c23 0x249a2d8c73d0f22 0x79c63783b318da 0x18e601280110566))) (q (q (w 0xcf45ff8ce71c55 0x1a4600881230672 0x1a4431c82fb0021 0xbee2e986510c4e) (w 0x1a463f887af0c3d 0x1b8e39e876f0f25 0xf1431a85fd1215 0x1bf433489990e66)) (q (w 0xdc42a187070e02 0x1dbc44643c58a26 0x1dbc413474d8eb2 0x1b8c3a683c50e8e) (w 0x75c15986910ae2 0xf16012863905f6 0x15222d8c6110b61 0x1c044cc85b106e2))))))) (q (q (q (q (q (q (w 0x20a46f685430e0e 0xbec1e2888f03ae 0x3592012c0250c72 0x2345bb41d7982e) (w 0x35941228b9485f7 0x170421f82ae878b 0x47c55542af8b86 0x15243708d648a93)) (q (w 0x940f885b198ba 0x48c62b45c18022 0xebc1d982f5073a 0x4401285c103e2) (w 0x2fec09181b4804b 0x14c4ff81d6873b 0x43c0ebc1b1036a 0x96008802503da))) (q (q (w 0x255a2e0c0a111e9 0x18e602980b10ff2 0x32406784030071 0xe461c88974819f) (w 0x6d2201c1550361 0x18e609181b10c72 0x1676621859d1145 0x1d5c371c08110b5)) (q (w 0x1d4e05081b68e9b 0x2e3419f8357036d 0x302c6624357848a 0x7b42ce81231712) (w 0x167629f80250022 0x10223b8c5cb15a5 0xacc44b426184c2 0x1dde2e68a528813)))) (q (q (q (w 0x23da1e5c3cb1611 0x794370478f8bb6 0x1e463158bd48dc3 0x307a3e9c2251999) (w 0xbe413f48898bb6 0x22565148c3c84ff 0x296244bc62515e5 0x8a42b948b98aa2)) (q (w 0x16a62a985a88ae7 0x2a42218c5530861 0x7046974553837a 0x86610c82969177) (w 0xd5a14bc6251969 0x316433d43578c9e 0x23560f689008cf7 0x32a246bc5d5137d))) (q (q (w 0xe1c13f48df8bae 0x239e0e08a1a84ff 0x9ca47bc1d91355 0x5a44ab42738b9a) (w 0x48c5b781b106ae 0x228c621822f0b3a 0x113a1abc011004a 0xf2424c459d88d2)) (q (w 0x2dbc5fe81b08933 0x168c14f8a049203 0xf542288e0a9297 0x179c2f285710ace) (w 0xf1600783c492a3 0xcf4501823b18f1 0x11444a8885892eb 0x31341d683d505a2))))) (q (q (q (q (w 0x26644ba864f06aa 0xc4c37d870112ce 0x273c02a8079045e 0xc5c60b82110142) (w 0x238c091833d0672 0x2f940cf495183e2 0x28402b89511c02 0x6e44718c170422)) (q (w 0xce418b833d03e2 0x278c620419f8246 0x17220d4c1a902da 0x18a431f8cab1812) (w 0x15c0f6853f033e 0x238c60b821100aa 0xcf419c83170352 0x1584626419f8246))) (q (q (w 0xc5c0cf869118d6 0x7c40918339067a 0xd5c01280110566 0x4409180251202) (w 0x67e1518cd8804b 0xc6c30b83cd1725 0x2c6a18dcdb70f72 0x193c2fa43578286)) (q (w 0xf122e4c5bb0ae6 0x36dc1d643c59442 0xeb2480c38f0f73 0x7c431283810636) (w 0x3b45218c068637 0x254612c800d01d2 0x24f435586e30575 0x14e43b787070ae2)))) (q (q (q (w 0x8c4445875705be 0x48c5918951067e 0x8bc0f889010372 0xacc00880250636) (w 0xd2a18dc025156a 0x302460746e38cd2 0xce45f683c50bd6 0x25840f681e70246)) (q (w 0x18ec2ab85cd117e 0x9429f831b1146 0x6a44a5431b8022 0xce434f855b062e) (w 0x25421e2c123067a 0xce41e282590012 0x7c451489010246 0x4401282b30636))) (q (q (w 0x75e09181d6804b 0x21ba008c011004a 0x189c36d40258b42 0xf1631587e08637) (w 0x31e22adc03f124d 0x252e1d785eb86f6 0x1cf24a8c4a909f1 0x28fc3ae49758386)) (q (w 0x17ae1be85ea931b 0x267e6ec838d18f1 0x6ec4ba49ab8f2a 0x37246b34975931a) (w 0x26be152899306f6 0x9c2197c32f19c5 0x11ac46542719386 0x26fe1568c769197)))))) (q (q (q (q (q (w 0x8524e1c5190a99 0x176c1fd4a1b862e 0x22240024a1d8482 0x15544a183ae9443) (w 0x1eaa2aac2eb143a 0x28be5a487511b96 0x1e32518c5d70ca1 0x175c5694a3f8376)) (q (w 0x295e132834c94a7 0x23aa494c92910e5 0x1e403e87b50246 0x29661128ab291d7) (w 0x219c52dc5d71615 0x1d5c0088cdd0ff6 0x6e40ff81fb10e6 0x232e16f88ca94df))) (q (q (w 0x2a461b8813d0695 0x97c66284bd0ad5 0xa9449382270476 0x1942113c3af0766) (w 0x3ac31684c10aca 0x18e41ce8bdd02ce 0x2ace59181230362 0x14ea243c48713dd)) (q (w 0x17641f08481079e 0xbae1758888879f 0x12064e7814d149d 0x2dc0bd81790ca9) (w 0x1c9c349867914fe 0x1d5c16f846b13b6 0x80c3ca87b5174a 0x216c0dc81ff03ea)))) (q (q (q (w 0x310c443822702f3 0x17aa0bdc7fb1116 0x5e40bd83af14aa 0x310c1178887143e) (w 0x19420bcc7fb1116 0x248c4b587330636 0x68c4dd868d0ba6 0x4f416f88eb0a52)) (q (w 0x80c3ca87b50eae 0x222c0dc81ff03ea 0x4443981791052 0x15320bdc88f0ff6) (w 0x4f43618501090e 0x232c3ab83af1356 0x287c3da885b0116 0x21fc1178ab3110e))) (q (q (w 0x20a401f87fb1116 0x18e2113c88f02f2 0x5e42ad44879646 0x44439817b111e) (w 0x13343ba453b8ff6 0x216c0458d7d0376 0x20a44478795079e 0x21cc0eb87b510ce)) (q (w 0x14ec1d7899f0022 0x89c2e986510c4e 0x223c0bc803f02f6 0x5e63fd801110e6) (w 0x1ccc37d8a6f0db5 0x1a3444f892312d6 0x6e466887b511b2 0x20a443380790aaa))))) (q (q (q (q (w 0x310c31389830592 0x222c447822f18ca 0xbac12083fb193e 0x252a0bcc1790bb6) (w 0x2e920bdc915155a 0x173403c849112de 0x102c1f089fc844f 0xf8423f853485d7)) (q (w 0x13ac175885a879f 0x2d14346896b1512 0x221c4338c93027e 0x4fe3ca87710c56) (w 0x25ac399831b15c1 0x4f40d1868d1246 0x1ed4113813f1052 0x7fc0fa82030f2a))) (q (q (w 0x223c3fd801110e6 0x4fe0bc88a30372 0x145428b83cb07a5 0x2b8c33142eb8c4e) (w 0x21fc58382eb02f6 0x5e4451801110e6 0xe4459b8c7882f7 0x75c00287b502f6)) (q (w 0x4fe0bc88bf027e 0x4fc0bdc2f11111 0xa5c2d1413f82f2 0xe04312899108ea) (w 0xbae28c84aa82f3 0x1d5c09e88eb0a51 0xc6e00289bb0f2a 0xc6a036c06d0891)))) (q (q (q (w 0x14445875705be 0x1de40e7873e8637 0xeb21c8c975131a 0x247c34d43cb85de) (w 0xfee0a18509184a 0x5e609f8ab502f1 0x1246002801110e5 0x33ec1c082970761)) (q (w 0xe4c175881c852f 0x1d1c411881b0aa6 0x209c41287a10f06 0xc6e18d87b485d7) (w 0x8bc01f8a1f05d6 0x24040ff81b9156a 0x12440fa813f0406 0x37a463c417982f2))) (q (q (w 0xfc09f8cfb090e 0xbd429782ea890f 0x208c1c983b104e2 0xc6e1c8831a85d7) (w 0x14bc1ca82710761 0xc6c1c98d1084e3 0xbac13884cd18f2 0x8bc01f8a1f090e)) (q (w 0x5e414b8cfb0922 0x28720bcc13f156a 0x1a7c117827194b2 0x4fc55a81790bb6) (w 0xa5e2e683ce82f3 0x31e42b78cc70b91 0xaf462983650462 0x1acc37582d1069a)))))))) (q (q (q (q (q (q (q (w 0x1a3434785291246 0x1ed46708ce910b6 0x221c41485cd04da 0x7fc1018227052e) (w 0x25840dc849103ea 0x1455a822f117e 0x4fc0bc85cd0d3e 0x21b42938b06844f)) (q (w 0x441138cfb12ee 0x15e42ab88bf000a 0x5e409f88a30c76 0x9046298c34844f) (w 0x173434f822705e2 0x330209fc13f02f2 0xc4c5dc4179862e 0x90419b8889062e))) (q (q (w 0xa5e1098c76844f 0xbae6ea8dd70f45 0x3440668065040d 0xc6e0ee874881a3) (w 0xe4615b8d6d0579 0x2caa1e7c1e500b5 0x34e2243c4210c4e 0x2fc2248c50715ce)) (q (w 0xe2466944ab88ce 0x82a28ac62506c2 0x7dc28845178132 0x145413e8cd28a23) (w 0x14d62cf864a8a2b 0x14ee1328365136d 0x179a2a9c6af0749 0xc6c3b345559536)))) (q (q (q (w 0x10842ea86fe8637 0x15e66c887a28ab7 0x34722e4c16713d5 0x7dc0c745eb850a) (w 0x7640e68778831f 0x149427d45798af2 0x192e04f88e28c77 0xb22331c1e318d1)) (q (w 0x8d62e882ed046a 0x1152176c6270bd5 0x5ac2e445eb937a 0x7840ef873a8b93) (w 0x18ee311863a8d5f 0x1b0e5c7805511c5 0x1bfe3608a930695 0x1fee21083ef1425))) (q (q (w 0x962411c6231581 0x894111833b198a 0x27ca2c1c5570b06 0x129e5b58009094e) (w 0x1162015c0090055 0xb4461848eb80ae 0x252e07f8196923f 0x5bc44bc317112d)) (q (w 0x155c2ac85f092eb 0x10740b884fc92ef 0x233416e88ee931b 0x267e25289c491df) (w 0x206a4d5c2dd0bc5 0x27163d387891522 0x13e24f9cc5f0759 0x18e24fec28d00b2))))) (q (q (q (q (w 0xb446764639873a 0x2a2620b89ee94df 0xf4a549c1011531 0x2a6e26584c910fe) (w 0x2ab64978437152d 0x1cea465c0811195 0x4845554ab383aa 0x7440ed873c9557)) (q (w 0x2ace559875a9573 0x2b063aa81db0ee5 0x195214bc21f052d 0x85c14b465585ca) (w 0x2b4e0b58aec852f 0x4a571c37713b1 0x349c4084ae583b6 0x308a573c8050e8a))) (q (q (w 0x2c742bb86bf04ae 0x19561bb86548d7f 0x3fa576c87b07a5 0x2ae45594af381c2) (w 0x7240df873c9567 0x2ae60a684e88e7b 0x38143b68cfd0f55 0x1d9c0dd87a295eb)) (q (w 0x7143ad41bb8f0a 0x2c6e5b388309613 0x15125a4cd510575 0x11a404085f38be6) (w 0x1db40ed875096cf 0x227c56546af8d5e 0x30343d94b6b8d92 0x2c260df8b0896ef)))) (q (q (q (w 0x166a012c02510e1 0x19bc3854b838512 0x213c23388648cdf 0x2e2e2068a2c8e17) (w 0x2e3e42f8acb0f55 0x20cc3c681bf0f55 0x172c56c45798af2 0x119c3d94ad98b5a)) (q (w 0xc6c4194b938f4e 0x234c41d431b8d5e 0x1d740e8877891a7 0x21720ddc1bb1612) (w 0x11ac32a46998d32 0x29de2348a768cab 0x1a6c021807b01b1 0x259c378844f09ce))) (q (q (w 0x103423485450df6 0x3661218b1e80f7 0x1d7a0adc15b042d 0x119c442475f8dc2) (w 0x176c11b8d589613 0xf9c121856e963f 0x176c5044b978bb6 0x56e0af815a9413)) (q (w 0x114c228840d1611 0x2f5601288749613 0x34c253bc1cb14ed 0x34cc41c4bdd850a) (w 0x75439f4be58f0a 0x7343da41d58ef2 0x7343cf4be990e6 0x145c0db4bed9012)))))) (q (q (q (q (q (w 0x2f9441845178362 0x172c2c085f097cb 0x75639e81d48b03 0xcfc5fc811d0425) (w 0x24a649487b48e7b 0xfdc67185bb0fdd 0x8fe013823e8b77 0x26023f7c1e90f09)) (q (w 0x103440749219242 0x6844538cf69303 0x301e03f81a497fb 0x24ba20ac415125d) (w 0x9c0154c0b88ee 0x303603281908057 0x245a607c625193d 0x33a60fc40d04da))) (q (q (w 0x2882613c2d1009a 0xe946838c2d85a2 0x30ee1c089ae986f 0x228609e88a116d1) (w 0x33025b4c09108b1 0x22c2284c3d862a 0x1b62de806c9883 0x2762249c4350925)) (q (w 0x142448945bd8a02 0x31ae0b18ca49227 0x338a63bcd410349 0x92c15b4c2b9856) (w 0x7412589b2990b 0xaec15c80d7008e 0x1a4c49e81a50346 0x17341fe49b38646)))) (q (q (q (w 0x74023865e87fb 0x68c15d82b901ae 0x22c44f88b51abe 0x8ec2bd8262991b) (w 0x29f415483fc84c7 0x32a631288a29927 0x224e1368b2d1125 0x62659c2551171)) (q (w 0x26cc1d24019990a 0x1bb24d9c6d1074e 0x279c0c846ed927a 0x3160628198990b) (w 0x28d60b486291469 0x34a65ac43f1955 0x64209bc191026e 0x32aa65bc06502aa))) (q (q (w 0x4d407f4cc78b66 0x65c0ca84b30652 0x341b0835f009e 0x101c01c404f82be) (w 0x332604587dc880f 0x14d2335c4670cd5 0x26641d28a6d06ca 0x151c38387010da2)) (q (w 0x341a29ac46705ba 0x7b40d84cd386ee 0x188420b8cc683db 0x142416e8a0c998f) (w 0xffc1fc8a1299ab 0x227616f889c99bf 0x2f8a5d5c1e91755 0x141c2734be382da))))) (q (q (q (q (w 0x339e051821499cb 0x1f1a373c6e708a1 0xd942de4ce9824a 0x20cc28587ee8b7b) (w 0x11a42f947ef8a0e 0x33b6120856e8be7 0xcf21acc359036d 0x6a609081650352)) (q (w 0x2d1a379c6f309d9 0x188c5124cf18582 0x33de55a822e99eb 0x1267ecb5f1021) (w 0x25c453f42b5856a 0x4ec3ee4d11889e 0x188c27b8b4b0816 0x34864b884529a3b))) (q (q (w 0x34ae0a686f311b1 0x335a697c1690a29 0x2ff440e4cd79186 0x16b41da46598cb2) (w 0x165c21a8a7897fb 0x29e608b8b5e8b2f 0x2f7a699c2e50bc9 0x108427f4d3f87aa)) (q (w 0x14b62968d889a83 0x19226a6c5070a85 0x103453b4d518c4a 0x15ec2e685f694ef) (w 0xdf41738b428af7 0x22c53545f784f2 0x15b2535c2dd119a 0xb3c12f80791502)))) (q (q (q (w 0x8de11b85db167e 0x151a540c4710a89 0x14242754b3f88ce 0xcac3628cd889d7) (w 0x30625a1c2791832 0x21da60cc2290c26 0x1cd41ae487785ca 0x2b9c400473586be)) (q (w 0x344603f8d1095cf 0x356623284610db9 0x1c02275c14309d5 0x19d605b85470cea) (w 0x1a0a397c1bf0e5d 0xc326aec3850712 0xb3e61882cf011e 0x49436c430d8502))) (q (q (w 0x35b65af8d67823a 0x301a6bec4bd163d 0x1d54560840d1a42 0xf544328a7910b2) (w 0x20ec03c80a3011e 0x89c4c1856f192a 0x294c442822f0bb6 0xa045af810110f6)) (q (w 0x90466887b31ada 0x21940a68826844f 0x2b066ea883290f7 0x27742f7805d1781) (w 0x2d8e04f8b630d56 0x28d651a828715f1 0x171e15686410b8d 0xeca320c2dd056d))))))) (q (q (q (q (q (q (w 0x2a424d7c3af135e 0x4f46964af9924a 0xffc24d4bc19522 0xef42c488468937) (w 0x199453645898772 0x270621089c08ccb 0x2582690c6c91a0d 0x1df44d34d2d8bb6)) (q (w 0x341a6b6c00d02de 0xb445f746658cca 0x2f261438bc897df 0x114a062c0c70189) (w 0x1f44794d7f8116 0x80610080d29b13 0x29fe17288a514fd 0x28146c8c4bd168d))) (q (q (w 0x32bc05680530c7e 0x1cb42d18c91053e 0x264c01383350626 0x15fc25e8bde8c7f) (w 0x1cfa31fc3350c7e 0x1de43d887a70caa 0x31ca32ac7a30f6e 0x1a3c4cc85e7139e)) (q (w 0x15c44cd8655034a 0x82460e862b096e 0x89c53c8c4712b6 0xc3416882a50552) (w 0x4042ed888908ae 0x14c02b802700f2 0x27c38480a30096 0xc4c18b8d7d011e)))) (q (q (q (w 0xc3604f863f066a 0x8d45e782e90e59 0x132c18642358626 0x12de65783b2861b) (w 0x1db43d581c51581 0x2bd425b82eb85d6 0xb744ed44b78372 0x136e54684da8c7f)) (q (w 0x14ac31283891735 0x1c2621a8cb48cab 0x8d2502c1251435 0x17345cc42358502) (w 0x2b0619a822f14f3 0x16b4655841f151d 0x28143128ac1050e 0x107e18984571326))) (q (q (w 0x115e22c854b132d 0x152e50282811305 0x14c1868a090a29 0x264c502822f0a96) (w 0x6ea186c00514a6 0x111c5aa454b89be 0x57c6a8819506c2 0x18942a58b010a5e)) (q (w 0xebc091841f140a 0x1ac4c3452f8372 0x152e0af814b032a 0x15f42a581170375) (w 0x2814189852f0fe2 0x6e41d781231326 0x14bc08b84b68a5f 0x13a25bc9930246))))) (q (q (q (q (w 0x18944c989870a66 0x14be30e8bde809f 0xf34312852116fa 0x152c29786468a97) (w 0x14be3128987097a 0x1ecc4428e1110c9 0x21bc708885e8a97 0x152e2a587f50f56)) (q (w 0x22c3d987f50f55 0x13c297454b8a96 0x13e4c98a05066a 0x3292297c4bb0e09) (w 0x97c6cb856f0c9e 0xc4c3f88993066a 0xac2323ca0502be 0x15fc39642b184fa))) (q (q (w 0x14dc32382b10e0b 0x10dc22284430a5e 0x264c5028987097a 0x13c11783130fe2) (w 0x4d425980fe8c8f 0xc4c18b8197032a 0x13c1898ccc826b 0x1a3c4cc8bb4951f)) (q (w 0x21440d0814f0022 0x53e3d3885910ba 0xac410382af0811 0x53c2a582d1075a) (w 0x14c0b8804d1336 0x15bc32783610276 0x15c40808117097a 0x53e11787f104fa)))) (q (q (q (w 0x53c0af80690269 0xc4c3238a8f0e5a 0x48c20f8a05066a 0x13c25b830d1326) (w 0x35d41d2404f9886 0x2ecc42c40699076 0x13e265804e826b 0x14546a7852f0a6d)) (q (w 0x261c26584370afe 0x53e4c984b50c3e 0xabe4c9898d130d 0x1e9c3d58d710f45) (w 0x239c43244b58f66 0x342a25bc8710f26 0x14be16e88f9141a 0x14bc5db8be5105d))) (q (q (w 0x15e462184b5096e 0xabc4cd83650202 0xd4c1aa8351029e 0x107c091830d009e) (w 0xc4c3f88571140a 0x12d45018704896b 0xd541a889930fe2 0x12d6189804f06a6)) (q (w 0x274444f8d211065 0x239c427452f9abe 0x12dc297878910a2 0x1de466a87a8896f) (w 0x12dc3d987ab0f46 0x40425a83810af2 0xd440a782af06ca 0xc34027835306aa)))))) (q (q (q (q (q (w 0x53e502841f0246 0x53c1c58ccd1949 0xd4c1aa89930626 0x13e265804f06a2) (w 0x35fa0a7c9cd0f55 0x21c2157cd5f12e2 0x124a186c9cf18e6 0x2e1c4ee43518802)) (q (w 0xcd45b9435396e6 0x13e0278b7f045e 0x13c6624401867a 0x1e44e788fa883f) (w 0x1f62249c9fb0146 0x12de43784b5881a 0x3622297c50714ed 0x66c3a8889115ea))) (q (q (w 0x191e66480048a97 0x32ca382c46b08a1 0xfb42f043f187e2 0x1bd427443eb87d6) (w 0xebc1c089ae8bc3 0x239e2ee869e8deb 0x132c3d3848110a1 0x189c4c1884f0356)) (q (w 0x15bc328822f18ca 0xebc25e81b90bb6 0x264c1778bb912fe 0x4fc19b80e50202) (w 0x2d7c40d824113e6 0x17741f084568903 0x23ec0138ce691f7 0xcdc62f80e5075e)))) (q (q (q (w 0x120444482ef0482 0x10d422c448196be 0x158422b48fb88b6 0x36c222bc13f0c3e) (w 0xebc4b8c4570962 0x95c64782a505ea 0x25fe016813f1326 0xecc59e81f51121)) (q (w 0x135430c8456935f 0xeb41c984d58406 0x264c016823b191e 0x186609f897f0766) (w 0x1eac2a584770199 0xaac11880110c32 0x323c0998407075a 0x25fc1d981011326))) (q (q (w 0x14016823b027e 0xaac59e89708557 0x25fc09f89930766 0xaac26a88708557) (w 0x264c11d8c8f0726 0xeb401680050022 0xaae09f897f0766 0x8943d78457124d)) (q (w 0x158426288c088af 0x25ba23bc9930c3e 0x264c23b861508fa 0xaae1558457027e) (w 0x21c444888f30f55 0x249c0dc81ab0996 0x1e411881010476 0x115e00280110357))))) (q (q (q (q (w 0x11de1d680bf075d 0x44101811d0fad 0xb408e822089ab 0x176415584570122) (w 0xa94647454b827e 0x152c26a8a550766 0xaac22b809108ee 0x4fc4c9802d0bb2)) (q (w 0x2445ac42ab800a 0xf346d84457804e 0x115c23bc993130e 0x317c1d74457866e) (w 0x4fa2a5c1f109ab 0x2be451d445788ae 0x1ebe6db8c348c33 0x317c1558457075a))) (q (q (w 0xa9470a42ab8556 0x25c6265813e88af 0x25fe1d98257124d 0x1ca43608ab10bc1) (w 0x21d44cd885f0286 0x17863c68ab51206 0x50c42f896110e9 0x248c1a4834f06e2)) (q (w 0x21bc13682b70d62 0x443c685d90bc2 0x25fc44881e70bc3 0xce4187833d0462) (w 0x25c4438881f0556 0x24e24e6c0050022 0x24e615589cd03e2 0xecc52a832708ad)))) (q (q (q (w 0xbd470a4457875e 0x1e447a49cd84ae 0x2a4436086670346 0xc3c70a839310ea) (w 0x1eac3c6813d0672 0x27341d6823b103e 0x6e449c833d1326 0xaac19c845703f6)) (q (w 0x140088971027e 0xeb416885e08d83 0x115c0fd86c1064e 0xce4187833d0462) (w 0x444b8881f0556 0x36dc6804327800a 0x21bc4dc8365075a 0x199c68a885f1206))) (q (q (w 0x6e403e82bb0d6a 0xc9c4bf87511122 0x207c43889390f56 0xce4118830f12e2) (w 0x1400882ab067a 0xaac26588508557 0x4fc24080050022 0x12cc06d80fc8557)) (q (w 0x36e309838f0666 0x3f61c982f50759 0x2d7c120864f1b21 0x30bc66d86131b5a) (w 0x39430d8ce2864f 0x4fc199c337067a 0x12f44bd44578556 0x264c4de85cf0246))))))))) (q (q (q (q (q (q (q (q (w 0xce40168ce30c2a 0xeb2240c3010bd2 0x323a240c481065e 0x178619c802d1aaa) (w 0xeb42f08d551c29 0xbdc00545e19326 0x4fc24089930bc2 0xaac45f82ab08ae)) (q (w 0x1534354852688af 0x173c23f89771386 0xaac514813e8903 0xcbc17b8cda8a4f) (w 0x178648a83af0766 0x248c39c810b10ad 0x2eb45d28d9d0d1a 0x7fc0fa87890f4e))) (q (q (w 0x4fc2f081b90406 0x14155852710ba 0x42e22b881b10aa 0x115c085801110a1) (w 0x180469c410b800a 0x1ccc1a581ff9572 0x534346892312d6 0x42a101c50711b2)) (q (w 0x1ee2085c2ab02f6 0xaae1c68b3703f6 0xc9a22bc6250959 0x28c4473813f0d8a) (w 0xc9e08583810c4a 0x189400887e110a1 0xc9e19380050216 0xdec4368dfb066d)))) (q (q (q (w 0xd5609f837d06aa 0xc1c05f80c712dd 0x15845078210895b 0x1fc40d58cb906b6) (w 0x12b411482f5053e 0x1bd419b8339048a 0x38aa0d5c3ad1b92 0xc5c5ff833d0fce)) (q (w 0x18ac1aa81ab009e 0x4442887e10c9e 0x42c193813f000a 0x324420f8cc28357) (w 0x4fc4c981ab053f 0x264c14f41ab8216 0x25c40d5429f827e 0xbd620083368357))) (q (q (w 0xa9a193c55f17fd 0x1dc44af8991045e 0xce444a8c8f06f6 0xbd45c4841f0472) (w 0x4fc0d5810b1326 0x6ae00689748217 0x2d2a153c0a7036d 0x17aa1aac3c90946)) (q (w 0x15640cf44018b9e 0x12b65b4897a833f 0x1d22293c2dd1b69 0x7543c287a3037a) (w 0x7562618a9a837b 0x3502176c5d705d9 0x188433b45598c4e 0x17ae3148bc88bc3))))) (q (q (q (q (w 0xf3a300c5211045 0x18ac4c643cf82a6 0x3662ed80d88c2b 0x98a33bc6271841) (w 0x79465b426385fe 0x1b060f18d1e8d53 0x31aa296c1fd0a59 0x3444b47398c56)) (q (w 0x135637a84d48f73 0xed21aac3d106a9 0x66c6d143b5928e 0x1fee31387fa87a3) (w 0x2c4a411c6211551 0x6fc4504855841e 0x225e3158d6c912b 0x12b2450c5d51381))) (q (q (w 0x5a436144ad800e 0x22fe0068a348d87 0x224a473c2d1135d 0xa0c5a14295852a) (w 0x103e2bf840e9127 0x208a2adc6270ab5 0x8a42dd48238b96 0x6a60d481d68b77)) (q (w 0x2ff20ebc5cd0d7d 0x18a445f46bf8c42 0x160e2028582917f 0x224a481c5db19e1) (w 0x29dc03d48938c4a 0xb6c45281a280f7 0x22c00248a580fa 0x24e62bb867a922b)))) (q (q (q (w 0x25be5b28b8d1b61 0x31f24bac1430f19 0x344a304c4ed0c12 0x25de27684e70276) (w 0x1d424bdc22518d9 0x140408ba303ea 0x25fe0858c2f01fa 0x32523aac0810ea9)) (q (w 0x12f45ec4327864e 0x15c4348498d867a 0x15bc2ca828c8d23 0xdec6f9423f847e) (w 0x37ca2cac5a3075a 0x314c6148393007e 0x30e44c645a3875a 0x18841eb498d8482))) (q (q (w 0x9b44cc886f1472 0x2e3c0458cff0d1e 0x7c466b8c6710be 0x24042be81b9016a) (w 0x184c56e8cfb071e 0x168c168813f1702 0x4440f88710216 0xf5e4b8898d000a)) (q (w 0x217c311889b0c91 0xebc639897f183e 0xe4c07e82a910de 0x207c1eb8df3156a) (w 0x2634002801110e2 0x2e04085844b12f6 0x168c1688971027e 0x2a541858d9a81fb)))))) (q (q (q (q (q (w 0x13c4a78df30552 0xb0c22b8d9719d6 0x95c5c086250ca2 0x3f409f85a305ea) (w 0x1e341558c3481fb 0x4043d5808b1782 0xcf45ca830f103e 0x4fc085833705ea)) (q (w 0x25c4002801110ea 0x38ac5ff42a981fa 0x4fc07380fd066a 0xaa412287d71982) (w 0xaa64b880050022 0x2d6460b802f047d 0x330c5af82f50ca2 0xaa409f82410bb6))) (q (q (w 0xaa62d088fc847f 0x217c534814d1a21 0x18643c642ab8896 0xc3c08081fb18ce) (w 0xcdc19e84d50a96 0x6e440f80b5027e 0xb0e09f82f509aa 0xb0c09f82f50f5d)) (q (w 0x3f4002801110ea 0x4fc17a89f312e2 0x217c3958ba68587 0x207c3a8876d0f56) (w 0x124c3d9430b90e2 0x1124280830b0fea 0x296c4fd89870096 0x8bc2c885930df2)))) (q (q (q (w 0x4cc25e85710ade 0xebc24b861f0372 0xb444a182ef0c36 0xb0c44485db0ca2) (w 0xcdc17a833d0202 0x4fc5c0810b0896 0x4ce11f800d12e2 0x31cc04086910d6d)) (q (w 0x4fc22588910ea2 0x44438810b0462 0x3f40998241000a 0x23c46ce42c392e2) (w 0x6e40f887ab0116 0x69c1ce87aa85df 0xbbc1d78c570202 0x1c11d8e350f1a))) (q (q (w 0xb0c5c0823f001a 0x9040028011103e 0x42c4b881330462 0x8c408582ef1256) (w 0xb0c71a878d103e 0x8fc00680070476 0x90400280111702 0x69e4b880fd0266)) (q (w 0x1ccc587868110bd 0x3674346892312d6 0xecc3d581b90116 0x42c0d382d111ce) (w 0x1e3440f887510e2 0x1c11d82c31c6a 0x445c0823f001a 0x3f40998241000a))))) (q (q (q (q (w 0x17fc68741a792e2 0x248c38987331216 0x22c3d542ef86e2 0x1ac415b82bd11ce) (w 0x94437826d05de 0xb0c71a878d034e 0x340038b81103e 0x42c11d8231047e)) (q (w 0x14008887510e2 0x3f44b881330482 0x217c0808326834f 0x42c0458d791a1a) (w 0x1bd40dc88750462 0x140088c4310de 0xb444b880fd0482 0x4fc099823b0b2a))) (q (q (w 0x20458c42b7834e 0x1b0c3a88c7314d2 0x21c4085844b03e2 0x21bc43a80250dea) (w 0x90400280111886 0x30ec168897101fa 0x4fc099823b0b2a 0x276a012c1a7047e)) (q (w 0x22d471a871d18e6 0x22c15b82bb0f1a 0x21bc16880250f56 0x21d40d38c430b2a) (w 0x904002801110e2 0x3409982310476 0x25c407e823f000e 0x965c0810b0896)))) (q (q (q (w 0x34341688a610759 0x187c25881230f56 0xbd4118810b0aee 0xce408086f50372) (w 0x945148b89083e 0x14008813f1702 0x355449c40fd853e 0x15dc63887f08267)) (q (w 0x4fc1d680251452 0x1e346818728834f 0x189c42f8b8f03ce 0x21d40dc810b162a) (w 0x207c09f80251452 0x12f456a423f81fa 0x4fc19c85770b9a 0x199c11f85e9004a))) (q (q (w 0xaec35886b51246 0x8c408587510102 0xcbc1d7830105a2 0x9417b82fd1be6) (w 0x46008813f034e 0x4fc01280fd0665 0x5ec01240118022 0x464b88011000a)) (q (w 0x1d42012c5cd0265 0x15c1f740fd8556 0x28fc3b6410b80a6 0x4a40be41339bb6) (w 0x4fe3e584e88253 0x165c2fa8d990be1 0x1d3a0bdcba10b5e 0x1d1c3a487591222))))))) (q (q (q (q (q (q (w 0x213c0a6881a82fb 0x13640d141a78f4e 0x3f440f423f99c2 0x3f63d5885110de) (w 0x2be004800d015d 0xeb214fcbe91079 0x208a155c64913a6 0x12dc428417b82f6)) (q (w 0x21c215bc7ab10be 0xb0e3d5885114d6 0xbbe5d284090a51 0x5f63a889cf02f9) (w 0x1e8c3d982e50e7d 0xbf668587aa85ef 0x2162185c50710b9 0x20aa193c7b30116))) (q (q (w 0xcbe4c2878306ee 0x1522185c30b109d 0x119c705433383ca 0x1f1a19ac5e70bc6) (w 0x261a19bc16b02ce 0x13f402c8cab0b66 0x2bac655439d884e 0xe7420d85b30c92)) (q (w 0x279c3a1439d8a42 0x119c41743d7895e 0x119c41343ef9076 0x115e2d78580883f) (w 0x124e38386d11a0d 0x346a167c285059d 0x12be2a1854708c6 0xd24023829110a9)))) (q (q (q (w 0x23ac4f442918696 0x12c62e783db137a 0x27ba25bc0110f3d 0x39418e44d5951a) (w 0x15dc2e683d681cb 0xf5e1328cac863b 0x13663d88c1f0f51 0x20ba274c0111025)) (q (w 0x215a2a5c78906d6 0x72453f458184da 0x3a406f81908b23 0x8ec17a40df84b2) (w 0x165e5a288068b2b 0x6fe3d981bf0f25 0x17922d1c46b1a65 0x8ac4f745e985ba))) (q (q (w 0x189c627422b8caa 0x10fc1fe45f18baa 0x4440445f587ee 0xb7c03e88951066) (w 0x17fe438878d0f56 0x11c437d8bb11119 0x4f46ce8a37113e 0x12dc3d1461380fa)) (q (w 0x184c65f87b71446 0x123c33644b7816a 0xf403182bb034a 0x19d451b893d0d26) (w 0x1f438385a70b4a 0x1dec29c82df0ffa 0x18443bc87970f0e 0x28bc2ff84b70f26))))) (q (q (q (q (w 0x724452403d816a 0x12de4878c36891f 0x1d6c3b681d90ecd 0x17fe0e8878c8b4b) (w 0x18461288cdf07a5 0x27d2309ca7b0699 0x5e410946198296 0x138c400802b00aa)) (q (w 0x132c41e461b836e 0x10343f78b671066 0x195641c81b91062 0x9441d84091975) (w 0x14041b282a5107a 0x20fc32a8be30d86 0x6c441b82230a2a 0x1f1c02b88390246))) (q (q (w 0x2f3400289550052 0x238c0bc8bfb0e92 0x230c267883c804b 0x1b0c1b1818916ae) (w 0x6c441b862b17c6 0x88e47180570246 0x195411d8515107d 0x143a480250446)) (q (w 0x1f1c5e6895517f6 0x6c441b802902f2 0x48c19e88e30246 0x195602b87c6804b) (w 0x15c65582ad1989 0xd8c1b083170f8e 0x48c41b88310c36 0x238c49880290c52)))) (q (q (q (w 0x17ac1568caa86c7 0x238c02a80570446 0x1f1a111c3630c52 0x24c4014822302f2) (w 0x305c3e3402991c6 0x18ac4d48741062e 0x9402a861b1062 0x9609188e30052)) (q (w 0x18842d68ac31045 0x95c58e40298b96 0xf62111ca7907ee 0x139c00d80430942) (w 0x1bc45f9844d0d36 0x67200dc40d12ce 0x4340d74043881a 0xcb40ca410d8126))) (q (q (w 0x676006806501fe 0xcb60ac8d051421 0xa9a1b1c5d90fed 0x176423d44a1823e) (w 0xb6c03e89b288f7 0xa2411480de80fb 0x82438484410676 0x128c26583d309a6)) (q (w 0x9c5dd8b0d0e36 0x284c04b80a70152 0x235c3fd8627078a 0x9140088007045e) (w 0x155c2be847b07ca 0x34c4253409786c6 0x25c06fc47b000e 0xa264c98986812f)))))) (q (q (q (q (q (w 0x6ea19dc2dd0aa9 0xf160088579099a 0xcba1f2c22513d9 0x2f7a253c36506c2) (w 0x8bc3c7455787c2 0x16664df85988bd7 0x20a444389bb0085 0x186e265830c8087)) (q (w 0xb7c2f38d090575 0x2c6448a788cdb 0x28ac01683e28d23 0xf4a016cb7316ca) (w 0x2ac6d843e391f6 0x17644b746b7970a 0x2e141f146f5970a 0x176c67643e387c2))) (q (q (w 0x1cae26588088df3 0x31a23a1c1f31a45 0xea464141ef83de 0xb0469f84508753) (w 0x79c5fa42c180f2 0x308c1d4895e8eb7 0x18bc2e88c5909d2 0x265415e43a98766)) (q (w 0x1a3c49186b3069e 0x326a3bdc1a30d1a 0xa0c2eb8599197a 0x18944a645998c52) (w 0xb7c4a98a808f07 0x189c450855a8f2f 0x4de0fb81368ab7 0x13ec205850114e9)))) (q (q (q (w 0x35dc27b47af89fe 0x1f6444f840b0df6 0x13de3d7813b0346 0xea23d7c5d1165d) (w 0x24946ce43a985e2 0x1fbe3148a328f97 0x2b6435f47f78506 0x208e3128d288d7f)) (q (w 0x30022bac6bf0ae9 0x29c212fc25f04ae 0x90c46f447388e6 0x1afe265879c8487) (w 0x1e760088bd30049 0x4412082f51079 0x2e9c2b882c09123 0xb3c615883c9137))) (q (q (w 0x1cb419e8c1716b2 0x330c2ed8241106e 0x9044c18d490022 0xcf2396c89114b2) (w 0xa146cb831519d2 0x4441b8a590e5a 0x222466188910482 0x1be218ac0110fd2)) (q (w 0x1fa418a822f097a 0x1fa4120833d0022 0x4441e472d8022 0x146628c84fc8fd3) (w 0x99427e85bd06c1 0x1684516858b0816 0x132c3ba458b8c56 0x12c61e484b08b7b))))) (q (q (q (q (w 0x251241bc30f1985 0x672282c5030a0a 0x6760aa86a90966 0x1d8c2a48c5d0ebd) (w 0x1db46eb83a10b4a 0x2d1a259c1b90d5e 0x20122d2c64f0c4e 0x216a357c74500fe)) (q (w 0x11423afc75700fe 0x1c1c29c48918dde 0x4411781d69143 0x18941c08734914b) (w 0x20146248c1291af 0x17bc5f548df8022 0x204a22cc56708b2 0x239e05185ef9306))) (q (q (w 0x2a412089c90dbd 0x239e47388131306 0x1b7a2f7c0530bdd 0x260c12089c9182e) (w 0x2ca22f7c8130bde 0x8bc6df8c8b054a 0x1b7c5cb812517f2 0x204c12082c91392)) (q (w 0x17be2f7887f0bb6 0x1a3c4cc86eb1135 0x11ac5af8101034a 0x90443f82351116) (w 0x1d5c0e482d100f2 0x1cb404f87b5011e 0x9041648cc30566 0x17bc473885b1306)))) (q (q (q (w 0xa0c11ac8130bb6 0xc5c08c893e8593 0x27e04f80a50dbe 0x18ac4d380ed1779) (w 0x27e04f88128bdf 0x25604a808f0dbd 0xb1c10982bf1835 0xb2411782350502)) (q (w 0x2be04f80b5015e 0x2d616289c91025 0x2bc3ab8095046a 0x1b7c05a88e6812b) (w 0x25604a80a30152 0x1cea054c4b30ecd 0x1d72057c73f038a 0x2be05781db0392))) (q (q (w 0x2d60a6836d0695 0x80a0e2c2e904f5 0x2c3450b41c986da 0x1d5442c42358846) (w 0x20240e9855484f7 0x101450086bf08ba 0x1efc638804d0ae2 0x6d41d7876301c6)) (q (w 0x1e0440881b31556 0x31bc18081f111aa 0x22c11287450f3e 0x204c40288df0102) (w 0xafe03c82d10022 0x1902162c8d3104d 0x2074432886304da 0xd640188c4c858f)))))))) (q (q (q (q (q (q (q (w 0x29409080090ca2 0x103430440318bb6 0xbc46758598814b 0x5a45538215042e) (w 0xb2614185d702ca 0x175c2fb8ccf1911 0xa0c31482c915ee 0xc043b885988603)) (q (w 0xc414182c9129e 0x308c04f8c3e8593 0xbc462c8c8317a2 0x208c4af82c90ba2) (w 0x251c4498782813f 0x27c312894f0702 0x2db45ad85ee8603 0xb2400889a90c56))) (q (q (w 0x220c5b787be86b3 0x2fc2202c0110062 0x29444b3801b07da 0x20542a285a10df6) (w 0x20144038811101e 0x174640187bd1012 0xb2400883591336 0x7c418681e70372)) (q (w 0xc0427484cb080a 0xf844cb42c9813e 0x17744828d1703e2 0x27e04f82c90156) (w 0x27c01880111665 0x27c607839e813f 0xc410f822102ae 0x2bfa0abc16502d2)))) (q (q (q (w 0x193c5b081ad12ae 0xc410f821d0442 0xd720d6c16502d2 0x2f1c10a81ad02ae) (w 0x55e0b4803102ca 0x1caa0d6c9eb0f7d 0x7a43c042158be6 0x854283850b1012)) (q (w 0x20544078807081a 0x327c6078c430c56 0x241c03c81b91026 0x6dc04c87450566) (w 0x5e45b7811b02ae 0x2d6a018c031035a 0x26601881570c96 0x1ccc48c89d91021))) (q (q (w 0xe9428386cb1026 0x203c40388151012 0x18a444181b91002 0x55c325809f0c4a) (w 0x193c62282d10c56 0x204a10ac0310132 0x192c10a82218996 0x204a10ac03102ae)) (q (w 0x27c3a183e519c6 0x2645a8864f188a 0xd6c006864b178a 0xc4140821506ca) (w 0x1ec40242c982ae 0x1b841f2874516c6 0x20241bb85070f02 0x20044078807102a))))) (q (q (q (q (w 0x27c1a388030f7a 0x189431588830372 0x18a4117864f188a 0x8541b28bc50132) (w 0xa0400681570c96 0x2d72018c2c90062 0x1ee0b38627094a 0x31d204cc9210e51)) (q (w 0x75c409409f897a 0x3740ba819482af 0x20c4163800481bb 0x5d611880110482) (w 0x178a10ac62310cd 0x1d3a163c5e507e2 0x76c42f878b09b6 0x20c44308b1b03a2))) (q (q (w 0x2cfc42f41db8ed6 0x1874355884f0996 0x1e2c2cf85310c9a 0xd941b4836b058e) (w 0x76c4668d0715be 0xb7456b84d30ed6 0x1448686c90e3a 0x5d412086b5116a)) (q (w 0x1f44430822f0c9e 0x189440e862110ca 0x201c0088831042a 0xfd42b741758c46) (w 0x188c327880702ea 0x32c20bac621045e 0x16fc5eb41db88de 0xb260ef84b2842b)))) (q (q (q (w 0x292a180c4671495 0x204440284671302 0x2024310817506b3 0xe546f5886c86b7) (w 0x6e41d7838f0726 0xb24400435b86b6 0xd6440442c99012 0x12f419e835b0592)) (q (w 0x15bc5b9857f07aa 0x193c26984cb0ad2 0xb260ba8621045e 0x203c40884ab1009) (w 0x1b8455587be86b3 0x182c51c435b97ea 0x2b3c1b28801071f 0x203c2d089d915c6))) (q (q (w 0x18ac53e8811153a 0x110c4f38537102a 0x1c044cc880d130e 0x74c2a186fd0e66) (w 0x14043c084d30ec6 0x31f21c9c4cb1012 0x180c64f87f5056a 0x103400d8b3107da)) (q (w 0x1ef4407835919f2 0x1bec38889671006 0x204440284670a86 0x6c2e9869e8037) (w 0x18944038a7d125e 0x20240e983930a42 0x132c3b18443086e 0x279c28084d3130e)))))) (q (q (q (q (q (w 0xad64098781101a 0x201a1c9c59f0c65 0x36455b87bf133e 0x1d142fd86f11316) (w 0xb441728ae90df6 0xddc51185131762 0x1e042ed8c0f102a 0x1e7c2698133056a)) (q (w 0x204c26588090062 0xddc289891881b3 0xe7c6078814873f 0x4cc3c080d91022) (w 0x2024018879f09a6 0x104206cc8130996 0x2a5419086c5033e 0x8120cfc6250702))) (q (q (w 0x165a102cc150796 0x17dc165862b00f2 0x81457f827905ce 0x176c3e986931682) (w 0x67c40a8bb10e0e 0xad43c080d91002 0xc43cf84d30266 0x36640984cb1012)) (q (w 0x2a54099c5bf0e69 0x3542102c6250702 0x267c18c86250266 0x20344c38c430642) (w 0x14d449788048267 0x10fc21c863d1022 0x8f45ef42cb8b72 0xb2c321861d07ce)))) (q (q (q (w 0x2004099838915fe 0x310c18c87bf040a 0x2024002899f0c2a 0x261c19086250996) (w 0x17d44084133901a 0x283468382d1040b 0x1b441b283811002 0x6a11ec5430e0e)) (q (w 0x16e421f8439125e 0x142411e8d510b66 0xad43128133100e 0x20344c380d9000a) (w 0x1d8c265880903a6 0x201200dc78109a6 0x2b3c37a85f91716 0x4ce621880f045e))) (q (q (w 0x203c2d0838f159d 0x20040998807161e 0x1fba099c00519a6 0xae4452861f04ca) (w 0x200416882bf11c2 0x355c1cf85f514ce 0x261c06c80051022 0x2ec4383893d101a)) (q (w 0x20240e9801b102a 0x1e0426987630996 0x20043e98b40847b 0x1ccc11e8cd30266) (w 0x1bf436887111332 0x2ec438386fb0e02 0x74c00d88150a26 0x131426587631012))))) (q (q (q (q (w 0x364002878109a6 0x16e4111401b9026 0x2054409822f01b3 0x24d459f88048267) (w 0x1b3c403813b121a 0xb746838ac711d2 0xdac0ec81331022 0x33bc40a87ff0f02)) (q (w 0x2022099c0050036 0x4ce099823d8442 0xf341e384cb0831 0x24340a18d82856b) (w 0x204459f8b25100e 0x23b4402840b0836 0x18746638cab0e12 0x1924321839b0542))) (q (q (w 0x204c2d983a1138e 0x1e041b5862103b2 0xb7410242a18ffe 0xa842808ac505a2) (w 0x4cc15a88091026 0x1e041b5880d000a 0x4ce40a801b0ffe 0x1e042848d2d100d)) (q (w 0x4f40948dc2840b 0x20141fd81748253 0x4a43cf86b7193e 0x1a242fa83a31022) (w 0x1c1c16886d10d26 0x1d8c1028543158a 0xdac0ec881309a6 0xf3400d87ff0f02)))) (q (q (q (w 0x4cc11e8c39101e 0x261c4094129902a 0x50442a4133901a 0xd2c16e82e113b2) (w 0x204433487330692 0x1c1c37e860f0bfa 0x2ec4574824f073e 0x144c47b8a231026)) (q (w 0x1e041b5880b03b2 0x4cc094801b0ffe 0x1af448e4129847a 0x50638886231362) (w 0xd9409d80770c91 0x5043028349069e 0x2cfc38386fb0cd2 0x1437a8cef100a))) (q (q (w 0x20344618d2d0c46 0x1de117880f0ffe 0x1dc40a837118b5 0x20240e9801b0ffe) (w 0x20344c387810442 0x203c40984cf098a 0x17d417881d680ef 0x30bc5e141419452)) (q (w 0x3942bf890301b6 0x1aac6d885d90dea 0x2014521881507c2 0xd5c1fd849d1562) (w 0x5044088077100e 0x6c3ff880f045e 0x88440481d3024e 0x131440689870f02))))))) (q (q (w 0x1de09488011026 0x1bc41a783d709d5 0x150c38386fb0cd2 0x50c1ab85090c0e) (w 0x36c1ce880681b7 0x1ffc31085b31872 0x88440481d30036 0x203440989870f02)) (q (w 0x2c3c40340db80ee 0x19a437887330d02 0x2ec438386fb0dfa 0x74c03b80db102a) (w 0x202400d87ff0f02 0x1b8442 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,472924145463132199),(2,1425454),(5,1026919682631073959),(7,1026919682631073931),(8,1581239),(9,657604719695413264),(10,9335178533706638016542),(12,6125535305539773151177804836323362),(13,12215091225),(17,109962371203209),(18,7084391998050771615808),(20,76473450479738995382894798),(21,14630903943),(22,71939499000295374905000104),(24,12550791327),(25,16980517099),(30,623994323613861535828511416337),(31,12483748009),(33,5030616993865470316506677456109594),(39,1121499123834839191),(45,824246703410593939),(52,792357796324581029851909455904),(54,72845898136035275971076235),(57,626473225306158197038409457805),(61,71032804604032815205605514),(62,8782530966338704681682979587874833),(74,136351992635535),(75,136903090692231),(76,37782326473739374294351901),(79,1121523863920238773),(82,896373164474025087224644976666),(84,1008911879848075288),(87,711652313672458273),(90,94905288935630121780789279),(98,66498631664601462463430801),(103,435805674616520401644369838214),(104,37222603098597377640259602120770150536),(108,76473745654665771425906862),(110,4462669911486872350414054800588938),(111,119860660461703),(115,14161469587),(119,940939013525957931114429112379),(121,102816619602070),(123,8117409665079062012051),(126,38884462676264130927647717288361721888),(133,75566276427615165756858507),(134,5903674260600472608903),(137,12282175623),(138,14094360711),(150,37783211921949165929889821),(151,136904365957321),(153,1671350),(154,8855365002462174257199),(155,544756487922148345432622899340),(159,27808651527870649867649038),(163,122407096840658888262115334),(165,1026944424931295389),(167,9298167939323516395550),(171,9298244509317838848174),(173,1022419930287661190),(186,139105067204698),(188,12550856851),(189,42041906565857916091005907649435386036),(190,343044507239979073989135416893476788502544),(193,1135044011469758623),(199,56825306493165181198278796),(206,66496823753066854281781387),(207,76473745560072036101308591),(211,8043708259925788049435),(212,842273746303803527),(213,76473192153242926384005267),(214,87420973432966),(221,864778000343957537),(222,864778000343892001),(223,8855148809891133005857),(226,1085496714558021798),(228,309514329630070911310925914126),(234,1843404),(235,76171514199766513588027566),(237,18777373921608059924054163248659177506),(246,869282149592932502),(247,1013410532143874201),(252,1135044010865909943),(255,63145347823020697107979014712485896223),(256,62871263855890825760309384),(257,309514329630048393312789061646),(264,91819019944070),(265,94018043199622),(266,9335151492319476555933),(267,124804368777350),(268,1657522582549143597),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,1843382),(273,9187564045975093166254),(275,1080966727188471920),(277,139103321940141),(278,9298289553561456754871),(279,1917155),(281,161630893957126),(282,68916852337807882366197899),(283,12323213264642600730703),(284,8412557571358731853959),(286,1491040),(287,86446239720617418101612558),(289,1058448728514502791),(291,819750800968704134),(296,129207314849999),(297,1139543212648267957),(300,102266662445202),(303,129205905268905),(304,128103306305670),(305,1085468126852882577),(308,2170465435547780508135207559380998),(309,17780452848009533727295386665674227718),(312,9150666048727804207279),(313,616566981956874076480680189984),(314,10994736874783114616842),(315,10994736881380184383498),(317,8855364976076176875535),(319,8892389092256384262289),(324,2040012),(325,1053937981860438154),(326,71939720181062681064751242),(328,52174349017582079009859655311515041832),(330,60486364449180741304786930597185806368),(331,623997346519066714166891987078),(335,1117015865776390177),(339,932332544376094855),(340,309519165923789306921090285597),(341,911200342696493442509342384208),(343,23879015370789649801011222),(344,71333560175304735051579531),(347,38884462676264129894350790795062362126),(352,100953866024305088229146703),(353,39881383643377746458808254021031510048),(354,8855301948774091194429),(355,911158025053197449290488053794),(356,1139548711146094758),(359,4868367635366576983066464839057547),(373,1008911880251703329),(374,1058470171944280203),(375,39881018525342561399556333858569052186),(378,136901748514982),(379,8855301933380122583070),(381,986376289995858059),(382,8265069173412978876431),(384,4169401053257889529888),(388,1080969475564880016),(389,9298140911124588765262),(390,1080987069696835665),(394,129204897710126),(396,100067639189650),(397,1008911879848984609),(398,1121528813669032136),(400,1139547609687875765),(402,114859759342597481028821024),(403,8855364983772758269967),(406,986376289995956359),(407,1135009371148263485),(409,824246153520488583),(410,7464550728467797728579036809797680),(411,8080538682834816122944),(413,34155991763773754454695968),(418,9149841794328953159704),(424,8855486617253091852491),(425,113810594709643),(426,139102919499930),(428,827016490425814969464474263622),(429,819743103783248017),(433,127557241856135),(439,37782510941170765541015584),(444,2515266397298923014271456770277404),(456,747778050492341194612722188326),(457,1711498158918238268),(468,8892384591956231446653),(474,9335178530960275210428),(482,100615918420001),(487,824246153520504977),(488,708167596529302768272017711126),(491,1126029664985899051),(492,21763284487978060213207046),(494,100067437764751),(497,1071973273439895694),(498,1080969475833340048),(500,626473226634521951819382628497),(501,1657386792527667271),(503,8855365002463449587776),(507,136905372827824),(509,279806791223248854758038175773),(510,136905372598448),(512,8892357580805170086086),(513,720663362091008139),(515,92369178402950),(516,1080969473349263407),(519,136904365760681),(521,20771479611373918284407259527203119136),(522,120410483581133),(527,8855274878243026100282),(532,564564134120640577691844821130),(534,8892384605701536342192),(536,307042076882487431396084695084),(555,9187564045424129581225),(556,614090198910676362088974450830),(569,1058469621383405766),(570,626472622134709627167821955244),(571,16711803022),(572,1026944424327389391),(573,124258706972807),(574,1026937277300465809),(576,1139543211977072800),(578,75264524628598619060306077),(579,1058466873409659027),(581,104576031436796394391986205),(582,1026944424327389329),(583,2398346971400487780369),(584,4612208489316584226848),(585,13023910258534991126560),(587,1080987069898670224),(588,1008923428546789520),(589,1080987069898653840),(592,932345738851205255),(595,76171550773456201677545533),(598,71938761044959085263569035),(599,1010265462141132823406800551968),(600,1085492868415037579),(602,264946674421302465400494309390),(603,13024225536897521778720),(618,125359426347153),(619,125359426732185),(620,38884340833215619192012538881155252238),(621,1121521666641600657),(624,1071980968410489001),(626,111225787599529900205940815),(628,2031809),(631,619041959399944847105205551238),(632,810742502202261534),(634,4612208486017445355549),(635,5071144682122309160996953009676302),(642,117269494288334069109948482),(648,56825306493165181198278795),(650,76472970648196653763477643),(651,554655172496268449266531500182),(652,9335178524913632362650),(655,66196547657538609962229900),(659,72544183090809514660061227),(660,14508844018487257410519054),(662,8301958157414907936913),(663,37782879903088132489469969),(664,1139536064882999453),(666,42041906573280111658934317106854223904),(668,1585329197751205905),(669,57128054056024804384047118),(676,824246703410520199),(677,7600923335263932358715),(679,106114684543129),(681,19647258394225192691089440),(682,4169432588351288246304),(683,15570952358),(684,1058466323049865370),(685,71032804635591001771557038),(697,9335178537559492362413),(698,9335137998015148032176),(700,1008911880251736097),(701,132505111232681),(704,8634004010904221769771),(705,74962256302701719049126034),(708,199027308986435),(709,7708211984171665776226566818062434),(710,1085492868750647441),(712,34155069282443883503108113),(714,136901748514985),(716,9298240006267967332527),(718,12322861933837510909966),(721,13577312604387052888081),(722,138003407749286),(724,277331515939561726010775109666),(725,102266863665299),(728,824246703410618513),(733,136905372336301),(734,15100739608),(736,1026934525165486219),(737,1135039063399415980),(738,9150571435200397525126),(739,130307833176253),(740,986388934379659398),(744,41875550224953372672536315348048805920),(752,1139544862318485692),(756,13577312604387119996975),(757,128658431205551),(758,9335174030106943537182),(760,8670996655768945770638),(762,136905372573872),(767,8264843959344669401113),(768,1139547061341610189),(776,1058471271456170188),(777,37783211921946417352228890),(779,9224489064268377325748),(780,8412728721890346262685),(781,1121528262436192337),(796,6752292045284460085382),(797,1139531116342124698),(799,111225787599529898595065903),(800,11142342363015744405542),(802,626473226634485914227076202653),(803,52591188072104872689000474),(809,14351864145614343323654),(810,7490242865328479584320),(811,14499438098204019736582),(812,86446239720617418101612566),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,824246153520562329),(818,279807093454649707523289243680),(819,3514655),(820,3547451),(821,4169401053257620783118),(822,7464818142250168895203232654172174),(823,2957581),(824,1135043460169736285),(825,3318029),(826,29319402820896926455676940),(827,1058466873409249419),(828,3547409),(829,76171514199768713013887148),(830,3318037),(831,3318039),(833,1080962878159519856),(834,3318043),(835,3416349),(837,3121439),(840,9187564041573959565480),(841,3547423),(842,14647165183078376472610),(843,1491097),(844,9298086840439994327101),(845,12765628834750780792858),(846,3186983),(847,16980492475),(848,3186987),(851,3350823),(852,8117283551094550700171),(853,15571108047),(855,927841588460380175),(857,3481903),(859,116562125512863),(860,932347937941610635),(861,3383611),(864,87421711753363),(865,8080520683831348682891),(867,80273610948675),(872,3547457),(873,14942313105852063088706),(874,16617053865335653605904364094353457167),(875,711649014735487006),(876,1080944184179867760),(877,940939013525975996096715374748),(878,15052993570294320398402),(879,136349240868998),(880,87421711687819),(881,1950091627960090650),(882,1013416029702013078),(883,1661872248266997774),(886,15975704609030874193934),(888,3383643),(889,1292583126337929242),(890,1017930077911302318),(892,124258102993071),(895,15791237168294584082458),(897,3023201),(898,12322933991431280402446),(901,8855419053355559501905),(904,3383659),(905,3416427),(909,1058466873409683663),(911,8265127720761850642528),(912,990912328639144093),(913,436892596644823057),(918,12281446446),(919,11806208973589243486237),(920,9224444022773874122891),(921,3416445),(922,75566497648920365718945964),(924,68916852234211894783967389),(926,6752310067930112245898),(928,75566497644411818020651146),(934,1117005966949605391),(937,932332544376094859),(941,106113543676051),(943,1117005966949474319),(944,1130540411842740422),(951,4169432588349073522705),(952,16175161531),(955,132506319249577),(957,3712052357313431324092304363569166),(958,9224425995178608017555),(959,626473226929692380496578347213),(961,1139516821147631770),(967,127558516924591),(968,986399381686542483),(971,279803768724034196522601160718),(973,34156139261156903793066016),(974,842273746303631424),(983,1085463728604979342),(988,76473192009125538680750227),(989,94904624852840169098043423),(991,100065357152390),(993,837749804301860922),(995,864771402066083904),(997,11621714496409299034126),(999,927821796849270862),(1001,16913473705),(1003,1008886590141939808),(1004,24181431311140196295327758),(1006,23879015370781403396653070),(1008,2048207),(1009,34155733428288629485338655),(1011,14631461010),(1012,16644497472),(1014,15705170086),(1016,138555177107636),(1017,5132068675008003069529822743593160),(1019,1103511113872875695),(1020,13892804755),(1021,71032804604059206840533146),(1022,4169450602747650113553),(1051,12282355763),(1078,1008905284121591904),(1083,111225787599529899735916561),(1085,8855419042361449373723),(1092,12282364079),(1096,1945599024791339022),(1098,19647221500728248306376718),(1099,8634062628076712738963),(1100,12322934001327489499206),(1102,11142342353119804121105),(1103,3383583),(1104,1945617167940845585),(1105,2048241),(1107,10551947470165694996502),(1108,708176663915671796787114942486),(1109,6420237140058287759494),(1110,1292568830941724704),(1111,8264979067335235330075),(1112,5570617367),(1113,15302492313),(1114,3383599),(1115,1585320400517603359),(1116,3874140543242431954978),(1117,4612122900030191558685),(1118,16980517083),(1119,8670811987840037240971),(1120,8781677116362912743566),(1121,1139536064883155144),(1122,8412670174545636294795),(1123,1058448728514674830),(1124,100617059221639),(1125,37783101309046414865981457),(1126,11806425149669892284448),(1127,8855419025868775497821),(1128,2482463),(1129,8855301932278463569979),(1131,76473192036149335736828076),(1132,10551947470165694996494),(1133,131952738099312),(1134,11142315338119512449038),(1137,100615985512590),(1138,7674638247921580048399),(1140,19647258443765338347929626),(1143,34154552733070276633559054),(1145,14508844000472858901004302),(1146,125358218330254),(1148,19647258394216945615552526),(1150,37782916796570231252451357),(1151,87971601793177),(1156,1292586425543950368),(1157,11585037196439035723823),(1158,3514721),(1160,309514329630138468605683433504),(1161,29319808793399880902377501),(1162,95662813470735),(1163,24181431311148993462222862),(1164,616566981956874076480680198176),(1165,1932159145617358880),(1167,1071952929722818609),(1169,3416379),(1171,8855306445777454497936),(1172,623996741465626866982448414752),(1174,594245071879327059109264850984),(1175,13960339658),(1177,824246703410585742),(1179,12282224679),(1181,100615717044371),(1182,3547439),(1183,100617260753046),(1184,9335079442422691348680),(1188,720663361889706131),(1189,4462655056206179551408873255616652),(1191,1139516821147566234),(1192,990912328840593562),(1195,824241204979908742),(1196,75566276427611317466275994),(1197,1062978718233223343),(1198,932341340804694166),(1200,16980492507),(1201,19647258394225192422604814),(1202,986388934446801043),(1203,3383631),(1204,2892111),(1205,3416411),(1206,1135044010932404336),(1209,24181431293125797785845777),(1210,8264843959346414444571),(1211,856711332602670283501880361034),(1212,127556637876399),(1214,4827778054336911403977479103758496),(1217,100617059385486),(1219,16711975116),(1220,19647110820264355939139598),(1221,8781492448984833335435),(1223,1080959577744744497),(1227,72544330835976965502140558),(1228,3481969),(1229,1135030266030686301),(1230,819742553893200006),(1231,120960977428627),(1232,34156139369243293977493518),(1233,589330188904001239532652576906),(1234,87421711761561),(1237,13577312604388730609711),(1238,74961665912330613857763511),(1240,8377254202826782809875593961103402),(1241,71946493676246668789299004826024402958),(1242,11142315338119445266446),(1243,19647258394225192691040270),(1245,1117021362932006955),(1250,777488611213829415970521333810),(1251,1139548160517701813),(1252,102816619479187),(1253,1950091627960090666),(1256,34155733428273785071722518),(1258,123616834470152191827386402),(1259,1080943079768596527),(1261,13577366650333239574576),(1262,13893189774),(1263,1026944424931451080),(1264,7084252354570109820987),(1265,119857975804039),(1266,1026942225169875094),(1267,15302631633),(1268,132505044336841),(1269,824246152782233734),(1272,7084401006900703273116),(1275,100616455241779),(1276,7084387452663326171179),(1278,323987697690282520023048404599917402964110),(1279,100616052662419),(1283,1139548160517701693),(1284,136904365695145),(1285,1013397337668722827),(1286,3579082717203525926944),(1288,986376289995956366),(1290,14094508182),(1291,8117553796212875042955),(1292,157786428899360),(1293,842273747645841542),(1294,9150666048727602815144),(1295,136355549823183),(1296,12282363950),(1298,75566497793053148128592076),(1299,11806479192865420607517),(1302,13356005721448725102666),(1307,3579028655864109285390),(1309,10551803340134145040406),(1310,68916557171886655438127242),(1312,515043509127709532471063355532),(1313,14094557334),(1314,106115489833105),(1315,589322330480304826479761670288),(1316,3579082731498653351962),(1317,3579028681705518579744),(1318,1126002722589589565),(1319,3579028655864109285398),(1320,34156139369260889183739936),(1321,15772115119),(1323,1414224295265525786),(1324,102266863739049),(1325,15772377263),(1326,819742553490407558),(1327,87421510336545),(1329,123617277192009961460531234),(1330,125359158288584),(1331,136905372590285),(1332,8265123242997524987979),(1333,279798327561762288056119066655),(1334,111225344855148633803726895),(1335,1071952929722081323),(1336,1058460275534569670),(1337,123615100291544634567647238),(1340,136905372745894),(1342,136905372827856),(1345,8117288055794293702795),(1346,1022417731398590602),(1347,309519165813032273038830600224),(1348,1058471271858823371),(1349,544757696257681158551681302668),(1353,14093967383),(1355,1053962173532463308),(1356,14094090375),(1358,2048235),(1359,4169450606599229530144),(1360,128108339847318),(1361,623997346519066714172261376202),(1362,1139539913106366621),(1365,87971601719431),(1366,1053963823471001807),(1367,13577366650333239771216),(1368,562999986770894877),(1369,702645114417717281),(1370,2072811),(1372,12765561280206010277919),(1373,9335178537559157080276),(1374,544757697290793403921059741836),(1375,117269494144196338226946082),(1378,3579082717203525926941),(1379,3579078213603831447581),(1380,130857454813223),(1381,86441553765684210439553055),(1382,2744641),(1384,16175087817),(1385,9224430503728185073803),(1389,136905372745935),(1390,139104932921525),(1391,11806208973589042167833),(1392,777502516148493539412584661039),(1394,44131105699797613446176793),(1395,111230030769548353227325544),(1396,4612208489316651335712),(1398,1080980472493310064),(1399,1058466873409495179),(1400,122105197422654854925770786),(1401,954879131560116373),(1405,9224214310052061986962),(1406,29319845686869884500394006),(1407,100067639132328),(1409,8892357587952868163744),(1410,932325396946477086),(1411,1085492869623152800),(1412,827016490425324027076103684110),(1413,15973834971),(1414,1026942225773822109),(1415,1925339),(1416,16712007797),(1418,16779190507),(1419,16175161563),(1423,136902486646953),(1424,12282151047),(1425,12282224775),(1427,11806479192865622130720),(1428,1058449279075868826),(1429,1126020867820175507),(1430,11806479192865622065184),(1431,8892402596457726746766),(1432,3579082731498653696032),(1433,842273196547989638),(1434,70427603630808318149271692),(1435,106115020095645),(1436,62871485144761566481203340),(1437,869298644146520221),(1439,1585329197751590944),(1444,91282681075957737871237134),(1445,9335079442422691332250),(1446,1360178899908419598),(1447,71939498968771828458766475),(1449,1657454962584191024),(1454,75566276427615712425721994),(1455,12282355862),(1458,1017927327454445702),(1459,29319845682389375690997777),(1460,8781587041620981850251),(1461,97019654687312215718232095),(1463,102815075917971),(1464,130855374209190),(1465,15168299174),(1466,9224444022772263690413),(1467,8855491084563197567006),(1468,837770148085678226),(1469,119860056211602),(1471,15772278971),(1472,229),(1473,5071191731706911683804820590133386),(1480,1139531115805270173),(1481,8855364983771751915550),(1483,15168036999),(1486,103916332540050),(1487,788217906391654539),(1490,927828394320977935),(1491,13577312602188029493265),(1492,87421443301514),(1493,1013412731167154326),(1494,7600896314770914394139),(1495,8855274911783164182555),(1496,1585335794820972573),(1499,7600923336362504347663),(1502,986391134678106271),(1503,788217906391621767),(1506,56826413423925238221193362),(1509,864790096045736000),(1514,9298240005718076661856),(1517,87421443252359),(1518,8670992132375961755799),(1519,15570878630),(1520,13288915049),(1521,990912328102273183),(1523,119860660191378),(1526,1008906382692851745),(1527,1139543212647850033),(1528,12322906976431257542726),(1529,12322906976431257542670),(1530,87971601817747),(1531,96217939001479),(1533,824246152782291087),(1536,129208187142310),(1537,109412078534791),(1538,510083890325488161882828259462),(1539,10551893412126692392977),(1540,136354475909272),(1541,1121521665434009745),(1542,66496823744058005491163275),(1543,16980074671),(1544,56826413423925238221193367),(1546,106115422920864),(1547,12282093703),(1548,76473782584190414391574709),(1551,264946674421302480245042307086),(1554,12987016787981905813536),(1555,3407841001077535926276414782881841),(1557,1121528810648805542),(1558,12281323566),(1560,1071953480082833547),(1561,134704805863570),(1562,102266863780006),(1563,11806740428032691372064),(1564,16980467887),(1566,12282405011),(1568,12322785372643577421855),(1569,1925307),(1572,869294795721678993),(1573,927841589400035343),(1574,1130512370671730834),(1576,235851754471456),(1578,1139531666702287002),(1582,824246703410618515),(1584,7084265882967285121088),(1585,7084252339176946802713),(1586,16846184619),(1588,824246703410593945),(1592,136904768463029),(1594,1121523862846480534),(1595,14508844018487257410486286),(1596,136351522848936),(1597,100615985520787),(1598,13355924648408021327914),(1599,589321724873593299405102047376),(1600,120410416005267),(1602,68916483177718935928864908),(1603,125359426871453),(1604,124806650757288),(1605,8412557571359201657000),(1606,8377647825138995449960361045000223),(1609,136905372598445),(1610,15973703867),(1611,16778911919),(1612,61057653792573688533360749),(1614,6936818044912480411754),(1615,2048175),(1616,1012654900665982928595003260938),(1617,990912328102273181),(1618,619038935314314707081465405594),(1619,6899906541816393212058),(1620,16980517051),(1621,1126029664986939562),(1625,3874140545991747928098),(1635,1139539912234213546),(1637,12282282119),(1638,138555176681641),(1640,12282355871),(1644,1026919682631098536),(1645,927840490828922958),(1646,106390084321065885076029457),(1647,129207314800841),(1649,16712106225),(1650,12765709902292852555850),(1655,1053944579600277547),(1657,869298093987979409),(1658,76473192157764120009621708),(1659,2072803),(1660,100953939941889617062133774),(1662,131953140613232),(1663,225322920576877649162462814222),(1667,11806425149670160719904),(1668,197919140020263),(1670,23878056036510077672480790),(1675,1013416029702013070),(1676,122408351372412926619615298),(1677,123315045737123898500644930),(1678,344403642784541989143871934271339628847118),(1682,1026944420635943057),(1683,13577312602188029632529),(1685,27506087995559712257204238),(1686,16980336815),(1687,76472970648196653763518603),(1688,124806851911818),(1690,1139547611097555120),(1691,9187564041576979857568),(1692,14020088509750865256508),(1693,851283146125410461),(1694,1360184397399375886),(1695,15570616391),(1697,72845455256526777952116878),(1698,1135037963686330554),(1699,130872971697813208642609166),(1701,9335174032306906521766),(1702,1585335794821455904),(1703,619038935314314707081465405579),(1704,1139540462862303419),(1705,14206428078128464511811598),(1706,136905372442797),(1707,136904835514480),(1708,123314603015258981840576578),(1709,1002758937318736161087940681743),(1710,9335133469124001595504),(1711,10551893420373096783894),(1712,9335061411529963667552),(1713,23878683284360327426474001),(1714,100615112966278),(1715,1080964526017429616),(1716,7600923328665922953231),(1717,279807093454708262015361998880),(1719,9298140877039728304144),(1721,8265136755452319170704),(1722,9298239962829606625341),(1723,1585388571379499040),(1724,309517351944682983435171766286),(1725,8043708243427744768027),(1727,12322780866295170981919),(1728,12282150951),(1729,1059696320886729280101571313679),(1730,792357796324418850233786949664),(1731,8080601748622762098766),(1732,14508844000472858901004305),(1733,264946673867810079443064709137),(1734,129208186880135),(1735,2914887322415409610766),(1737,1139547611097333965),(1739,1026919682966642856),(1741,131405733748886),(1742,10551803340134145040398),(1743,32342344752912628957028366),(1746,1117021362930966571),(1750,76473782561672416254763189),(1752,125358554341518),(1754,8855491099955487432747),(1758,7600896314764337471503),(1763,1135044007376068777),(1777,9298140900131283918875),(1782,1135043456008986717),(1783,9298086840441269624910),(1784,9298239962829606887517),(1788,106114214764689),(1797,9298240005716868702286),(1798,8855139800492855271457),(1799,940910601039015841510602686524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2519689 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e00d86970ec5 0x38407f832906bd 0x18ac00d81630326 0x10ec4c340778952) (w 0xe0c57981911026 0x328c39084a900ee 0x1de00d8163101a 0x1dc58684cf1025)) (q (w 0x1de34b801b101a 0x354419084471579 0xe2c4c384c50a66 0x36e00d880d1026) (w 0x8bc0358b970f7d 0x3dc19887f70332 0xf9443b8c9c81cb 0x140728ce31022))) (q (q (w 0x1ef4405874500fa 0x305440088151006 0x68454987be81cb 0x1c40ca813b02be) (w 0x6c07b87e701ca 0x1c044cc87070d26 0x205440989871a9a 0x8844048077100e)) (q (w 0x1f4c57f40e5901a 0x6c0728abd00ea 0x204c262880d130e 0x20243b181c701b6) (w 0x326400240758442 0x2cc4408840b1a0e 0x18dc40085fb1232 0x141c1b2837f0922)))) (q (q (q (w 0x1ccc38386d11026 0x2f7a072cd4d0dfa 0xb443a28231166a 0xae444e82bd07aa) (w 0x14132808b1882 0x1744314895b1956 0x24bc408880508ce 0x110c21b8445063a)) (q (w 0x133c072807513ce 0x204c49e8967130e 0x141c6a687070df6 0x1d8c0e380db102a) (w 0x203403b88070d2e 0x1e7c11088090036 0x127459c84c080eb 0x2ae403c86af0202))) (q (q (w 0x201c49788d9114e 0x261c2918437088a 0x1bec34986f109a6 0x202400d85430e0e) (w 0x1d43ff879f0442 0x1de40689e70a02 0x36e0e683af1001 0x2cec62480370401)) (q (w 0x20043a2818d071a 0x7340e580db0ec6 0x202400d8077038e 0x20344f3879f0442) (w 0x2cec67940779026 0x77c3cf88011bf2 0x6e41d940e5838e 0x1d6c37087be81ef))))) (q (q (q (q (w 0x2f6c4ce41279556 0x5065d481388253 0x8f20afc1df0479 0x15020b1c80103c2) (w 0x2034459418d8df6 0x6e406580710327 0x4345f641998036 0x3d41d587bf1002)) (q (w 0x1940dc818b030a 0x11040c9410d8036 0x62e1c68c48830b 0x20045f686a91751) (w 0x4e44f380c50316 0x31600d81b9101a 0x20045f6812914bd 0x349406280f91892))) (q (q (w 0x20340cc81850192 0x1efa062c01b0372 0x2002049c08d0126 0x3d40498bed01ee) (w 0x6c69280c50186 0x9c3df40c3901a 0x321409c805301c6 0x6e440681850186)) (q (w 0x135a061c0c50036 0x62c0c741298a5a 0x61600d81b901a6 0x20040c280bb01ed) (w 0x1efc071812917da 0x30c00d880d1752 0x3140dc8139004e 0x14c03b81908177)))) (q (q (q (w 0x6e405d808d00ca 0x204a03bc0c50036 0x8845f640bb89b6 0x432094cc491002) (w 0x2034069807109ae 0x1dc061801b0372 0x6c07c81288187 0x1dc07a80930186)) (q (w 0x252203bc01b018a 0x20045f68093133a 0xd400d81b901ee 0x203405d8077017a) (w 0x2ec00d40bd8036 0x26740d940bb901a 0x6e459d880117da 0x1dc01b80350036))) (q (q (w 0x2ea201bc0bb017a 0x26740d781310a22 0x1dc01a801b0372 0x1e7a01ac037017a) (w 0x2ec404803501b6 0x50201ac0370372 0xde2a78a8304ba 0x1de3cf81cb0479)) (q (w 0x6e41d78b3b006e 0x58c01a87450036 0x52a01bc0350e8a 0x55447f40bb89ba) (w 0x72c3cf81b9017b 0x6c01b80bb1012 0x30e01a8745101a 0x1efc0da80210271)))))) (q (q (q (q (q (w 0x1e7c36080c31752 0xdc05d88090396 0x1d1400d81b9101a 0x61c1d74021806a) (w 0x2ea40dc81b10042 0xd43a281630036 0x1dc00d81b9017a 0x392010c0350e8a)) (q (w 0x77440087451892 0x6c110880903be 0x1d8a01ac0210ec6 0x2002010c02102be) (w 0x6c0dc8021166e 0x34ec5944021806a 0xde4ce81ae806b 0x1de2b8857715cd))) (q (q (w 0x219a05dc97510bd 0x2dc205ec7950286 0x77c2ff40c387f2 0x3146318832818b) (w 0x5b401540a98152 0x2002012c801004a 0x55a012c0250f3a 0xae11788110c5e)) (q (w 0x316311877f0c01 0xa6c12a832306f1 0x29b44668d070676 0x266438386d108ce) (w 0x1f8206dcb3f0e02 0x2e0a072c8150c46 0x19dc55280f58ba6 0x188c299841b0b66)))) (q (q (q (w 0x312c09d8a3681ef 0x845c889590f3e 0x2002086c623101a 0xd941ca8b3f0926) (w 0x10e453e86491022 0x4a62998021086a 0x43423380d91021 0x201407b822f0252)) (q (w 0x884404801b01ca 0x188c3f28133078e 0x33e206cc813102a 0x11a4040854712d2) (w 0x8411786f5100a 0x115c40840e58fca 0x24342a3853908ba 0x200416d83a50d9e))) (q (q (w 0x192457f8365072a 0x18842d98aa5138e 0xf3407285330042 0x2042072c8150fca) (w 0x88440484671b26 0x1bd207bc45d0266 0xf3420b810d845e 0x3dc402892f0266)) (q (w 0x3de40a881308ba 0x1bd41f08a71045d 0x3d2098c3cd08fa 0x18842d98aa50252) (w 0x25da07ac5330fca 0x1814301890b06ca 0x203c677840d18fa 0x1e7c0f2819d01ea))))) (q (q (q (q (w 0x1c4409888051596 0x1bec34986690de2 0x1c407b85470e0e 0x204c26980e50e8a) (w 0x843ff80d9100e 0x1f941108809101a 0x4cc00d88150a66 0x20044cc82aa81b3)) (q (w 0x119c59f80db0e02 0xd1c01087bd1016 0x201206dc8150c4a 0x191440880db021a) (w 0x1f9440683c7079a 0x16cc0bb82211012 0x3641c586250c92 0x4cc40a801b0a66))) (q (q (w 0x259c5a4845081b3 0x1c1c37d8081127a 0x117424485470e8a 0x16bc40282d114fa) (w 0xac53385cd0bea 0x202401088111aae 0x3643f281330442 0x2aac625402b9026)) (q (w 0x15b411882470576 0x31c12f85550ae2 0x112c2e987e505a2 0x2cfc383893d08ce) (w 0x2f8419d40c78042 0x49c06488010046 0x8403c8c4b03ca 0x2912064c4670896)))) (q (q (q (w 0x15fc19d88011676 0xec206dc0210ae2 0x3963e98b3b03f6 0x8c415d82dd1002) (w 0xf1c06380c90ada 0x1c1c49e85d30fca 0x31e2208021167e 0x1e462581e5006d)) (q (w 0xf5425e83e708a2 0x6c24b80db018e 0x36431787e50266 0x112c2ef881309a6) (w 0x2cfc37d896708ce 0x8401582211012 0x32c011856c806f 0x8c06940c79672))) (q (q (w 0x19ac1ea856d07ba 0x26ca063c0c700f2 0x20043cf8c4b05ba 0x36c06381fb03ca) (w 0x200c3de880b00e2 0x1c1c233844b078e 0x19b2063c021167e 0x169c02080630cde)) (q (w 0x2dc05c859d07e6 0x1dbc16f87fd0102 0x266401b80c70e8a 0x1c0449e867912ce) (w 0x119c59f87070df6 0x202400d81770042 0x1f94099842f0442 0xac40984d301b2))))))) (q (q (q (q (q (q (w 0x2d342ab40378ba6 0xb7c3838571127a 0x1e43a285390ede 0x20340108db10262) (w 0x4cc1e682211012 0x1d12020c02b0fca 0xb4416f880101ca 0x203c4cc89db0c7e)) (q (w 0x119c59f80370e02 0x840158041100a 0x1f9411088090036 0xae40980d90c5e) (w 0x2aba01bc533033d 0x1aac23880418ae2 0x1c0440288111332 0x201c6a6852f0752))) (q (q (w 0x203c1178c9f0c56 0x2054404802114a6 0xde0fd8745006e 0x1e42031c2f30be9) (w 0x1efc403840b1a76 0xf544c583591496 0x15c44ed856705a2 0x2e5c50485a1153e)) (q (w 0x119c2ed880f045e 0x1c044cc86fb12ce 0x844028811167e 0x8dc0ad8034816f) (w 0x2dc14185990486 0x119c59f86fb12ce 0x8440280631022 0x36c201acc0f102a)))) (q (q (q (w 0x82401a80b7813a 0x6c4068c09006e 0x4cc1e682211012 0xd634b879f0056) (w 0x11a440880630e89 0x1d201bc80508ce 0x5843df4035806a 0x22c4180407582ba)) (q (w 0x2cfc37d86f109da 0x166c1b28a56818f 0x203c31085b30c92 0x2054063840b081a) (w 0x19a43ff85010a0e 0x31e0108b3f0e0e 0xd2c1a7829304e9 0x31c55c869b0c0e))) (q (q (w 0x19a4378865d0d5a 0x293c38386fb0206 0x18c4088467167e 0x20143578089010a) (w 0x200c3de80791b62 0x5341e6880d0042 0x1ffc26987630bb6 0x4cc159879f006a)) (q (w 0x18e01582211012 0x11c440280b70e89 0x20546c9881108ce 0x227c22e86fb1a9a) (w 0x53403188d9146e 0x884404880d0042 0x1e7c0158133079a 0xda031c0350ffe))))) (q (q (q (q (w 0x200201bc45d082a 0x205416882f1165a 0x148c01080c50bea 0xac2ed81330036) (w 0x276c52d880e810b 0x1f4c59d83ac816f 0x2c4431940c58036 0x266427285a10ae2)) (q (w 0x31e37e87330e02 0x106c2fe83930891 0x31c405880f0522 0xb8c172874500e2) (w 0x3144008adf06da 0xacc40a80b705a2 0x6c29184d30ec6 0x1ccc38089990cd2))) (q (q (w 0x204420a88050dfa 0x151c38386d1010a 0x84099802b006e 0x18c40382211012) (w 0xac69680350ffe 0x2bfa01ac063100e 0xed425c8399163e 0x203431189c71282)) (q (w 0x159c0208810810b 0x1d427c84b90ec2 0x189c407822f172e 0x26642ed801b0a46) (w 0xac01b85470e02 0x88440480210266 0x10d40428815193e 0xac1e38035087e)))) (q (q (q (w 0x201c099801b0a46 0x267201ac81300c6 0x30244d281e3177e 0x1063f38a98806f) (w 0x240908bf702b2 0x18e00d802b006a 0x8bc632859300bd 0x12f40d6856700d6)) (q (w 0x32ca02fc1b70236 0xfb41d38675053a 0x204457382e50b46 0x1e416084510bea) (w 0x266456f807700be 0x1bec38086d112ce 0x201423485470e0e 0x1ef435b85db193e))) (q (q (w 0x1ffc1e688090042 0xdc26987630062 0x267411081330056 0x20040f2874500c6) (w 0xde01a801b03ce 0xdc5cf8bf50359 0xac01a801b00c6 0x1f5c0f087c68037)) (q (w 0x19c443940138026 0xcbc4f0883e8057 0x18bc1b68c61006f 0x18e09288c880bf) (w 0x2e0425888c50801 0x229c0a686f280eb 0x1d2401e881680ef 0x2de0fb8c0c810b)))))) (q (q (q (q (q (w 0xde01b832f102d 0x1512062c8a91079 0x20fa063c7511ade 0x20e441d88170552) (w 0x3372064c7851066 0x32e23889db0e06 0x2e0425e84c71181 0x36602989dc81a7)) (q (w 0x135206dc0111821 0x2e041e940e59702 0x3de5c088b281eb 0x230a093cb8112f9) (w 0x2e0423c41299702 0x4ce5c08a3c8263 0x3a09ccb811181 0x2e043f9400f9702))) (q (q (w 0x52e5c08b068283 0x279a0abcb811605 0x2e04586415b9702 0x58e5c0853082bf) (w 0x23d20bbcb81169d 0x2e0421441859702 0x62e5c08940830f 0x2d720c7cb811695)) (q (w 0x2e0424641919702 0x6665c08a648327 0x32920cecb811915 0x2e0411c419f9702) (w 0x71e5c089e4835f 0x33620e5cb8107d1 0x2e042e041d39702 0x77e5c0895883bb)))) (q (q (q (w 0x14520f0cb810801 0x2e043fd41e79702 0x8065c08a8883f7 0x321a102cb8113bd) (w 0x2e042c642219702 0x8e65c08c0a846f 0x1ce211ecb811a39 0x2e0469742439702)) (q (w 0x9565c08d96848f 0x2a12ecb811a9d 0x2e04085400b9702 0x97e5c085f08217) (w 0xc720bdcb8102f5 0x2e0401642759702 0xa465c08690805b 0x156a149cb810c31))) (q (q (w 0x2e04308429d9702 0xaae5c08d368543 0x121215acb810ae9 0x2e0411a42bf9702) (w 0x1ee5c0807a846b 0x341a0d7c1af05e9 0x18944a7882d149a 0x163c132826d1032)) (q (w 0x28b40d1884d0276 0x22d438986670d92 0xef41dc86b10d6a 0x40419e88028583) (w 0x293447c42cb8462 0x18944a7882d0596 0x210404b884a8597 0x5bc0b886c71006))))) (q (q (q (q (w 0xeec1dc84ed1086 0x68c346896b1b1e 0xb0446e88190276 0x237440c82bb0596) (w 0xb2e16082b904ca 0x1c4438e80030bc5 0xb2c42685a1145a 0xef41dc82c10576)) (q (w 0xb061e183bf0782 0x782165ca670511 0x78621083e104a2 0x9461dd83b919c9) (w 0x50216fc47303a9 0x1bc40c642e18a3a 0x292a0c6c2510a0e 0x6e40f2874b08d2))) (q (q (w 0x48c1dc83b70362 0x278c36342e39006 0x5640aa8153067a 0xb8c173c8030246) (w 0x299c29c884885c7 0x1bb4383884b0512 0x210405587eb05b6 0x1e4008882d05c6)) (q (w 0x7943a581b911c6 0x200c09182e70362 0xedc18040ab908a 0x32a43f842e38772) (w 0xc4c17188490aee 0x2fc2fa42e39006 0x6c428b82890162 0x96400680e911c6)))) (q (q (q (w 0x442bb84d318ea 0x200c59181230156 0x22645668c3684b3 0x20641b582591092) (w 0xee41db884105c6 0x2ac3c381d91096 0x21144018011105a 0x77407686c68157)) (q (w 0x212c05580971486 0x2062055c8030246 0x3b6424884d1952 0x200c09180ab0671) (w 0x40403c81848157 0xee403b8d2b03bb 0x2ac3d281cd0776 0x21144018011105a))) (q (q (w 0x337c08586c684b3 0x25c4ee8c81125e 0x189c21088031096 0x24ba085c2591086) (w 0x4ec2808afd08ba 0x40425d85590e36 0x2ac3d281cd0216 0x21144018011105a)) (q (w 0x206412c88430842 0x106c09984fa8217 0x77c0af84270267 0x1e1c12cc627099e) (w 0x212c09d813d1086 0x210404587dd1a56 0xee41db88190216 0x2ac3d281cd0776)))))))) (q (q (q (q (q (q (q (w 0x200c4228011105a 0xb7458b88488217 0x35fc04586ef0dda 0x2ac3d283b9076e) (w 0xb8e4018011105a 0x13f4173c15b125d 0xbce210862905e3 0x9141b181e10b05)) (q (w 0x5c40b786c7012e 0x200c171884105e6 0x5e43f341e18216 0x2132171c8031486) (w 0xb7412888491a6a 0x212c376896b05a2 0x35fc04586ef0dd2 0x2ac3d283b9076e))) (q (q (w 0x200c4228011105a 0x2102128c1e11086 0x42c0f0825105c6 0xee42838b3083c3) (w 0x2ac3d281cd0776 0x200c4228011105a 0x32a4048849a84a3 0x1094663845b095a)) (q (w 0xa1c2e980ab07c2 0xee41db82ae850f 0x20b405587a5039a 0xabe42288030022) (w 0x49408e82870d8d 0xacc128884d1006 0x40415788410216 0xb9c38d410b83c2)))) (q (q (q (w 0x12ec08588430842 0x78408082af1082 0x63403b80ec8217 0x5dc22e88430676) (w 0x1aac36384ad0ae2 0x40425d811d07c2 0x1e940e683bb0772 0x2114008882d0156)) (q (w 0x200c23d85d90566 0xb0203bc10b045e 0x2ac3d281cd05ba 0x21144018011105a) (w 0x212456d884a81db 0x211c0c2807901da 0x1de0858077045e 0x167c1188d3d07ed))) (q (q (w 0x1c4c424858914f2 0x1ba4076884b127a 0x21046bf808b0dde 0x42c423822f00ee) (w 0x2ac3d283b9076e 0x163c53785e680ef 0x1ba44b387130e3a 0x2124420889908ce)) (q (w 0xedc4258a7907c2 0x90442283bd0772 0x1e3c2b886f90bb6 0x1fac4018585045e) (w 0x34c455040ed80ee 0x28c22988408217 0xedc142898300f2 0x155a0c6c8030772))))) (q (q (q (q (w 0x42e1208b730216 0x1e44248b2f0e95 0x114c44c807f03c3 0x1bbc0c6810b1082) (w 0x1e9442283b9076e 0x176c40182410156 0x3b442380770fd6 0x226423481e08217)) (q (w 0xee41db844d08a6 0x32cc23385e6831b 0xda41d3831f1092 0xb4412a8b2f074a) (w 0xb343a5881914b2 0x1e403f8983118e 0x1e940e683bf0f92 0x1b440768847105a))) (q (q (w 0x6344b3871d0216 0x1dc3f582410bb6 0x200c00880ab108a 0x6360808b5e81db) (w 0x1e940e680ed034a 0x2114008882d0156 0x1a4c03b87eb1006 0x2d7c3f540ed8216)) (q (w 0x34c20f0c80300ee 0x69403c8b7306a6 0x3b442081e10202 0x1fac120810b0d26) (w 0x2ac3d281cd00ee 0x21144018011105a 0xf84261813880ef 0x132c42540ab8bb2)))) (q (q (q (w 0x804497407780ee 0x42e1208b7281db 0x4e603b81031941 0xf3c19986e10f8d) (w 0x8062d9828883c3 0x33345e585b70511 0x152431c42518402 0x2a4175831b18ba)) (q (w 0xfac62042558372 0x141c02f88b90f46 0x18cc0cb82d505b2 0x182c19885e50c62) (w 0x187c4b389990e66 0x1bec38086fd18e2 0x23f42a385710f0a 0x20bc1f78255153e))) (q (q (w 0x10fc223883b125e 0x20cc2d784430872 0xc7c265828909a6 0x1f14621881704a2) (w 0x20fc18a82b30b3e 0x1241ec405f8402 0x28dc06b801f07da 0x22c3f189d10cd6)) (q (w 0xc12024c07708ce 0x68a100ca41054a 0x89c4134251915a 0x129408e819084ab) (w 0x77c20d80f4850f 0x45412280c30946 0x128c07a40c38ba6 0x13f45958172855f)))))) (q (q (q (q (q (w 0xb060f285b082e7 0x1d9c3a481c30f45 0x47464040af815e 0x241e78c048387) (w 0x54e08c8153001a 0x1dc0d28d5b0341 0xb562698772859b 0xa60bd802904a5)) (q (w 0x115404881d50935 0x134c445417b88b6 0xb662698a1e84a7 0x35d40d1868b0c6d) (w 0x6fe44687b3037e 0x5fc19284330b51 0x1a1c6ba87db037e 0x289c127868d0e66))) (q (q (w 0x1b240348793111a 0xe843d981a3113e 0x1b2403481bf0532 0x1ecc1d081a3113e) (w 0xdc42fe8ae880d3 0x62c280888d1176 0x2854144841b02e6 0x3ac071800d1116)) (q (w 0x21c40e0816f104e 0x59c3d9815d0f26 0x93c13541738c4e 0x1cbc1d28adf069a) (w 0x5fe03b86d10cd2 0x62c205893f0c8d 0x5fc38385431be2 0x2044008883b058a)))) (q (q (q (w 0x21e43ed80d5020a 0x3ac07480e30276 0x1e4c0e0816f104e 0x3a60b387b302ba) (w 0x37c428786d50479 0x117c37d85430a02 0x684527889f08c6 0xf543fc885901d2)) (q (w 0x35444284c1142a 0x38c09d88790fb6 0x5743c981c101d6 0x5cc03b81670f66) (w 0x132c44540d58a7e 0xb5406a887101c7 0x22c3bd40d59116 0x216467e80051b6a))) (q (q (w 0x359c0c88a430c4e 0x3540068811094a 0xb444db40e9904e 0x186c0668db50116) (w 0x292c20380050166 0x10ec21a803f19fa 0xf541b684f90816 0x57c438862710b2)) (q (w 0x64452184c1111a 0x133c26584d30512 0x12946b3883b0c76 0x2ebc44588110022) (w 0x34004882701d2 0x642074c19b01aa 0x3440884a51ace 0x5be31580eb81aa))))) (q (q (q (q (w 0x2ba438385fd1395 0x36d43c98df11762 0xdb4438800502a6 0x20ec52184cb19fa) (w 0x4409184a5111a 0x3ac408862702ea 0x138c07487b31116 0xbaa074c16f104e)) (q (w 0x4402d82530996 0x6e406a888b1022 0x2ebc03440d581d2 0x2b140bc82c481d3) (w 0x35446787931076 0x20ec4ae898f10e2 0x16c0f5810903da 0x3ae40881ef0cc6))) (q (q (w 0xb140a1830f0dc5 0x89c12a83390e0e 0x3ac18680b10a8a 0x6dc4388793119e) (w 0x7bc33181b903d6 0x240f6881100b6 0x42406a8865001a 0x16e40881091276)) (q (w 0x3ae4678e0d0a85 0x46c40880e71485 0x204466881528213 0x3ac43841098212) (w 0xb1437f890d01c6 0x1e4c0088143068e 0x16c084811910ca 0x204202dc81101aa)))) (q (q (q (w 0x16e02d882702f2 0x1532075cb5f0009 0x9a2084c1d50a56 0x1dc32e414380ee) (w 0x5ce03b865e82df 0x1b720bac0770da5 0x1dc329417f80ee 0x64603b86568317)) (q (w 0x29ca0a3c077028d 0x1dc68c41bf80ee 0x7b603b8d1a8383 0x10c20f7c0770825) (w 0x1dc4d9422780ee 0x94e03b8c8c847b 0x76a12ac0771ab1 0x1dc25741db80ee))) (q (q (w 0x1f603b807c84d3 0xf1203bc0770a09 0x189c569426b8336 0x78600881e08533) (w 0x1ea155c2bf0555 0x1884014407b801a 0xafe2eb82ce8053 0x1162167c5d907c5)) (q (w 0x66c17742e38bb2 0x1d4254817685df 0x1203ac5cf07c2 0x108c4ee4177891e) (w 0x12180c05305e7 0x137c3da430f9306 0x440d985790376 0x6f2135c26b0372))))))) (q (q (q (q (q (q (w 0x4413580910142 0xf426587b4837b 0x1e5201ec73f0f42 0x20f43ab8829112a) (w 0x13f2135c0110996 0x8c41f082e70b4a 0x9ac042842312c6 0x28c0028409007a)) (q (w 0x1d403c80910142 0x4401b8301037a 0xf6c0bd403d85e6 0x2162118235078e) (w 0x82419c8b9d0329 0x4c425d822f05b2 0x12c05084a90cee 0xb9c49780850122))) (q (q (w 0xf40b085d913ba 0x1d40088423001a 0x108c31582f0807b 0xbc201ec03d02e2) (w 0xf431180758846 0x28c179403d8602 0x2860ad8950810b 0x128c03a86270219)) (q (w 0x13e201ec085007a 0x364211803d05ce 0x121c277403d8846 0xf410b803d0c4e) (w 0x30aa03ac6271656 0x242c00240858482 0x43608088f881b3 0x196a098c9f91071)))) (q (q (q (w 0x7343d0415b8316 0x119c27b417b902e 0x7362d08a50837b 0x8d6283890911b1) (w 0x1ea135cc090541 0x1bec59f407b8236 0xb662fa82888543 0xbc62bb85bb0cf5)) (q (w 0xb4416e83fd10b1 0xc061178ad085e7 0xfa17fc2ff0af5 0x404075403f8b2a) (w 0xc4e262823681d7 0x2e61d3812b0171 0x1142095c10302dd 0x205a18ecb090e16))) (q (q (w 0x15ba194c831029a 0x82197c24507ce 0x134c14f43318022 0xd262de876c8667) (w 0xd3e26182211515 0x52c2648199125d 0x34c0c2419988fe 0xd4e20e81de81a7)) (q (w 0x1e121abcb230041 0x73e5598749039e 0x13340dd80e5015d 0x6ee1ab80af8662) (w 0x6ec175c33305d5 0x207a0ddc33106ae 0x130c0c9417b82f6 0x12940ae84f88327))))) (q (q (q (q (w 0x20f40ec87948667 0x76619880a909a6 0x2a40ec84d310e5 0xb0401040a98662) (w 0x6e45fa40218152 0x100c19881bb0026 0xcc418d81110372 0x16f2009c0a90042)) (q (w 0x1ac1a74021839e 0x1f1a035c4cd02aa 0x13342de806b15ca 0x6ec19881b917ea) (w 0x1334198802080d7 0x8403581d48043 0x6e42a640218026 0x20f40e8879480d7))) (q (q (w 0x132c198806b0442 0x4c0c984cd0b7a 0xbac05780138042 0x2da009c0130662) (w 0x7941ad402181f6 0xbf415b406b8582 0x33402981968153 0x1c006803901fe)) (q (w 0x3ee13c8004815f 0x150a07fc17103cd 0x15c419d41118a02 0x6ee1b28c368373) (w 0x217a0e7c16f0d49 0x35436c41d1915e 0x83c10682bc83b3 0xaf429382ba83cb)))) (q (q (q (w 0x31456580ea841b 0x20a43ca85091432 0x15e4409886710e6 0x1ebc3af40c58336) (w 0xf543ee40eb80f2 0x8bc44386f9081a 0x7260e4888e841f 0x904075820f0066)) (q (w 0xc0a019c14d0896 0x17840e58617044a 0x16b43108573056a 0xe945f78c788397) (w 0x72c1b283970732 0x26ec05287ba8397 0x14414814d110e 0x2940e581c8814b))) (q (q (w 0x248c4b587130d92 0x22c565868d113e 0xa7c4148033000a 0x20f4409886710e6) (w 0x83a019c0c50336 0x112c61c824101d6 0x2ad405240c59026 0x1a34491896b0e26)) (q (w 0x53406280051596 0x247c36f40a59052 0x404092811d11f2 0x17341208b5f01d6) (w 0x1ccc07280ee818b 0x1a343ab892312d6 0x3140028acb091e 0x20f4409888f06da)))))) (q (q (q (q (q (w 0x20a4052814d0896 0x1962019c0130066 0xcc43340a5831a 0x248c41b80b48067) (w 0x3ae0c688a70d1a 0x28646ce81dd114d 0xcc42d40ef8a12 0x1c405f80dc8067)) (q (w 0x10b455682e316d2 0x120c2e683e1152e 0xd9416888e881bb 0x1d5c24180dd085a) (w 0x26ec07787951b16 0x8bc0cd8873110e 0x20a441e814d000a 0x8bc019810b0eee))) (q (q (w 0x2fc52340dd956a 0x2ac5b983e1085a 0x1204077c47f0b9a 0x8bc019810b01ba) (w 0x376409819b156a 0x80c6a6890d1b05 0x534075836d000a 0x20f44398829111e)) (q (w 0x3b20e4c0dd0217 0x3b601981c908fe 0x130c0778aad02ad 0x18b40e48c9708fe) (w 0x66c01980ed045e 0x2dca019c81301ba 0xcc43340dd8422 0x2f744c140338026)))) (q (q (q (w 0x30e411740ed96be 0x227c15040ef84e2 0x14565888b0393 0x3be439885b01de) (w 0x8d20e5c0eb111d 0x22c445888f08ce 0x7740e5800483bb 0x3bc439803310b6)) (q (w 0x204c019882910ce 0x349c1f68cb281df 0x9441b483671332 0x11ac4b985910d1e) (w 0x1d7c3ab88d905ca 0x120e5c7df029a 0x1b2444f8acb014a 0x3943ca836b186e))) (q (q (w 0x20a442d888b0396 0x219c40980ef0066 0x3be03c8a36814b 0x21cc3ab899708e2) (w 0x27604e80ec8397 0x150c1638503044d 0x8f423787070e4e 0x34c20eec2dd146e)) (q (w 0x6160c289dd084a 0x1b240ee8367186d 0x33fc128889f04ce 0xb740c2807911b2) (w 0x16140e5809d000a 0x534085822f0c5e 0x219c43983e1143e 0xcc445887d0fbe))))) (q (q (q (q (w 0x27641480a50bb2 0x8ba085c185143d 0xf8450f81d508e6 0x294019809d030b) (w 0x2761f082de8067 0x1b62019c0331025 0x4c01940a58122 0x176407780d28067)) (q (w 0xce019883c81a7 0x3be10d850302e9 0x5d60808b5f1375 0x9a205bc0f9016d) (w 0x72e1a080f98cc2 0x1bc6a1851f046d 0x2bc44b141d583ee 0x7761a183410466))) (q (q (w 0x2c9c367890d04d1 0x6440b786a303ba 0x6461b681050272 0x77a0eec1cb0689) (w 0x4ce33b86270266 0xca0efc4a50dbd 0xaf20fbc5d31616 0x34a023c233008e)) (q (w 0x13440fd845d0276 0x34e21083e1125e 0x83e1178ad10251 0x17f406289bb0c25) (w 0x223c3ca8929027a 0x83c01b82278336 0x14040fb80331052 0x367437c8914841f)))) (q (q (q (w 0x21cc3ca83df1432 0xaa4447427990b6 0x221c3ca84670252 0x216c445827910e6) (w 0x7dc117820f1052 0x83e40980330a02 0x1213cc1f70601 0x223c1ef81ef0df2)) (q (w 0x222c43e8873110e 0x9e44098829045e 0xcc107852502be 0x83e0cd829f03ee) (w 0x3d213cc4a30065 0x180467a827915a2 0x9e60fb822f0066 0xdc1138ded10e5))) (q (q (w 0x83c0fb882904f2 0x33d456882ae844f 0xaba13cc22f0c02 0xaa60b084fb06a6) (w 0xb442fe888901b1 0x19a43998b2d0c6a 0x150c38386fd0da2 0x9e4447836d110e)) (q (w 0xad625f833c81b3 0x77c08a85c509f5 0x72c59341df8552 0x259c15bc6c90df6) (w 0xe4066845d089e 0x102c07a80210eea 0x285c20e805700a2 0x863ef887d02c2))))))))) (q (q (q (q (q (q (q (q (w 0x10ec6048489026d 0x1b7c199815d0856 0x1a4c0c881a480a3 0x22dc51b8707028a) (w 0x70423180b70eea 0x1b4007831f15e2 0x128c27980f5046e 0x14401d81610042)) (q (w 0xb5c169832f03be 0x358c4db875705a2 0x31400289bb0116 0x21cc447836d01b2) (w 0x173442d887d0fbe 0x20a4117877704f2 0x260c02e828c8043 0x83c010822680a3))) (q (q (w 0x8bc568803303ee 0xabc512402183ee 0x204a036c6230c02 0x5d41a640218042) (w 0x1b2444f86bb1476 0x20a409e836b186e 0xa8445a82b8816f 0x222c4dd808b05ba)) (q (w 0x9c4002885b10e6 0x204c01081f7045e 0x28640808a3a8043 0x8206cc51316be) (w 0x12010c19b053e 0x8441e41378bb6 0x11ec0e186de8043 0x7dc019803d045e)))) (q (q (q (w 0x8420aec813027b 0x11ec01e8b730386 0x860ae802082eb 0x57612085ab1ac9) (w 0x1404582dd0479 0x1e543e58ae08383 0x22c6b1875703fa 0xdb406280051376)) (q (w 0x814036814b111e 0x216c117819b15a2 0x188c55d406d9052 0xb1c44783550b3e) (w 0xda41b683670276 0x8f44db85290e4e 0x22c16e8a6b0442 0x2dc00289bb0f2a))) (q (q (w 0x20a4036888b04e2 0x8bc42d887d0fbe 0x20f40fb80210066 0x86409813d0026) (w 0x2d2014c5cb0051 0x1aec378873303fe 0xce1b686c90d96 0x1b609d8c550651)) (q (w 0x84a05ac1050255 0x1bec6a640b785da 0x68a095c89f018b 0x16bc144413d9432) (w 0x33dc01441c394fa 0x1d646f187228053 0x301a0efc87510ba 0x1d1c3b2807f0172))))) (q (q (q (q (w 0x1b443498679165a 0x3ac1b681768173 0x22dc40f885f03a2 0x2cb440d40c7818e) (w 0x31c38386d10172 0xb44269801b03be 0x11741ff84950bea 0xa601080290386)) (q (w 0xa401083130385 0xaec468823e8053 0x141048ba5157a 0x2c6aa82e909a6) (w 0x1104168825715ba 0xf342fa8d93087a 0x8c42bb819b0512 0x17346a2802114f2))) (q (q (w 0xa4205cc029045e 0x15dc64982ff15ba 0xdb44b140c78626 0x2e40638d4482ef) (w 0xa601085cd0052 0x2e62aa887b146d 0x21c411e87271a4d 0x1f5443588510ea2)) (q (w 0x144c78ba50172 0x327a05cc30d0336 0x6c0e1c2410592 0x8401485710172) (w 0x24f40f2823c83bf 0x1c1c5d2855103ef 0x22dc002898f0172 0x2ad411780fd0f1e)))) (q (q (q (w 0xc340cd81df0036 0xf9461a40fd8052 0x66c1208b5f18fe 0x21c41b6859083bf) (w 0x21440e8875110ea 0x174c0ef41fd903e 0x176c0ef41ff8bd6 0x2e6014801b0172)) (q (w 0x144c78ba503ed 0x2e42a8857103fe 0x7f445b87070036 0xa40cd830d01fa) (w 0xb140b186488173 0x140c09f40fd86ca 0xd2c1278607125a 0x2b7c07e83a3074a))) (q (q (w 0x1a3444f89230d92 0x118c565828f0b6a 0x1a0c3b9832708be 0x66c43d8859104e) (w 0x1eea09fc6210e16 0x1a3469589230c0e 0x22141938acb081a 0x77e0cd8859104e)) (q (w 0x7f634a87170529 0x16cc37d81110c85 0x68c0ef889f0c42 0x119c045887b15da) (w 0x239429441118e16 0x215c08a826d04c2 0x336c61e8ab50fce 0x1e2410a8071060a)))))) (q (q (q (q (q (w 0x69c1798289158e 0x66c38581111036 0x18742bf857d08ba 0x70c00284d3098a) (w 0x7f416341118042 0x1b2413383430682 0x227c29482511332 0x236423082dd0d1e)) (q (w 0x217c0e888710692 0x207c3ea886b10a2 0x1408881fd85fa 0x2e4014819b0386) (w 0x2e600d802109a6 0x446385813f03bd 0x40c0c580770a85 0x21c44f890d114e))) (q (q (w 0x94436486cf0106 0x206c3e681a70ed2 0x11bc16e88cd10a6 0xd2a03bc19b08ce) (w 0x248c25e813f93ee 0x16cc3468c0101fa 0x77c56588db0c42 0x21644138aed0222)) (q (w 0x1c2c0108add10f6 0x283413380ee81fb 0x140c52440ef91d2 0xda4330817f093e) (w 0x1dc1a1834101de 0x206c3e681a70ed2 0x11b423782dd10a6 0x1c2c07e819b08ce)))) (q (q (q (w 0x66c0e1800503fa 0x133c26280b90052 0x1de00d802109a6 0x66c43d8327146d) (w 0x6438c82948173 0x20c3e687690272 0xa6c0fb8dbd0116 0x341c2f485510646)) (q (w 0x2e416e833b119a 0x26641e88289085e 0x1c04368893d0d26 0x134c0cd88b70e0e) (w 0x18842d983d68173 0x2a43ec82dd19fe 0x74443882fd0512 0x2e440f885110be))) (q (q (w 0x6c0cd81c3000a 0x1de010802900ee 0xdb407589150405 0x2a6233888d104e) (w 0xc2c1b68033186d 0xce42c881b10ba 0x12054c70b0152 0xdb40758c3716d6)) (q (w 0x214442f887510e2 0xb4444440b9903e 0x19aa077c5710bce 0x8bc1ea80ed00f2) (w 0x704077878f12f2 0x151438387011332 0x207441588270a0e 0x245207ec8210f82))))) (q (q (q (q (w 0x2194446823501d6 0x5340c68a4e81d7 0x140e48aca8223 0x2240d241118222) (w 0x2260a481bf0272 0x30dc367890d116d 0x3ac088886906da 0xcc42740eb81fa)) (q (w 0x6c05c80a901d6 0x206a014c02900ee 0x133c13a4033883e 0x2a620d828880ef) (w 0x7e205cc2451b19 0x15dc1178567117a 0x2c3c01080eb8b9a 0x44638388b681fb))) (q (q (w 0x36f40a6c2dd047a 0x2dd415f417f800a 0x1f0c58f84271862 0x174c1208063056a) (w 0x120c5c4a50c4e 0x840de818b029a 0x189c41387c11042 0x260c08e80b6829b)) (q (w 0x140318b5f01da 0x66c0a680791b7a 0xa407e80331036 0x188c64f817e816f) (w 0x5363e088210336 0x1be407783d50dcd 0x8f439340ef8f1e 0x3bc00282dd0c7e)))) (q (q (q (w 0x13e2077c7c11042 0xad402c81cd0a02 0x260c028828d0ae2 0x176c120878f0df2) (w 0x3bc03c8dbd000a 0x2094117814d1056 0x209c40d819b016e 0xce01480fd0066)) (q (w 0x840148b1701d5 0x154c16882f080b3 0x3ae5878028816f 0x19c16882071669) (w 0x4046b38c770552 0x36d44b0855f067a 0x134c22e830d08ce 0x50464f80050116))) (q (q (w 0x66c311857d0252 0x33c17740678042 0x2ebc1038053009a 0x1b6420e82a909fa) (w 0xa2067c19b1b6a 0x12ec19e40ef92c2 0x19c27b80ef0abe 0x188c64f80050116)) (q (w 0x19e02c80eb0052 0x802077cbaf0279 0x16fc3248399040e 0x119c341814100e6) (w 0x1dea039c45d061a 0x27c45d780cf024a 0x1a0c2df86490732 0x2b7420780051b6a))))))) (q (q (q (q (q (q (w 0x327c26781290282 0x33e010819b0c46 0x281a07ec5650569 0x8c400589630b7e) (w 0xb7432880fd0ad6 0x1cc27b84a5019e 0x2b7426781290282 0x3ac117840f00ce)) (q (w 0x327c00284d30116 0x84014819b0c46 0x3a2033c0590066 0x1a2039c50102be) (w 0x4fa034cbaf1be2 0x4ec0d1868d1246 0x1a415481331ace 0x189c2c2819b00e6))) (q (q (w 0x1ce4b6836d0afa 0x1e404580ed0009 0x13f2039c55d00e6 0xa5c21387311546) (w 0x174c06a8073065e 0xdc25b40738c4e 0x33e280815f184a 0x179c44081f70e4d)) (q (w 0x3a604582dd150e 0x119c0748c9f0009 0x189c010857100e6 0x1b6404780ec80e7) (w 0x57a047c0630f1e 0x22c0348677099e 0x1b640478069800a 0x66c186846701aa)))) (q (q (q (w 0x7fa075c0b90b0a 0x35436c8069011e 0x8405c85850336 0xad403c84f680d3) (w 0x9043c7897901da 0x7dc088408f8c4e 0x3b616e80e90aa2 0x1a404780050116)) (q (w 0xcc010807301d6 0x1a6014806700b2 0x23e427c807900a1 0x1e4c168816102be) (w 0xdb406c8c310202 0x3544b686d9067a 0x1ce12085db0afa 0x1e44c1805113f9))) (q (q (w 0xad403980cf0cd6 0x90403186f907aa 0x842be822f0bb6 0x14040af80ee80a3) (w 0x37c409e40638336 0x2c82039c19b175e 0x2ba047c1d91ace 0x11242e182ad0452)) (q (w 0x15c27c84a315da 0xe40328161019a 0xad42b74065800e 0x33e0818190815f) (w 0x13e405782311aa6 0x134c3b9806506a2 0xec15481610c9e 0x10240318073011e))))) (q (q (q (q (w 0x36d41b689b705a2 0x103c3ed887912da 0x22c010857d045e 0x19c0348051000a) (w 0x18e014803300b2 0x14031846701d1 0xcc014857100a2 0x146034806700b2)) (q (w 0xb4c6af889f056d 0xec4db80cf05ae 0x2234047877306da 0x22c3ed88791b6a) (w 0x1963838b3e80c7 0x119c076407383ee 0x14269808b00c6 0x1a4028822f0f1e))) (q (q (w 0xcc014802100ce 0x2a4595405180b2 0x17f44e240638c4e 0x14040af80678c6a) (w 0x4ec0998bac80d3 0x7b4237833a811f 0x2d7c0b98635000a 0x40400b85fd0622)) (q (w 0xd340d0834b008a 0x15f4034808f0346 0x1f34429819b0ae2 0x1ccc36486bb113e) (w 0x21741b68c370d96 0x133c0344017956a 0x19a022cab510ba 0x18c14b86771bde)))) (q (q (q (w 0x1ccc00b80b9008a 0x30dc36486cb0d76 0x189c55a885d06da 0x5e42c819b0ba6) (w 0x306432485bf19b5 0x26c4302890a808b 0xd9461b86c90d76 0x21640948141008a)) (q (w 0x9b4311822f081e 0x327c00284cf10ae 0x183c0ed40678c46 0x18cc55783350a1a) (w 0x1ccc4cc85711c1e 0x1436586cd0f1e 0xdb40f785a1186e 0x8bc42b806710ba))) (q (q (w 0x1f3442c8853002e 0xa4010805900a2 0x5841a940178066 0x514082815a8067) (w 0xd041a183690292 0xb0c4db852918ee 0x1db4587886f04da 0x1426982fd05ba)) (q (w 0x1f540cd8623193e 0x952028c87110d6 0x183c55785e313aa 0x1e3c31985710c1a) (w 0x2c3c437822f17aa 0x1ccc428886b0faa 0x30dc36689990d96 0xa4028887506da)))))) (q (q (q (q (q (w 0x164438881f0042 0x9644374067802e 0x367446e813b0f1a 0x1417e82dd0346) (w 0x1b2444f88b500ce 0x14443a836d186e 0x840cd805910e2 0x5e00b881f0052)) (q (w 0x17f404c40298036 0x1c2a028c4f50a16 0x6a02cc5471a9a 0x85c06e40678022) (w 0x23e26282ce80d3 0x26601e8c8100d1 0x1c1411885711a7d 0x209a054c2bb174e))) (q (q (w 0x20743a3882b19ba 0x33e110814a815f 0x1206ac2850009 0xacc05840d98506) (w 0x2b615980ac8163 0xa2a06ec2b31155 0xa0400240e98566 0x3b6120800481d7)) (q (w 0x12059c2b30165 0xacc18440a38146 0x3f6159830681df 0x1df2088c2b3148d) (w 0xacc49341258566 0x4f61598b648267 0x1209fc8c70009 0x334400241418f1e)))) (q (q (q (w 0x52650e8004828b 0x18e20a5c2b30539 0x30e4002414d8566 0x57e15981d682b7) (w 0x120b0c2b30e81 0xacc3dc41738e7a 0x62e159873482ff 0x120c6c2b3112d)) (q (w 0xacc0d5419194b6 0x68615982228337 0x10a016c2b30059 0x25400240438566) (w 0x69e0e28004812b 0x120d5c2b311ad 0xacc0a940318062 0x216042800482a7))) (q (q (w 0x120dfc1c30009 0x57400241c194b2 0x11ac0408bf2800b 0x146558805082bb) (w 0x1e820e1c07908ed 0x71603388170052 0xb820bdc06702f6 0x64c08441c98792)) (q (w 0xdd4163410983e6 0x16e414441938b42 0x7a415541a18342 0x85c1088a78839b) (w 0x19c01087b483af 0x76c0a2881283b7 0xc3c06a800483bf 0x155c08e8aa0800b))))) (q (q (q (q (w 0x3b404b8b7300d2 0x6c04b80050146 0x6c07687ed03be 0x1a61e681c8800b) (w 0x1d5a051c0670261 0x1e404d86ed1142 0xb74439810b0246 0x19c409883d1116)) (q (w 0xcf204dc1db000a 0x27a40b381fb0ac6 0xf42108a851aca 0x76c59180050296) (w 0x39e0738be681ab 0x76c098c1231486 0x26e04d801b01aa 0x5d406ac0e70981))) (q (q (w 0x26c11783e10246 0x27404dc1db1026 0xb441b588e8813b 0xa4c2168795017a) (w 0x11fc1178ad102ea 0x20f404e8da5030a 0x19c04d88291026 0x26e00981db000a)) (q (w 0x2440fb8707015d 0x209c16e882100f2 0x2760028067102e 0x105c663823901b9) (w 0x25c002828908ee 0x1d2057c09b0036 0x6c04b842105ce 0x8d203ac5d50136)))) (q (q (q (w 0xf8403c8a7108ba 0x20fc418828908ee 0x19c40b87a31066 0x37603a80af0136) (w 0x105c04e82390159 0x1e8440f828908ee 0x26c00d8097000a 0xda04ec075015e)) (q (w 0x40447c8365032a 0x824006805317ce 0x8e41738441015a 0x1e4144841714e2) (w 0xb74269847707c2 0x6c04b800500ce 0x37403a80af0136 0xdb40e1820281cf))) (q (q (w 0x39c438888d10ca 0x37403a80af0136 0xb741b740e7813a 0x1ecc3d587a90f6e) (w 0x1d406e809d01ce 0x26a03ac005015e 0x4c03a809d8996 0x68c46889b480eb)) (q (w 0x2dcc03c83290462 0x14117847702ea 0x19c41c88170136 0x64a057c0750036) (w 0xf40ec40dd8646 0x1404038819681cf 0x3842a18365015a 0x74461b8289001a)))))))) (q (q (q (q (q (w 0x2f9c521887b047e 0x69409d81010132 0x199c48686c90346 0x1e410686b5116a) (w 0x4bc5b9808f0462 0x1404d8097045e 0x1c600d8075015e 0x11742cf8aad0c99)) (q (w 0x154c2aa89a106ca 0x8c42b8861d00f2 0x2dcc355847702ea 0x9b43db82dd045e) (w 0x1ecc3d587b103de 0x1c43d087ad0f46 0x1d400d809b00ce 0x16009809d000a))) (q (q (w 0x1600282cb0135 0xf84091809901a9 0x26c00d8097000a 0x2004014879e800b) (w 0xc54038c00500ce 0x30940c8814e80eb 0xdb461b86cf121a 0x1e9c3d987ab0f6e)) (q (w 0x1403381c5002e 0x1d603a807102b6 0x20cc5878329146d 0x20cc1f78bb700ce) (w 0x1403a80670f46 0x26633b86d6811f 0x1c1c32486d10375 0xa2459f85b30a66)))) (q (q (q (w 0x244c3bc409b8c42 0xb7458787a90136 0x1eac3d384670f6a 0x23c00b817b0f66) (w 0x1c4033800500ea 0x18c04c87788137 0x2e461285010a26 0x1b3c3d48571121a)) (q (w 0x1edc5968911150e 0x119c16e87b50136 0x5c3d387b30f56 0x19c0bd8071011e) (w 0x309a03ac00500ea 0x13f429482ef00a6 0xaa420e820700da 0x6f425280a30f8e))) (q (q (w 0x20bc4198bb71076 0x1a407a8129000a 0x1e8c01080750c46 0x914665406980ce) (w 0x134c207806900db 0x84038872d099e 0x1d411780670f46 0xca425a88308043)) (q (w 0x1a60338005105e 0x1262d08049153d 0x2edc0348021107e 0x20cc41c83ef0e5a) (w 0x1f1441d87a3105e 0x1403a807100ce 0x5c0df87b48043 0x1c403380050042))))) (q (q (q (q (w 0xdb4616879a811f 0x71404787b716ee 0x1ecc3d587a708ce 0x1403a8021002e) (w 0x14d2047c07100ce 0x8c431181291a96 0xf540dc856a8133 0x8c404c87a917e2)) (q (w 0x133c45a89670722 0x7bc3da87b70542 0x1ec4233808f04da 0x1eb43d387b30f56) (w 0x1c40e28021002e 0x1403a8067045e 0x8600d8145002f 0x2a74488862710cd))) (q (q (w 0x1c64148ab5111e 0x1c46d28d810c81 0x119c16e82a1116a 0x84033885b107a) (w 0x6c00b8123000a 0x13f4252865480e3 0x188c09488e3031e 0x35a448b4075866e)) (q (w 0x10343c281e10812 0x28c03a883107f6 0x20bc40b8ab51072 0x133c033800507de) (w 0x1d24280879680eb 0x2fec03c82990462 0x1ec47187c7067a 0x2c8c0918067066e)))) (q (q (q (w 0x10246b48b4c811f 0x1c1c0f0893d067a 0x141c0288c250f0a 0x19c002882f102e) (w 0x232c0f087488133 0x20c404788390192 0x2c8c03a883f0132 0x19c40b882f07de)) (q (w 0x5c09180050042 0x6b203ac0710036 0x63c27e84a500ae 0x35da047c6230252) (w 0xa5c5fd8299061a 0x238c2e9807b0c4e 0xc342a340998b92 0x1e4376870717f6))) (q (q (w 0x2c8c09185c911c6 0x1403a82dd002e 0x258a04dc0210036 0xa1c01b864f1592) (w 0x15c404d800d02a6 0x23c04c822f066a 0x1e437687070e4e 0xb7403385c911c6)) (w 0x1403a84cf1646 0x5c09180710042 0x998036 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,472924145463132199),(2,1695930),(5,98967590600871),(7,98967590600843),(8,1581239),(9,33),(10,9335178533706638016542),(11,1080987068354773024),(12,6125535305539773151177804836323362),(13,182),(16,1080987068353855520),(17,109962371203209),(18,864793943463813184),(20,67707446821770989517668383),(21,1135043460573380701),(22,8781668106413200965679),(24,12550660142),(25,9224358437886534852747),(26,1491102),(27,1135012671697158205),(30,14698537099),(31,16711606441),(32,119856834953351),(33,5030616993862445045968391117332506),(34,344407298749772276904364207488875061641294),(35,747804641510285463041551196166),(36,2535581007247681997787375056715807),(39,1121499123834839191),(40,68725584125981),(44,106394327545140724812750880),(45,131952066846832),(47,9187546031024546177088),(49,1121525514597261459),(50,1945617167941230624),(51,193),(52,539798076127001435043195510798),(53,10671595665),(54,1499271),(56,74962256262170968113029152),(57,18777373921606548176402759913245499406),(58,72543814155954431969460256),(59,16712081629),(61,129207314407571),(62,1072086299564918101250582765585),(66,1121528810648805422),(68,8296213653474466247241273599811609),(71,76472638665336927068217478),(73,819742553154920591),(74,136351992373294),(75,136903090692231),(76,72543814304613352921112608),(79,1121523863920238773),(80,986405430409904282),(81,1053944571681431595),(82,72543186786529536023511152),(84,7464753769368126050912144132808718),(85,15101190286),(88,7600707155339020124207),(89,7600770205733803311151),(90,14942015839136175546378),(91,41875732783975191682572819602900041760),(92,129208187019399),(93,8265123215508995792923),(94,1117012564824776731),(97,75566534682017901153828999),(98,1855551772463685664),(99,139104932995217),(101,309519165923789312967666040849),(103,132506251952285),(104,37222603098597377640259602120770150536),(105,71032472508592990812635167),(108,129205167022126),(109,58337607614449670245531799),(110,7464236253309738361193875993133090),(111,119860660461703),(113,16107970672),(114,15100780689),(115,1080984320984793200),(116,1053936882281431087),(117,102815813951534),(118,12282290222),(119,1080969475564634159),(121,102816619602070),(123,1671321),(124,58488567363354082089591988814730248224),(125,102815948431406),(126,8855234387083904811055),(127,9335038892432046751883),(132,139103321710737),(133,9150666053677015818382),(134,45639348037424201655902222),(136,589322330480304822630866878511),(137,12282175623),(138,14094360711),(146,9224425995178607796271),(147,589327468599550683531280171168),(148,139103053766856),(149,1292601819042373664),(150,37783211921949165929889821),(152,119860660461727),(153,8855306442478382612527),(154,8855365002462174257199),(155,1957934),(156,15089589791725851959306),(158,1017927327454117935),(159,1058448727910498350),(160,127558516924462),(161,264949393471234821048244518918),(163,14942272545964605792262),(164,9150666048727602757678),(166,6752228994339048570927),(167,9298167939323516395550),(169,7600882804521855770671),(171,1085491220020101280),(174,100949475383917387656323089),(175,76171514199766513588027439),(176,75566497644411816678342703),(177,139103053611165),(183,1823976541990764550),(185,6752310065730753216558),(186,124259512475831),(187,309504657042845805769784557582),(188,12550856851),(189,1008919578712195130),(190,343044507239979073989135416893476788502544),(191,76473192009125537338515503),(193,1135044011469758623),(194,136355549814991),(195,63476206507172337844174986),(197,75566497648920365718929455),(198,8634062628076712517679),(204,132506252337312),(205,76473192153242926383783983),(206,842273747646120104),(207,75564763632450092364177562),(208,9335174030110567612463),(211,1085496714423746606),(212,842273746303803527),(213,76473192036149335736811567),(214,87420973432966),(215,1121499123834781831),(224,102266863689774),(225,16711802895),(227,121510129402006),(229,3925101312742167678799194081404364583195639833),(230,1121528813467197597),(231,1328580582980009990),(233,98967590625448),(234,596753294007457792766359249038),(235,1121528808165425286),(236,1080984316354281584),(237,16644522142),(238,32155801483842282775756505656489489113211845492768),(239,16644522030),(242,166029410197518),(243,9334894775043940892811),(251,1072086299564922611997035716622),(264,91819019944070),(265,94018043199622),(268,1657522582549143597),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(277,139103321940141),(278,9298289553561456754871),(279,1917155),(281,161630893957126),(282,309514329630138465305336471566),(289,8080516178031825715357),(291,9334894775043940933771),(297,1022662088029581465168818470943),(302,75564763632450092364177547),(303,1058466322848104590),(305,1085468126852882577),(308,123323420671525002857275424),(309,9150643529632370516120),(313,616566981956874076480680189984),(315,10994736881380184383498),(317,8855364976076176875535),(319,8892389092256384262289),(324,2040012),(328,1121528810447405224),(339,932332544376094855),(340,9224362949182743617675),(344,71333560175304735051579531),(352,100615985537169),(357,16712081615),(358,1002817873374779577945752330262),(362,136905304703000),(364,16712081584),(378,136901748514982),(379,8855301933380122583070),(381,986376289995858059),(389,9298140911124588765262),(390,1080987069696835665),(391,100616723611694),(396,100067639189650),(398,6774919089568719059797132448415758),(400,1139547609687875765),(402,114859759342597481028821024),(403,8855364983772758269967),(406,986376289995956359),(407,130857051807879),(410,7464550728467797728579036809797680),(418,9149841794328953159704),(487,824246153520504977),(510,136905372598448),(516,1080969473349263407),(534,8892384605701536342192),(570,626472622134709627167821955244),(571,16711803022),(581,104576031436796394391986205),(588,1008923428546789520),(592,932345738851205255),(595,76171550773456201677545533),(620,38884340833215619192012538881155252238),(624,1071980968410489001),(628,2031809),(632,810742502202261534),(652,9335178524913632362650),(668,1585329197751205905),(669,57128054056024804384047118),(676,824246703410520199),(677,7600923335263932358715),(704,8634004010904221769771),(709,7708211984171665776226566818062434),(739,130307833176253),(740,986388934379659398),(758,9335174030106943537182),(799,111225787599529898595065903),(816,15089887040847405711394),(818,279807093454649707523289243680),(819,3514655),(825,3318029),(827,1058466873409249419),(830,3318037),(831,3318039),(833,1080962878159519856),(834,3318043),(835,3416349),(841,3547423),(844,9298086840439994327101),(846,3186983),(847,16980492475),(848,3186987),(851,3350823),(853,15571108047),(857,3481903),(860,932347937941610635),(861,3383611),(865,8080520683831348682891),(872,3547457),(876,1080944184179867760),(877,940939013525975996096715374748),(879,136349240868998),(880,87421711687819),(882,1013416029702013078),(886,15975704609030874193934),(888,3383643),(895,15791237168294584082458),(911,8265127720761850642528),(912,990912328639144093),(921,3416445),(934,1117005966949605391),(937,932332544376094859),(951,4169432588349073522705),(952,16175161531),(955,132506319249577),(961,1139516821147631770),(971,279803768724034196522601160718),(973,34156139261156903793066016),(974,842273746303631424),(995,864771402066083904),(999,927821796849270862),(1001,16913473705),(1011,14631461010),(1012,16644497472),(1078,1008905284121591904),(1096,1945599024791339022),(1103,3383583),(1105,2048241),(1114,3383599),(1118,16980517083),(1119,8670811987840037240971),(1126,11806425149669892284448),(1127,8855419025868775497821),(1129,8855301932278463569979),(1137,100615985512590),(1140,19647258443765338347929626),(1143,34154552733070276633559054),(1145,14508844000472858901004302),(1148,19647258394216945615552526),(1158,3514721),(1163,24181431311148993462222862),(1165,1932159145617358880),(1175,13960339658),(1177,824246703410585742),(1179,12282224679),(1182,3547439),(1189,4462655056206179551408873255616652),(1195,824241204979908742),(1200,16980492507),(1201,19647258394225192422604814),(1202,986388934446801043),(1203,3383631),(1220,19647110820264355939139598),(1228,3481969),(1229,1135030266030686301),(1231,120960977428627),(1233,589330188904001239532652576906),(1237,13577312604388730609711),(1238,74961665912330613857763511),(1243,19647258394225192691040270),(1252,102816619479187),(1259,1080943079768596527),(1269,824246152782233734),(1279,100616052662419),(1285,1013397337668722827),(1286,3579082717203525926944),(1288,986376289995956366),(1293,842273747645841542),(1295,136355549823183),(1296,12282363950),(1299,11806479192865420607517),(1326,819742553490407558),(1329,123617277192009961460531234),(1332,8265123242997524987979),(1340,136905372745894),(1342,136905372827856),(1355,1053962173532463308),(1370,2072811),(1375,117269494144196338226946082),(1379,3579078213603831447581),(1384,16175087817),(1396,4612208489316651335712),(1399,1058466873409495179),(1400,122105197422654854925770786),(1401,954879131560116373),(1405,9224214310052061986962),(1410,932325396946477086),(1413,15973834971),(1418,16779190507),(1425,12282224775),(1430,11806479192865622065184),(1433,842273196547989638),(1439,1585329197751590944),(1449,1657454962584191024),(1459,29319845682389375690997777),(1463,102815075917971),(1465,15168299174),(1468,837770148085678226),(1469,119860056211602),(1471,15772278971),(1480,1139531115805270173),(1481,8855364983771751915550),(1490,927828394320977935),(1493,1013412731167154326),(1499,7600923336362504347663),(1502,986391134678106271),(1506,56826413423925238221193362),(1509,864790096045736000),(1519,15570878630),(1521,990912328102273183),(1523,119860660191378),(1533,824246152782291087),(1537,109412078534791),(1540,136354475909272),(1546,106115422920864),(1547,12282093703),(1548,76473782584190414391574709),(1551,264946674421302480245042307086),(1561,134704805863570),(1563,11806740428032691372064),(1569,1925307),(1574,1130512370671730834),(1576,235851754471456),(1588,824246703410593945),(1594,1121523862846480534),(1596,136351522848936),(1597,100615985520787),(1604,124806650757288),(1609,136905372598445),(1610,15973703867),(1619,6899906541816393212058),(1620,16980517051),(1638,138555176681641),(1645,927840490828922958),(1668,197919140020263),(1670,23878056036510077672480790),(1675,1013416029702013070),(1692,14020088509750865256508),(1699,130872971697813208642609166),(1702,1585335794821455904),(1704,1139540462862303419),(1706,136905372442797),(1710,9335133469124001595504),(1711,10551893420373096783894),(1712,9335061411529963667552),(1713,23878683284360327426474001),(1714,100615112966278),(1717,279807093454708262015361998880),(1721,8265136755452319170704),(1724,309517351944682983435171766286),(1725,8043708243427744768027),(1727,12322780866295170981919),(1728,12282150951),(1730,792357796324418850233786949664),(1731,8080601748622762098766),(1732,14508844000472858901004305),(1741,131405733748886),(1743,32342344752912628957028366),(1746,1117021362930966571),(1750,76473782561672416254763189),(1763,1135044007376068777),(1782,1135043456008986717),(1783,9298086840441269624910),(1784,9298239962829606887517),(1797,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2519689 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x26e00285811035 0x2dec2b0809f16f1 0x23a204ec123067a 0x206c6bd809b0a96) (w 0x19204dc00500ce 0x31ec47180790dda 0x2ad404e81530136 0x26e16e8123000a)) (q (w 0x283204ec6ed1121 0xb74033899b006e 0x1e5c04e830a806f 0x5541ea88e300f2) (w 0x2dec186817d0462 0x54c160833d035a 0x2c8c04c809b006e 0x48c038807505ba))) (q (q (w 0x6c002802100ce 0x10243764037802e 0x1c6091807917f6 0x223203ac0371115) (w 0x2fec047840902ee 0x20ec2e488e300f2 0x26602d882700ce 0x13437f891b0199)) (q (w 0x238c46988cf0276 0xb444eb8bfb0582 0x136091805b1076 0x2164186827b0139) (w 0xb0456387928137 0x134c011804d0136 0x2644328b7b07aa 0x8c459184cf0db2)))) (q (q (q (w 0x20ec0108123067a 0x5c02d882700ce 0x6c03a8037000a 0xde6c089628047) (w 0x1e4047887506da 0x20cc40f871f11c6 0x136404812300ce 0xc343a880810139)) (q (w 0x1d643882dd10a2 0x21d41368ab510dd 0x2ec1b5805111d2 0x1d2047c85f0f1a) (w 0x54c1608b7b07aa 0x2c8c267804d011e 0x1440f812310e6 0x20cc16e80171012))) (q (q (w 0x84011887100ce 0x5ac04681b6802f 0x20e403f80688043 0x19c3d1882f0e92) (w 0x15246b24023800a 0x1360f9896505f6 0x1b6a034c0671079 0x2a203ac04d0582)) (q (w 0x266403a87570e9a 0x1aec4b386f10e66 0x1b2436586cd116a 0xb74409888f165a) (w 0x1d6414800510b6 0x102c4338b910f29 0x358c48b8c1f06d6 0x221c3ab874d08d6))))) (q (q (q (q (w 0x1d455a81091b4a 0xb74002885b1052 0x76c0ef801700d2 0x4c00b84cb1116) (w 0xf3c3708d64802f 0x27fc0298d6480eb 0xa2029cc691266 0x3222014c00500ce)) (q (w 0x3b40e0822f034e 0x15dc00d8141010a 0x22f4011407f802e 0x31c3a48469156a) (w 0x14419882f002e 0x20c2011c1db00ce 0x29f422e82351616 0x20fc40085cd00be))) (q (q (w 0x9a202fc01700ce 0x199c48681a30112 0x29e411882bd0d6a 0x1d9c02f822f0146) (w 0x2edc011883f09a6 0x1f1441a882f1066 0x1fc0bd801700ce 0x132c014800503b6)) (q (w 0x188c26c402383b6 0x117400a82db0c42 0x31c649873f174a 0x1e8c3d080170bda) (w 0x5600287a700ce 0x2e4031867703ad 0x8c405b40298aee 0x1ec4117826d14f2)))) (q (q (q (w 0x17e3db836d0b9a 0x144c0a780290ef1 0x132c3db87ab04e6 0x1fc00a805f00ee) (w 0x1e843cf81db002e 0x4c01180670f46 0x844b28d64802b 0x27aa011c10f03d6)) (q (w 0x2c8c091807b0042 0x13e2014c0151026 0x129460481c7030e 0x172456880211aca) (w 0x8c00b80050246 0x2c8c014822f002a 0x258a011c0151026 0x1d341b682db126e))) (q (q (w 0x14414888f0eae 0x5c2e6896100d2 0x77c01180151026 0x223c55a80428047) (w 0x1e54028836b0a12 0x216c4148867017a 0x77c0348029800a 0x204c59180750046)) (q (w 0x272021c873002a 0x17e04082db08d2 0x54c5bd83d50139 0x1d3409182db08d2) (w 0x1a442d87570052 0x204c01181df000a 0x8e4398043002a 0x223a014c04d0029)))))) (q (q (q (q (q (w 0x219c3ca810900a2 0x6c2a480751052 0x6c014801503e6 0x15c05040298046) (w 0x15340ab832d1aca 0x146c0ac81531422 0x5400b800503d2 0x228c3138da48087)) (q (w 0x10c3ca836b1ac6 0x20a442d875703be 0xa4002881300d2 0x33a021c023002e) (w 0x8c00a801703d2 0x369455a888e8047 0x1e541b58d6300a2 0x216c43387570046))) (q (q (w 0x19c0ef8829107a 0x4c0218029000a 0xa60f180528047 0x252a021c07f0045) (w 0x324c6aa84991ae6 0x6dc63a804b0522 0x5542bb84cf0476 0x1ac09189eb067a)) (q (w 0xa40028153002e 0x6c0118017039a 0x6c5918043002a 0x340584029802a) (w 0x19c105814d036a 0xa42002c123000a 0x31c16c8ccd05f2 0x5c2bb812318ea)))) (q (q (q (w 0x5e00a80230036 0x134c00b84cb0009 0x8c00a801b1646 0xd1c002c0430052) (w 0x5e1bd8004802b 0x12011c3850009 0x18a400240298706 0x13606c80048087)) (q (w 0x12028c1710009 0x5a4002405382da 0x19e0b2800480c7 0x12034c35d0009) (w 0xd7c002406b86c2 0x1de312800480eb 0x9da03dc38b0009 0x540a8407f802a))) (q (q (w 0x2063158004802b 0x12042c0fb0009 0xdf4002408981d6 0x26618b8004811f) (w 0x1204ec27d0009 0xe1c002409f8712 0x28e57780048143 0x12054c1250009)) (q (w 0x2ccc00240ad8642 0x2de5bf8004815f 0x1205ccc4d0009 0x4fc00240bb978a) (w 0x31e3908004817b 0x12064cb6f0009 0x329c00240cd833a 0x3560cf8004819f))))) (q (q (q (q (w 0x1206cc4750009 0x358400240e19b0e 0x3d613f800481d7 0x1207dc7710009) (w 0x5e400241099886 0x4960f38004821f 0x12097c1610009 0x2724002413f9952)) (q (w 0x51664a80048283 0x120a5c2430009 0x6a4002415197c6 0x5560bf800482a7) (w 0x120abc2470009 0x62c00241599aa2 0x5860c6800482b7 0x120b2c8bf0009))) (q (q (w 0x267c002416784ba 0x5ae17a800482d3 0x12027c04f0009 0x2bec002416d8562) (w 0x3ce079800482e3 0x120bbc19b0009 0x1e0c00241798456 0x5f634f800482f7)) (q (w 0x120bfc79d0009 0x305400241878b16 0x25604a80048317 0x120c6cbbd0009) (w 0x6ac002418f8d86 0x36e06d80048323 0x12018c0310009 0x2eac00241938d72)))) (q (q (q (w 0x960128004832b 0x120cdca1b0009 0x3574002419d835e 0x1607f8004833f) (w 0x52c01480a103a5 0x2ee04780ba8053 0x4dc0a484e11441 0x8bc04a80bc81ff)) (q (w 0x2f640980ed01fe 0x8bc3bb80cd02e5 0x3b402680850112 0xc3a026c813017a) (w 0x136409804d012a 0x1ec43d480cb0e7d 0x1ecc3db82f70f56 0xd4076816a810b))) (q (q (w 0x36b2018c031009a 0x8a403b81910656 0x13604084fc806b 0x287a00bc0170759) (w 0x86410d408988ee 0x50c15e40958e1a 0x32e069826a817b 0x2dcc355825b0059)) (q (w 0x35c0e7402d8bb2 0xb741bb879a81a7 0x49403687c681db 0x1a4c0d1813b02aa) (w 0x20f2036c01100ca 0x2edc419806d007e 0x562036c011105e 0x4a407fc2890b7e))))))) (q (q (q (q (q (q (w 0x3ac60c886d024b 0x274034413780ee 0x454260821f009e 0x29a46bf83d50fce) (w 0x3ac60c886d026e 0x1bbc3838b3f10de 0x43c267803f00ee 0x4046af40eb8062)) (q (w 0x22c07586930dda 0x112075c03105ba 0x1f3c144819d013e 0x27e03b80050252) (w 0x1424022807b0f11 0x213c14485430a02 0x7dc0878707013e 0x133c01f82dd00ee))) (q (q (w 0x27a03dc8530062 0x3a04fc03102ee 0x3440568045054a 0x117428087cf0072) (w 0x1f9c2a38543022a 0x134c03b80110512 0xfc267809f10a2 0x50201cc01b0212)) (q (w 0x11608e80a91b36 0x2540b781030599 0x30dc46683230686 0x1c0436886931332) (w 0x213c02280390e0e 0x2e940418087013e 0x21443b4807b00f2 0x133c07588530f9a)))) (q (q (q (w 0xfc036807709a6 0x424018801b02fa 0x21f403988728073 0x1ce42d82dd0116) (w 0xc400d806d0072 0x49434140398212 0x1b603b819f1832 0x122c3c9816301fd)) (q (w 0x219444288590dee 0x564151806a80f7 0x1e4c0d181630276 0x219403d8d9f0d26) (w 0x221442c84cf00da 0x1dc0cf8c190d06 0xc9c084801b007e 0x222c01c88710062))) (q (q (w 0x12441940398072 0x4441f87c51072 0x1ad44868b3e8093 0x22c0b582310576) (w 0x374477406b85ba 0x5aa036c2dd12c6 0x7dc393806d0462 0x1f54435886f10ea)) (q (w 0x22c02482dd00d6 0x9141f38bde8093 0x13402e816680d7 0x17e431885011bde) (w 0x5843e780e1030e 0x16442b885d0102 0x1cdc19a857100d6 0xfc38387150e4e))))) (q (q (q (q (w 0x4409a88511c16 0x52c02c406b90ba 0x643928265121a 0xdcc34c837501ba) (w 0x1b4449e8c37119a 0x1f34429803f00d6 0x4409a882f10ba 0x12442b88510062)) (q (w 0xe408480310036 0x44039883c8093 0x126018801b0092 0x166438887904d1) (w 0x7640cb811315e5 0xaa4014806f0946 0x18d42808df1018e 0x198418f860f0d06))) (q (q (w 0x68c09d84cf00b2 0x21e41d186c9113e 0xb4c204803f0fb6 0xc4008883b05ae) (w 0x223443887070e6e 0x34e443240298102 0x298c33080290c1e 0x21e4383873700b2)) (q (w 0xb4c438888d0fb6 0xc4008883b05ae 0x411982bc8053 0x138c0a5801504ca) (w 0xc7400f814680d7 0x1bec4b3806b10ca 0x2afc02c86850d3a 0xdcc53180d715e2)))) (q (q (q (w 0xe8c6c281a50346 0x1b4449e8693144e 0x21643ed88790052 0xb5c01f8871111a) (w 0xa601880111076 0x1c1c34980b50349 0x1dcc1a081cb15e2 0x91436c803b09a6)) (q (w 0xb5c014816b021e 0x1f6c43c803105a6 0x4441d888d10b2 0xd0c16a402990e2) (w 0x1b241d283a714c6 0x7dc383805904a6 0x1f6c43c80310052 0x4441d888d10b2))) (q (q (w 0xe402483271116 0xa608480310036 0xb74045810d067d 0x8c5e58cdb0016) (w 0x5e4066815b06ca 0xa2005c01100ee 0x298c31940238996 0x934001870f0c1a)) (q (w 0x26ac23284611a12 0xe2d0863f00da 0xe600d80230fd1 0x227c11980d30345) (w 0x23e4364826f003a 0xd941d289b712c6 0x2c112824901b2 0x1f7c443808b02f2)))))) (q (q (q (q (q (w 0xc447400b85ba 0x221c3ef887d0016 0x22c6a387270e6e 0x6c01c885b05ba) (w 0x8c01481090062 0x1302001c02901c6 0x140348c33009e 0x1594108809d0c3e)) (q (w 0x5ac27882450abe 0x1b4461b83651832 0x1dc0be804500ca 0x1ecc00887a30062) (w 0x62002c01b007e 0x24f40a588cd04ca 0xdcc1ba87790da2 0x19940768727029e))) (q (q (w 0x1edc2d0863f1ad6 0x2e4c3da803f000a 0x1e9c3d687990f56 0x1e8c16e81090f62) (w 0xc3d9801b0022 0xc3da84cb0062 0x228c09f822c8007 0xc00d80fb045e)) (q (w 0x2e02b80b2800b 0xb5c0e58a630745 0x1b2437d826905a6 0x8cc13782bc8033) (w 0x8e08286a70272 0x2afc34e82330179 0xdcc1d1402985ae 0x1c1c36880290682)))) (q (q (q (w 0x41416b802304d2 0x227c0d18d5f01ae 0x6445a808b0032 0x5bc34e80468047) (w 0x79416b8af1157e 0xc941a28a268053 0x3d401ccded0f2a 0x98c08b80f318f2)) (q (w 0xb5c00c87570eea 0x4441e82d305b6 0x4fc447887d0fbe 0x227c364868d0e66) (w 0xdd412581dc8033 0xe9415d803b8646 0x1b2437d8019074e 0x20f4347889f0d66))) (q (q (w 0x223c43e87df0022 0x1fc15e4019827e 0xa43508001003a 0x7616980d7157e) (w 0xac05180c30dbd 0x10c43985011bda 0x183c1b98ae88053 0x7462886b4808b)) (q (w 0x351c3838542803b 0x2640148045003a 0x68c080813b0672 0x22c2c280191abe) (w 0x1f7c008883d0062 0x4fc447887310fa 0x21f43ef80f88033 0x22c0d2889f0df6))))) (q (q (q (q (w 0x754005804c803b 0x31e42808ded0056 0x21cc00e831f064a 0x1b243468733111e) (w 0xc404581a5113e 0x1444ab400b8eea 0x2c095886702c2 0x8c3ab8775022e)) (q (w 0x20f416982db05ae 0x21cc43e87df0022 0x1ddc443813f111e 0x173400c822f065e) (w 0x69400d80050006 0x2622005c0310116 0x2c68688f90076 0x22c0d2889f0df6))) (q (q (w 0x1f7c008883d0062 0x14447887310fa 0x2e00d8003027e 0x7628385130029) (w 0x183434380f10301 0x289c09680610d96 0x52c00a842f094e 0x4ec271808101ee)) (q (w 0x35fc4b380c4802b 0x2740e94029881a 0x58400a86df01e6 0x7c00e802910ce) (w 0x19fc34281070002 0x2bc41a286730cfa 0xb4c080822f065e 0x8c3ba82d705b6)))) (q (q (q (w 0x221c43e87df111e 0x1b7a000c0d70062 0x5a4026814b00ba 0x21cc2808ded0056) (w 0x183c1b98ae9002b 0x223c439813b0002 0xe2000c22f065e 0x58407b86df0066)) (q (w 0x219c39986c90102 0x68c095868d113e 0xb5c01187750002 0x1f7c018808b05a6) (w 0x221c447887310fa 0x150a000c22f065e 0x351c3838873002a 0x4ac43340158116))) (q (q (w 0x5409d80510346 0x2c000810f0dbe 0x8bc3bb8ad1065e 0x20f4439888f0032) (w 0x4fc2e680050022 0xc4045801b0006 0x6c00287e88003 0x4041188d888017)) (q (w 0x35fc1ea80b90ade 0x1f416d86ef021e 0x35e43ca80e50eae 0x223c4438867081a) (w 0x8bc00587df10fa 0x407d88a3028a 0x173400280310116 0x216c00d8003027e)))))))) (q (q (q (q (q (q (w 0x143da4001800a 0xe05b80018002 0x1dbc3e380910e91 0x20cc41d8571021e) (w 0x132c16584770d56 0x1604b80110062 0x8c45f3810111e5 0xc40ba8b73021e)) (q (w 0x1401882dd0017 0x43c0524005845e 0x1423b800b0812 0x8bc04b80110062) (w 0x6c00080030386 0x1d5a002c0010596 0x1b7c38385390122 0x32c0878d4701be))) (q (q (w 0x20f443982dd0216 0x44018888b030a 0x2e00d80050002 0x1400580790215) (w 0x4ba005c0010036 0xc4040803d0336 0x2c1178a1e802b 0x223a005c0050002)) (q (w 0x6643988671a9a 0xf34273849d1359 0x120c4978a970816 0x1bec03e86f10eae) (w 0x4fc00c802b0e0e 0x21f43ef8011107a 0x219c1178ad107c2 0x49c05f81108033)))) (q (q (q (w 0x11fc05584c3085a 0x5d45b98ad10032 0xc4084822f07c2 0x2c2e780050036) (w 0x43c58240058002 0x224265817d010a 0x140088a1f02ea 0x176400d8003045e)) (q (w 0xb2c3da40038002 0x4c00180050002 0xe10981708003 0x160c6853b00e9) (w 0x5c418c822901d1 0x46c0db400b825e 0x10c01880b10006 0x6da00cc00102ca))) (q (q (w 0x401880b114ba 0x1c416e805a803b 0x7e03c81230dda 0xf540b68b530135) (w 0x35400780b90142 0x1c9c269820b019e 0x7c0778409061a 0x27ac04680550096)) (q (w 0x48c471817f029a 0x46419c4023807e 0xc459180230132 0x255a011c01b0002) (w 0x18c033812302a6 0x400d80230053 0x1603c80048047 0x20432789a308b5))))) (q (q (q (q (w 0x43c4f5402b8086 0xe609180338ea6 0x6c0118001012e 0x18c03389ea8077) (w 0x8c00d80970076 0xee40980238002 0x21ca022c0231079 0x7c42d8707167e)) (q (w 0x4018804791c6 0x222c01d80450046 0xb7400240498046 0x54073819b04be) (w 0x4c40188081007a 0xec00080450092 0x941538046800b 0x14445811f036e))) (q (q (w 0xec01180010062 0x14c0338040800b 0x19c0a986de802b 0x4002803b00c6) (w 0x57a002c0130046 0x8bc011c0310342 0x1400081ad02ca 0x2fc06083fc804b)) (q (w 0x46c06481b70162 0x40188025001a 0x5940014025800a 0x204a001c0010086) (w 0x2c540024025804a 0x300c5bd403b8086 0x2040048121007b 0x2401d800b0083)))) (q (q (q (w 0x40128031000e 0x47c60b81b6804b 0x11609f80048087 0x161c37687370c6d) (w 0x221c5b382db1ac6 0x21cc42d8757111e 0x62429e843d14fa 0xd9425185010b8e)) (q (w 0x15c0c784ff02a2 0x6b40d8802100f2 0x20409188e302fe 0xc4022804302c2) (w 0xec01280050002 0xf608f803c8043 0x11600081830009 0x21cc42d805f0ead))) (q (q (w 0x48c5bd8bfb07aa 0x238c022810f02fe 0x8409f80010062 0xf2022c005004a) (w 0x9401080450012 0x4f401840218002 0x9601d822f0042 0xa9c005802f0055)) (q (w 0x940038009014e 0x8400080310076 0x940918000804b 0x8401280010066) (w 0x401080250942 0x5609080148043 0x14011c0231025 0x82002c03b045e)))))) (q (q (q (q (w 0x1600280010052 0x12010c05502e1 0x7c406440058026 0x4400180010032) (w 0xc640bd4019800a 0x74a012c011006a 0xae3e980fd002e 0x440f880930365)) (q (w 0xae04e802a805f 0x62c06d808f001d 0x8a405d40338362 0x5c00740358022) (w 0x1f4c015803501fa 0x94017801d1026 0x400c80310022 0x8bc0088023000a))) (q (q (w 0xeca007c0050032 0x62c02a80331b8e 0x7c405840178366 0x3408d80c9036e) (w 0x140008031001e 0x104084800a801f 0x1400880010062 0x1e0078009000e)) (q (w 0x1c0028011015d 0x5400340098002 0x2dc003c0090002 0x24117802c8013) (w 0x1c00280110062 0x1e010800a800b 0x1462004c0b1036d 0x7cc004400b80ee)))) (q (q (q (w 0x2600680c90236 0x222c443815d10cd 0x7c377875710b6 0x55c005813f007e) (w 0x255c02b8bfb02fe 0x2e47180090246 0x1e5416d8377006d 0x2c2658757111e)) (q (w 0x240ca807917f6 0x6c09188e302fe 0xc400080050212 0x6c01c80008013) (w 0x10c00d40098012 0xa004c0010012 0x9c0fa80110192 0x1400086e51a2e))) (q (q (w 0x445058a5c8007 0x43728d17004e 0x5c274400b800a 0x1dc01381f50162) (w 0x345c372811b000e 0x87409940078022 0x46c00381930332 0x345c01381f50062)) (q (w 0xc00280010dca 0x4c00440038016 0x6c00080290006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h92 h95 h97 h107 h108 h111 h115 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u121 := (R u57 Z2912 57)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u63 (R u59 (R u57 Z3019 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3031 57) 59) 63)
  have good : Claims4 f s2519689 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4035 u27 27),(R u1 Z8 1),(R u1 Z8 1)⟩,Z820,(R u98 Z1837 98),(R u57 Z2922 57)⟩,⟨⟨Z310,Z4151,Z310,Z310⟩,Z1063,Z2046,Z3439⟩,⟨Z512,Z1228,Z2329,Z3761⟩,⟨Z697,Z1530,Z2691,(R Z3944 u27 27)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4057,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z903 82),Z1892,(R u127 Z3152 127)⟩,⟨Z341,(R u82 Z1107 82),(R u57 Z2083 57),Z3498⟩,⟨(R u107 Z556 107),(R u18 Z1290 18),Z2363,Z3829⟩,⟨(R (R Z747 u31 31) u47 47),Z1606,Z2755,Z3965⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4079,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u115 Z961 115),(R u98 Z1944 98),Z3223⟩,⟨Z388,Z1161,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3595⟩,⟨Z626,Z1406,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3899⟩,⟨Z781,(R u34 Z1715 34),Z2800,Z3985⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4126,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1012 82),Z2014,Z3328⟩,⟨(R u65 Z441 65),Z1197,(R u108 Z2275 108),Z3651⟩,⟨Z653,(R Z1497 u95 95),(R u115 Z2630 115),Z3922⟩,⟨Z797,(R u115 (R u107 Z1789 107) 115),(R (R Z2880 u55 55) u64 64),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4041 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,Z828,(R u98 Z1841 98),(R u57 Z2932 57)⟩,⟨⟨Z318,Z4161,Z318,Z318⟩,Z1070,Z2053,Z3458⟩,⟨Z539,Z1232,Z2333,Z3793⟩,⟨Z713,Z1535,(R (R Z2721 u55 55) u61 61),Z3949⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4063 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z910 82),(R Z1900 u97 97),(R u127 Z3165 127)⟩,⟨Z345,(R u82 Z1115 82),(R u108 (R u98 Z2145 98) 108),Z3517⟩,⟨Z568,(R u82 Z1322 82),Z2368,Z3854⟩,⟨Z752,Z1646,Z2776,Z3971⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4095,(R u1 Z212 1),(R u1 Z212 1)⟩,Z970,Z1955,(R Z3227 u128 128)⟩,⟨Z400,(R Z1177 u95 95),(R u108 (R u107 Z2254 107) 108),Z3614⟩,⟨Z632,(R (R Z1469 u31 31) u61 61),(R (R Z2461 u44 44) u64 64),Z3903⟩,⟨Z785,(R u98 Z1736 98),Z2805,Z3989⟩⟩,⟨⟨⟨Z281,Z4132,Z281,Z281⟩,Z1027,Z2020,Z3339⟩,⟨(R u65 Z449 65),Z1212,(R (R Z2299 u47 47) u61 61),Z3682⟩,⟨Z658,Z1502,(R (R u115 Z2642 115) u123 123),Z3928⟩,⟨Z807,Z1799,Z2897,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4046 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z859 65) 82),Z1868,Z3003⟩,⟨Z330,(R u18 Z1077 18),Z2057,Z3465⟩,⟨(R u107 Z545 107),(R u57 Z1254 57),Z2343,Z3801⟩,⟨Z719,Z1540,Z2731,Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,Z917,(R u34 Z1922 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z349,Z1126,(R u108 (R u98 Z2157 98) 108),Z3538⟩,⟨Z593,(R u82 Z1334 82),Z2374,Z3873⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),Z2783,Z3976⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4105,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z983 18),(R (R Z1983 u47 47) u55 55),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z404,Z1182,(R u108 (R u107 Z2258 107) 108),Z3619⟩,⟨Z643,Z1478,(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨Z789,(R u98 Z1742 98),(R u127 Z2841 127),Z3997⟩⟩,⟨⟨⟨Z288,Z4137,Z288,Z288⟩,Z1043,Z2031,Z3375⟩,⟨(R Z483 u2 2),Z1217,Z2309,Z3733⟩,⟨Z664,Z1510,Z2647,Z3935⟩,⟨Z811,(R u34 Z1811 34),(R Z2906 u128 128),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4051,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z890 18),Z1882,(R Z3015 u121 121)⟩,⟨Z334,(R u18 Z1089 18),Z2062,Z3491⟩,⟨Z550,(R Z1285 u121 121),Z2358,Z3817⟩,⟨Z723,Z1546,Z2748,Z3961⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4074,(R Z191 u66 66),(R Z191 u66 66)⟩,Z951,(R u98 Z1937 98),Z3210⟩,⟨Z378,(R (R Z1153 u31 31) u55 55),(R u108 (R u107 Z2198 107) 108),Z3582⟩,⟨(R Z612 u92 92),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2379,Z3881⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),Z2793,Z3981⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4110,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z999 82),(R Z2009 u111 111),Z3321⟩,⟨(R u1 Z424 1),Z1189,(R u108 Z2265 108),Z3635⟩,⟨Z648,Z1493,(R u98 (R u82 Z2586 82) 98),Z3917⟩,⟨Z793,(R (R Z1770 u43 43) u51 51),(R u127 (R u115 Z2849 115) 127),Z4008⟩⟩,⟨⟨⟨Z300,Z4145,Z300,Z300⟩,Z1051,Z2042,Z3399⟩,⟨Z497,Z1224,(R Z2324 u111 111),Z3756⟩,⟨Z679,Z1525,(R u115 Z2679 115),Z3940⟩,⟨Z815,(R u108 (R u98 Z1827 98) 108),(R u59 (R u57 Z2914 57) 59),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4036 u27 27),(R u1 Z11 1),(R u1 Z11 1)⟩,Z823,(R u98 Z1838 98),(R u59 (R u57 Z2926 57) 59)⟩,⟨⟨Z314,Z4152,Z314,Z314⟩,Z1064,Z2047,Z3445⟩,⟨Z513,Z1229,Z2330,Z3762⟩,⟨Z701,Z1532,Z2699,Z3945⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z906 82),Z1893,(R u127 Z3153 127)⟩,⟨Z342,(R u82 Z1109 82),(R u107 Z2091 107),Z3500⟩,⟨(R u107 Z557 107),(R u18 Z1299 18),Z2364,Z3830⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2757,Z3966⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4083,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u115 Z962 115),(R u98 Z1948 98),(R Z3224 u128 128)⟩,⟨Z389,Z1162,(R u108 (R u107 Z2250 107) 108),Z3596⟩,⟨Z628,Z1411,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3900⟩,⟨Z782,(R u34 Z1716 34),Z2801,Z3986⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4128,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1021 u92 92),Z2016,Z3331⟩,⟨(R u65 Z443 65),Z1200,Z2276,Z3654⟩,⟨Z654,(R Z1499 u95 95),(R u115 Z2636 115),(R Z3923 u27 27)⟩,⟨Z804,(R u107 Z1790 107),(R (R Z2881 u55 55) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4042 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,Z829,Z1852,Z2965⟩,⟨⟨Z320,(R Z4163 u60 60),Z320,Z320⟩,Z1072,Z2054,Z3460⟩,⟨(R u107 Z542 107),Z1233,Z2339,Z3794⟩,⟨Z714,Z1536,(R (R Z2722 u55 55) u61 61),Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z912 82),(R Z1901 u97 97),(R u127 Z3166 127)⟩,⟨Z346,(R u82 Z1119 82),(R u98 Z2148 98),Z3521⟩,⟨Z573,(R u82 Z1323 82),Z2369,Z3861⟩,⟨Z755,(R (R Z1653 u92 92) u95 95),Z2778,Z3972⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4099 u60 60),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z972 18),Z1958,Z3228⟩,⟨Z401,(R Z1179 u95 95),(R u108 (R u107 Z2255 107) 108),Z3615⟩,⟨Z633,(R (R Z1470 u31 31) u61 61),(R u108 Z2479 108),Z3904⟩,⟨Z786,(R u98 Z1737 98),(R u127 Z2834 127),Z3991⟩⟩,⟨⟨⟨Z282,Z4133,Z282,Z282⟩,Z1032,Z2021,Z3341⟩,⟨(R u65 Z450 65),Z1213,(R (R Z2300 u47 47) u61 61),Z3684⟩,⟨Z659,Z1503,(R (R u115 Z2644 115) u123 123),Z3930⟩,⟨Z808,(R u34 Z1800 34),Z2898,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z4048 u27 27) u60 60),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z862 65) 82),Z1874,Z3004⟩,⟨Z331,(R u18 Z1081 18),Z2058,Z3467⟩,⟨Z546,Z1262,Z2345,Z3803⟩,⟨Z720,Z1541,Z2743,Z3957⟩⟩,⟨⟨⟨Z150,Z4070,Z150,Z150⟩,(R (R Z941 u27 27) u51 51),(R u34 Z1924 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z352,Z1129,(R u108 (R u98 Z2158 98) 108),Z3540⟩,⟨(R u108 Z598 108),(R Z1337 u92 92),Z2375,Z3874⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2787,Z3977⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4106,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z984 18),(R (R Z1984 u47 47) u55 55),Z3317⟩,⟨Z405,Z1184,(R u108 (R u107 Z2259 107) 108),Z3620⟩,⟨Z645,Z1479,(R u34 (R u18 Z2560 18) 34),Z3913⟩,⟨Z790,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 (R u115 Z2843 115) 127),Z3998⟩⟩,⟨⟨⟨Z289,(R Z4139 u60 60),Z289,Z289⟩,Z1044,Z2039,Z3378⟩,⟨(R Z484 u2 2),Z1218,Z2319,Z3735⟩,⟨Z665,Z1513,Z2666,Z3936⟩,⟨Z812,(R u34 Z1815 34),(R Z2907 u128 128),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4053,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R Z900 u2 2) 18),Z1886,(R Z3016 u121 121)⟩,⟨Z335,(R u18 Z1094 18),Z2063,Z3493⟩,⟨(R u107 Z551 107),(R Z1286 u121 121),Z2359,Z3823⟩,⟨Z724,Z1547,Z2750,Z3962⟩⟩,⟨⟨⟨Z194,Z4075,Z194,Z194⟩,(R u115 Z952 115),(R u98 Z1938 98),Z3212⟩,⟨Z382,(R (R Z1154 u31 31) u55 55),(R u108 (R u107 Z2200 107) 108),Z3589⟩,⟨Z618,(R (R Z1391 u92 92) u123 123),Z2380,Z3895⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),Z2794,Z3982⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4112 u60 60),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),(R Z2010 u111 111),Z3323⟩,⟨(R u65 Z434 65),Z1190,(R u108 Z2266 108),Z3639⟩,⟨Z650,(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z3918⟩,⟨Z794,(R u107 Z1777 107),(R u127 (R u115 Z2850 115) 127),Z4009⟩⟩,⟨⟨⟨Z307,Z4146,Z307,Z307⟩,Z1053,Z2043,Z3417⟩,⟨Z498,Z1225,(R Z2325 u111 111),Z3758⟩,⟨Z680,Z1527,(R u115 Z2680 115),Z3941⟩,⟨Z817,(R u98 Z1828 98),(R u59 (R u57 Z2915 57) 59),(R Z4032 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4038 u27 27),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z825,(R u108 (R u98 Z1839 98) 108),(R u59 (R u57 Z2927 57) 59)⟩,⟨⟨Z315,Z4158,Z315,Z315⟩,Z1065,Z2051,Z3447⟩,⟨Z517,Z1230,Z2331,Z3763⟩,⟨Z702,Z1533,Z2700,Z3946⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z907 82),Z1894,(R u127 Z3154 127)⟩,⟨Z343,(R u82 Z1113 82),(R u107 Z2103 107),Z3505⟩,⟨(R u107 Z558 107),(R u18 Z1303 18),Z2365,Z3831⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2767,Z3967⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4085,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u115 Z963 115),(R u98 Z1949 98),(R Z3225 u128 128)⟩,⟨Z395,Z1167,(R u108 (R u107 Z2252 107) 108),Z3602⟩,⟨Z630,(R (R Z1418 u27 27) u60 60),(R (R Z2459 u47 47) u64 64),(R Z3901 u27 27)⟩,⟨Z783,(R u34 (R Z1729 u2 2) 34),Z2802,Z3987⟩⟩,⟨⟨⟨Z275,Z4129,Z275,Z275⟩,Z1023,Z2017,Z3335⟩,⟨(R u65 Z446 65),Z1202,Z2294,Z3661⟩,⟨Z656,Z1500,(R u115 Z2639 115),Z3924⟩,⟨Z805,(R u115 Z1791 115),(R (R Z2883 u55 55) u64 64),(R Z4017 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4043 u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z833 1) 18),Z1866,(R u57 Z2971 57)⟩,⟨⟨Z328,Z4164,Z328,Z328⟩,Z1074,Z2055,Z3462⟩,⟨Z543,Z1234,Z2341,Z3799⟩,⟨Z717,Z1538,(R (R Z2724 u55 55) u61 61),Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4065,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z914 82),(R Z1903 u97 97),(R Z3175 u121 121)⟩,⟨Z347,(R u82 Z1120 82),(R u98 Z2151 98),Z3524⟩,⟨(R Z587 u44 44),(R u82 Z1331 82),Z2370,Z3866⟩,⟨Z761,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2781,Z3973⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4101,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z974 18),(R (R Z1979 u47 47) u55 55),(R Z3229 u128 128)⟩,⟨Z402,(R Z1180 u95 95),(R u108 (R u107 Z2256 107) 108),Z3617⟩,⟨Z634,(R (R Z1471 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3906⟩,⟨Z787,(R u98 Z1739 98),(R u127 (R u115 Z2837 115) 127),Z3993⟩⟩,⟨⟨⟨Z283,Z4134,Z283,Z283⟩,Z1038,Z2025,Z3372⟩,⟨(R u65 Z452 65),Z1215,(R (R Z2302 u47 47) u61 61),Z3686⟩,⟨Z660,Z1504,(R (R u115 Z2645 115) u123 123),Z3931⟩,⟨Z809,(R u34 Z1802 34),Z2901,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4049 u27 27),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R u65 Z864 65) 82),Z1880,Z3007⟩,⟨Z332,(R u18 Z1083 18),Z2059,Z3488⟩,⟨(R u107 Z547 107),Z1264,Z2356,Z3809⟩,⟨Z721,Z1542,Z2744,(R Z3959 u60 60)⟩⟩,⟨⟨⟨Z172,Z4071,Z172,Z172⟩,Z948,(R u98 Z1932 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z353,Z1132,(R u98 Z2160 98),Z3542⟩,⟨(R u108 Z604 108),Z1381,Z2377,Z3875⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1658 u92 92) u128 128),Z2788,(R Z3979 u60 60)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4107,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z985 18),(R Z2005 u111 111),Z3318⟩,⟨Z406,Z1186,(R u108 Z2261 108),Z3632⟩,⟨Z646,Z1480,(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨Z791,Z1746,(R u127 Z2846 127),Z3999⟩⟩,⟨⟨⟨Z293,Z4140,Z293,Z293⟩,Z1046,Z2040,Z3395⟩,⟨Z486,Z1222,Z2320,Z3739⟩,⟨Z670,Z1515,(R (R Z2671 u51 51) u60 60),(R Z3938 u60 60)⟩,⟨Z813,(R Z1824 u44 44),(R Z2909 u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z901 82),Z1887,(R u108 Z3111 108)⟩,⟨Z336,(R u18 Z1095 18),Z2064,Z3495⟩,⟨(R u107 Z554 107),(R Z1287 u121 121),Z2361,Z3826⟩,⟨Z726,Z1551,Z2752,Z3963⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4077 u60 60),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u115 Z953 115),(R u98 Z1942 98),Z3221⟩,⟨Z385,(R (R Z1155 u31 31) u55 55),(R u108 (R u107 Z2205 107) 108),Z3591⟩,⟨Z621,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2381,Z3896⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),Z2795,(R Z3983 u27 27)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4113,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1008 82),Z2011,Z3325⟩,⟨(R u65 Z437 65),Z1191,(R u108 Z2267 108),Z3641⟩,⟨Z651,(R Z1495 u95 95),(R u115 Z2624 115),Z3919⟩,⟨Z795,(R u115 Z1778 115),(R u127 Z2852 127),Z4010⟩⟩,⟨⟨⟨Z308,(R Z4149 u60 60),Z308,Z308⟩,Z1057,Z2044,Z3418⟩,⟨(R Z507 u66 66),Z1226,(R Z2326 u111 111),Z3759⟩,⟨Z694,Z1528,(R u115 Z2681 115),Z3942⟩,⟨Z818,(R u98 Z1829 98),(R u59 (R u57 Z2916 57) 59),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4040 u27 27),(R u65 Z24 65),(R u65 Z24 65)⟩,Z826,(R u108 (R u98 Z1840 98) 108),(R u59 (R u57 Z2928 57) 59)⟩,⟨⟨Z317,(R Z4160 u60 60),Z317,Z317⟩,Z1069,Z2052,Z3452⟩,⟨(R (R Z536 u27 27) u43 43),Z1231,Z2332,Z3764⟩,⟨Z703,Z1534,Z2710,Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4061,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z909 82),Z1898,(R u127 Z3164 127)⟩,⟨Z344,(R u82 Z1114 82),(R (R Z2115 u97 97) u121 121),Z3506⟩,⟨Z565,(R u82 Z1319 82),Z2367,Z3832⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2768,Z3969⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4093,(R u1 Z211 1),(R u1 Z211 1)⟩,Z964,(R u98 Z1950 98),(R Z3226 u128 128)⟩,⟨Z399,Z1171,(R u108 (R u107 Z2253 107) 108),Z3613⟩,⟨Z631,Z1447,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3902⟩,⟨Z784,(R u98 Z1735 98),Z2804,Z3988⟩⟩,⟨⟨⟨Z277,(R Z4131 u60 60),Z277,Z277⟩,Z1025,Z2019,Z3337⟩,⟨(R u65 Z447 65),Z1210,(R (R Z2297 u47 47) u61 61),Z3680⟩,⟨Z657,Z1501,(R (R u115 Z2641 115) u123 123),Z3925⟩,⟨Z806,(R u115 (R u107 Z1792 107) 115),(R (R Z2884 u55 55) u64 64),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4045 u27 27),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z836 1) 18),Z1867,(R u57 Z2972 57)⟩,⟨⟨Z329,(R Z4167 u60 60),Z329,Z329⟩,Z1076,Z2056,Z3464⟩,⟨Z544,Z1235,Z2342,Z3800⟩,⟨Z718,Z1539,(R (R Z2726 u55 55) u61 61),Z3954⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4067,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R Z916 u66 66) 82),Z1905,Z3177⟩,⟨Z348,(R u82 Z1121 82),(R u108 (R u98 Z2154 98) 108),Z3536⟩,⟨(R Z590 u44 44),(R u82 Z1332 82),Z2371,Z3868⟩,⟨(R Z772 u111 111),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2782,Z3974⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4104,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z981 18),(R (R Z1982 u47 47) u55 55),(R u127 Z3254 127)⟩,⟨Z403,(R Z1181 u95 95),(R u108 (R u107 Z2257 107) 108),Z3618⟩,⟨Z639,(R (R Z1473 u31 31) u61 61),(R (R Z2539 u97 97) u121 121),Z3908⟩,⟨Z788,(R u98 Z1740 98),(R u127 Z2840 127),Z3994⟩⟩,⟨⟨⟨Z287,Z4136,Z287,Z287⟩,Z1039,Z2028,Z3373⟩,⟨Z459,Z1216,Z2308,Z3688⟩,⟨Z663,Z1507,(R (R u115 Z2646 115) u123 123),Z3933⟩,⟨Z810,(R u34 Z1803 34),Z2904,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4050,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z866 65) 82),Z1881,(R Z3013 u121 121)⟩,⟨Z333,(R u18 Z1087 18),Z2061,Z3489⟩,⟨(R u107 Z548 107),Z1273,Z2357,Z3813⟩,⟨Z722,Z1545,Z2747,Z3960⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,(R u115 Z950 115),(R u98 Z1936 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z377,(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),Z3543⟩,⟨(R u108 Z606 108),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2378,Z3879⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2789,Z3980⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4109,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z997 82),(R Z2008 u111 111),Z3319⟩,⟨(R u1 Z417 1),Z1187,(R u108 Z2262 108),Z3633⟩,⟨Z647,Z1492,(R u98 (R u82 Z2583 82) 98),(R Z3916 u60 60)⟩,⟨Z792,Z1753,(R u127 Z2847 127),Z4000⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4144,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1048,Z2041,Z3397⟩,⟨Z491,Z1223,(R Z2323 u111 111),Z3741⟩,⟨Z671,Z1516,(R u115 Z2678 115),Z3939⟩,⟨Z814,(R u98 Z1826 98),(R Z2910 u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z902 82),Z1888,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z340,(R u82 Z1103 82),(R u57 Z2070 57),Z3496⟩,⟨Z555,Z1288,Z2362,Z3827⟩,⟨Z735,Z1552,Z2753,(R Z3964 u27 27)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4078,(R u1 Z200 1),(R u1 Z200 1)⟩,Z960,(R u98 Z1943 98),Z3222⟩,⟨Z387,Z1158,(R u107 Z2211 107),Z3594⟩,⟨Z622,(R (R Z1393 u95 95) u123 123),Z2435,Z3897⟩,⟨Z780,(R u34 Z1714 34),Z2799,(R Z3984 u27 27)⟩⟩,⟨⟨⟨Z244,Z4124,Z244,Z244⟩,(R u82 Z1009 82),Z2013,Z3327⟩,⟨(R u65 Z440 65),Z1192,(R u108 Z2268 108),Z3642⟩,⟨Z652,(R Z1496 u95 95),(R u115 Z2627 115),Z3921⟩,⟨Z796,(R u115 (R u107 Z1780 107) 115),Z2859,(R Z4013 u60 60)⟩⟩,⟨⟨⟨Z309,(R Z4150 u60 60),Z309,Z309⟩,Z1058,Z2045,Z3428⟩,⟨(R Z509 u66 66),Z1227,(R Z2328 u111 111),Z3760⟩,⟨Z695,Z1529,(R u115 Z2682 115),Z3943⟩,⟨Z819,(R u108 (R u98 Z1836 98) 108),(R u57 Z2921 57),(R Z4034 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
