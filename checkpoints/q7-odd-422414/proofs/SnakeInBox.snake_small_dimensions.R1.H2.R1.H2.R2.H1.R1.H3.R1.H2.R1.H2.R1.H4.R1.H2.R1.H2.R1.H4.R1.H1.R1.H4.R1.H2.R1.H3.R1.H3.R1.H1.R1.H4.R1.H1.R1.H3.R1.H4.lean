import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 5436416071) (lf 136904768684216)) (node (node (lf 25840603750407) (lf 16643981408) (lf 25840603750407) (lf 25840603750407)) (lf 7315234859) (lf 47834460741651) (lf 3424567)) (node (lf 1237015) (lf 100617462112403) (lf 193520556769360) (lf 3482023)) (node (lf 12550660251) (lf 136901614297257) (lf 130857051963562) (lf 524316))) (node (node (node (lf 9597689991) (lf 12482797626) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 43435877294091) (lf 3285391)) (node (lf 96217938911367) (lf 26941189316623) (lf 1540279456911474710) (lf 3506497)) (node (lf 87421443301523) (lf 3825639445) (lf 1892455) (lf 3219847)) (node (lf 122606218043535) (lf 103916399583387) (lf 16040911023) (lf 10603724830))) (node (node (node (lf 110512261243017) (lf 15435874368) (lf 110512261243017) (lf 110512261243017)) (lf 3825541129) (lf 1504246261309030414) (lf 3244315)) (node (lf 88520417992841) (lf 62125695688749) (lf 53332287348761) (lf 3342675)) (node (lf 6715326495144419672198) (lf 1396146674501828646) (lf 62129454243913) (lf 113259361976336)) (node (lf 53328528793617) (lf 103916332548268) (lf 7852679267) (lf 12483584058))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 10994520700901422022666) (lf 53331750412305) (lf 3211559)) (node (lf 10134659219) (lf 132503030833297) (lf 1827019) (lf 3260771)) (node (lf 7969714099905612644488) (lf 35737953558569) (lf 8855486620552901755048) (lf 10201071640)) (node (lf 1335331) (lf 56630687948871) (lf 16712114419) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 12214337590) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 14027399367) (lf 2007277)) (node (node (lf 87420906365067) (lf 16108003440) (lf 87420906365067) (lf 87420906365067)) (lf 7315365933) (lf 14430134419) (lf 3178809)) (node (lf 30238650343447) (lf 133602810945683) (lf 1859683) (lf 3277173)) (node (lf 33537051025429) (lf 833265998702641304) (lf 1974509) (lf 786460))) (node (node (node (lf 11208351879) (lf 12483076154) (lf 11208351879) (lf 11208351879)) (lf 127005338427527) (lf 13893197963) (lf 3449251)) (node (lf 6420178585566483398790) (lf 1360113478899417102) (lf 118211661586583) (lf 3260741)) (node (lf 100615985504407) (lf 12416622771) (lf 1612345848116068390) (lf 3416479)) (node (lf 999887088878043278) (lf 103366643826842) (lf 1657386792527921232) (lf 10603986974))) (node (node (node (lf 1812062219) (lf 13825065027) (lf 1812062219) (lf 1812062219)) (lf 11342766217) (lf 122609439662223) (lf 3408159)) (node (lf 7674566190327676371080) (lf 62126769446959) (lf 53332287332377) (lf 3490135)) (node (lf 84628054252200188107210772) (lf 101717107957927) (lf 108807751456828358694338600) (lf 15369109520)) (node (lf 53328528777241) (lf 1441187618913386528) (lf 7718330451) (lf 1335363))) (node (node (node (lf 42333143965709) (lf 14362083414) (lf 42333143965709) (lf 42333143965709)) (lf 102815948431499) (lf 62128917192777) (lf 3244331)) (node (lf 10403111059) (lf 1080961229026328720) (lf 1663131) (lf 3424615)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 16040960171) (lf 10201333784)) (node (lf 811043) (lf 127007486189767) (lf 1117027414004498612) (lf 16643981347)))) (node (node (node (node (lf 1105927) (lf 12214599734) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 14564335817) (lf 16376496316)) (node (node (lf 96216999387271) (lf 16644874360) (lf 96216999387271) (lf 96216999387271)) (lf 15906218155) (lf 7852433491) (lf 3391803)) (node (lf 30238650327059) (lf 133603213598867) (lf 827491) (lf 3375481)) (node (lf 10478020867438799962124) (lf 4094124075) (lf 1974511) (lf 16107044892))) (node (node (node (lf 13356032135) (lf 133053390143546) (lf 13356032135) (lf 13356032135)) (lf 8486285992611741450374) (lf 7315529805) (lf 3383707)) (node (lf 7600842271574581174406) (lf 96218744414351) (lf 999917878962176150) (lf 3342667)) (node (lf 118209782161559) (lf 12685090997) (lf 127008828350631) (lf 86871082516496)) (node (lf 18144022470681) (lf 1548349) (lf 132507191877809) (lf 131951999451166))) (node (node (node (lf 5033517067) (lf 15435874371) (lf 5033517067) (lf 5033517067)) (lf 15637815465) (lf 8781650092566125297806) (lf 3522847)) (node (lf 1204243) (lf 35737416572945) (lf 66526963769369) (lf 3408225)) (node (lf 101715631349911) (lf 828762948696850582) (lf 132506789404841) (lf 136349106503696)) (node (lf 35736342700049) (lf 680003) (lf 134156727894226) (lf 14362632278))) (node (node (node (lf 17043571204107) (lf 131955757547606) (lf 17043571204107) (lf 17043571204107)) (lf 12550791339) (lf 114912858284177) (lf 3457327)) (node (lf 14161240211) (lf 32439284441139) (lf 14161633435) (lf 3211625)) (node (lf 32437673631771) (lf 35737953443865) (lf 16040878283) (lf 133051108442136)) (node (lf 1859747) (lf 127008023109831) (lf 1693419988130267224) (lf 11677466670)))) (node (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 100617059377319) (lf 14564270217) (lf 3187075)) (node (node (lf 113811198713999) (lf 133057014022256) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 1761367) (lf 3375425)) (node (lf 47830836371463) (lf 1482805) (lf 1876195) (lf 3506553)) (node (lf 1288047087694594070) (lf 3959775259) (lf 1958119) (lf 10940039198))) (node (node (node (lf 110510650499207) (lf 14362001472) (lf 110510650499207) (lf 110510650499207)) (lf 3825541159) (lf 44535523139655) (lf 3490065)) (node (lf 44533509398541) (lf 1071953480082833550) (lf 53332287348821) (lf 3457359)) (node (lf 100615985488007) (lf 16443220149) (lf 1071984270166769830) (lf 100065222246416)) (node (lf 18144022437905) (lf 35738221977629) (lf 1085498367919587504) (lf 11678277678))) (node (node (node (lf 10403045515) (lf 117661569302606) (lf 10403045515) (lf 10403045515)) (lf 8560118009301034123400) (lf 53331750412365) (lf 3260709)) (node (lf 1812127763) (lf 132503030849709) (lf 136903761928345) (lf 3514795)) (node (lf 101715631349909) (lf 101167352037526) (lf 136905372803241) (lf 10939990040)) (node (lf 88521357598865) (lf 1876169) (lf 2007157) (lf 1335397))) (node (node (node (lf 43433863553039) (lf 1876064) (lf 43433863553039) (lf 43433863553039)) (lf 1417261) (lf 114912791167120) (lf 3277107)) (node (lf 29139004497941) (lf 63225610002451) (lf 1826975) (lf 3342701)) (node (lf 102815008776339) (lf 94300641405253634983526424) (lf 130857723248842) (lf 1335324)) (node (lf 1417379) (lf 963883583378350214) (lf 136905641238713) (lf 11677728814))))) (node (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 5973352521) (lf 1121530463204868280)) (node (node (lf 43432789794823) (lf 15435874405) (lf 43432789794823) (lf 43432789794823)) (lf 4094042157) (lf 63227757748243) (lf 3473719)) (node (lf 17044108140563) (lf 133602945179827) (lf 193520556769312) (lf 3506545)) (node (lf 12550627475) (lf 136901614297241) (lf 1941613) (lf 548892))) (node (node (node (lf 10134560903) (lf 113262180548666) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 1486229663507824650) (lf 3293443)) (node (lf 113810124955783) (lf 25841409253391) (lf 1540279456911376406) (lf 3522881)) (node (lf 100615582834835) (lf 7852204085) (lf 57731273252903) (lf 3244411)) (node (lf 720663361889681550) (lf 102816351084699) (lf 16040714415) (lf 10603749406))) (node (node (node (lf 1138699) (lf 16107044928) (lf 1138699) (lf 1138699)) (lf 7046897705) (lf 1504245711217672206) (lf 3277083)) (node (lf 97317584773263) (lf 35737416622121) (lf 66526426882121) (lf 3359063)) (node (lf 7895918115861830975622) (lf 1396146674501828630) (lf 62129454243881) (lf 117657408552976)) (node (lf 53330676293663) (lf 35738222010417) (lf 7852679251) (lf 524323))) (node (node (node (lf 13624500363) (lf 131955220676686) (lf 13624500363) (lf 13624500363)) (lf 102816082665643) (lf 62127843434513) (lf 3309863)) (node (lf 10403094675) (lf 132503030800529) (lf 1826971) (lf 3309923)) (node (lf 7969822190145161576596) (lf 35737953558553) (lf 9150634525732254580904) (lf 10201096216)) (node (lf 319523) (lf 47834057990151) (lf 136905641320629) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 14564270279) (lf 16443613373)) (node (node (lf 96216999387275) (lf 16241279077) (lf 96216999387275) (lf 96216999387275)) (lf 11879686315) (lf 133605092909203) (lf 3211577)) (node (lf 47830836387863) (lf 102816619585683) (lf 13060808269526108487714) (lf 3309941)) (node (lf 33537051025421) (lf 1116994424494424216) (lf 16175177901) (lf 827420))) (node (node (node (lf 13355835527) (lf 15369453626) (lf 13355835527) (lf 13355835527)) (lf 127005875298439) (lf 1663115) (lf 3482023)) (node (lf 7600770206283894702214) (lf 1360113478899384334) (lf 122609976533143) (lf 3293509)) (node (lf 118208171548823) (lf 12685058227) (lf 1612345298024710182) (lf 3383707)) (node (lf 999887088878010510) (lf 103366643761306) (lf 1657386792527921200) (lf 10604027934))) (node (node (node (lf 2885804043) (lf 14362001475) (lf 2885804043) (lf 2885804043)) (lf 15637749927) (lf 8781650092566125297862) (lf 3440927)) (node (lf 7674638247921714299016) (lf 62125695688721) (lf 66526426865689) (lf 3539287)) (node (lf 84628054252200188107210760) (lf 101717107957911) (lf 108807751488355205353373736) (lf 126453501706256)) (node (lf 35736342732817) (lf 1441187618644951072) (lf 7718330419) (lf 13825064995))) (node (node (node (lf 42334217805837) (lf 14362124374) (lf 42334217805837) (lf 42334217805837)) (lf 12550774955) (lf 53331750363153) (lf 3309867)) (node (lf 12013723795) (lf 1080961229026295952) (lf 14967005387) (lf 3457383)) (node (lf 1269787) (lf 35737953542169) (lf 15906660555) (lf 15369175064)) (node (lf 1368227) (lf 127008023060679) (lf 2039929) (lf 16644333688)))) (node (node (node (node (lf 1006706695) (lf 12214640694) (lf 1006706695) (lf 1006706695)) (lf 56628003266567) (lf 15638077641) (lf 1958111)) (node (node (lf 113809185431687) (lf 131956831289446) (lf 113809185431687) (lf 113809185431687)) (lf 12685025453) (lf 7852466261) (lf 3473723)) (node (lf 47830836371475) (lf 6863008549520194945170) (lf 860261) (lf 3424633)) (node (lf 1302559) (lf 4094124059) (lf 16175194343) (lf 16241279004))) (node (node (node (lf 7305658333200028598407) (lf 136351925076026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322021408760414342) (lf 5436448781) (lf 3211529)) (node (lf 7600842271574514024582) (lf 792729753094504590) (lf 999917878962077846) (lf 3391821)) (node (lf 100615985488019) (lf 12416622741) (lf 1071984270166999238) (lf 9663963152)) (node (lf 18144022470673) (lf 35738222026805) (lf 132507057856689) (lf 133051511095326))) (node (node (node (lf 9597722763) (lf 16107044931) (lf 9597722763) (lf 9597722763)) (lf 12416524425) (lf 8781650092566125265038) (lf 3178789)) (node (lf 1812111379) (lf 62126769446953) (lf 136903762043081) (lf 3440993)) (node (lf 119307817394327) (lf 101167352135846) (lf 136904835915977) (lf 10200776728)) (node (lf 53328528744465) (lf 811075) (lf 134156727894194) (lf 786467))) (node (node (node (lf 17043571204103) (lf 133055269191766) (lf 17043571204103) (lf 17043571204103)) (lf 11745452171) (lf 132505178595473) (lf 3506479)) (node (lf 14161436819) (lf 63225610018867) (lf 122059885199514) (lf 3309929)) (node (lf 32437673615379) (lf 66524816023593) (lf 16040878251) (lf 136349643374616)) (node (lf 434221) (lf 118211393151111) (lf 1693419988130267192) (lf 11677491246)))) (node (node (node (node (lf 2617434119) (lf 133053121708086) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 15638012041) (lf 3195139)) (node (node (lf 96217938911371) (lf 136355548954736) (lf 96217938911371) (lf 96217938911371)) (lf 15906349229) (lf 48934106587159) (lf 3408193)) (node (lf 47832447049751) (lf 3825639475) (lf 1908965) (lf 3539321)) (node (lf 1288047087694594062) (lf 11584825526706189451290) (lf 1958095) (lf 95668115193886))) (node (node (node (lf 110511187370119) (lf 786496) (lf 110511187370119) (lf 110511187370119)) (lf 3825606697) (lf 43435743043599) (lf 3522833)) (node (lf 82208726765350394861289480) (lf 1071952929991475342) (lf 66526426882133) (lf 3490127)) (node (lf 118208171532423) (lf 9002857885867424759956) (lf 1071983720075411622) (lf 102264245534736)) (node (lf 35736342749209) (lf 35738221912093) (lf 1085498367919390896) (lf 12214255651))) (node (node (node (lf 11476787339) (lf 13825212494) (lf 11476787339) (lf 11476787339)) (lf 1400875) (lf 62127843434573) (lf 3309861)) (node (lf 5570224147) (lf 97318524493969) (lf 119311374549144) (lf 3539297)) (node (lf 119307817394325) (lf 100617260679318) (lf 132506789159081) (lf 95667712540696)) (node (lf 10805821592) (lf 1867976) (lf 66528306159701) (lf 1876131))) (node (node (node (lf 25840603750411) (lf 15435874400) (lf 25840603750411) (lf 25840603750411)) (lf 3288703019) (lf 131955422773392) (lf 3309875)) (node (lf 46731190542357) (lf 92487031301390908245950482) (lf 14967038159) (lf 3285391)) (node (lf 10671579283) (lf 101717107974297) (lf 130857723248810) (lf 11677319196)) (node (lf 1482915) (lf 1035941177416278150) (lf 136905574121688) (lf 11677769774))))) (node (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 7047159881) (lf 942139)) (node (node (lf 43433863536647) (lf 15436914790) (lf 43433863536647) (lf 43433863536647)) (lf 3288702989) (lf 12470512450370236071954) (lf 3506487)) (node (lf 47830433718291) (lf 102816485367955) (lf 193520556703776) (lf 3539313)) (node (lf 12550627467) (lf 136901614280857) (lf 62129722466349) (lf 13825064988))) (node (node (node (lf 11208302727) (lf 117660227125306) (lf 11208302727) (lf 11208302727)) (lf 100617059360903) (lf 1695947) (lf 3326211)) (node (lf 113811198697607) (lf 11142049619144025096206) (lf 1540278906820018198) (lf 3547567)) (node (lf 118207768879251) (lf 4094074901) (lf 1612345848116297798) (lf 3277179)) (node (lf 8191075032088930599054) (lf 846779546229620890) (lf 1974385) (lf 113260301500446))) (node (node (node (lf 1006739467) (lf 16241279040) (lf 1006739467) (lf 1006739467)) (lf 11879653543) (lf 113813078204559) (lf 3391773)) (node (lf 114909770817679) (lf 62125695688745) (lf 66526426882073) (lf 3424599)) (node (lf 7896026202252887867526) (lf 1396146674501730326) (lf 66528037642281) (lf 9664462864)) (node (lf 18143888220177) (lf 1441187618913452080) (lf 7852679219) (lf 1335360))) (node (node (node (lf 15944059559947) (lf 133054732320846) (lf 15944059559947) (lf 15944059559947)) (lf 96218878664843) (lf 62128917192781) (lf 3326247)) (node (lf 12013707411) (lf 797232803100295312) (lf 1728715) (lf 3342691)) (node (lf 7969822186296669536392) (lf 66524816023607) (lf 9150666052578913616040) (lf 113259898847256)) (node (lf 352291) (lf 56630151012359) (lf 16443662517) (lf 16241279011)))) (node (node (node (node (lf 1335443) (lf 113261912113206) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 15638012103) (lf 2007229)) (node (node (lf 113809185431691) (lf 16242221170) (lf 113809185431691) (lf 113809185431691)) (lf 12684992683) (lf 16309182611) (lf 3277113)) (node (lf 47830433718279) (lf 133603213631667) (lf 16309346531) (lf 3342709)) (node (lf 85835946946058649289785356) (lf 1531963) (lf 1941677) (lf 1875996))) (node (node (node (lf 11208417415) (lf 126456320278586) (lf 11208417415) (lf 11208417415)) (lf 6715398561535624495238) (lf 5436448843) (lf 3514795)) (node (lf 7600842263877932630150) (lf 1360112928808026126) (lf 999917878962176198) (lf 3342661)) (node (lf 100615582834823) (lf 12148170901) (lf 128108608643239) (lf 83572547584016)) (node (lf 999886538786652302) (lf 846779546229620890) (lf 1657386792527724592) (lf 15369224222))) (node (node (node (lf 5033287691) (lf 786499) (lf 5033287691) (lf 5033287691)) (lf 12416589993) (lf 8191291231262545068174) (lf 3473695)) (node (lf 7674638256168252850312) (lf 35737416605713) (lf 66526963769417) (lf 3318163)) (node (lf 88520954929301) (lf 101717107859607) (lf 136905372803303) (lf 131951059927056)) (node (lf 53328528777233) (lf 581699) (lf 7718199347) (lf 13825761358))) (node (node (node (lf 11543879818) (lf 15369683030) (lf 11543879818) (lf 11543879818)) (lf 11611234443) (lf 62128917192721) (lf 3359023)) (node (lf 14161207443) (lf 1080961228892078224) (lf 14967005339) (lf 3506535)) (node (lf 17044376608787) (lf 66524816023605) (lf 15906660523) (lf 126454038577176)) (node (lf 1400995) (lf 118210990497927) (lf 66528306077753) (lf 100067235512366)))) (node (node (node (node (lf 4764803079) (lf 15369420854) (lf 4764803079) (lf 4764803079)) (lf 88858040197222780681601030) (lf 14027399305) (lf 1949918)) (node (node (lf 96217938927759) (lf 133056342933606) (lf 96217938927759) (lf 96217938927759)) (lf 11879686285) (lf 5973385237) (lf 3522875)) (node (lf 47832446984211) (lf 8929043885775664726162) (lf 893029) (lf 3449251)) (node (lf 17044242358287) (lf 3959840811) (lf 16175194319) (lf 16643981340))) (node (node (node (lf 9740205152083657170950) (lf 548928) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8486322024707295297670) (lf 12249124497688531386380) (lf 3260681)) (node (lf 1187857) (lf 1071953480082866342) (lf 999917328870719638) (lf 3359055)) (node (lf 118208171532435) (lf 16443187381) (lf 1071984270166999206) (lf 10939924496)) (node (lf 35736342749213) (lf 35738222026797) (lf 132506789224625) (lf 136350046027806))) (node (node (node (lf 10403029131) (lf 16241279043) (lf 10403029131) (lf 10403029131)) (lf 15637881001) (lf 8781650092016033906830) (lf 3195173)) (node (lf 3422724115) (lf 62126769446929) (lf 119311441666201) (lf 3473761)) (node (lf 101715094462601) (lf 101167352135830) (lf 136904835915945) (lf 86871619387416)) (node (lf 53330676293657) (lf 696397) (lf 134156727763122) (lf 1335392))) (node (node (node (lf 25840603766799) (lf 136353804124246) (lf 25840603766799) (lf 25840603766799)) (lf 12550758539) (lf 132505178546321) (lf 3522863)) (node (lf 7748434236364146507923) (lf 32439284424723) (lf 1827031) (lf 3342697)) (node (lf 32437673615371) (lf 66524816023577) (lf 16040681643) (lf 10603446300)) (node (lf 10773348927599370633250) (lf 127007486173319) (lf 1693419988130136120) (lf 113261375242286)))) (node (node (node (node (lf 4764917767) (lf 136351656640566) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 8560262142083443769480) (lf 3227907)) (node (node (lf 113810124955787) (lf 136355683172466) (lf 113810124955787) (lf 113810124955787)) (lf 15906218125) (lf 48934106488855) (lf 3440961)) (node (lf 47832446984199) (lf 7852171315) (lf 1941733) (lf 3162491)) (node (lf 1288047087694561294) (lf 103916399648939) (lf 1958063) (lf 100066161770526))) (node (node (node (lf 92919001391241) (lf 827456) (lf 92919001391241) (lf 92919001391241)) (lf 3288670217) (lf 1504246261309063238) (lf 3162391)) (node (lf 82209907429036952849072140) (lf 1450033) (lf 53332287348809) (lf 3539279)) (node (lf 118209782210711) (lf 1499191) (lf 1908841) (lf 9664200720)) (node (lf 53328528793625) (lf 12685107381) (lf 1085498367650955440) (lf 12215148598))) (node (node (node (lf 13624270987) (lf 13825253454) (lf 13624270987) (lf 13624270987)) (lf 32438747504683) (lf 53331750412361) (lf 3326245)) (node (lf 3422773267) (lf 132503030849705) (lf 136354006106264) (lf 3162467)) (node (lf 119309428072601) (lf 1515577) (lf 136904835670185) (lf 100065759117336)) (node (lf 10805821584) (lf 1630279) (lf 66528306159669) (lf 15435874339))) (node (node (node (lf 43432789794827) (lf 16107044960) (lf 43432789794827) (lf 43432789794827)) (lf 4094009387) (lf 1728595) (lf 3326259)) (node (lf 12080816274) (lf 92487031319405306755432466) (lf 14967038111) (lf 3375473)) (node (lf 102815008776331) (lf 136901614297269) (lf 130857723052202) (lf 12214255644)) (node (lf 1417385) (lf 1035945575462789254) (lf 136905574121656) (lf 15369355310))))) (node (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 5973286921) (lf 25368084538)) (node (node (lf 43433863667727) (lf 16107044965) (lf 43433863667727) (lf 43433863667727)) (lf 7315267629) (lf 16309215443) (lf 3522871)) (node (lf 17044108140551) (lf 133603213615283) (lf 1585320401054597152) (lf 3178869)) (node (lf 837756402512576650) (lf 136901614182553) (lf 1639370194458083372) (lf 14362001436))) (node (node (node (lf 10134610055) (lf 12483035194) (lf 10134610055) (lf 10134610055)) (lf 127005875364007) (lf 13893197963) (lf 3350935)) (node (lf 113811198828687) (lf 1360113478899417126) (lf 119311441748167) (lf 3178821)) (node (lf 87421443301511) (lf 7852236853) (lf 1612345848116297766) (lf 3342715)) (node (lf 999887088878043286) (lf 103366643826858) (lf 62129454063665) (lf 117658348077086))) (node (node (node (lf 2885787659) (lf 16643981376) (lf 2885787659) (lf 2885787659)) (lf 12416524455) (lf 122609439694991) (lf 3359007)) (node (lf 6493974569610265067656) (lf 35737416622097) (lf 66526963769429) (lf 3473751)) (node (lf 1253401) (lf 1396146124410372118) (lf 108807456308923179341512744) (lf 9664503824)) (node (lf 35736342732825) (lf 1441187618913452064) (lf 64329148424243) (lf 548899))) (node (node (node (lf 24740957921293) (lf 136353267253326) (lf 24740957921293) (lf 24740957921293)) (lf 11745468587) (lf 53331750395921) (lf 3162411)) (node (lf 14161191059) (lf 1080961229026328744) (lf 1728667) (lf 3359079)) (node (lf 7969822190145161576584) (lf 31339772715033) (lf 16040960227) (lf 117657945423896)) (node (lf 417827) (lf 118211393167559) (lf 16712114357) (lf 16241680498)))) (node (node (node (node (lf 89070240874630) (lf 117659958689846) (lf 89070240874630) (lf 89070240874630)) (lf 56628003282983) (lf 13490512009) (lf 1941693)) (node (node (lf 87420906365063) (lf 16643981413) (lf 87420906365063) (lf 87420906365063)) (lf 11611234445) (lf 133055269986450) (lf 3359035)) (node (lf 47832447000599) (lf 133602945163411) (lf 1089997568963535010) (lf 3252619)) (node (lf 10478020867438799962132) (lf 4094124083) (lf 16175177901) (lf 15435874332))) (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 8486322024707362447522) (lf 7315497035) (lf 3547567)) (node (lf 7600842271574581174410) (lf 97318524477583) (lf 8191327264458147414166) (lf 3244363)) (node (lf 118207768879239) (lf 16443154611) (lf 131407143526567) (lf 9663905808)) (node (lf 1318945) (lf 102816283967642) (lf 1657386792259289136) (lf 126454441230366))) (node (node (node (lf 2885902347) (lf 827459) (lf 2885902347) (lf 2885902347)) (lf 11879653513) (lf 8781587041621250719886) (lf 3490079)) (node (lf 7674638256168252833928) (lf 62126769446957) (lf 53332287234073) (lf 3375457)) (node (lf 88520954929289) (lf 100617327796375) (lf 132506789404873) (lf 133050571571216)) (node (lf 53330676293661) (lf 614467) (lf 133605898215603) (lf 14362001443))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 102816082649227) (lf 132505178595529) (lf 3440943)) (node (lf 12013756563) (lf 1466419) (lf 14966939803) (lf 3539303)) (node (lf 17044376608779) (lf 66524279119897) (lf 15906463915) (lf 131951596797976)) (node (lf 1466531) (lf 127007083520135) (lf 66527500640313) (lf 102266258800686)))) (node (node (node (node (lf 1543626759) (lf 126456051843126) (lf 1543626759) (lf 1543626759)) (lf 88859811084653856798556166) (lf 15638143177) (lf 3162371)) (node (node (lf 113810124972175) (lf 136354877866086) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 7852433429) (lf 3350935)) (node (lf 30238650327047) (lf 8929061900174174208146) (lf 958565) (lf 3473785)) (node (lf 10551681742394114621454) (lf 3959840795) (lf 16175194287) (lf 10603487262))) (node (node (node (lf 84122371432583) (lf 13825065024) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 1695823) (lf 3457297)) (node (lf 44531361898509) (lf 1071953480082866318) (lf 1777753) (lf 3440975)) (node (lf 118209782145171) (lf 12685058197) (lf 8781695141208057757862) (lf 95667175669776)) (node (lf 53328528793629) (lf 35738222026781) (lf 1085498367919587536) (lf 11677319203))) (node (node (node (lf 11476770955) (lf 16643981379) (lf 11476770955) (lf 11476770955)) (lf 15637749897) (lf 1712209) (lf 3227941)) (node (lf 5570207763) (lf 97318524526737) (lf 136903762043033) (lf 3490145)) (node (lf 119307280507017) (lf 828762948696850582) (lf 136905372803273) (lf 10200834072)) (node (lf 53330676293649) (lf 11953940565911115726914) (lf 133605831098546) (lf 1876003))) (node (node (node (lf 43432789811215) (lf 827488) (lf 43432789811215) (lf 43432789811215)) (lf 6862972516324592599178) (lf 131955422773448) (lf 3162419)) (node (lf 15944596496403) (lf 63225878470707) (lf 1827023) (lf 3244397)) (node (lf 10404224881745549475850) (lf 94298575369917379513745432) (lf 15235375275) (lf 286748)) (node (lf 1384611) (lf 127008023044231) (lf 1693419987324829752) (lf 117659421818926)))) (node (node (node (node (lf 4765048839) (lf 12482773050) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 1663051) (lf 3260675)) (node (lf 113811198697611) (lf 1433647) (lf 1540279456911474758) (lf 3473729)) (node (lf 84023517438318590189256710) (lf 4094107701) (lf 2007269) (lf 3187075)) (node (lf 1288046537603203086) (lf 103916399648923) (lf 16040911055) (lf 102265185058846))) (node (node (node (lf 110511187435657) (lf 1876032) (lf 110511187435657) (lf 110511187435657)) (lf 7046832169) (lf 1504246261309063182) (lf 3522841)) (node (lf 82209907429036952849072136) (lf 35737416622125) (lf 66526963769431) (lf 3293523)) (node (lf 118209782145159) (lf 31339772698647) (lf 66528037642343) (lf 9664225296)) (node (lf 35736342749201) (lf 12685107373) (lf 1990771) (lf 12482723875))) (node (node (node (lf 11476885643) (lf 15369617486) (lf 11476885643) (lf 11476885643)) (lf 10994466657705893576714) (lf 62128917192783) (lf 3162407)) (node (lf 5570453523) (lf 132503030849681) (lf 1827027) (lf 3228003)) (node (lf 6789122479188201341064) (lf 35737953558581) (lf 9150666052579048063144) (lf 102264782405656)) (node (lf 10805772432) (lf 47834058006599) (lf 13724904574675183108148) (lf 15436374118))) (node (node (node (lf 43433863536651) (lf 16241279072) (lf 43433863536651) (lf 43433863536651)) (lf 3020251149) (lf 63227757764691) (lf 3359031)) (node (lf 12080840853) (lf 102816619602099) (lf 14966972575) (lf 3457393)) (node (lf 10671579275) (lf 101717107875993) (lf 129757540335786) (lf 12482723868)) (node (lf 1482921) (lf 1035945575865442438) (lf 136905573990584) (lf 126455514972206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x161a44fc4870959 0xb543f845158a2a 0xb2439e48a18596 0x10f2450c8a10e6e) (w 0x10441ed48a388be 0x11542048450914b 0x22a616a8750914f 0xaa2455c8a10b5d)) (q (w 0x1cac37348ad80ea 0x191a458c699115f 0x22d634c88b38e56 0x1c5433748b78332) (w 0x220245dc6e91173 0x1a6245ec87b0a7e 0x13443b748bf8e56 0xea2460c89b10fa))) (q (q (w 0x18bc35148c381d2 0x192a462c3cb0d47 0x1a82463c6e90e2a 0x232632783cb0c5a) (w 0x1c4a465c16b0751 0x233e34e88cd8e2a 0x234e1e588d18be6 0x14ca46ac41109b9)) (q (w 0x13541ed48d78a1a 0x236e395866c91b3 0x1c4e38987150da5 0x237e2fa88dd8a0e) (w 0x17c2470c1c30a0d 0x22cc36748e38a7e 0x1c42473c19d11cb 0x1cac36748e98e56)))) (q (q (q (w 0x23b6457871091d7 0x23be29f88e30a4a 0x196a347c72b0d1d 0x23c60fa86ab0d9a) (w 0x18ac37548f387ae 0xd6c123835491eb 0x22fe45f866c91ef 0x1592474c8e90cfd)) (q (w 0x1cac37e48f98496 0x23f623883da91f7 0x17d247fc30f06a9 0x18bc32849018e26) (w 0x195c38786f68ca3 0x18e22c3c1f50b0e 0x9c415d46398db2 0x241610882a69207))) (q (q (w 0x5ac483c25b0755 0x191c336819b0552 0x8941ac46318c62 0x236c37e4647825a) (w 0x24260b583aa8cdb 0x1932485c2c90795 0x1e42486c6710e02 0x9c43cf490f876e)) (q (w 0x4bc25949118f36 0x22ae29f88aa9227 0x24560e181bf0e89 0x141c48bc5ef0b5d) (w 0x1a6436786fd0796 0x7bc188800e9233 0x194c38f86769237 0x6b233bc1f505f6))))) (q (q (q (q (w 0xd941a0491d827a 0xb142a285aa923f 0x102420884b29243 0xadc02e857c9247) (w 0x249e486819a924b 0xec44654929855a 0x6f4084819c9197 0x24b619483129257)) (q (w 0x24be14682910c21 0x16da498c68f0d31 0x89c29a49338b12 0x24de2c9854d126b) (w 0x175249cc4d70c01 0x16242bc493b8bc2 0xf2445a819c927b 0x25062ab85fa927f))) (q (q (w 0x1b5a4a1c7d1001d 0x251e35089458db2 0x1c0435c49498a0a 0x1aee36c86ba9297) (w 0x18a4340494d8ce6 0x25464728504929f 0xf22348c7290d21 0x1f1400749539292)) (q (w 0x1f563ea800e8f8b 0xad23e0c7c1001d 0x18ac3384955844e 0x255e34f82ab0ce3) (w 0x147428f83c10c21 0x3a4acc205040e 0x256e1ed87db8fb6 0x17d24aec72b0cfd)))) (q (q (q (w 0x257434c495f919e 0x1a124b1c34512c3 0x193c1a289658c5a 0x1b1638a86c492cf) (w 0x25ae25189698c96 0x1c44361c72b0d85 0x25be4a7864a92db 0x25c62d7862f0e09)) (q (w 0x25ce3278965068d 0x19d24bac7bd001d 0x1b1435b49778c5e 0x25ee22084a312f3) (w 0x20e4407836510e9 0x25fe113835a92fb 0x204440784bf1039 0x260e36186ce9303))) (q (q (w 0x17fa316c62d0c9d 0x92c104464f89ae 0x20ec1b28880930b 0x1c8432a49879022) (w 0x3a4c4c1f50d16 0x25ac0cb498b82fa 0xbf43108678832f 0x1f4410446218cb2)) (q (w 0x1a9c1eb465990da 0x147428f86108cf3 0x7d4313865c931b 0xf5c19088f08c4f) (w 0x197602c82ba8643 0xe9c0778349001e 0x69a478c2630756 0x26460bc898f8242)))))) (q (q (q (q (q (w 0x262a4c9c5e10bfd 0x6141d547d18fa2 0x147c2f189849317 0x26160f585ff0c02) (w 0x1b3a4cac51f0ba5 0x2644007499791b6 0xf223dec8070f7a 0x6040d64999928e)) (q (w 0x267624484b09337 0xd6a4cfc09d0f89 0xad24d0c1eb03de 0x26c0d649a384e2) (w 0x267c41b49a582fa 0x269e138857c933f 0x15ea4d4c5e10ba5 0x255c1e449ab8a1a))) (q (q (w 0x26be0bd800e935b 0x1b3c395c72b0d69 0x14a24d9c4411363 0x17842fd49b58dd2) (w 0x26e64a5864c936f 0x1a02314c6291369 0xcdc07e46819172 0x26d64b5819c9173)) (q (w 0x1ada4ddc7ad10da 0x168429c49bd8e2a 0x89c15d49bf844e 0x20b41db878e9383) (w 0x1e4c1db88309387 0x271e29f8528938b 0xde24e4c8c90339 0x19741d549899312)))) (q (q (q (w 0x3a32ec61304de 0x268400747b98f72 0x38e07180fc9343 0x25ee41c897b106d) (w 0x3f23e6c7cd001d 0x147c2e849cb865a 0x9bc15b49cd8a32 0xaac486819c939f)) (q (w 0x8c60f5823093a3 0x16ec2dc84130ac5 0x1ebc0b8878e93a7 0x147c2fe49d5905a) (w 0xc2c1aa49d78a36 0x105c2de49d98246 0x18ac37f49db8822 0x1fdc25f880493bb))) (q (q (w 0xa3414d857c93bf 0x278e16383ca93c3 0xe9a4f2c25513a5 0xec412d89e785de) (w 0x27ae1f9845493d3 0x27b619483310751 0xab24f7c699078d 0x1c7c30b46818d02)) (q (w 0x7d4000865313e3 0x27d629e85f293e7 0x17d22edc5db0be9 0x5ec3e249f789a2) (w 0xaa445f83c893f3 0x186430b800093f7 0xff620483fc8c2f 0x17da30cc17b0fa9))))) (q (q (q (q (w 0x11424fec34511d2 0x1dca1fec45507fa 0x8ba4ffc36306ca 0xd943f8422f83d6) (w 0x241a501c7ed1403 0x11bc1ed49078762 0x18be3178694940b 0x20da34ac3690be9)) (q (w 0x14242bc4a0793fe 0x27de1b489f69413 0x6b2505c4d111ba 0x8442954a0d8202) (w 0x7c428c850e941f 0x284605181aa8a1f 0x1602509c62b0d05 0x115250ac05f00c2))) (q (q (w 0x1742c04a17884a 0xd941e54a1980b6 0x28761db88369437 0x17da50fc2d5106d) (w 0x16242bd4a218a7e 0x1ad647d86b49447 0x18ac34f48fb8b5e 0x1bfe1e5862b8dfe)) (q (w 0x15e2512c3650f41 0x12242794a278c1e 0x25841a14a298306 0x12ba516c3c71457) (w 0xeaa517c8d9024a 0xa4c15b4a3189ce 0x91415b4a33851a 0x1bae50986ea946b)))) (q (q (q (w 0xaa2509c54f0b6d 0x6041d74a378cda 0x28ee29e85249473 0x96251ec42509e5) (w 0x210a51fc40f081a 0xb1c3a64a418b7a 0xa7c1648a439002 0x290e4508a42948b)) (q (w 0x6b2523c369108d 0x102c1fd4a49805a 0x293625a84b11497 0x1ba2527c48709e5) (w 0xfc422a47158e2a 0xc425a4a518b3e 0x248c1ed4a53805a 0x20dc051899e94ab))) (q (q (w 0x16ec1288562933f 0xd6440445638b6e 0x12d252bc35d06d2 0x7f41c54a5987e6) (w 0x15fc2cc850e94b7 0x297e26285f494bb 0xba617581fd05d1 0xd12175c2ef075d)) (q (w 0x1802375c5290dd6 0x9542b04a618a7a 0xaea531c5fb0bfe 0x10ac2794a6584e6) (w 0x28de51b85ac94cf 0x19d2534c6710551 0x91c118467592e2 0xd6c535c35512e3))))))) (q (q (q (q (q (q (w 0x1d663ac800e94db 0x1a9a537c94f0685 0x27c61eb800113e2 0x3a538c5d510c9) (w 0x2240d441f783ee 0x29d628485d294e7 0xeba53bc30d06b5 0x15742fd4a79861a)) (q (w 0x29f620583f894f7 0x141a4ccc9990a05 0x1b643814a7f88da 0x2a0e24384b09503) (w 0x112a489c8d91225 0x140a542c59b084a 0x134c2fd4a878982 0x9542ff4a898aba))) (q (q (w 0x18840fa4a8b8bf6 0x2262310c31d0b8a 0x26aa546c605090e 0x25a425049ab8b32) (w 0x42c0cc4a8f8332 0x2a4e18685d69523 0x14e2180c30106a9 0x174254ac4130812)) (q (w 0x25bc0ce4a978a1a 0x257c1e34a998686 0x2a6e0c083a892bf 0x13cc54ec577075d) (w 0x26c42804a9f8302 0x2a8e22f843f1543 0x184c552c54d0b79 0x128c4c18506954f)))) (q (q (q (w 0xcbc19c83a69553 0x2ab647285069557 0x1dc2308aaf8336 0x2ace0b881989563) (w 0x14fc26888dd0bed 0x42c260896a91bb 0x6cc3a94ab59522 0x28d415d41b38e5a)) (q (w 0x18402c8450946b 0x2ae60ec81aa956f 0x160236bca810dad 0x70c3f84a818856) (w 0x141c4d8843c9577 0x25964b286c8957b 0xbbc54c4abf8686 0x2b0e17783429583))) (q (q (w 0x1fc2562c96f0685 0x25a40ce4ac7839e 0x2ab40cc4ac98942 0x2b3622f85a89597) (w 0x46c567c96b0331 0x2b4e563877a95a3 0x141a56ac27514f1 0x9141184ad788ba)) (q (w 0x87c1bf835895b3 0x2b76065873695b7 0x1164356c6ad07ad 0x5ac55d819895bf) (w 0x2b8e284858095c3 0x19fa572c1310eb5 0x2b9e281867f91d6 0x2ba608481bd0686))))) (q (q (q (q (w 0x2bae08781d51551 0x6a2364c6d90d91 0x1a9434346d9835e 0x12b401784b08d0f) (w 0x1144015844a95db 0xfcc013845495df 0x1b5c2804a5994b2 0x1a1c1a34af18b52)) (q (w 0x2bb41fd84ac95e7 0x2bde22f85ac95eb 0x8c257cc4b70a05 0x2bee1a98355005a) (w 0x66257ec7fd07b5 0x1c7c3534aff8236 0x1492353c3d70dba 0x9341ac4b018a7e))) (q (q (w 0x1b4c36284a09607 0x14ec017835a960b 0x14d41238600960f 0x88429a4b098aaa) (w 0x174a586c5551617 0xfe2587c5e30606 0x14cc588c5350062 0x2c561fa853a9627)) (q (w 0x23e629988f90a75 0x15f258bc54d0bf5 0x92c2b04b19883e 0x178c18185d49637) (w 0x128c4c18500963b 0x1aae35583d6963f 0x17c2590c8e10fe1 0x4943ad4b238e26)))) (q (q (q (w 0x2c9625b84d10962 0x10fc593c9b10a09 0x11840e080771653 0x1c04326819a9657) (w 0x1dc22086b98d72 0x2cbe4d98506965b 0x228a598c18509e5 0x6f45544aa19542)) (q (w 0x46c1a14b338216 0x2cde2cd8578966b 0x200259cc5910ac5 0x2b9259dc7ff1602) (w 0x2b963f88a0306ea 0x2cf62fb88cf078d 0x1ba259fc4571579 0x23ac37346e9937a))) (q (q (w 0x107c55d8abc8dcf 0x14f42dc48eb8af2 0x117c55049bd857a 0x107c21287f507c2) (w 0xf844514aa189e6 0xe7414682769683 0x2d161f884ac9687 0x66a5a3c54d0b6d)) (q (w 0xf742204b4980ee 0x2d361b183ca9697 0x2d3e1aa802d06a5 0xc5a4e5c0e51395) (w 0x7ac116431783de 0x8d60f58234845b 0xc522f4c51f0bd1 0x7b413b431583de)))))) (q (q (q (q (q (w 0x8ce0f5823284ef 0x157a189c1ef0625 0x146c2b0455f8a36 0x159628d85648ac3) (w 0x293a496c1ef1259 0x7bc5a14a4f89ea 0x97e0f2825e9687 0x177a2a3c5130a8d)) (q (w 0xf3c21145df8a2e 0x9860f282608847 0x152a2a4c5130a91 0x79c17e454b8a26) (w 0xbee0f382fa85fb 0x121210ac1e30429 0x78c10b448587a2 0x142e0f4850a842f))) (q (q (w 0x2b6a532c09b14c9 0x1fac4d74adb825a 0x19de0f38676935f 0x188252bc37514ad) (w 0x7e447846218a2e 0x2bae2608aea91e3 0x2311c6230001 0x186c00046258c4a)) (q (w 0x187630e80008c37 0x7d2000c61f0001 0x19540fa461f8ca6 0x195632b81f48ca7) (w 0xf5a0fac65b03e9 0x1acc21a43d78d52 0x195e3918606886b 0x181a32dc7250c0d)))) (q (q (q (w 0x1c7430346a98e4e 0x191639486448c0f 0x18da21ac7290869 0x1a9431d46378e02) (w 0x18fe352863e8c77 0x18f2352c71f0db9 0x1c7c32f463d8e3e 0x199e38f86668cbf)) (q (w 0x186a303c71f0c0d 0x1c84329461b8e42 0x1ace38786de8ca7 0x195230ec70f0c39) (w 0x1bec37046558e1e 0x18d637d86348dbb 0xf5a000c6fb0001 0x1b3435f43d78df6))) (q (q (w 0x188e36686228d7f 0x1992355c6cd0d55 0x1a5c33e46658d2e 0x189634b86248cfb) (w 0x3a0f5c1eb001d 0x7c400741fb83f6 0x7860f0800e83e3 0x3a0f6c1ed001d)) (q (w 0x7e400741ef83de 0x1a5e3e4800e83f3 0x3a366c7d9001d 0x1f7c00746df8f32) (w 0x1bee3f3800e8dc3 0x3a380c7e3001d 0x1fac007470f8ef2 0x3e39a800e8e3b))))) (q (q (q (q (w 0x822003c0070411 0x34104400b8016 0x14441e9850a801b 0x142e2ce8a648413) (w 0x2ac2288c1e70c41 0x6f455a46218382 0x1c8611583128e3f 0xd6a391c0250461)) (q (w 0x1c0f747258052 0xedc1e347278016 0x140768a6c8e53 0x1de631585ac8e6b) (w 0x188c33d47998792 0x192c46685f68f93 0x1f7e4bc84428fb3 0x18523f1c6b90885))) (q (q (w 0x44c31247e78b26 0x16b23f5c19d0232 0x233c2fb4a6593ba 0xaf429e88cf8796) (w 0x1ee2558c5bb0b6e 0x2ad6005800d000e 0x10fa5a8c20b0a71 0x1dc23186b98d72)) (q (w 0x29d61778a7496a7 0x2d56187813306a9 0x2d5e2fe852d06a5 0x10f25acc22b0f71) (w 0x1a8c1e34b5b87ba 0x2d7e45a83c696bb 0x12b25b0c5830af1 0x4042594b5b96b6)))) (q (q (q (w 0x2d962c185a896c7 0x1bca5b3c02903d5 0x1bc42a346f38d56 0x23c0d54b698ca6) (w 0xf8403b819696d7 0x28bc09787b8832f 0x2db62cd8614945f 0x16ba5b7c58b0b71)) (q (w 0x14925b8c3cb0c56 0x3cc39a4b7387c2 0x2dd601584b48e6b 0x266255ac7fd1569) (w 0x4ac2584b77839e 0x2b4c2824b7989fa 0x7541e34b7b88be 0x16bc11d85f296fb))) (q (q (w 0x153c29945458a8a 0x103420485b696ff 0x16ec20985b89703 0x2e1609584b29707) (w 0x15e246bc59911ad 0x2e262cc8b878a1a 0x17c42fb83230bbd 0x2e362f285d29717)) (q (w 0x10f402680170c49 0x36c2424b8f8882 0x1b025c8c49f0946 0x128c06d8485171e) (w 0x153c46b40db893e 0x1342114b9395fa 0x24ca5cac441087a 0x26643f849338b22)))))))) (q (q (q (q (q (q (q (w 0x1bd25cbc2bd0762 0x32439b46f58c4e 0x11840d7805700b6 0xfbc28085030f72) (w 0x2bf4369840f0812 0x139424f85810d8a 0xf74286847d091a 0x2e6e2a783da9733)) (q (w 0xf1c5cec9470a05 0x2d765ae86da973f 0x185a257ca2f095d 0x4c45414a2f8086) (w 0xd0c2e684a09743 0x2d664ec8b589747 0x1fbc533c18514cd 0x2d6429c4ba58c0a))) (q (q (w 0x17d42f8835d0a7a 0x2e9e2cc861496b3 0x171429e8b51123d 0x1fb450185f50bee) (w 0x1852501c7f10b32 0x170c4714b518b22 0x1b4c36188cd093e 0x117c2808ba98d9e)) (q (w 0x1ffc1f08b511002 0x277c3fb8805174e 0xcbc55a4bab9006 0x91413586110752) (w 0x15f429c8abb172e 0x138c2a78b831702 0x1ff42c483db09c2 0x200c30287ef13be)))) (q (q (q (w 0x2eac27c879b0c26 0x2e545c786b09577 0x14f42b68532972f 0x160c30785a90756) (w 0x2ad41bf8354975b 0x12841de8b430202 0x2d642ec85c30c22 0x18143f7826b04ea)) (q (w 0x20145d6857d1406 0x280e40186050fde 0xd545acc9cb02c9 0x170c3f685f506ba) (w 0x2c7c24f81010236 0x280c1ee840b081e 0x23341ed84e109c6 0x1b4c34386c313ba))) (q (q (w 0x140436d86cf0daa 0x277c3fb88050ffa 0x13e43cd86131006 0x2aec400845f1756) (w 0x1ac2c284349407 0x190c1b781770c3e 0x42a285f50cf2 0x170c241847f0c2e)) (q (w 0x674250843b0092 0x194436189dd119a 0x1b3c36a86d10da6 0x141c1ef83e30db6) (w 0x42c0de8aa91596 0x1d6a000c45f0c0a 0x2aec40080011406 0x20143db87f30ff6))))) (q (q (q (q (w 0x1e6c40189df0fee 0x15e2000cbab09f2 0xdbe2c4806b89c2 0x143c309845f1002) (w 0x10ee2c488ea886b 0x10ec4008ba91641 0x1ffc28783e1086a 0x184c27c879b0002)) (q (w 0x277c3fb88051756 0x198c10b40019006 0x10ee2e184a0886b 0x151611583ef0a75) (w 0x161629d840d0a69 0x18245c384e10c29 0x190e28685990ba2 0x14f4400845f15e1))) (q (q (w 0x2e1c46b8b930b06 0x166432184e51732 0x1b4600089df0fee 0x23ae08086510331) (w 0x117c1ae89010a01 0x14bc40085d906a6 0xc3454987e70baa 0x18341d449018c2a)) (q (w 0x2c142814a038baa 0x127c24888e29577 0x1cac36188cd01b6 0x117c28086cf0da6) (w 0xedc5bb4b0587c2 0x2e0c15e87f11643 0x24ca5bbc5910b12 0x2d444004a3b9476)))) (q (q (q (w 0x16fc36887ff160a 0x20143fb89df0002 0x128a5c3c7f30f6e 0xc3436187ed0236) (w 0x1fbc2818a030d9e 0xf6c3bd8b77036e 0x2e1c27c84e30f36 0x1fcc3fe8b051002)) (q (w 0x16fc4ef88050f6e 0x1b443ff83e10002 0x2b4c28140018fee 0x11f424f86c50da6) (w 0x1b443ff83e10002 0x12ca000c9df0fee 0xcac18a46d187ee 0xebc501c3ab13bf))) (q (q (w 0x2e1e1f684b2960b 0x12dc5c9cb810959 0x2dde2c88b770b12 0x1c3428a83d51715) (w 0x8ec19186270df2 0x16bc47185f7050e 0x1b5436989dd119a 0x1be629f850115e2)) (q (w 0x6dc578c9510331 0x404095879b02e2 0x12dc26884b10eb6 0x2ddc400845f0df2) (w 0x190c1ed87ff0ef6 0x1ff43028803090e 0x190e27a87b70ff6 0x2dde20884171265)))))) (q (q (q (q (q (w 0x16445c5c4f50c29 0x8525d4c0011733 0xf9430f865f1402 0x2cec29382870476) (w 0x17742d785a90bee 0x1ffc471853f0b82 0x117c3db87fb174e 0x22bc4ee88cd1002)) (q (w 0x140436786d50da6 0xf96400845f050f 0x2dea257c7fd095d 0x107c451894b0daa) (w 0xfb43dc818309e6 0x13443ad84af07ba 0x13d45d283e5096e 0xa1c40143e59002))) (q (q (w 0x2b0a143c80108be 0x183c36d83ad0d0e 0x1fb40e7857d0a0a 0x4c457287f104ea) (w 0x244c25987b90202 0x1ee2257c7fd0b32 0x160c2bf82751226 0x1ffc287853f0b52)) (q (w 0x1b544ee87fd095e 0x15fa257cac70a0a 0x143c13a853f16ca 0xfb41f587b90ffe) (w 0x141436a89dd095e 0x12dc268875b158e 0x122427284e7050e 0x2ea4400845f07ca)))) (q (q (q (w 0x1ff440183db0ef6 0x432187ef09ea 0x2ddc5c94287900a 0xd0a1f2c5910b12) (w 0xbbc18687ed06d2 0x1ff41f283da895f 0x1fb22eec48709ea 0x238c50587ff1202)) (q (w 0x233425785d50bb2 0x1b6c36981c90d0e 0x135408085010eb6 0x117c25684b5096e) (w 0x1edc3fd86f8895f 0x1be640087ff08be 0x6143fdc42b149d 0xfac37c8b250f72))) (q (q (w 0xf6c3bd84af07da 0x16fc24385dd1002 0x13d432187ef050e 0x600088050ffa) (w 0x174a143c8d1078d 0xd52257c5e5060e 0xf8424f45dd81de 0x1be623e849e8c87)) (q (w 0xd4a468c26b0755 0x38407e4901861a 0x1fe2070c16702d2 0x4ec36840018002) (w 0x20042ab893282d3 0x1d6a500c45708be 0x4d409087f70982 0x6a401380890f72))))) (q (q (q (q (w 0xc41164a0b834e 0xc5a561c5350a66 0x2b1e1ad83590652 0x2a82572c1390456) (w 0x1ee237cc3e10df2 0x2e9457684b1026a 0x1bc5a54aa189f2 0xeaa592c1ad0966)) (q (w 0x9d42bf8b3b8c1e 0x1224592813b0f72 0x60427c8aa109ca 0x123a3dcc6050fde) (w 0x13cc3ad81ad0242 0x110420f84c100de 0x1fdc1f08b410df2 0x1be6361872b09f2))) (q (q (w 0x200437c84d30f71 0x1ffc0c086150b22 0x18143f78ba70a1e 0x1ff41ed8a0109f2) (w 0x1cda37cc72b1006 0x14040d781cd1416 0x1dec37c86cf0a0a 0x1fbc0c083db1402)) (q (w 0x1ff43cd84f90c0a 0x1be63fc88030002 0x1ee624181130949 0xf6a505c55707b5) (w 0x154c2994aa189a6 0x14cc2058b12964b 0x2dee26c83da96cb 0x2d6e20f84e516b5)))) (q (q (q (w 0x2e4e2f3837d0bf9 0x1d6c3f684c115d1 0xbbc55a83870702 0x138c2be83a904d6) (w 0x16641ae8ba709c2 0x13d45d34ae98002 0x183457487f7174b 0x18042fd83350c12)) (q (w 0x43fe83db0aa6 0x1d6c57587ec95d3 0x2ea61c383810fe2 0x2eae1d580ef0629) (w 0x2ec63058baf874e 0x1bc03b80c70e6d 0x155c2d488008e6f 0x2ea455a4bb38a7a))) (q (q (w 0x179c304857f04d6 0x10bc5d985fb0c02 0x20c31286b1172a 0x11043dc841f00fa) (w 0x1edc3f983e1087a 0x1b0c3958ae90ffe 0x141436a89dd0d9e 0xf6c500877b036e)) (q (w 0x2b723dcc0010ffa 0x9d4037807700da 0x15fc15e819d04d6 0x12cc2c185af0202) (w 0x106c2098bb31002 0x429e8557081a 0x1fb439b892a95bb 0x934129875b03b6))))))) (q (q (q (q (q (q (w 0x2ad403683870702 0x18242bf826b04ea 0x2b742fd86010bce 0x1ee43fb84f516b6) (w 0x1b54328872b13ba 0x6dc28286db0d9e 0x143c1ed8a010ef6 0x64c3fc87fd15d2)) (q (w 0x200c30287ef0df2 0x9ac2be47378002 0x2e9c5d68ab509c2 0xd1c3f68b930442) (w 0x1ffc2cc85390416 0x12841f08ae10b9a 0x194434386c313ba 0x1b3c36a810b1666))) (q (q (w 0x20043ad87f70db6 0x136420b84d30a02 0xf6c5008b770816 0x18143f78737096e) (w 0x43fe87f90df2 0x189435846f99006 0x1ee6185835a8e6f 0x17fa3f7c457154d)) (q (w 0xe0430047fd86fa 0x180256ec555156b 0x15642dc8ae1849a 0x24ca574c5890b22) (w 0xbc53e4b5b8a7a 0x235c2058afc9753 0x1ff62f187fc975b 0x175a5d9cb091585)))) (q (q (q (w 0x251c2834bb5891a 0x2ee636b8504976f 0x17525ddc30d0751 0x2bf25dec5e3060e) (w 0x2e525dfc00109a6 0x2e3c06d86b107aa 0x1b3c082872b0d86 0x1ffc1f08501163e)) (q (w 0x105c500875b175a 0x2efc3fb8afd09b2 0x1fe42df87b70fe6 0x41637c8001096e) (w 0x8223adc1810755 0x1cdc21146a78d4e 0x13400b83d50902 0x228c22080db093e))) (q (q (w 0x2c7c367872b0d86 0x6a239bc45f0a02 0x25241e347b789f2 0xd741d88ad30fff) (w 0x16a40e78bb89403 0x280430885830ef6 0x17fc3fc845f0fe2 0x4142f085fb0a7a)) (q (w 0x18423bdc0010df2 0x155c57e4a018b1e 0x1be408285e10bf6 0x63bd88010002) (w 0x824082c6a50c3d 0x1dee12885608df3 0x20060008b6d0fe9 0xf02569c29104ed))))) (q (q (q (q (w 0xb842dd4afd8662 0xe0c5d94bad8b16 0x5bc3f54bb38c02 0x1c4c28147eb8336) (w 0xb3c16986268e27 0x171e2e38342977f 0x17425e0c11b0339 0x61456a4bc3890e)) (q (w 0x122c09b84b0978b 0x2f265bb83da978f 0x16f2462c8c50db5 0xeba5e5c5fd049a) (w 0xf742514bcd8622 0x1fd427b8800979f 0x1b5c28340018002 0x141a5e8c5a91003))) (q (q (w 0x3b45a24bd3897e 0x2d161f884fb0966 0x23e25eac42904ed 0x141a47cc533082e) (w 0xe1c3004b239646 0xfa45924bd78aaa 0x13dc30a4b258b3e 0x1b5c2d74bd98b3e)) (q (w 0x2e125edc46d14fe 0x14fc2d74b8591b2 0x2f7e09981a697bb 0x2f8624383e70959) (w 0x17ea5f1c5e70bfd 0x42454c4be5914a 0x2fa62f2861097cf 0x7aa5f5c1290355)))) (q (q (q (w 0x6b25f6c02d01da 0x23142834bef8276 0x9bc1d54bf186ea 0x10cc24a832097e7) (w 0x6440c7823b050a 0x109424684f2850b 0x12d422284f28643 0xdd440e44338912)) (q (w 0x2fd636d8504888b 0x16025fbc271075d 0x9d41d74bf98a1a 0x2ff6212845097f7) (w 0x2ffe2688375173d 0x1892600c8bf0551 0x187a601c17302ea 0xf1a602c2bf0586))) (q (q (w 0x7d2603c3b306d6 0x13ca604c2bf0586 0xcac1d74c0b8302 0x25d2607c3ab181b) (w 0x304640a800d0016 0x3042609c3730c4d 0x24415c4c11800e 0x6560ca8aa8982b)) (q (w 0x160260bc2710755 0xb6415b4c198a1e 0x5ec09081ac9837 0x307e04f8454983b) (w 0x14d24dac10b1369 0x26c421f4c21843a 0x304640a8c109847 0x233a612c3110751)))))) (q (q (q (q (q (w 0x14a2467c2c90a7e 0x2ed2476c5f711da 0xad2613c9751236 0x3bc1d34c29843a) (w 0xa4c2dd4c2b8756 0x30be3678502985b 0x30c60748ab712e9 0x1c2e18e870b0bbd)) (q (w 0x116c21e842f0b51 0x22bc37e86ed0d76 0xfcc04984529867 0x30d610582aa88a7) (w 0x12ca61bc46f0895 0x27f25f6c4ad17da 0x14cc29d853d0416 0x7f416c89d29873))) (q (q (w 0x19d633a82aa9877 0x7ba4b1c9630795 0x12245264c3d81d6 0x310624385d6987f) (w 0x121c2e8832f0bad 0x311613e89f29887 0x121c62183130bad 0x311e1378b049887)) (q (w 0xaea624c22706b1 0x77a625c1ed03d6 0xd8c4b14c4d82ba 0x14ec125822c92c7) (w 0x72c1e4422d8a66 0x5fc30c4c4f876e 0x160456985788c33 0x314609a81a695a7)))) (q (q (q (w 0xbbc17b83af1045 0x31561f8853a98a7 0x1154228840907b5 0xfae1f583da98af) (w 0x160262cc3f10459 0xc5c1aa4c5b884a 0x2b1c11881ff048e 0x84c10789f298bb)) (q (w 0xd1c12d82ea841f 0x2574175c2a70427 0x275c4484c5f91b6 0x199e333861e98c3) (w 0x2d32631c2f70681 0x22fc1534b4d8592 0x105c20684b2917f 0x1a644ae834098cb))) (q (q (w 0x31a627884b498cf 0x12d4258802b1495 0xa4015853a9497 0x31b61f584b498d7) (w 0x27ea637c53d0b55 0xec44fd4c718592 0x31d625b84b298e7 0x31de09c81331285)) (q (w 0x512598c48f1661 0x6b20a2c0030012 0x4e461e4c7998ee 0x21ea63dc35906a6) (w 0x153429a4c7d8422 0x320610582a698ff 0x27ca641c06f0359 0x16da032c06500ce))))) (q (q (q (q (w 0xe742bf40678aae 0x28c2642c61109ca 0x137c30a4a318c1e 0x24b46428a310ad2) (w 0x3cc1ed84170bfa 0x15a62f085d30ba2 0x81c28e8c850625 0x174c2e880f30ad2)) (q (w 0xefc30843138bc2 0xca428d87270b1a 0x17fc54585fb125a 0x174c2e880f30626) (w 0x118c59643138bc2 0x1e404387308ad3 0x1e9403a87409463 0xf842204b2d9462))) (q (q (w 0x321e23185ae990b 0x20425e8c45f17a1 0x308c2834c7d98fa 0x26d2644c45f1847) (w 0x46c2504c8b87c2 0x1e840e0873c991b 0x5c43c24c8f9076 0x1e42648c8230f4a)) (q (w 0x324e41787b102e2 0x1ea464ac1710f11 0x32446498bd1104e 0x326608489c8992f) (w 0x326e2c8858b0af5 0x10fa64ec11b1531 0x328642c8c9f88be 0x117c651c2c9106d)))) (q (q (q (w 0x1ada2d4c5a90b56 0xf845a086298c52 0x20dc04387a0994b 0x127c2e48524994f) (w 0x17261f086c3115e 0x1bea654c6230cd5 0x32ae446800b000e 0x20ac00580070f81)) (q (w 0x49c05081aa995b 0x263e0bd898e995f 0x1c0f681eb0569 0x1645b34cb18016) (w 0x32b25b3c2b7056a 0x13fc5084cad801a 0x32ce0be83aa9423 0x32c265acc2b16cd))) (q (q (w 0x32d41d54cb1801a 0x1b7a65bc263196b 0x343d680070016 0x17a43084cb98f5a) (w 0x2c00687c49977 0xd6a65ec83f000e 0x1f1265fc225025a 0x165c15a4cc18142)) (q (w 0x4840bc81ac9987 0x330604d8cc0998b 0x6aa663c4610a09 0x332627e8b7902ba) (w 0x1f12389c7130be9 0xea2665c17902fa 0x13ca666c3af051a 0x16141fc4ccf81e6))))))))) (q (q (q (q (q (q (q (q (w 0x334e286853a99a3 0x335642083e11071 0xe9a66bc50d0a69 0x91c15a4cd98662) (w 0x163465d4cdb849a 0x2daa66fc3bf19bb 0x22bc2934ce183b2 0x33961df8bae99c7)) (q (w 0x30ea673c2670575 0x15ea61dc58f0b2e 0x16741338ce98b1a 0x98c51983aa99d7) (w 0x33be2cc853899db 0x218a66cc32919b1 0x1f52678c46108da 0x33ce413817d02f2))) (q (q (w 0x10fa664c1291991 0x16242dc4cf58e56 0x284123823299ef 0x293267cc2b7056a) (w 0x5e46284cfb8916 0x26c0074c5189fa 0x6b267ec0a1012a 0x340609d8cff8142)) (q (w 0xd6a681c13d1341 0x11842834d05844a 0x22404789a09a0f 0xac0d64d09827a) (w 0x343618a83a89a17 0x342e27e813b1a15 0xeaa686c9ed1a19 0x343e0be81a900b6)))) (q (q (q (w 0x2032688c5e10c21 0xf8440b4d1387c2 0x345e02e8a4e9a2b 0x240a68cc3bd074d) (w 0x9c42c049038b3a 0xf6428d8b129a37 0x347e1388cda9a3b 0x348661280f10ba9)) (q (w 0x348e2588aed0281 0x349663582290571 0xaca60ac21b1829 0x349e16d821b0122) (w 0xae2694cc670789 0x184c695c027005a 0x34b61ac8353187a 0x17f42ff84171635))) (q (q (w 0x2aac02f83a89a5f 0x1412698c32f0672 0x14fc2d54d3388be 0x32e269bc2c91a6b) (w 0x10f269cc2e105c6 0xd24bcc49f12f2 0x141c2208407002a 0x284a00ac461017e)) (q (w 0x164c2dc40bf8b26 0x16445c144078a9a 0x1cac58c843e9427 0x1e6c59685050d9e) (w 0x284c16c828b0b62 0x115c2c78775039a 0x1cc423787a50f52 0x18143d9446f88ea))))) (q (q (q (q (w 0x1eb423783da8b63 0x179c1de861088df 0x24ca69dc5891633 0x1eb45748d3d914a) (w 0x34ee69d8cb90ab2 0x34ec3cf85e10b61 0x179c2fd4d3b9516 0x35063d683da9a7f)) (q (w 0x16243084d438aae 0x32e46a18d3e9a8b 0x1eb469e4d3b9a76 0xf6a69dcd431a76) (w 0x102c46b4d3d88ea 0x155429a4d3f882e 0x1eb41f483da9a87 0x31b627a8c6c87d3))) (q (q (w 0x8742c28d4787f2 0x16643d68cb904ee 0x352603183e90a1a 0x99c561840d1a8d) (w 0xc3c0758d4903fa 0x1eb400280f30612 0x351e1f4850d0b32 0x351c36f83ef07b5)) (q (w 0x35026a3c0630f5a 0x18c6a3891b07de 0xfbc24686de9a8f 0x18c6a385d707b6) (w 0x1b7a6a3c50d0f5a 0xaaa6a4c48d0856 0x18242e84d4b929a 0x15ec1f78d491a9b)))) (q (q (q (w 0xf6c28685991a8e 0xaf40654d478f5a 0x353e15682a7165a 0x110423185bd0f61) (w 0x28c606587311462 0x2b0c6a8c3031719 0x1aec51882451972 0x15c3cd8d4f0ce6)) (q (w 0x1e941ee8a1904e6 0x160412d8b890522 0x103c20684091a8e 0x35042c2820b07d2) (w 0x35321f4c50d0b32 0xfbc1f486df091a 0x14346a38b891a82 0x163449789aa87d3))) (q (q (w 0x174c1818b0d1972 0x14342cc85e10626 0x8b46a88cb8881f 0x92c001827304da) (w 0x235c28685990a76 0x8a413b4a3187d2 0x174c07983070dbe 0x32e4561c5e50ba2)) (q (w 0x166429d824b0522 0x28c41f488d70a1a 0x233451285f2961b 0x14ec1018ac29a83) (w 0x166451883e90a1a 0x1c8639086de9587 0x1c84002830f0459 0x99c5da87218a76)))))) (q (q (q (q (q (w 0x2b0c65c826b1462 0x14342cc853b0496 0x16ea6a3c3e911ae 0x3504337446f88de) (w 0x1e7439882cb054e 0x1b7c635822b0196 0x15946a384130836 0x17843da846f0f62)) (q (w 0x1e6c39085d30bb2 0xa2c147826704d6 0x28c45868ac31972 0x92c105853d04b6) (w 0x235c28685990a76 0x1c342ef472187d2 0x17cc16086270996 0x1c442d589210bee))) (q (q (w 0xd04341895d13ba 0xb40b2875506d2 0x1eac3cb829f045a 0x132e3ce853b0416) (w 0x132c3cd82291a91 0xbbc1818329065a 0xc642f285d10ba6 0x159447c8cb90836)) (q (w 0x16242c687b50f62 0x14f42df87ad081e 0xfa446b853b0496 0x1c842bd85830b02) (w 0x113a1f4c5990a1a 0x1ed2207c44d0c26 0x113625b84bf0c02 0x113e43c84bf18c1)))) (q (q (q (w 0x132e25f84c50ed1 0x132c3b984c11101 0x21a426887668997 0x1c8626887548d07) (w 0x1a0e265868310e9 0x1e6e3b284c110b1 0x2486256840d15e9 0x28c63b884c110fd)) (q (w 0xc5a561c05b0569 0x2c361ac835301d6 0x211a6a0c59d0c29 0x9cc4924d47897e) (w 0x2b0e56182b8924b 0xae26a4c3e90f65 0x2aa26a6c2510496 0x18043414d4f87c2))) (q (q (w 0x9bc61e4d53896e 0x18526aac3a90756 0x75c3d44d578b42 0x2aaa48ac9150e62) (w 0x117c4064d5984e2 0x21c4064d5b9032 0x357e22f85069abb 0x35861db81cf12a5)) (q (w 0x358e090812712e9 0x227a58dc51b1635 0x16744d3489f89ea 0x2d1e2c98b46934f) (w 0x247263bc13d18ed 0x13ec528491d89fa 0x245648a8c8e94a3 0x3072647c1291ac5))))) (q (q (q (q (w 0x13ec2294c1d89f2 0x1c9e006872688a7 0x2db2385c5c50e15 0x16846144d6389ee) (w 0x33860938ce09853 0x30ea4c7c4f9131d 0x164467b4c3b840a 0x31562cf8c5499ef)) (q (w 0x2a7a682c13f1a09 0x13ec52c4a9f89f2 0x2f8627d8be094b3 0x337a63cc91d18f1) (w 0x16744924cdf8406 0x2b960028ae4924b 0x2e12599c4c11665 0x167c62c4b8589fa))) (q (q (w 0x31664eb8d2e8b3f 0x315a219c4f70865 0x78c1074c5789ee 0x2bc00180b0841f) (w 0x2c627b8a84815f 0x311a542c3111a41 0x7545ff4c478012 0x118403c844097ff)) (q (w 0x20ac6564d2187c2 0x2dd60138b74995b 0x28324e0c5a11381 0x14345884a0d80de) (w 0x109462b4b1191ae 0x7e00f82149a5f 0x85639784610f09 0x8c26b2c3e10a51)))) (q (q (q (w 0x16e218bc317000a 0xd526b3c51b0a3a 0x8644e94d698656 0x31626b5c597044e) (w 0x9940fc4d6d844e 0x996181830f197a 0x15926b7c1c90f01 0x2f7a2b2c5350b0a)) (q (w 0x18522eec1330bba 0x4a40d34d7189f2 0x15e403182769ae7 0x9da6bbc57b1aeb) (w 0x26ac5c480630516 0x3ee07d88f284ef 0x216a2a4c6f50a91 0xd4a37ac74508c6))) (q (q (w 0x23ce18185e31ada 0x35b644a853f1139 0x1c726bcc00d1895 0x2244003800b001a) (w 0x3346668853a9af7 0x35f6001842907f9 0x502237c58f08dd 0x4c41aa4d7f81d2)) (q (w 0x360e2b685b89b03 0xe9a2f4c5e91401 0x340f84d858522 0x361e28c80070016) (w 0x7aa6c4c2ff0e4d 0x14f43014d8b801a 0x60c66783a89b1b 0x9c42ce8cb4999f))))))) (q (q (q (q (q (q (w 0x364627b84f29b1f 0x63c07b80f900c9 0x121c57640658322 0x5bc0b6862481ef) (w 0x41e083862481f3 0xada6c9c6c90949 0xaea6cac59705be 0x29742be4d978122)) (q (w 0x366618683a694bb 0xd526cdc02f06b1 0x36761868901005a 0xb410f8d8906a9) (w 0x12d420583da9b3f 0xf842524da18962 0xa401383589b47 0x104c20886009b4b))) (q (q (w 0x36a611282ba9b4f 0x15926d5c59d0b01 0x4dc1aa4dad84a2 0x36c611383529b5f) (w 0xd541ac82211b11 0x36d61108cd09b67 0xd626dbc4570881 0x60c5b34db9827e)) (q (w 0x36f61f087a49b77 0x185206dc3e101b5 0x2be43004dbf89f6 0x131408789fc9b83) (w 0xbdc1a149fd86d2 0x336466d8d869b87 0xdf41c08d869b8b 0x37261de83a89b8f)))) (q (q (q (w 0x372e02f8063149d 0x373609981390eb1 0x1d626e7c9570789 0x1c3b5800b001a) (w 0x184c6924dd18ed6 0x11844a88b489ba7 0xdfc10c83589bab 0x3400381ec9baf)) (q (w 0xd5419882471bb3 0x1c3e64ddb86b6 0x377642f800d0016 0x20326efc4790b79) (w 0xaaa6f0c8610422 0x17842fe48bb9176 0x152e379854a9bc7 0x1d9a379c5911445))) (q (q (w 0x1baa6f2c11b0212 0x1c3ea46eb8422 0x20926f3c00b001a 0x37a63af879f0216) (w 0x37943ae810b101d 0x6e40de87449bd7 0x37b6005800e8373 0xaa26f3c8791bcd)) (q (w 0x1c3704997932e 0x37be442800b001a 0x2742655c00d1955 0x253421f4df18422) (w 0x84444b494d8552 0x121c6d04df3903a 0x105c44f4df589ea 0x104444f4df7881a))))) (q (q (q (q (w 0x21c4734df98812 0x21c2214dfb9a66 0xd126ffc3e11bfb 0x12c6224e018236) (w 0x34da701c2ab054e 0x149a37fc2c90dfe 0x29d269bc5f30b82 0x17cc48f85270bb2)) (q (w 0x29d6466894f0e2a 0x3662674c26b19d1 0x96c1534e0584d6 0x382616483c89c0f) (w 0x382e1b181bb078d 0xd1a706cd9f06b1 0x4bc0f64e0f85ea 0x179443f4e11824a))) (q (q (w 0x230c0f54e138c0a 0xd5401683391a62 0x34c6197833506a6 0x274270ac08710b5) (w 0x181443f4e17810e 0x386e3438e009c33 0xce470ec4e30751 0x384e7098827065e)) (q (w 0x387e16380751391 0x13d43d4811b10d1 0x19f43864e2189f2 0x147c28d85fa8cfb) (w 0x291445088429c47 0x389e12682e69c4b 0x38a61c283871bb9 0x296a715c30d0ba9)))) (q (q (q (w 0x13dc5fe4a5b8406 0x1a0c5f84bfd8b36 0x2fc63b3886910ea 0x1e9a716c21b0571) (w 0x109442c4e2f80ea 0x2df61ba8b7c9c63 0x1be630283b50df1 0x1412719c12d1c19)) (q (w 0x13343568e3588ca 0x38d43554e37898e 0x13342e082090dc6 0x25142fb85f3098e) (w 0xf1c34e86a1119a 0x17061b683b30a7e 0x177c371cbbf0e19 0x17dc2f984c7064e))) (q (q (w 0x12c1304e35878e 0xb5c16d86589c73 0xa9c71c82aa9c77 0x2b5e2668ad69c73) (w 0x38f6115812d06b1 0x2c5271fc5bf1619 0x89c6d64b158452 0xecc6094dad926a)) (q (w 0xb241e4890b076a 0x14d46a685649827 0x1d0c04c8bfc9c83 0x115c22f846d10b2) (w 0x38c66998e309c87 0x2162722c2110a4d 0x391e22b845f0162 0x2ff4049808d03e1)))))) (q (q (q (q (q (w 0x117c23688590e86 0x25142824e4988ae 0x393613a898a9c97 0x149a727c0950351) (w 0x7e29f8b01003e 0x38da728c273056d 0x251400f85f70cca 0x1a7435088af119a)) (q (w 0x7a332c53f0d32 0x1c4430f88af0cbe 0x19941e38e350766 0x14fc16982c9059e) (w 0x251471b85068ccb 0x187c32f801f0dda 0xb3c332836d177e 0x21ca32fc2d30592))) (q (q (w 0x38d628686658c0a 0x33424e7c08b139d 0x10945774e5398d6 0x3956343834095df) (w 0x185a72bc48d0ba9 0x13dc42c4e5982ea 0x39762a685fc9cb7 0x1674286821d1a85)) (q (w 0xb6432c4d438cb2 0x70c4344e5f85ba 0x398e16a8c869cc3 0xae2732c20b068d) (w 0x2543a14e6780de 0xd8c5158e0a9cd3 0x28ae40787671bd6 0x2a9a705c1170c2d)))) (q (q (q (w 0x154467b4aa79a7a 0x39b65bd85fe9cd7 0x17644fa4e6f8bc2 0x39ce26386ac9ce3) (w 0x238273ac2df03b9 0x27c273bc4b71c86 0x45c0228469092a 0x252423289990222)) (q (w 0x212c4348ab30336 0x1a6445987cf10d6 0x19140b8818f0322 0x21c41db83c90d36) (w 0x20e44078e75008b 0xaf441287a70f0e 0x64405b8d60831f 0xedc1e4869b0c8a))) (q (q (w 0xf2434c88b30336 0x20940b883b710d2 0x1e9c16f8743057a 0x40473b8162816f) (w 0x1a6445988691566 0xedc1e486a1128a 0xcc419b80b710e2 0x63c15e82930782)) (q (w 0x209441c87a70f0e 0x19642f28d44816f 0x2dc02282d905ba 0x1e1c41c880f057a) (w 0xf6a022c8250f4e 0x390c28240b79706 0x25f41e386a1128a 0x162405b41638bc2))))) (q (q (q (q (w 0xf064368597031f 0x175224ac58d0cb1 0x58c30a8e7589be 0x20e43c383b710d2) (w 0x20941e088710b3a 0x22cc0cd4045808a 0x22cc1cb819882c7 0xf1c34c8a2b0783)) (q (w 0x1d9c1b187a71bd6 0xe3c5374a2b901e 0xe4c537c1990c96 0x203c1b18a2b1cef) (w 0x1143b387a71bd6 0xd0a022c8251072 0x179c32c4a2b8782 0x39ee2c484069cf3))) (q (q (w 0x180273ec6651049 0x39fe1c3855916f6 0x21ca740c58f0cb1 0x209417782f7008a) (w 0x45c6544045901e 0x11c559825f0222 0x19141cd819104fe 0x1a6434d88b30d1e)) (q (w 0x21b4737404782e2 0xf1c1ae897d0cca 0x212c3c380471072 0x1e9c14f880f0f9e) (w 0x6461db8786808f 0x28b2023c839008e 0x37ac1b18787076e 0x209402280470ece)))) (q (q (q (w 0x39843d38839101e 0x35c2022c8390f4e 0x11602280478b3a 0x17ea12fc5970c29) (w 0x155c4ed8b830c12 0x32a612a8cf684ff 0x117c46e4e619d02 0x21cc2c68d109d03)) (q (w 0x8242954e838c0a 0x1a9431e811f003a 0x318c17882f5180a 0x761088341068a) (w 0x27d2631c5530c01 0xcfc0ce49f5919a 0x82411f85269d0b 0x189430b86e50c3e))) (q (q (w 0xa9c156807b0102 0x5cc72c4e878422 0x382e0888e0a9cb3 0xe5474382bf054d) (w 0x22bc48f82f105ea 0x181434c88db12ba 0x3a1e10881c3078e 0x22bc1538bff0039)) (q (w 0x84434c88db12ba 0x1f3c434884b1d0e 0x73c3c3401d90d6 0x247a744c3c71d0f) (w 0x1a6400e895d072a 0x21a443a897d1d12 0x7640782111072 0x358c42c80871251)))))))) (q (q (q (q (q (q (q (w 0x1143fb87a70386 0x33da494c83910d2 0xb2443883db0aae 0x378a745c86d057a) (w 0x149c744853d06ba 0x19bc46d87150d32 0x21a41ca8e8b054e 0xc4c284880f0422)) (q (w 0x20e400e860510e6 0x3a3641280450fee 0xd8c4c98b7b0ecd 0x3a347458d2906ba) (w 0x84400e860510e6 0x1fdc407882510da 0x47a00ec839008a 0x27dc60280170c7a))) (q (q (w 0x233415382ad068a 0x1a6434e88db12ba 0x24a42ec81931d12 0xbd41cb83950ba6) (w 0x1f3c43582ef05e2 0x21a402287f7101e 0x1814439886f0a1a 0x20e400e887512fa)) (q (w 0x2574407891f104a 0x25f443a8e890d32 0xf6a00bc8691072 0x143400b820b0b0a) (w 0x21b430288730b32 0x5e00e886f104a 0x21cc022c50d0625 0x7443780170c0a)))) (q (q (q (w 0x20e44128191104a 0x164c54a80be802f 0x16242c880b6803b 0xbd615e82aa823f) (w 0x161620f84251941 0x1ee040807b0c45 0x18f62c485910b75 0x21ba494cdeb0f4d)) (q (w 0x159c30a4a95974e 0x328648682a88acf 0x315a694c50d19a1 0xe0432c4c579432) (w 0x1bc2c24e8986fa 0x15f22c2c2b70afa 0xa5c2be4e8b84ce 0x282c2de4e8d8516))) (q (q (w 0x30d41ac4e8f9a7a 0x24fc34c810111b6 0xc0c57d4c358792 0x2b0c6958c3c9d23) (w 0x3a4e1138c4906a6 0x24966b589251a59 0x1842663ccc710b1 0x3a5e2f28e958662)) (q (w 0x330a654c2dd1951 0x35ae16c82671ad6 0x196474ac3351d29 0x3a6643685891ad6) (w 0x3a6e19a83291ce9 0x32a600b8ca91d31 0x199418185e51ce9 0x24946b582dd0cb2))))) (q (q (q (q (w 0x20944368b510b12 0x2b0c6964925802e 0x21c465489249ad7 0x1e1c1db87fe924b) (w 0x397c73085bb08ae 0x5c412835d06fa 0x12dc59087868fff 0xaf472f85e70bfe)) (q (w 0x21b42c480b7104a 0x21a449288710ffe 0x11b44a447ff9072 0x3a6c32c82d70e86) (w 0xd7415e83cb049a 0x2094332861510d2 0x209474d8664924b 0x163413385849953))) (q (q (w 0x23743b3837f0cb2 0xd7400b872b1c86 0xecc3138e368b0b 0xf1c2fb82d3059e) (w 0x1a6436787110796 0x21bc29f8ca90b0a 0x20943e7886b1096 0x249430a835d10d2)) (q (w 0x38d449a458590ea 0x99c654865904aa 0x20942c28227056a 0x161600b8615124a) (w 0x20e2492c1231285 0x16163fb87ff0b0a 0x194c37c8661003d 0xf241b9836d076a)))) (q (q (q (w 0x22bc38286a30796 0x21ac72189190b5e 0x5c19e88250f9e 0x2efa00fc53f0fee) (w 0x197c10486e50b82 0x21bc00f86051c86 0x20943e7886b1096 0x21d400b87f7067a)) (q (w 0x3a4c71a8dac803f 0x1fdc4348825003e 0x20e42c285a5002e 0x15f200fc7f70ffe) (w 0x1634133858589c2 0x197e22f89488b83 0x5c30a85c11d11 0x378c20b877a8cc3))) (q (q (w 0x209433286f99326 0x99c73c477b8b4a 0xae415b821918b2 0x179c24a857a926b) (w 0x34b410c8c590562 0x125649a86151432 0x143c2f08c591ad5 0x18542d2877b092a)) (q (w 0x350a24ac661002e 0x1dee30a88f30b82 0x2e4c479c55307b5 0x1254113877b161a) (w 0x5c2d2886d0cc2 0x158420b85fe892b 0x2982330cb930bce 0x125400f477b896e)))))) (q (q (q (q (q (w 0x331a00fc7f70ffe 0xb847468743084a 0x25144398e970cb2 0x9341e586a10c0a) (w 0x12562c4835d057a 0x21b424a89e519ed 0xa4c2f444958b12 0x3a5412682770cb2)) (q (w 0x162424a80b70b12 0x125614f882510da 0x196442c842513c1 0xdec1bf845f0c22) (w 0x1a0c2d785830bb2 0x233c29f86ff0be6 0xb2443a801710de 0x1a7c4ee869d119a))) (q (q (w 0x21a424a88711216 0x1a0c28146ff86ba 0x95458547ff86f6 0x82c70389aa926b) (w 0x24d432c85650b1a 0x1ffc33280170a1a 0x1a8446d89450dfe 0x21c4164890b0d32)) (q (w 0x5c412835d092a 0x3a4400b449590d2 0x35d451146ff83fe 0xa7c10186ff0a1e) (w 0x7c2c48839092a 0x115c6b087868dff 0x209432c82511266 0x1ffe15e883910d2)))) (q (q (q (w 0x1e1c42c84611ac1 0x3a341708743084a 0x21a441282bd0ffe 0x162443680b71072) (w 0x14346a846ff8dfe 0x2fe23a80be8fff 0x16244368277016d 0xa7c41286ff0cca)) (q (w 0x2ee42d746ff803e 0x2e342468e4913cb 0x5c18185e50baa 0x30c5fe4a618592) (w 0x12dc341885901c2 0x3584590845708be 0xf22585c8690f0e 0x93c5854ca98322))) (q (q (w 0x21cc530849505ce 0x14fc41282c90c0a 0x21a4438887510de 0x7c14f82e91072) (w 0x117c5f8424f8dfe 0x10941ed8859007e 0xba41278e8d1616 0x298424a829f10da)) (q (w 0x2094164860510e6 0x21c443a886f0a7e 0x20e4434801f0dfe 0x22bc1058528849f) (w 0x391c34c83dd147e 0x1e1c1db8d610792 0x298432c886d07b6 0x2094164860510e6))))) (q (q (q (q (w 0x20e4434801f0a7e 0x10945048b00947f 0x1a6442c83dd115e 0x35841e4845f1c8e) (w 0x28fc2c68787076e 0x21a4412886f049e 0x21c4164849510ea 0x93e00f88390dfe)) (q (w 0x21644d58bd51711 0x25242d5845f0b06 0x32a414f869f13ba 0x196411085350a7a) (w 0x1ffc28682c9104a 0x11a47394495802e 0x24642818c1308ca 0x19cc46d89450d32))) (q (q (w 0x26ac105825b054e 0x12540fe858d0aca 0x1f3c435884b0a1a 0x21c41648875104a) (w 0x209437f824f0cca 0x93e00f883910d2 0x17cc2fb84930bbd 0x153c23a85bc88d3)) (q (w 0x115c149863c88eb 0x25144c985051d12 0xf244cc86a1096e 0x162400b8d110762) (w 0x2da24ac8250cca 0x21b42c48495057a 0x12dc4cc449590d2 0x38c44f0454f9326)))) (q (q (q (w 0x1814439854f1d12 0x1a844a28871002e 0x21a441283b10792 0x93c24a88710592) (w 0x21ca37fc01f1072 0x3a240c886050a9e 0x3a0c00b8869104a 0x125443882c9104a)) (q (w 0x7c41c824f0dfe 0x70c6b887a6803f 0x1364300424f90d2 0x7a24ac3830aa6) (w 0x34ca00fc839049e 0x153e381824f928a 0x64437fc65f0791 0x1fdc43888590592))) (q (q (w 0x20942ce85910b36 0x3a1c00f883910d2 0x2ed200fc83910d2 0x8645864191861e) (w 0x28fe02e8e8c9413 0x298616380790551 0x2662585c365078d 0xd943be4bb5858e)) (q (w 0x2fc627c81dc97ab 0x1f623e4c7c905f9 0x13dc43347d98a7a 0x286e1638a1a9827) (w 0x241e1e489070551 0x2f0428384610f49 0x1a6435088b3128a 0x331e47385069953))))))) (q (q (q (q (q (q (w 0xd6412d820b0549 0xec40b581010756 0x19441e4819b033a 0x35aa152c6a312ee) (w 0x25bc7004d2d844a 0x2c0f5835a92df 0x350e6c4800d000e 0x141425f846110cd)) (q (w 0x22c4ba4d518a06 0x36b64a285029aeb 0x188a703c4f71019 0x66c08c811302de) (w 0x19040bb4e31833a 0x21c60941778c3a 0x6141d746419782 0x67448682ac9827))) (q (q (w 0x40471ac25b121b 0xd4c1aa83af0416 0x390e23e8e2a9c6f 0x391e14d82910755) (w 0xf7c56b845d1365 0x392645a819a9367 0x398660885591031 0x381e39c84611c0d)) (q (w 0x3a0e1e683d10949 0xa84743c2b90001 0xa8615e806f0416 0x3760f380dd0f91) (w 0x30ba3e4c4f71659 0x2bfa748c8b3096e 0x24fa562c11b158a 0xf845074e9780ea)))) (q (q (q (w 0x3a6e01e81649d33 0x2bca74ec2c90001 0x140c4cc86db0542 0xbbc19785ff096e) (w 0x19341e18a6895e7 0x365e1388d969d3f 0x1dd2750c5cf0625 0x15743004ea389f2)) (q (w 0x240a753c3db1d4b 0x13e43ce4ea98416 0x2a6474f8bc09d57 0x305274fc11b010e) (w 0x3a445e04ead85b6 0x46c1978af30bfe 0x12f422e8aa895e7 0x13c15643df87be))) (q (q (w 0x29415d4eaf8416 0x39964a78e649d63 0x192a74bc2c71d2d 0x12fc2814e659cca) (w 0x1e5410a8bd29d67 0x1d0422f874c9d6b 0x12742204cf199e2 0x107c12d8ae29d6f)) (q (w 0xf846ff82ad0a56 0x155429c4ae38422 0xa861508bc09d73 0x354233fc67f0685) (w 0x43c5164d5189ee 0x105c26d4ebb86c6 0x16f275ec5ff0bfa 0xada75fc55905c6))))) (q (q (q (q (w 0x35743ce4ec185ae 0x3b0e0438c9c9abb 0x11164ff84450eb9 0x291e4ff8a470ec1) (w 0x12646f5810f0ea9 0x326e1358c9a9d8b 0x42c763c0870339 0xb6c10c82b89d93)) (q (w 0x86458182b89d97 0x37660058dd89d9b 0x3b3e2f383850bfd 0xc544e580eb02c9) (w 0x3b3c01e83871326 0x388c76787271da3 0xf41c381649da7 0x3b5e5458d869dab))) (q (q (w 0x3b661df83bd1bcd 0x1c9a76dcce30d9d 0x278a76ec2e105c6 0xb1c35182a506ba) (w 0x3b862c4889a9dbf 0x1a8c32882a10795 0xdec6a142a18c26 0xefc6c24ee386fe)) (q (w 0xef469886109b0b 0x3b8e77183549dcb 0x1c4a773c9cd1119 0x3bae3088ee98bb2) (w 0xeaa776c51d1cdd 0xefc1488eef89c6 0x80c1488baa9de3 0x3bce5bd8ed29757)))) (q (q (q (w 0x3bde28e8ef58b1a 0x137c76989cd16f5 0x234277ccd11077e 0x275c5bd48d1877e) (w 0x2344769815d1df7 0x2c6477c83150306 0x17f277bc1dd1dee 0x16a422f853d1c52)) (q (w 0xf2434f89dd0b5a 0xd7473645a98592 0x2f044598699078e 0x16a44318819010e) (w 0x162470e83b10c16 0x6bc28e85831b0a 0x16a677b84f70002 0x16e273ac5e11ce9))) (q (q (w 0x3bf6309855905c6 0x2f3a655c88d1955 0x2f5c2aa8539096e 0xa9c105821110c2) (w 0x2bfc0b583af04b6 0x184c4068ddd0236 0x110424e8506979f 0x2f3c043845f033a)) (q (w 0x236c39586c3128a 0xf2434c86a11166 0x3bf44314bcf8592 0x37642bd4eff9bba) (w 0xd1a780c6131b0e 0x964646820b0b9a 0xf45eb8555096e 0xf1c449835d1e02)))))) (q (q (q (q (q (w 0x19c44a5869915c6 0xaf44a786c50e2a 0x24fc325864d1166 0x206444c811b1782) (w 0x3c0e04386131112 0x3c0c77e8d8700d5 0xefc73a8bcf1dfe 0x16a458c8e1d0762)) (q (w 0x40ee81af1dee 0x3bd22d4c4f70c26 0x2f5c65e4ef7907e 0x2b8c5bd83bd1082) (w 0x184c77b8d851c3a 0x192c38a8837107e 0x2f04326894b0ce2 0x3bde65381af1012))) (q (q (w 0x32f477fca7d1d71 0x84442088d11da6 0xd1c00281830416 0x184c1778ef9062a) (w 0x2f5a781cb191012 0x117c4208507096e 0x32f477e884315c6 0x2c647818e1d077e)) (q (w 0x19c44a586cf1dee 0x1934459894f0e2a 0x202408d8bc10c96 0x6bc2d48837194e) (w 0x184c000849903ba 0x21e477a45a989ee 0x3b4c77f8de69deb 0xc54002818311a2)))) (q (q (q (w 0x21ec77a8b191df2 0xbbc1a3820b0422 0x253c71084990c26 0x21c4088bc10c96) (w 0x2f5c43d4ef590b6 0x38745718b7b1db2 0x19c4325871510f2 0x20445e0864d1296)) (q (w 0x184c77a885b010e 0x40ee85a9035e 0x57477645a989ee 0x2eaa776cef11da6) (w 0x1eb47768ef3077e 0x60c4688ef29ddb 0x3bb458c8ef9062a 0x153c2d64eed8f5a))) (q (q (w 0x1ec42a7c2c908be 0x3bc62c18d851a76 0x16bc283853d0899 0x1a844ee89451de7) (w 0xb2422f83c90d3e 0x34ec65c87b1070e 0x2c6470e83b1077e 0x1e843d28eed1de2)) (q (w 0x6bc0ee85a90f52 0x14122d4c00109ee 0x265e1d5825b132e 0x3bb6163807913f5) (w 0x16a2778c4570c79 0xa2c05b45a989f2 0x184c1df8e470756 0x3b3a77bc4e31deb))))) (q (q (q (q (w 0xec45da4ef996f6 0x17342ec8a70976b 0x1c6c64685f508fa 0xd0c15082ef0d96) (w 0xd9425f8ae7068a 0x1e9440688670236 0x207432087b48543 0x2996532864c8c83)) (q (w 0x226c32082c908be 0x117c4a4890a94e3 0x2b9c76187b095cf 0x236c1544ec386ca) (w 0x21c164845f1232 0xbbc761879d1032 0x3b0e1d583a904b6 0x3b0a77fc0871781))) (q (q (w 0x13e453884e30c1e 0x3bfc69c4a718b06 0x141c29e84570b7a 0x22cc46689450bee) (w 0xf1c34c869d0d42 0x34e625f861306ca 0x4150858914e1 0x46c6fd4a7189f2)) (q (w 0x3bfe40e87b51136 0x3c0e25f8365173d 0x2064782c2c91331 0x138c76183b11e06) (w 0x13e41508eff097e 0xd1c05f8df29d87 0x224470e82ef07b6 0x321444b4eff903a)))) (q (q (q (w 0x16ec2dc84570aa2 0xef449f8d7b057a 0x252c77f83b1077e 0x46c325864d129e) (w 0x20743da8641010e 0x34e2320c4f90c26 0xd9477583b1077a 0x26f42f84eeb897e)) (q (w 0x96c4bb88cd0552 0x140c1d586db0da6 0x184c30884e30bb2 0x1b3c3958c84937b) (w 0x115c2a888e1102e 0xb8c77fc5bb0b72 0x26f41df83bd1822 0x12fc775879d010e))) (q (q (w 0x29c476182a10c82 0x13e400081af0c26 0x3c264598c2e9e0f 0x20245e08f0b897e) (w 0x3c1c3d08ca7108e 0x3c1e27c8001035e 0x1a641e383b11c39 0x2a645e082ef1166)) (q (w 0x20444c380870236 0x3c1c3d4883b10b6 0x6bc2d484f903ba 0x37722d4c00109ee) (w 0x18042c683db0aba 0x275c5bd89d71d9e 0xb2457b4f078706 0x2bdc152870495ef)))))))))) (q (q (q (q (w 0x1c02786c0870592 0x1c9c56d8f0d04ea 0x138c1d583a905fe 0x160c1c189d913ae) (w 0x3c462ae83da9e1f 0x2dec76786011972 0xe0c4eb858d1e1e 0xbfc73f87269e1f)) (q (w 0x3c1c2c48f0e9e27 0x350a783c001035e 0x17f40a983590496 0xefc1de860b0bfe) (w 0x3c1e1c189d71e0e 0x362409682691879 0x180401f855d02ca 0xe0c4eb8b7b07b6))) (q (q (w 0x387427183ab01fa 0x2c641c189d91e2b 0x3c66215857c9e2f 0x377456d87cd04ea) (w 0x2c641c189d90c26 0x16bc3bd85069e37 0x1a7c35089dd128a 0x1dee164845f0792)) (q (w 0x6141cf8b4f0e01 0x3c663098f189e3b 0xe743938adb0e02 0x1ec40438f1d1c6e) (w 0x3c761c189d913ae 0x2c78fc1eb06a5 0x3bf46c48f21800e 0xefc78d877b1e3a)))) (q (q (q (w 0x3c1c58c8f170762 0xe0c4ec89d7035e 0x9d41d54efd8002 0xe0c4eb8e329e0f) (w 0x38cc72687c49c67 0x3c6e1c189d90b1a 0x12dc29e8bd11085 0x32f42ff85fd1cfe)) (q (w 0x3c6c1df83bd0c16 0x3c6e1c189d70b06 0x61471b839d1e31 0x3c5c1df8e330f8a) (w 0x1e8441b8ca71e36 0xe0c4ec81af1dfa 0x39343ea4efd8002 0xe0c4ec8e331e37))) (q (q (w 0x38cc1018f149c67 0x30d2719c38313b2 0x3b6473f887d0592 0x216c0438e330762) (w 0x6bc77e87a91076 0x16a41c181dd13ae 0x38ce27c84f70002 0x1c9c1868e471975)) (w 0xefc77ec98d0752 0x1e2b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,3925385817382702699704222881551757502893400078),(11,117660227911766),(14,1085497268072161446),(15,14362820694),(34,136905507004598),(35,1433759),(50,3166841942105464870330712589260270865372815366),(51,9187564047075276095689),(53,130857723248863),(61,122406174417886809864421391),(87,927837191354318991),(88,13960339654),(91,1085498367919554736),(95,1085497268072161425),(109,465561775529117575319551556915063255744546),(110,282270278373146871828672757766),(112,7969822201140747640968),(113,12080865429),(123,1094496769738989703),(124,123615100178952994481725446),(125,136125575894832257351907518491613175422997),(130,13097638680886774136866),(131,1012654900665982928595003260938),(143,16175104176),(162,963870386017198219),(177,1860004240370647054),(180,8523395679932774604935),(187,163425615864559321056148537350),(199,132507124924592),(200,133605830877331),(202,1967611635298214628990811881299983),(203,2089306092920087586909012038434833),(217,684626310412361752),(220,79167052046361),(240,80273610948643),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(260,23757471843),(263,2089335797133173826439968242941962),(265,93698650796001910482845718),(266,927820694585745436),(267,10847144907794660253702),(278,71939609680754869359984774),(279,1035927981531660455),(280,1035923583082487942),(281,1035927981128999046),(282,1035927981531652230),(295,1932106369059119136),(303,16175055023),(304,1342104577746755594),(306,601694174053664785228046057536),(315,8966180596340978229422),(319,1121528814339956912),(322,25942769221037435847080815516898551768567796441114),(323,36574286156377732552261664),(336,41210591356760314522499722281679855648),(338,71948258538071699694848073926311141390),(372,131953275027600),(373,6288294749438710112992674367979542),(378,1360184397399375886),(381,11289920813158069854226),(382,11289920815357093109778),(384,828762948898046099),(393,136905506963638),(394,1089971177462849682),(395,599232499111751435999570624679),(400,1094496769134510227),(439,132507124908255),(480,15237276345301798739990),(491,14794739153262386675778),(495,3579060206902842753046),(498,1085489570417098953),(500,133606166216734),(501,127008895590599),(510,589328980125787104889837568134),(515,1121528814205984944),(519,936862535504150670),(529,181424519471114),(537,7933032281490435760271),(538,14905428604010761609222),(541,12618099930801560543254),(546,1116992773347090489),(550,70124486651089690659840030),(551,125906430140503),(553,8781618567368733237383),(564,113652751966364216383176756),(567,8892402597007952429086),(570,8892402627246401388689),(578,1522279351851835410),(586,1121523314298642585),(599,133605830910133),(613,136349643120727),(645,96218408804491),(647,16242229475),(648,4316799350066922192914),(650,200118431744044),(674,8781690634857973473415),(675,13282160193960348811304),(676,2434149150677748454006948261855266),(677,2434166482744992868098160277864488),(679,34156139337725794375295008),(687,1117024664621465768),(688,1080992019110232232),(689,614091106047893552814687387848),(690,74962256325246109491724454),(691,15906660574),(692,34155069304946488477171729),(706,130857723224234),(707,32946918275615548856664098),(719,69823804979453883109982342),(724,67404514345549944361001047),(728,133051510644766),(736,130856850415789),(739,93696068076206599713513494),(740,124825834094778407486939215),(749,13872496542212319518776),(750,8191183131674529751187),(751,1675403390463148084),(756,9150675064173530349741),(771,26106282042),(779,14351864145614343323654),(780,87421577379936),(781,14499438098204019736582),(782,14647012050793696149510),(783,14315123789751604543522),(784,3579064710499651502097),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,1508763056686546982),(789,3023169),(790,3514655),(791,3547451),(792,1022595298862544476828044877838),(794,3285257),(795,3481873),(796,3514641),(797,3547409),(798,16174940336),(799,3547417),(800,22655962939689028569255333885687883132422731456544),(801,12618036865563303231567),(802,3416349),(803,828762948495417479),(807,1121530462063755417),(808,3547423),(809,14499591230488700059682),(810,14647165183078376472610),(811,26576044090),(812,963869287847886934),(813,26844479546),(814,8228094636420488282251),(815,1445717609303105568),(816,75264487744095128357609640),(818,133055268962363),(819,11031603344631304355874),(822,3023151),(824,3481903),(826,34155991687194967395319822),(827,282280554095039643588122443794),(828,14315123807345938333762),(830,3055923),(831,1589801458478759958),(832,1400645325454360590),(833,136353804386393),(835,3547447),(839,3383611),(840,3416379),(842,13872496542762075086873),(843,80273610948675),(849,3547457),(850,3187043),(851,34458075653734221088358466),(852,27381350458),(853,14942313105852063088706),(854,15052993570294320398402),(857,3252579),(858,3023183),(860,24181431311140196295327758),(861,3514703),(863,3318099),(865,3383639),(866,3449175),(868,3514711),(870,80273610948709),(872,8523395679932774531207),(875,3023201),(876,999886538786586657),(878,3285347),(879,711649014735487006),(880,1035908187906162790),(881,112736502093620529255030818),(883,2941281),(884,2941263),(885,31435871654542306642878486),(889,16175087786),(890,927820695659610193),(892,9187573055373639614641),(893,1089951383434608754),(895,34155733428283682555559968),(896,1080944184179867760),(901,222109201236019),(903,80273610948636),(905,4464634536726706454560),(906,3449191),(910,1116972981198831736),(911,3579060201952221806617),(912,5829855740962542395422),(913,1035923583082487945),(914,824256598411174023),(915,1026919683100868776),(916,11806208973589243494429),(917,3383631),(922,1035943925054292115),(923,2312474498584867068740447205081122),(940,684627416971264024),(941,103366643761311),(956,1445717610041311280),(957,5050775587399456383787711003484192),(972,34156139261156903793066016),(973,7896134288640320413774),(987,87971601793166),(988,842273746773524627),(990,4503145590547870250863577975439414),(992,837749804301860922),(994,80273610948672),(996,1004389587986276367),(998,927821796849270862),(1000,64684431147823790921138262),(1002,80273610948704),(1004,1292661194280861752),(1005,125903880405126),(1007,1544778107864006670),(1009,23879015370781403396653070),(1011,16175128798),(1013,8296213655892576140887563882962958),(1015,9187564043226112720977),(1021,133605092442251),(1022,1121529912375042229),(1023,133606166421685),(1024,1661881594719895584),(1103,133605160050886),(1104,95667176218673),(1105,12322934001327489499206),(1106,15302598865),(1107,8781650092016033931406),(1108,9150233644884560453681),(1109,111227595520068409375907920),(1110,11142049619144025038865),(1111,3383655),(1112,2941249),(1113,3383583),(1114,2629919),(1115,1445673074652561430),(1116,12684796050),(1117,1616818657659502606),(1118,1117019159009239136),(1119,1445681871819456550),(1120,1117024659184681049),(1121,846779546229465235),(1122,1589806406348177440),(1123,2941215),(1124,1292568830941724704),(1125,102816283074587),(1126,3449209),(1127,299615645461891771489036132384),(1128,12550774938),(1129,36574286156377732283760672),(1130,136354006179992),(1131,133606233923782),(1132,125358889951385),(1133,3383599),(1134,299615645461932312132019552281),(1135,36574286124865180886564896),(1136,12986944725439260139551),(1137,13872496542763753201752),(1138,2892063),(1139,1589788262728384526),(1140,3088695),(1141,1950141653927059482),(1142,36573843430029008950460454),(1143,36574286196931022469922886),(1144,589316285113278448538689577094),(1145,136904835916004),(1146,3481959),(1147,100617260703894),(1148,614090803816416130059611087046),(1149,1508768004556062768),(1150,125358353014929),(1151,1094475876802936979),(1152,1094477526137757862),(1153,102816082608270),(1154,11142297321521979711530),(1155,6491118845475226862268143154495502),(1156,103366643761179),(1157,11806425149669892284448),(1158,14206428078128464511811598),(1159,1080925487582650427),(1160,770202401591640094),(1161,8412715214939620581511),(1162,10604380193),(1163,111225640025567413313937456),(1164,1020099166546597742856454406176),(1165,1094477525801844870),(1166,968374535870169230),(1167,11437526296992653131814),(1168,70428415494743934782554318),(1169,999917328803635350),(1170,64684283546847403920375894),(1171,1364608281359892494),(1172,7896026205551489368087),(1173,10551974489564368805902),(1174,837771247731761298),(1175,16375980203),(1176,2629947),(1177,16175136976),(1178,8781690634856899731625),(1179,9187564043226314105007),(1180,1121523864993988761),(1181,136905506832562),(1182,132507124908234),(1183,19647258394216945615552526),(1184,1121530463808848073),(1185,963850593868234838),(1186,3514721),(1187,2892097),(1188,176478126473248),(1189,3481935),(1190,24181431311148993462222862),(1191,3449143),(1192,157786428801056),(1193,3579028674007997480992),(1194,8781690611216795689130),(1195,1445681871819423758),(1196,1876154),(1197,109960961802374),(1198,3383607),(1199,36574286084320138514333728),(1200,2629943),(1201,19647073926779507122053142),(1202,2810167),(1203,1292563883072208918),(1204,2810143),(1205,1292581477405999126),(1206,3088727),(1207,10588822942266880737311),(1208,1035929630799093894),(1209,1292563332980850710),(1210,819735405792378934),(1211,3547439),(1212,26599578134329822517215302),(1213,529900599740840194489595379726),(1214,1117010367546572857),(1215,1040432131183337622),(1216,1117010367546597430),(1217,2892119),(1218,9187573042176412975271),(1219,136351656443961),(1220,2434136757675242939008448914014232),(1221,103366643761291),(1222,1876156),(1223,87971601784979),(1224,8191196629828960985235),(1225,136905506881720),(1226,133606032556210),(1227,3813556041608429855752780016517134),(1228,3579064702805016444960),(1229,999901932284985486),(1230,999917878961684627),(1231,716152614697943104),(1232,824241204979908742),(1233,1071959527463968934),(1234,8191196638075298168971),(1235,129755929600175),(1236,136905506963634),(1237,133606502359210),(1238,19647258394225192422604814),(1239,9150301218122102784120),(1240,2892111),(1241,36573585103549435377614862),(1242,26599578080260235488075790),(1243,136905507012824),(1244,2744607),(1245,567041221353621031109127225358),(1246,328071418461103197387784207343399083442190),(1247,1044962120432017583),(1248,1040432130981970062),(1249,1035930175722233917),(1250,1089973372055986237),(1251,13208413754460270542886),(1252,19647110820264355939139598),(1253,1466517),(1254,16309330130),(1255,8781492448984833335435),(1256,14508844000472858901004302),(1257,614091106047893552814687125672),(1258,1035930179480633371),(1259,16711983288),(1260,842274297670213779),(1261,1085498366644265136),(1262,3481969),(1263,1089975025887764626),(1264,130855441244333),(1265,11806208971939372072977),(1266,4169432588351288246304),(1267,103366643761203),(1268,102808431255595),(1269,71939277589826895831220359),(1270,102816753819802),(1271,1855518784631537696),(1272,2028448957264014187361744988487686),(1273,2028404384168011861222355525255174),(1274,1896143544348737592),(1275,13872496542762679066649),(1276,716157562165182528),(1277,19647258394225192691040270),(1278,4464580488031405129753),(1279,1116976274834137143),(1280,134156593365165),(1281,73146911988722182323912850),(1282,132506453680335),(1283,9150512885651294593079),(1284,73146875104243433854066857),(1285,136905372803300),(1286,999886538785611791),(1287,13208332681418425950255),(1288,932333094467453063),(1289,132506990485680),(1290,130857051578507),(1291,1071978770998018190),(1292,130857051480203),(1293,96718529974000387191210001),(1294,927784408285929501),(1295,927803650880184337),(1296,13872496541113814548536),(1297,132507124908202),(1298,711635265403674654),(1299,130857051963581),(1300,999917328333758611),(1301,1022632166377712273343293677590),(1302,19647258430258388293386262),(1303,14352192925980401221638),(1304,1089954680358510679),(1305,1071960626908471438),(1306,1071952929991499918),(1307,34156139261147557071765518),(1308,102816283967647),(1309,13208954238642357551174),(1310,122059885240474),(1311,1071954029704241291),(1312,8781695128560317890624),(1313,1080959577744744497),(1314,1080943079768596527),(1315,136349642858551),(1316,8191106557286322126983),(1317,69521425950599287017750671),(1318,69521425950599287017750662),(1319,133605092835482),(1320,1040449725315760270),(1321,999917328870465671),(1322,1026942775261274262),(1323,747680009636225049),(1324,8781618568468245332103),(1325,136351858401432),(1326,133056746307754),(1327,13872496542762007986201),(1328,11142189240628413808657),(1329,75264635363109006095352008),(1330,1292595222710714416),(1331,122059885076619),(1332,1914056233065988110),(1333,69519986937908557633470598),(1334,8486326530506415587462),(1335,151046518514938761147261861910),(1336,337599490888433513322907932576381856653344),(1337,8191075032088930558091),(1338,8539496118570289373311757392994342),(1339,1094477526070509718),(1340,1094477526070542490),(1341,1121530462131003561),(1342,977398780709625990),(1343,12987016787981636993041),(1344,130857051701387),(1345,1094496769738989718),(1346,1099011912359174291),(1347,1585320400987095065),(1348,1121530462063894697),(1349,136905573990569),(1350,1080982122229792827),(1351,26599578134303431016529942),(1352,10551929440923711389721),(1353,1094498968359362743),(1354,122060152815702),(1355,134156727935186),(1356,16926990841650492131688462),(1357,103366643826847),(1358,1022428728394137754),(1359,1022432576684834975),(1360,136904500256983),(1361,4169401058206027431950),(1362,9187564047074940551344),(1363,75264524642111067344208017),(1364,29319698144468883111936022),(1365,134702725243050),(1366,1292586425275514912),(1367,29319698112917294823981070),(1368,4888650045273050160963861810184224),(1369,10551803340134145040406),(1370,1121523865061089449),(1371,8781650092566124912779),(1372,8191070525190499868814),(1373,3579064714901120614422),(1374,29319698112943136233275424),(1375,1544765462205054998),(1376,54101496710806484809859086),(1377,1071953480082833547),(1378,26296202859679909463449626),(1379,8929061901822569136274),(1380,26599578134303431016497166),(1381,29319698112917294823981078),(1382,13577312604388730871887),(1383,26599578080260235488083990),(1384,26599578080272879938953242),(1385,8781668103664690380938),(1386,1094477526070411403),(1387,12987052816778052313120),(1388,1035925232752582790),(1389,100616656593031),(1390,1121523315305275561),(1391,1010189298781407367250928271426),(1392,1121523865061040297),(1393,487339850825484890811800425190117651767310),(1394,8929264565456209174663),(1395,34155733428283682287116320),(1396,136905372663977),(1397,29319661219450040407744537),(1398,999917878962176135),(1399,1071978771065200775),(1400,3579028655864109285398),(1401,2776766756606286776941593812023321851416805407),(1402,69521425955105635693084872),(1403,111225344855148633803726895),(1404,193528609906720),(1405,8486331036855090659496),(1406,103916332589228),(1407,10551929453568162258970),(1408,13208413754460270772294),(1409,824256049930616982),(1410,8929066404872709161106),(1411,71939609680746622754275463),(1412,9187550532427432263849),(1413,11806461178467179749408),(1414,8929061902373466046630),(1415,1121529913046130869),(1416,73451025236729929615917256),(1417,71939646596776410226475208),(1418,8781690634858376061063),(1419,1121530463808970968),(1420,136905036882101),(1421,1080992019110232231),(1422,1121529911972389045),(1423,3579064714900986707990),(1424,3579064702804949336093),(1425,36574286156395326617550880),(1426,1121523315976560841),(1427,184174707867680),(1428,3579028681705518268430),(1429,436892599530545169),(1430,927828394320977935),(1431,29319698112943135964528654),(1432,73148203404935175592886411),(1433,3579060207452397232153),(1434,11437373169657520209951),(1435,129757540376778),(1436,74962293209726508034818248),(1437,130304678641818),(1438,36573843362462369485094944),(1439,63169953139574876915941408),(1440,100949475365906288218857546),(1441,851278747542053002),(1442,1040450275608486035),(1443,1121528814205984976),(1444,10551893412126692425745),(1445,1504311682318065678),(1446,96718234826095207838384153),(1447,101167352135815),(1448,1974494),(1449,34155069322960886986653713),(1450,1094475876803010707),(1451,75264635322574957228515506),(1452,7969822200590522040456),(1453,16174940265),(1454,1589806406616678432),(1455,1292568831210225696),(1456,130857051963501),(1457,999917878962077719),(1458,71939646596776410427867342),(1459,8781442908838840983698),(1460,2271889873848535090615370251567138),(1461,8191075032088662122631),(1462,1818831),(1463,1085498367650693293),(1464,34155991687204313848217632),(1465,13208337187768711700559),(1466,999917328870269063),(1467,16175014089),(1468,972895731106177177),(1469,136904500256921),(1470,11806461196059701379097),(1471,8892402627248079315142),(1472,1085498367919333575),(1473,1085498367919333552),(1474,1026938925829316761),(1475,8191327264457543041159),(1476,133606502359242),(1477,1949911),(1478,133605830860978),(1479,8296332496021207130562548075782162),(1480,103375628089503363965288518),(1481,136904768413877),(1482,12323911273100780077126),(1483,6774522901905032740218755923238930),(1484,1974487),(1485,132506789404900),(1486,176478126538784),(1487,3579064702805016510496),(1488,8966117537701804040345),(1489,846844682865367743344960528406),(1490,1892567),(1491,1892574),(1492,977398780709626007),(1493,73148756690155549895319725),(1494,1085498366040055953),(1495,8929070911221921120426),(1496,74055635742983640613028010),(1497,616566079210716153310124294297),(1498,57125324041494032648765457),(1499,1445708812606111776),(1500,202866405539872),(1501,1094478076094898330),(1502,1121529911972421813),(1503,123616834470152191827386402),(1504,10551929453568162258958),(1505,134156727894231),(1506,133603213631627),(1507,8966117537701804040339),(1508,16175104217),(1509,75264635367617004037603497),(1510,1094477525197996179),(1511,102443858305657278275474977935319719140227980568710985556349419551),(1512,34156139369260888915304480),(1513,12987052816778589241376),(1514,819721656997453852),(1515,1121523315305160857),(1516,1892559),(1517,34155991763778151360233489),(1518,13577348635934461657136),(1519,8191178615430451511443),(1520,1094493471136932041),(1521,136903694680245),(1522,1121530463204966609),(1523,16926990841650492131713038),(1524,133606502006965),(1525,8191178615430451503246),(1526,8191327264457341853834),(1527,8191322730068435910791),(1528,14966595728),(1529,846779546028163211),(1530,237501021814816),(1531,102816284008602),(1532,1094505566838538410),(1533,102816283836555),(1534,13960339598),(1535,544988885588344857),(1536,1445681871819456526),(1537,123615100291544634567647238),(1538,117269494144196338226946082),(1539,11806208973589042167833),(1540,122105197422654854925770786),(1541,999914579554689183),(1542,851283146058317978),(1543,102816485294234),(1544,819754099772031030),(1545,102816283967627),(1546,8781442908838773792903),(1547,103366643802266),(1548,1090001967144059050),(1549,8892402596458196713614),(1550,87421443268750),(1551,71939277553795349765021835),(1552,8781695141208057569449),(1553,29319698112943136232964110),(1554,1094478076094660755),(1555,73450582312183234219262006),(1556,1040428282691272873),(1557,103366643761299),(1558,8892402629995650326701),(1559,226505905602592),(1560,4827763193918320661489088323436598),(1561,13245271208861257801798),(1562,3732416472773544201412099336036366),(1563,72846562281873423809978566),(1564,4827785482278861670450123736801302),(1565,1117025214175502509),(1566,98416425255046),(1567,69521425950597084236374150),(1568,133605831139506),(1569,8966135551548611543186),(1570,16616688737389691836617105506075492358),(1571,8929066404873044705419),(1572,1040432681274695830),(1573,8781438389294415822982),(1574,119309428072592),(1575,11806208973588706598929),(1576,968376734960574611),(1577,62265952296756033513513011),(1578,1040455773166624934),(1579,8781677124059494170763),(1580,9187577558973266985127),(1581,130857052004522),(1582,599232499111764944048062873734),(1583,1022594995413635990054074892310),(1584,15369437304),(1585,1121523315305423032),(1586,1049460773398061206),(1587,1445686270402904102),(1588,8191322754260644618390),(1589,1071983720074961031),(1590,1040456872678277270),(1591,1657452763561164848),(1592,34154552751084675411476494),(1593,57124143269719434202447886),(1594,999917328065019993),(1595,824246153117778006),(1596,67102135213099909569921110),(1597,828762947891486858),(1598,1035927976296177703),(1599,9187564047074940698790),(1600,1360178899908419626),(1601,999886538786652175),(1602,12322888959833724805134),(1603,13577312602188029493265),(1604,34155733468823776722681870),(1605,255042247670909129261354000398),(1606,12617969311018801094687),(1607,716156463526002742),(1608,927843788423544859),(1609,1080966175754420251),(1610,52780517810203),(1611,4868288392393466748074087856472091),(1612,160949132097932079029763121166),(1613,132506319282349),(1614,26296202859679909463449614),(1615,12322934001327489499150),(1616,1292559484488859662),(1617,927803650880184367),(1618,279805884750272098667825020966),(1619,927828388952268815),(1620,53339451898466473756697213432303329294),(1621,1089970077414260850),(1622,837768498281513018),(1623,8191142586633432539271),(1624,71939498793112749145948328),(1625,846779545692659851),(1626,8781496958631842013354),(1627,8781496958631842013357),(1628,810742502202261534),(1629,1117025764334076084),(1630,98967590600768),(1631,824256600088977543),(1632,788217355763310656),(1633,1085464278964977830),(1634,8191196629278802469006),(1635,29319698112917294823948302),(1636,64987511270063823201181838),(1637,842260551895662656),(1638,102816283992218),(1639,999910180568653971),(1640,71939609680763667063554182),(1641,1094505566838505638),(1642,1035945567341568064),(1643,1094505566905884838),(1644,102816753819818),(1645,1071958427885191337),(1646,1117025761112785069),(1647,136355683721389),(1648,999886538719502471),(1649,1860043827621675046),(1650,8929066404873380405418),(1651,1071952930192801934),(1652,130857051840685),(1653,15168037037),(1654,8781492448434943377550),(1655,127558852591782),(1656,1080977169931051089),(1657,716157561896435770),(1658,1860030631871332366),(1659,16175136944),(1660,589328978760583911203012952223),(1661,601708380518645410685210747014),(1662,788217355763310608),(1663,8191142586083341156487),(1664,8191322738864864575623),(1665,7932924197847889428614),(1666,968374537145409671),(1667,12986944725439192760337),(1668,7932924197847889485967),(1669,968383331963191431),(1670,73146948904731627220058258),(1671,8191201148272062488715),(1672,136905507045564),(1673,7600878270131204579382),(1674,8486321976872633163830),(1675,1094492917286953099),(1676,102816485359786),(1677,1071980969685639343),(1678,8781690636508918890702),(1679,1071959528067948713),(1680,100949106403997718168330257),(1681,549710667370013839713662861458),(1682,8781690634856295686279),(1683,788223404620783751),(1684,73451025232216983602512006),(1685,1071953480082710663),(1686,71939314343690258917744775),(1687,130857186222222),(1688,134702725259445),(1689,1585329197751590944),(1690,13577348635934797389872),(1691,931039112868091513011654033446),(1692,180357981719887222760773493933313796167743406845845536),(1693,1121528809910419486),(1694,132506453680273),(1695,133606166700233),(1696,1818799),(1697,68915671624575129729958038),(1698,16376537276),(1699,1116946039875231808),(1700,127004197142558),(1701,1508732266602610702),(1702,1071984816164249742),(1703,255044967790932805512935505942),(1704,106394622715503976368046097),(1705,1044952773643403353),(1706,6936818041062713122950),(1707,15503966383),(1708,134702725243055),(1709,8855364996965891448886),(1710,7600878300365559554063),(1711,12987016787981637378080),(1712,3579028674007930372125),(1713,207),(1714,13208337187767973437478),(1715,132507124932784),(1716,851281496925184150),(1717,71939314343690258917744806),(1718,9150675058121249792105),(1719,53330609184793),(1720,1949855),(1721,8191178615430451511449),(1722,55012581810496695578968118),(1723,8781713152855103619244),(1724,4827778040735130712100415426609286),(1725,1116991675178483832),(1726,71939572769261121201881227),(1727,6715326496793754263686),(1728,968375087236792473),(1729,8892402627797902033067),(1730,130304678707373),(1731,124806650757288),(1732,8412557571359201657000),(1733,68915413320611904489603206),(1734,1121530462130864233),(1735,103366643810479),(1736,115462614106266),(1737,1932092074401251350),(1738,1085463728873414798),(1739,8781492448434473541767),(1740,1094478076094898346),(1741,896317493198766215),(1742,1094477526137757831),(1743,68915671629080378624761991),(1744,1026942775261282454),(1745,12618036865013211848726),(1746,101167351849095),(1747,136903225057464),(1748,8781474434036232470663),(1749,124258371362986),(1750,235851754438688),(1751,968375087236792467),(1752,1040432681274720431),(1753,69823878640316744065187990),(1754,589329282504815960585776996486),(1755,1504317179809021966),(1756,968375087236694151),(1757,8781492448984833540251),(1758,7600770183740147687454),(1759,15973671119),(1760,12987629351754437238816),(1761,11437499272096421175318),(1762,71939461931154746920763562),(1763,1121521114201645228),(1764,102816485359770),(1765,133605092581515),(1766,6752224486891466080280),(1767,19647258430254539801411598),(1768,810742502202212376),(1769,8523413698176957669511),(1770,3579024152264481914897),(1771,824254950418882710),(1772,1026919682631098536),(1773,564557786411420262863350186122),(1774,927840490828922958),(1775,72846562326908870193447056),(1776,8486430115490425069607),(1777,136905507012792),(1778,963853886832238615),(1779,98967590600800),(1780,7896044219949998620695),(1781,963870386016215063),(1782,564555065922452710034360025104),(1783,1035926881885814886),(1784,255032272593907155633241767950),(1785,9150620988537844391975),(1786,133605965357206),(1787,133606300901577),(1788,133605092892873),(1789,34155733428273785071722518),(1790,12322780866295170981919),(1791,100949106358957323512569887),(1792,11437373169657520111647),(1793,3367548648892260790728930442054176270729756678),(1794,1094478076094898349),(1795,8228067591177988874294),(1796,11806425149670160719904),(1797,117570471175457090184601610),(1798,68915671629080378624622727),(1799,11437247068317056942099),(1800,968367938397724810),(1801,134705141162080),(1802,927794302950825999),(1803,23878056036510077672480790),(1804,16241131579),(1805,15975272211790069809183),(1806,122608164495538),(1807,19647110815760756311769105),(1808,122601989398551),(1809,16711983320),(1810,1080959577744613423),(1811,1080965627274182828),(1812,9187406391946964574286),(1813,1099011913835569335),(1814,8781442908838773768327),(1815,7895918079570966880271),(1816,8215084017477969459191774877818894),(1817,75263860361136339221160023),(1818,51683312953622706023219214),(1819,3793266213132243371059007497429006),(1820,91284893901607603404111910),(1821,7896017208799139078230),(1822,1040432681274515591),(1823,6863017558368784269427),(1824,614090803816416128956676489358),(1825,1099011912292032595),(1826,13208337187768711438383),(1827,130304678666394),(1828,1445673074652561422),(1829,235851754373152),(1830,12617998475),(1831,8191142586633432547473),(1832,1071953480082636939),(1833,71939609680763667063554191),(1834,1950089428668399654),(1835,134156727500947),(1836,117570471193471488694116358),(1837,122609908498510),(1838,1121530463808970936),(1839,8892294512816187367510),(1840,75264229273503114548084790),(1841,13577312602188029632529),(1842,1292624905967648790),(1843,1071953480082833423),(1844,7895994680903249608720),(1845,132506654736553),(1846,1121530462936170649),(1847,1121529913180356761),(1848,1693488165703065656),(1849,1010195645752699359689353789506),(1850,136905506939058),(1851,18438295717155610491609110),(1852,9187582048275350749270),(1853,136905372786864),(1854,133055269781590),(1855,1121528813668606105),(1856,299615645461932311582263738393),(1857,188022327369750),(1858,86440299278989811010232334),(1859,1071953479478657070),(1860,9187442420744721891414),(1861,1071986467243679917),(1862,130855441146029),(1863,9187564047074738962577),(1864,157794482004000),(1865,8781690611767021273263),(1866,15839207605),(1867,19647258389713345988182033),(1868,108202661326189092844003375),(1869,65288783422201560281809041),(1870,95665095450673),(1871,14456956925470291855008006375962050591),(1872,1121529912039489715),(1873,14965522460),(1874,1121515067961442473),(1875,1121521666037842089),(1876,102816082411559),(1877,122607760752670),(1878,1071952929924194439),(1879,11142585547498675355659),(1880,8781582520427289559175),(1881,1585333595798167584),(1882,871584748658430950584644534300),(1883,100948589850123809736286222),(1884,9187550532425552830630),(1885,26296534923593984359268377),(1886,1121530461996646552),(1887,9187564047073396727953),(1888,8781438404139701903502),(1889,337599989348931932666359924721359119573024),(1890,6715326495140123959319),(1891,10551893420373096783894),(1892,86441406191725022686732313),(1893,8781474434036165386382),(1894,8781474434036165427342),(1895,136903694655641),(1896,75263602084204058466525329),(1897,75263602084204058667851921),(1898,75263602025642968384438417),(1899,9187577551825501847724),(1900,103916399558752),(1901,1589827849979445286),(1902,8892357563211104788625),(1903,8782746403266620561577615816794126),(1904,136355347628144),(1905,68915671624574030218207382),(1906,129754922934453),(1907,15369650290),(1908,9039449585004812107808),(1909,180359169669473050802848091237140501481208032778379296),(1910,23878683284360327426474001),(1911,122608164495530),(1912,16174678097),(1913,500954133871790544796550192144102608601118),(1914,8892357586851141623962),(1915,1085492869488664749),(1916,136904499962009),(1917,136903761789081),(1918,74960337634152471336386714),(1919,180359352502125758300073207271163877628005712987938830),(1920,8707890146113576337576),(1921,36573585103541737923993632),(1922,34155733468816079201886240),(1923,103366643630219),(1924,157786428866592),(1925,1292599620019085344),(1926,254561786412725788297391331211218472140831),(1927,186345845907543983917547911282434648387132014838800416),(1928,136904835891369),(1929,616566985757308729666741567641),(1930,74960300722648275670597786),(1931,616565474415571276442096574609),(1932,129757338747019),(1933,846779544081842272),(1934,1526545169583256465280500524576203297773152177347832963104),(1935,6789226075723257692294),(1936,564556275254154755074738684050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c02791c2750f99 0x160c13a86df1e1a 0x3c8c786c5891976 0xbfc65d8efd15b6) (w 0x138c1d583a9061a 0x3c964ec84f90002 0xe7c5a781f10b01 0x184c0c284ef0742)) (q (w 0x38de0438e368743 0x32c3d784571a9d 0x15c02d82450442 0x1ed436f8cb9097e) (w 0x4040a78f231c6e 0x24046ce8355075e 0x353e4ec81af061a 0x184c6d9850f1501))) (q (q (w 0x3ca63078f189e4f 0x27646ee8adb0f9a 0x15ea795c3bd077e 0x184c6a18d870a3a) (w 0x160421581ee9e5b 0x3cb456d82210a1e 0xefc4ec861306b2 0x2212796c39d077a)) (q (w 0x113c4dd8cd107c2 0x32e46c48d87010e 0x2252227c4990c26 0x128c25083e10b86) (w 0x226a4ddc4bf0be2 0x26ee28789bb1446 0x226c25f843b0be1 0x14f44dd85511132)))) (q (q (q (w 0xb2446686c504b2 0x67449f864b057a 0x3ca436f49bb810e 0x4b41a7844f1376) (w 0x3cac7968101029e 0xefc1d884f9073a 0x6bc4ec8613077a 0x38dc13a86de829f)) (q (w 0x53c5a783af1e46 0xefc1de83a11a9e 0x13e400081af1e4a 0x33746c4414f93b2) (w 0x2b6c5a78d9d05fe 0x20fc4ec8e4d0f8a 0xe7479487c499bb 0xe8465e8e3715b6))) (q (q (w 0x20dc66e83bf077a 0x13dc0d7814f0f42 0x13e471981dd0002 0x3bf20a7c5a913b2) (w 0x80c0fe8cdd89c6 0x379c56d8f1a9a9f 0xd540a6833a9e53 0x353c79482ff1c26)) (q (w 0x21e4793414d93b2 0x21f42c48f188677 0xcec080893f0592 0x1f5419dc30d073a) (w 0x3b641d08adb1c6e 0x21c0a683b1077e 0x53c3d4883b10b6 0x427b81af13b2))))) (q (q (q (q (w 0x53627c8e330b52 0x32f40a7c4bf173d 0xec41df8ed91af6 0xd741bf837b19ba) (w 0x6bc2d48e33029a 0x16a60fe8f14829b 0x1b5e69986d71599 0x21a2566c2c9194d)) (q (w 0x37641d74d4f89ea 0x3a141554e138e4e 0x1a8c4bb865113c6 0x11845fa8e33858e) (w 0x39fc2c78de69d0b 0x18c434c4f1590f2 0x39fc77b86588c63 0x380a77bc86d1df2))) (q (q (w 0x44408b833f12ee 0x117c2828dfb0db6 0x25241af83610792 0x3c66164845f15ce) (w 0x203c3d38ef710e2 0x21ac3e7883910b2 0x6bc27a8f279096 0x2da6a7cd4f03b2)) (q (w 0x3ca6309858f05c2 0x39ca318c6310795 0x140c07c8e7388b2 0x66c56b8f2f8a0a) (w 0x1a6435088b3128a 0x3cce30980b69e63 0x18c415e8f358b12 0x21ac4258f1910e2)))) (q (q (q (w 0x21c40787cf10da 0x39cc2814f378002 0x45c7974e738a0a 0x25140ce819b15ae) (w 0xf1c34c86a11166 0x1e1c0438f370762 0x203c43a897d0f4e 0x1f3c434883910b2)) (q (w 0x3cbe000884b10d6 0x3cba79bc3b9078d 0x2fc40ec8d4f09ea 0x53427b81af0002) (w 0xec427189969a9f 0x21c422f877b0592 0x21643d380871dee 0x13dc0d788691072))) (q (q (w 0x353c1c1814d0002 0x3bde27a8bf103b2 0x189c36d8ad71ce5 0x18c41ae8373054a) (w 0x21c1d883b90776 0x236c00d82aa95af 0xf2449f86991e62 0x3cd256bc08715ae)) (q (w 0xb2443882bd10da 0x212c0d78ad70002 0x1e9c3c387cf10d6 0x21d45f8800103b2) (w 0x13dc434883910b2 0x53677b814d1a9e 0x5326a7cd891dc5 0x46c74b414d89ea)))))) (q (q (q (q (q (w 0x19341c88a689ce7 0x142429e8e4494d3 0x3bde27c879e9c8b 0x1cec5e0846112a1) (w 0x2cb440388271046 0xe441544f318326 0x77279cc2c71d2e 0x13e43d44f3b8326)) (q (w 0x22ee45d85289e7b 0x352e1088d4b1909 0xd74416854d1b81 0x37064e889c90422) (w 0x84428287ef1059 0x370415e83c31c02 0x20843df8f19105e 0x192c4a7811b1052))) (q (q (w 0x21c5e088b30d9e 0x141425c8ade8fdf 0xb0c1af86270a06 0x1fbc49f83c7057e) (w 0xf7c45986990d9e 0x20a4043811b1782 0x208c3cf87bf1042 0x391443047ef900e)) (q (w 0x114189835d0bfa 0x1a6443283c70bc2 0x192c45986050e2a 0x37063c283b71566) (w 0x39161c8838f1d3d 0x192c38a861315c5 0x2f04326894b0ce2 0x39bc44a4f19810e)))) (q (q (q (w 0x11473d88989e7f 0x275c78c8e7b9e7e 0xf1c15e82c906ba 0x22cc34c8e45127e) (w 0x37040438bc10c0a 0x11bc69d4dc18236 0x184c15e82c90f62 0x1ebc2848e989e33)) (q (w 0x1ecc45780450626 0x3c641e486050d32 0x37043ba87a5076e 0x3cfe22b8c849b83) (w 0x20543028e7b0c7a 0xaf4164835d1032 0x1a641e48e7b878e 0x66c32688b31296))) (q (q (w 0x1df404383b702e2 0x1fbc6e0880d0f3a 0x3d060ec8001035e 0x3d044088dc1104d) (w 0x2fc40ec8001035e 0x3d060a6801f09ee 0x1d043a88e451615 0x22cc33886991e72)) (q (w 0x2cb408d8bc10c9a 0xe4c7764f398326 0x1ce44c086210732 0x3cc479c8811101a) (w 0x286a798c01f035e 0x1cc43d484bf1952 0x13e4654cb2d0f6a 0x13dc7988eab035e))))) (q (q (q (q (w 0x3d040a6801f0002 0x323406f85109e63 0xb0c46686c50bea 0x272464e864b057e) (w 0x21c25f83651782 0x37e08d88231066 0x144644d8ee1016d 0xf1c1ae836518c2)) (q (w 0x24fc34c82bd0592 0x21c5e08e451166 0x46c30980df0542 0x39dc1e089ee81bf) (w 0x261c4138087193a 0x37e08d80df10b6 0x5c41e0cf090335 0x26043be808713df))) (q (q (w 0x37c408880d100e 0xedc78140df803e 0x1ed43d4879d0f3e 0x76427b80df0eea) (w 0x40d78f411e62 0x2102630c14d003e 0x252c73bc04515c6 0x193442287150ce2)) (q (w 0x184c5e086050c96 0x13e43d04ee19012 0x20dc03c8ee11e63 0x1e82770c1af09ee) (w 0x1b6c32884f91782 0x20dc23080790a0e 0x3b8442384bf09ee 0x207c4048001035e)))) (q (q (q (w 0x318441d801f0e7a 0x39dc4224ee1829a 0x13dc41b8ca70c0a 0x19c432587150c26) (w 0x5c457f864d1296 0x211a73bc7a11012 0x1b3c73b8f399d66 0x1e040b88aff1166)) (q (w 0x3b840ec87a11012 0x6bc630883b103e 0x31860a6801f0002 0x53427c8f3b0f3d) (w 0x11043f58ade9cef 0x19cc24e862d0d76 0x12f404382ab1c2e 0x3a3c4174adf8972))) (q (q (w 0x82c56f82bd0592 0x12dc4c98ecf161a 0xe0c4eb80010c26 0x2b7e41488210f7e) (w 0xee41dd82391311 0x1a841e483cb0556 0x82c6b249898ce6 0x14f42a68b0d105a)) (q (w 0xe0c30089931d9e 0x2624164882f1df6 0x51c56f8dad0dda 0xe0c2f5833d035e) (w 0x21c3bf88290f7e 0x208c00081d90f3e 0x53400f8e7709ee 0x39bc4324e7798c2))))))) (q (q (q (q (q (q (w 0x275c77dc6051dc3 0x39bc4e24f3b8706 0x3cec0438c350c0a 0x3bea79dc38313ae) (w 0x264a77dc9d7010e 0x324c44c819b1d22 0x64c1c181af1e83 0x6bc57c89929e87)) (q (w 0x321444a4af98706 0x162431e840708ae 0x22cc4a586cf15f2 0x39bc3c94af98c9a) (w 0x3b8457c819b02e2 0xb2477d86051e86 0x6bc27b8f3b057a 0x275c0a6801f0002))) (q (q (w 0x2be673b8c610706 0x1ec469d82e108dd 0x1dd43d283b70ef6 0x2be427b8bf103b2) (w 0x40d786131cee 0x21fa237cc610706 0xe0c4eb86051cde 0x534237882718c2)) (q (w 0x1a641cc816288df 0x38c20b1c3c913f6 0x239c2814af98ca2 0xd7410583590202) (w 0x36da718c3cb0556 0x1b3c2de83e10e56 0x140c378853d0a8e 0xee41e186530bee)))) (q (q (q (w 0x36b438c89b30c26 0xb2415e84bf010e 0x1b6a2a3c2c3057e 0xdb4604850315f2) (w 0xb244178547078e 0x36b435086731c62 0x208c25f80870efe 0x20cc3df88211052)) (q (w 0x26ce00f81af0de3 0x21c53483930335 0x2c82534c3b70f0a 0x21c4338785097e) (w 0x33da534ca6902c6 0x21c1c9819b0fb2 0x1e543c28791097e 0xb2415e83b70786))) (q (q (w 0x217c0c788628fb3 0x2be615e8613010e 0x144630988910a21 0x1e426dbc63d10c5) (w 0xdb45ae4e318c7a 0x396422b8c0511c2 0x1e0c3c587771c62 0x6740cd811902e2)) (q (w 0x2be428884bf1e16 0x29a415e82c90fb2 0x7c00081af1366 0x13dc2378c61029a) (w 0x1e2e1db87888eef 0x58e04381af02c6 0xaf4164818f10f9 0x209c42d81631367))))) (q (q (q (q (w 0x184c27b877710f2 0x1e920b1c14d0002 0x115c5ad477789f2 0xedc25f899895f3) (w 0x2fc40ec87750f6a 0x11bc0b18ef7035e 0x1cc2237c14d003e 0x47c3d84b5d89f2)) (q (w 0xb1c5ae81d90f5a 0x423782bd0592 0x58e0b18f3d02c6 0xe0c3028e6f1089) (w 0x58c40f883f18c2 0x2d6c421446f829a 0x329c4f7878096b7 0x11bc42384bf09ee))) (q (q (w 0x7c00081af0326 0x5340b1881f1076 0x11e20a6c1631e62 0x184c2c4863d1706) (w 0x82c1ae835882c7 0x1a64237c2ab0796 0x27be32688b30ce2 0x18020a6c4f50299)) (q (w 0x16346c34b5d8a9a 0x30160e18c3497e3 0x140a61ac075058e 0x119c23586ab0972) (w 0xeec1b0895103ea 0x3a5c70f86db0772 0x20345e0811b1c66 0x217459687410f0a)))) (q (q (q (w 0x64c42c88490f96 0x1aae00084f70386 0x18cc23582410069 0x46430d80bd0176) (w 0x18c40b6818b02de 0x18b41d8819b033a 0xe0c4c48c350c72 0x216419e81470bd6)) (q (w 0xb1c42e87cb1092 0x1b6c6a881c30002 0x2cb43a087851dbe 0x64c35584f710b2) (w 0x376201ac1c30002 0x1c9a05dc3a71b0a 0x2ee4c680bb1756 0x242c120c9611c01))) (q (q (w 0xe146c3461b8386 0x18f41708f008c67 0x9ac5d746ab8b12 0x2ee02280bb1e02) (w 0xd1c15389e90791 0x22cc4a786710d32 0x1a624b0c64b0c9a 0x7d41dd83c918be)) (q (w 0x2bfc0b5816d00f6 0x186c1af836112c2 0x186e164811b0386 0x25860e182410795) (w 0x21844f4cb7b17ad 0x39fc431861b0422 0x1f2c42488d11bba 0x3be442c880d10ba)))))) (q (q (q (q (q (w 0x13dc3c284e310be 0x138c468461b8002 0x3ca473f8ddc9757 0x241a61ac85f1df2) (w 0x218c1648c5f89c6 0x22cc3388699186a 0x70c30d8bc10c9a 0xd427b880d10b2)) (q (w 0x13dc42c82a10002 0xeaa150c1c30326 0x57a30dc3bf04d2 0x4b45a78c359396) (w 0x36246e44c61806e 0xefc66e4d518016 0x31846a7838306f6 0x318642f812d15b6))) (q (q (w 0x33760c281830f99 0x39740ab82e7018d 0x7fc2ff8d4f15f6 0x34c41d7805700b6) (w 0x38202bc20305fe 0x186c6ee803d16f6 0x1f3466e885f00ae 0xd41508c6113b2)) (q (w 0x3caa02bc4f7029a 0x276402b8f251e46 0x70c01a82a118c2 0x377202bc4f7029a) (w 0xe0c1bf837b0b52 0x13dc6308cdd00ae 0xd60a680350542 0x70c40e8e730ea1)))) (q (q (q (w 0x55e1b28c9c80af 0x9642aa85591125 0xab2150c20b0422 0xaf416482a10426) (w 0x253c3388699120e 0x2f04325864d1166 0x3a109c1c30236 0x46439f8733145e)) (q (w 0x66c0ce801501b2 0x1a3431c862d0c6a 0xc7c1bc86730d12 0x27ec15486bd0db6) (w 0x21c0e182a50c62 0x21c6024015867a 0x251470385048543 0xaa44fd86731d3e))) (q (q (w 0x16ea152c0870386 0x2bcc23c87271c8e 0x290c39c8e9f04fe 0x96c15282bd058e) (w 0x184c1d483ab05de 0x275c00084370386 0xcac1df8c1084ff 0x24fc12d811b075e)) (q (w 0xde61d881c313f6 0xefc003800d1bd9 0x9fc1bc82c7077a 0x44eb808709c6) (w 0xaf40b18a4284ff 0x180420c8dde82c7 0x290c39c85590426 0x18d630982bd058e))))) (q (q (q (q (w 0xeac177825b0549 0x3adc6d642a58752 0x1a8408d872b1c0e 0xec41e4893f0d32) (w 0x9fc2718635054a 0x70c0008087086e 0xb1c64e873884ff 0x70c1d4863105de)) (q (w 0x1ce44598bc08c6b 0xde41e382c70d32 0xe1c27186350762 0x21c0e1827f06ba) (w 0x3a14407427f8002 0x21c0e1827f0e86 0x1c9a13fc0350002 0x2bcc1d583a904d6))) (q (q (w 0x275c0e186131d3e 0xeac12d83a905de 0xeac1358c1086f3 0x275c1bc8ef90c6b) (w 0x82c730825886f3 0x262415682bd0592 0x3b4425b8dad0ce6 0x84c40987bb0efa)) (q (w 0x51c0ff81fd007a 0xea42f580870386 0xde61bc83ab04b6 0x18e61de83bf1c25) (w 0x3ac7308de30629 0x272c4c4815f0592 0x51c76984b71b5a 0x204c2f580870386)))) (q (q (q (w 0x33da344c77d0f76 0x2f3c40c8e6105c6 0x18e401e82130d12 0xde41d883bd077e) (w 0x70c0a689d709c6 0xd421b8001010e 0x327431a421384fe 0x9fe04383a905de)) (q (w 0x22cc5e088150c71 0x70c1d883c70d32 0xe141c384e304fe 0x21c0e1821306ba) (w 0x64c79380350002 0x401a84370386 0x9fe19787268427 0x15e0e18b0b00ad))) (q (q (w 0x29c47618eeb0c81 0x10dc0e180010326 0x1d1c2a3875086f3 0x3ad41638a430e66) (w 0x1a64367890700ae 0x2f0432688b30ce2 0x404384370386 0xb1c5da82a480af)) (q (w 0x402b87391302 0x3bfc31c40578386 0x241c76189bd057a 0x36b4350867314e2) (w 0xde440a8981103a 0x70c30984e300ae 0xd421b8001010e 0x64c1098f2f0426)))))))) (q (q (q (q (q (q (q (w 0x15e01a84370386 0x78436682c71311 0x30d2109c70f001e 0x4b45a78359004a) (w 0x66c3168212854b 0x84e0e1816b030a 0x541bcce7f1485 0x17ac0008147046e)) (q (w 0x96c1c189d713b2 0x38dc4688d890756 0xe0c4eb81c30002 0xec41bc82a0802b) (w 0x38dc4688d89002a 0x21c0e181470426 0x17ac19e80350002 0xe0c15289d713b2))) (q (q (w 0x1c0200ac14d00ae 0x18b44c482c9127a 0x1c3c0f086cd03e2 0x5ac0c284ef0336) (w 0xcf40e181470c26 0x391c78941e193b2 0x275c0c98f171e1e 0x70c00083831c6e)) (q (w 0x3c743058e6c8427 0xefc31c877b1cfe 0x38dc17f82130762 0x275c152801503c2) (w 0x70c0a685eb0706 0x64c01a8001010e 0x3c3465d401580ae 0xa944ec81930756)))) (q (q (q (w 0x471b82ff061a 0x58c15041e18386 0x421b81e10762 0x113c01e89ba82c7) (w 0xe747968101069e 0x16a40b18f250762 0xa9471b830d05fe 0x10dc0e181930c26)) (q (w 0x12fc5ce41638002 0xec40a78d7a83c3 0xdfc1bd8efd0b52 0x54271816306ba) (w 0x15c01a81c3029a 0x1dec1d88996802b 0x39fc438845f0592 0x38dc17f861b0cb2))) (q (q (w 0x27641528943030a 0x21b404381c30706 0x84e0e18ad682c7 0x21b4150cd3d0c79) (w 0x1d0c1648871057a 0x58c43a8213058e 0x212c43587cf0f0e 0x53401a8057002a)) (q (w 0x18143e040158002 0x181443240358df6 0x15743938afa80af 0xf6c1c189d7092a) (w 0x275c5bd8ecf0c02 0x92c58641638706 0x3c82109c6011326 0x7bc78f43798e4e))))) (q (q (q (q (w 0x151e1248358889f 0x64c4118dc11019 0x39ec4c445a98386 0x22cc316894b0d32) (w 0xedc0b8819b0c9a 0x370440987bb0efa 0x13dc2d480870fde 0x70c0008193028e)) (q (w 0x16a62f58015003e 0xb1c2308e4b1311 0x20a4411873b0efe 0x2cb419e81c30f7e) (w 0x163c05b461b8326 0xe0c0b189d70c26 0x3cec15e8a43016f 0x70c00081470c36))) (q (q (w 0x2dc417461b8bd6 0x36b44c482bd0592 0x208c3bf808715be 0x70c0a387bf1052) (w 0x430d833d0bd6 0x70c0c98f408c37 0x3bec30280b70592 0x13dc30d8f3b057a)) (q (w 0x70c00085a90706 0x37a05bc015003e 0x70c000819309ee 0x16a65ce83ca81bf) (w 0x188a30dc6db0a05 0x46408983591d5e 0x19440cd819d0202 0xdb4604861b12ee)))) (q (q (q (w 0x70c04384bf06ba 0x19060e186f08c6b 0x1a2600081c314d1 0x416482bd0a21) (w 0x144600086410d12 0x218c3a08d3d1b6d 0xb1c16482bd10be 0x1b360e187d88d1b)) (q (w 0x70c25f8635173d 0x1f5c0c787e08c6b 0x3bc455e46f18c26 0x1d1e1e683cf10a6) (w 0x144c4438ef11645 0x1bc43a386350a2e 0xaf4164868d0d9a 0x190428884bf0d12))) (q (q (w 0x7c05b80df09ee 0x560e18001002a 0x27bc4fd83990335 0x5627a8014816f) (w 0x2bea06fc6131759 0x14460ff82ff06f6 0xf1c43d8aa7130d 0x252c34c887d15c6)) (q (w 0xaf416487150ce2 0x192c32688b30e8a 0x46c5e08e97127e 0x21c43c86131022) (w 0x21f478a8f328a2f 0x3be462f82bd0592 0xbbc70e463590f2 0x431a888102ae)))))) (q (q (q (q (q (w 0x22cc34c864d0ce2 0x21c00a88111782 0xa9478d41578002 0x3ca43a2463593b2) (w 0x379c16482c710fa 0xd741bf837b0c62 0x21e40a681570c6a 0x55e0008087002a)) (q (w 0xf1c4c38e7f1db1 0x22cc164869910fa 0x204408d8bc1127e 0x18c61d8808710f2) (w 0x1f541d0833b1c6d 0x3b641bf8adb13b2 0x55c1d88631077e 0x427b885b010e))) (q (q (w 0xd1a0abc01510d2 0x6d43c4433b8d02 0x55e00a81570743 0x13dc42d8e450a2d) (w 0x24fa28bc3a11022 0x2de05b86318202 0x18d643c86131365 0x216c043878b016d)) (q (w 0x36d205bc63509ee 0x2da31ac6130a1a 0x55c41385170742 0x5600a800110d2) (w 0x184c12a82470a69 0x5627a8014816f 0x20620abc4f70eed 0x184c72943a19a66)))) (q (q (q (w 0x1dd40e785a88a2f 0x16a63da84bf06ca 0xc5407280eb02bd 0x32e41c3803d1cde) (w 0x3be427183a911a2 0x43d38b2d0b52 0x53427c84f7131a 0x1134280415f802a)) (q (w 0x251437e85af0a7a 0xe1c33988db08be 0x34ec6ec82a90f62 0x138c1d588d104b6) (w 0x26343d385a91df2 0x57c27c8eab02ae 0x57e00a80011d56 0x11360e781d70e5d))) (q (q (w 0x16345bd8ecf1dad 0x16a62f08d110626 0x57e00a815f1ded 0x27641528e4d0dbd) (w 0x48c36f42a58706 0x9d4771812d0c83 0x1a066cc8e05061a 0x141a344cee51975)) (q (w 0x1c0c3ba8945039e 0x1ec40ab845f15ee 0x1a0434485830b12 0x1e9c15287b5097e) (w 0x5400084f9131a 0x540af8ef7029a 0x178c2ff415f89ea 0x1b0c06d42a5870a))))) (q (q (q (q (w 0xa8439840db8e56 0xb2415e87ad0f62 0x54000815f058e 0xa861088d6482bf) (w 0x1a061b284bf0bed 0x57a344c3e10a55 0x73c37f415f89f2 0x1b365ea87948d1b)) (q (w 0x1bc6406836510cd 0x27744a283871de5 0x3c0c34f86a10f6a 0x1e940e7845f0792) (w 0x1e7465c87750f62 0xec427b84f90f4e 0x34ea37fc3bf077a 0x32a2381c3bf09f2))) (q (q (w 0x1e943da81cf1a72 0x1d1e3d3879d0eea 0x1bfc27b870309f2 0xef41d880150002) (w 0xb2427c87b08dff 0x1dde27c8f188e07 0x1b23a3c4f70e8d 0x14e06780cd00a6)) (q (w 0x1c0c3bb84f90e8d 0x5400083bd0dfe 0x57c00a8ef70762 0x1dec3d246ff89ea) (w 0xdfc69d84f70f62 0x1c0e3ba81cf1972 0x1ec4171803d00a5 0x115c230845f0e62)))) (q (q (q (w 0x1a844a281570a0e 0x1d1e3ba81cf0792 0x1cc401e8d3d00a5 0xaf416482c70f62) (w 0x1c0c3da84bf0e8e 0xec43d387ad1972 0x427c83bf077a 0x1bfc0af814d002a)) (q (w 0x57e27a80151dee 0x1eb430285a90f65 0x73c1db8b9e8b53 0x1ed41b284bf0eea) (w 0x7c00a879d0b52 0x1c022d4c15f071a 0x1bfe0058007001a 0x16a2381c1cf0f09))) (q (q (w 0x16243d845a989f2 0x55c3d9877b1a22 0x1dd40e783b70c0a 0x12fc39b47478706) (w 0x2c843ba473787c2 0x3cd43d84777897e 0x1ed43bb82bd0592 0x5400087ad0e8e)) (q (w 0x16a40af838d003e 0x1c8e12487228b53 0x39ba2d4c4f90b51 0x1bbc35183c506ba) (w 0xc4c3d785091d32 0x18140ab87b307d2 0x16a43d683b10f3a 0x3c640af838d003e))))))) (q (q (q (q (q (q (w 0x1eca2d4c0150002 0x16a41c186051cde 0x16a600a815f0f5a 0xaf4164818f0f61) (w 0x1eb42d487b50eee 0x7c00a80010c26 0x13d427c815f071a 0x57c00a8f3c82bf)) (q (w 0x57e2a38166802b 0x63e2a68be51265 0x1a1205dc3bf0175 0x329c57145479b26) (w 0x16a63d08613106e 0x210a3a3c61319d1 0x1604511841f193e 0xe1c75347778c26))) (q (q (w 0x181440f8747197a 0xc4c5bd88451d9e 0x23d42d4477b907e 0x1b2c36389771296) (w 0x1bbc1ae8e1a8b53 0x14242878e991326 0x12dc25f88470ef6 0x20dc66a85a90946)) (q (w 0x126442082111076 0x13dc40487a10236 0x1dee27a88388b53 0x543f884f90b52) (w 0x16ec170873c8b53 0x1e2e309845708c2 0x9410582f50199 0x184c116853b18d6)))) (q (q (q (w 0xf7422b84610e7a 0x963f88443087e 0xe9c17ac2ef068d 0x184c5b28bb28f5b) (w 0x3be43a38cbc8faf 0x1d1e41f8605103e 0x15543a380451089 0x542d484f50fae)) (q (w 0x20fc05d8cbc8faf 0x181440f8ef913d2 0x20fc3eb850d108a 0x17c205dc0150b52) (w 0x170c22b845f16b6 0x1b1436784a10a0e 0x2f0432588b3119a 0x1e0408d84bf036e))) (q (q (w 0x1f5e42384f51072 0x9de2c482771e65 0x2f043ecc1b70f01 0x20e43f88ca71076) (w 0x14023f7c7a109ea 0x117c3f788b30d9e 0x20fc1c682771086 0x211427a8839097e)) (q (w 0x20dc3f88ca70fae 0x20ec42388090f42 0x9421c850684ef 0x19c44a586cf0946) (w 0x192c32688b30d8a 0x1aa43c081b70fd6 0x20e408d84bf04ee 0x1f5c422850d09ea))))) (q (q (q (q (w 0x202441d88350f86 0x1fc465388370f42 0x13e40a680bb108e 0x9627b85a9002a) (w 0x27c205dc4f9194d 0x7f40b1427788fe 0x211400a80250e8e 0x2a020b1c50f002a)) (q (w 0x2b6c4ec87c504ea 0x144466f8cbd06fe 0x21143098605103e 0x5401281630a1e) (w 0xe0c41f8e6e82c7 0x210a21cc025002a 0x1f1422f842b127a 0x404096812312f6))) (q (q (w 0x1dda23fc8370c26 0x19c44a582ad04b6 0x24cc20a81668a23 0xf6c421853d16ee) (w 0x17442ec88e30be2 0x1c5c363849f08fa 0x11fc1ac820b0a22 0x21041f08499107e)) (q (w 0x210a20ac4bf106e 0x115c22f88f51476 0x1264251897b0d8e 0x11fe41b884107c2) (w 0x115c22f863d1085 0x1aec1558c85057a 0x14ac37786ed12ee 0x11fc08083590416)))) (q (q (q (w 0x21041f084150a12 0x1aa20ac4bf106e 0x1e2c421406b8c26 0x252c47a8c851602) (w 0x24bc2c2447f87c2 0x11fc38b85f50bb2 0x184c2c6806b0a12 0xeba23fc4bf1082)) (q (w 0x11fc65e451189de 0x10541ae837f06f6 0x211c41b883b029a 0x940b184390176) (w 0x543bd80150fe2 0x20fc1ed40bb89ee 0x9405d8015092a 0x210c2c7878a829b))) (q (q (w 0x183c52e416388be 0x1f142158e4d04ea 0x38f4302881f13b2 0x5442280bb004a) (w 0x10e6302881e882b 0xdfc1bd8cbd19be 0x544228025082a 0x1634035414d829a)) (q (w 0x1ae28687ff197a 0x543098e3d1b6a 0x2ec0a6850d004a 0x10541bf806a882b) (w 0x2ec0a68015004a 0x376200ac4f709ea 0x32143d740258516 0x1cac0cd87a70f4a)))))) (q (q (q (q (q (w 0x1ae36d86cf0ca2 0x2ee19583390ba5 0x36020a6c00d06f1 0x1e7a1bcc13116b2) (w 0x28da20ac823010e 0x7aa23fc25b0b06 0xd541a98b4f0246 0x161621581f6892b)) (q (w 0x1e9c3d787370f69 0x1e943cb87a30f62 0x1dbc0ea88428b53 0x70c0de87608be3) (w 0x15546f18b0c8e2f 0x7243ba47378442 0x1bfa3a3c7170eaa 0x117c55646ff9112))) (q (q (w 0x224a3c5cec90eef 0x1e2c4da87d787c2 0x1344433478b810e 0xfa42d447ef8eca) (w 0xfa63cf86050f66 0x1dea2d4c4d11065 0x1b6c32889079d92 0x115c22f8a4092f7)) (q (w 0x13043bd49978c26 0x58c4bd877b8a0e 0xa7c00a87170ec2 0x1c5c784890682c7) (w 0x20dc14f80150ec2 0x2f8a4bdc4f70f42 0x134442389b386fa 0x543b0897b096e)))) (q (q (q (w 0x95c029497b853e 0x210c39e82e3132e 0x1dec22b845f08c2 0x22cc367897b197a) (w 0x1c5c0ed8163120e 0x13dc3d088370ec2 0x14e27c829f002a 0x1d7a0b1c53f1081)) (q (w 0x13d442c42578b52 0x1d946488a908b53 0x1fbc22f88c08ef7 0x26a2483c5030a0a) (w 0x6f43c5497b8e4e 0x16246bb478b8982 0x21c64549978b22 0x26ee22b80b09353))) (q (q (w 0xd6425a80311499 0x6644728906937b 0x1d3a472c4f302d6 0x31724f4c86508c2) (w 0x27be39a8ac70062 0x14ca4f8c45f198d 0x118467a4a238a36 0x9d42c04a2f8d9e)) (q (w 0x2c0038d8a946f 0x29a6546882e9483 0x12c425a840b09b9 0x2a9e2f08c5894e3) (w 0x117c28385c90d9d 0xc06091830095af 0x14fc23682cb0b5d 0x2b8e018823095bf))))) (q (q (q (q (w 0xc5e57d83171619 0x14d2579c2cb17b5 0x7b42c04afb84a2 0x249e49382a8961b) (w 0x2d3e3b784c110e1 0x2d663af84c11049 0x2d6e3a984c10f0d 0x2eb6044817f0351)) (q (w 0x37d25d9c13916d5 0x2f7a4e6c487139a 0x1e44334bb582f6 0xa740364bcf8ea2) (w 0x3de27a80f6853b 0x37325eac29f1c49 0x16645fc4be58252 0x301619e8ec497f3))) (q (q (w 0x11d250bc4f7142d 0x168c75844758b26 0x31663098ecc986b 0x1f2262ec6131a59) (w 0x13e45d647c98326 0x2c462cc8b10975b 0x35f2461c0eb1185 0x16746e24c5f8b36)) (q (w 0x32a62d08e9298c3 0x274a663c6131ad5 0xcc46b449d39ace 0x1526289854899eb) (w 0x376a2f4c2030bd1 0x81477a4d2d851a 0x84e1c082129a73 0x387a6b2c1bf1d2d)))) (q (q (q (w 0xe0439b4d69837e 0x35ae1028e8e8e6f 0x1926bbc4e90755 0x166c50b4065838a) (w 0x35f62ce8d96942f 0x1cda109c1ff0425 0xb846b5473783fe 0x35ae2308c8485c3)) (q (w 0x7b26c2c05d1661 0xeba6c5c1390266 0xa446ec4d9383de 0x365e29f8bda8523) (w 0x2c26c2c0091b09 0x36f43d74db587ba 0x36f6302873a9b6f 0x18143af4dc18e9e))) (q (q (w 0x2aca6e6c7711b8b 0x252c6424ddb8216 0x6ce0d987549bbf 0x118c6424ded8372) (w 0x384e741884a9c0f 0x2c00681eb19a1 0x16744d14e1b800e 0xc2c0f749a38432)) (q (w 0x209425f88269c3f 0x38962ce857a904b 0x1db43c78ddb0f5d 0x1e22718c86f105a) (w 0xf745b14e338362 0x1344236872c96c7 0x391613382b69c6f 0x1cc2504c1ff1411))))))))) (q (q (q (q (q (q (q (q (w 0x37b40d98775038a 0x15e02b88228367 0x19646bd84bf1bcd 0x1dee3bd87a4838b) (w 0x32aa2d8c5b10f3d 0x20b26f6ccad0c0a 0x393644a8e478c0a 0x1cc270cce19104d)) (q (w 0x365e3da87a91b2e 0x226472cc605105d 0x21c425f887c9cbb 0x18144194e619136) (w 0x2092739c89d1cdb 0x386473984bf0cca 0x36be1858dae8ccb 0x39de0a180e91aa9))) (q (q (w 0x239273dc2631bb1 0x345a472c4870856 0x345e6e582b716ce 0x29c2728c08b1ca1) (w 0x267273fc48b026e 0x117c6424e85826e 0x3a4e1ba88ce9d1f 0x1b843e287010eb2)) (q (w 0x1f141ba87589d2f 0x3abe0ed80cc9d3f 0x1cf2758c2490461 0x2b3415641d383a6) (w 0x58c2fb4acd854e 0x1b4c35188cd1216 0x33f20b1c5070db6 0x1d7a75accc103ae)))) (q (q (q (w 0x29da75bc81f03aa 0x29b2761c30d14d6 0x1ee2762c30b026e 0x3b3609189d912e2) (w 0x2ae2768c1d91321 0x23462f4ab9812a 0x29ae53587b89da7 0x3b5e1d583bf1aa1)) (q (w 0x2cc2609c26f1825 0x3b8656a8edf8856 0x332c099813d0f8a 0xf6c238840e9dc7) (w 0x103e2138d910952 0x1e840008dfb106d 0x103e046840e88e3 0x1cf4080883f08e2))) (q (q (w 0x614000853f15e6 0x1d8426887c50286 0x1e2c51e883688e3 0x4dc07480ed1072) (w 0x210477187a108e2 0x2972238c0010ec2 0x9d421584a99676 0x61423887c51d86)) (q (w 0x166c513478b8f8a 0x20dc0c183a9084a 0xc2c762883915ae 0x3b0c28788450f16) (w 0x1344420853f08e2 0x11c63b08d6f0ec2 0x48c3e281851dc1 0x3b4c41b478b8262))))) (q (q (q (q (w 0x2bcc39e883915ae 0x28f642288410a7e 0xf446c88b902c9 0x9d41d58ed706fe) (w 0x1e2c41f87c5147a 0x210429f8af30e7a 0x43c58ec31d9a 0x6140c187c48f17)) (q (w 0x2ee456f478b8f16 0x22e6000873d08da 0x354251ec37f1d35 0xde2134ced704d2) (w 0x22e4134837f007a 0x20e476687c5030a 0x20fc3c584b7097e 0x1f643d0403d9082))) (q (q (w 0x1f660d78d730f17 0x1f6445ccccb0f15 0x1cb201ec471007a 0x14fc4678af306ea) (w 0x1ebc1ba8d6888e3 0x11c6238876d0e96 0x24643ecc8b30339 0x2b5e164845f010e)) (q (w 0x1d5456b840f0ec9 0x40446783750ed6 0x2b5c20788609773 0x11c45dc88850f5e) (w 0x3c141d88f0688e3 0x26625dcc03d0002 0xc2c1d48d518762 0xf41648bb91d2e)))) (q (q (q (w 0x60c74b4bb98002 0x2ee60008bb9030a 0x1cb448c80750fb1 0x1f6626882c91c6e) (w 0x2b5c3f7876b081d 0x4f43ecc7550fb2 0x61408084d10d06 0x69c04481de9c6f)) (q (w 0xf9c1ed4e97835a 0x110439589189d37 0x3a6c3f7845f010e 0x1dac1648e970eaa) (w 0x1a0c25983dd09a2 0x1d6471b8185096e 0x2ee426886831d8a 0x1d4a5dcc03d0002))) (q (q (w 0x2ee471bc1cf03aa 0x96c6394bb9807a 0x3a5e1d783a918e7 0x2b5476bc0091dbd) (w 0x2ee4770c1311dbf 0xa9c6d686729dc7 0x35441d54dad84b6 0x36b61ac820b1b5a)) (q (w 0x416488cf06ba 0x36b2775c03d1dc6 0x3bac442826906fe 0x401e82c91dc6) (w 0xc2c0f648859772 0x35446d6c3ab0752 0x401e82c9110a 0x6626a8c185110b)))))) (q (q (q (q (q (w 0x4044d04ee39e12 0x60c0c086df1dc6 0x2216442816b1aa2 0x2cc456b842710b1) (w 0x4c40948ad50f4e 0x12a256bc0090202 0x12a60d6805d00b6 0xdfc0af8a3d03b9)) (q (w 0x14742158a5c82bf 0xebc4e5815f04d2 0x2b5c76184a904ea 0x12dc5dc803d0002) (w 0x24920afc885097e 0x236c64044a98262 0xf241bf869906a2 0xec41df825b1bb2))) (q (q (w 0x36b41d78dc910da 0x12a44d0830b1d8a 0x401e82c902be 0x57e44284bf1772) (w 0x61425481831341 0x2ee444284bf02be 0x2ee46b9877482bf 0x57c0e181cf035e)) (q (w 0x5f43ba4351807a 0x19060948640910b 0x1dd4492c1790e1d 0x73c0e18351110a) (w 0x2ffa01ec03d02be 0x1dbc13a83ab0762 0xde20afc03d1086 0x3b5c1ac8eb111b2)))) (q (q (q (w 0x2224134837f1d86 0x57e01e815f1dc2 0x1dba1a8c8bf0791 0x36b41d88bff1d9a) (w 0xf4421815f0e02 0xde60c1870082bf 0xf40af8885830a 0x117c66a8aa8807b)) (q (w 0x1cf40448c5f106e 0x4420853f15e6 0x57e09e801f0202 0x1d4a45fc6051129) (w 0x233c1ba875f1642 0x2c843c74a3d8592 0x57c1648a3d105a 0xf4000813d0d06))) (q (q (w 0x20dc65389f082bf 0x1344579873d081e 0x21043b087a10a7e 0x1f62207c101107e) (w 0x103c238810109a2 0x24000815f0286 0x3b4c1f4415f8202 0x2c8439743e99b2e)) (q (w 0x11f455d440f8e76 0x12fc215847189e6 0x4040af8131003e 0x270c1e4415f807a) (w 0x1a8c4ee88ab1082 0x33c428286db0daa 0x6b4044809d1142 0x1f6640085ae813b))))) (q (q (q (q (w 0x234214859b08a1 0x117c0b8806a9003 0x329c41b85030f02 0x18144228df51da6) (w 0x1e8441f8af30e7a 0x22ae302884480d7 0x1ac25f801f1bea 0x20fc420881f0a7e)) (q (w 0x208c590878480d7 0x117c207880113e3 0xb2457987d908ae 0x121c4f7440f8a7e) (w 0x7c4f7c4b10966 0x420784b7097e 0x28f64e18998881f 0x121c45f4abb8592))) (q (q (w 0x12dc25f801f0962 0x1ac207882d1576 0xf4000815f013a 0x35cc539872c80d7) (w 0x57e0e98760813b 0x1e2c0d78d7314e6 0x75404e877483a7 0x74c0e781d70386)) (q (w 0x7a035c06b035e 0x1cf457984bf0866 0x211204ec133012e 0x23741ae860516aa) (w 0x20dc0ec845f0ec2 0x4cc0d6809d015a 0x1f1440f800117be 0x4c44ce409d8a7e)))) (q (q (q (w 0x12fc268801f0ec2 0xc8442241d3896e 0x1234422440f8c0a 0x322420f860509e6) (w 0x74c2078ca7106e 0x1f1440f8001013a 0x6bc5ef878a813b 0xf442087c5013a)) (q (w 0x2f1c4d0409d80d6 0x12dc25f801f18ee 0x3c5aa8dc083a7 0x25c0ec8764881f) (w 0x2f940d381ad081e 0x1f641ae837508be 0x14fc16488cf15e6 0x37342448b78881f))) (q (q (w 0x74c00f8c771342 0x103c25b84bf09a2 0x1d941908dcc83a7 0x109423843219d3e) (w 0x40409184a90f9a 0x7bc0f58356881f 0x10942cd8ad28867 0x23fc55dc50f117f)) (q (w 0x10740ad80cc91ff 0xfc118824b15b2 0xf6c1ab83ff01ea 0x21946fa830f091a) (w 0x208c42f87410c0a 0x103c21988ff0166 0xdd422b845f0642 0x233c57987d906ba))))))) (q (q (q (q (q (q (w 0x40e9853f0592 0x12a46fa8dec83a7 0x1f6c0fb81f903f6 0x134400f8e850eb2) (w 0x74e0e984b7097e 0x12dc25f8bc7003d 0x1b843028895147a 0x1ac01e81d3105a)) (q (w 0x74e000809d0592 0x1d6436f8641034d 0xc845ef87748643 0x6bc0e781c303aa) (w 0x1ae035809d03a6 0x115c22f8801106d 0x1a2c0818376813b 0x7d4329819b00f6))) (q (q (w 0xc8c16282c10ca2 0x58c3ec8acb0db6 0x1cf404e85071646 0x1f0c41e883515e6) (w 0x1d8204ec8410a7e 0x12fc268801f1742 0x5fc3d0809d096e 0x419e8605108a)) (q (w 0x7a04ec81f02d6 0x58e25b84bf0962 0x117c1ee80b1106d 0x176459188ef08ae) (w 0x21142eb85d50a12 0x3a407881630c0a 0x207c04e87c501de 0x1d8204ec8410a7e)))) (q (q (q (w 0x6ac3c081290392 0x2743c58059035e 0x1f140bd878a8393 0x1d5204ec09d0392) (w 0x72646783751dc6 0x7240988ee307d1 0x1d020e4c2c90202 0x3ac406541d397fa)) (q (w 0x7240e9835915b2 0x1f641ae845708be 0x5ac29f88cf15e6 0x1640bf80550592) (w 0x1ac000803d013a 0xf404e82c9147a 0xf6a02ac06b0002 0x1d546e688e517c2))) (q (q (w 0x72608081310ed6 0x12fc268801f13de 0x1ac0bf8055096e 0x2f940c34055807a) (w 0x5ec21941d381d2 0x17646da88ee8643 0x2aec2eb85d50a12 0x61c07780f113e2)) (q (w 0x115c22f81d30642 0x233c3ec835d06ea 0xb2451e82c90a7e 0x31dc4d041878002) (w 0x12a43ac41d382f6 0x121c01a432181d2 0x7c190816301e2 0x1540c384bf09a2))))) (q (q (q (q (w 0xd601e806b013a 0x1640d581290ea5 0x5ec38740558eea 0x70c0ea80550eea) (w 0x27401a81af039e 0x218a01ac03d00d6 0x291424f8ed307c2 0x1e443678b210d86)) (q (w 0x7c730847d0a06 0x22642158a4f09e6 0x20bc42180010c0a 0x15601a8893007a) (w 0x2ff462f8df907b5 0x20bc30288991112 0x27604383c080d7 0x39840e48a691499))) (q (q (w 0x1a645be809d096e 0x218c043819b1166 0x1ec43c883b700d6 0x1540b5805902fe) (w 0xd441788430002 0x15c430a4055807a 0xc3c24685d709e6 0x1c0441786051132)) (q (w 0x257c1ae835480d7 0x17543c885d9076e 0x3c40b186051132 0x1c0403580ef01d2) (w 0xf4417884300aa 0x73c3c8403d806a 0xd601a8843007a 0x2a0201ec6e308d1)))) (q (q (q (w 0xd202ac59d04e6 0x4dc3dc40359a82 0x27618583ae80d7 0x1814411416384e2) (w 0x73c0e18774830f 0x2472190c78b0393 0x11b46b043238136 0x3b4c04f87511142)) (q (w 0x39421abc84718be 0x1d4440283778b3a 0x358415e82d50592 0x1e541ab886708be) (w 0xd5e4238edf1066 0xf06212859b07f9 0x25141e08d3310cd 0x3a5c1e4806f0d42))) (q (q (w 0xec40b188050592 0xd5c38e8dad0616 0xfa601a889b108e 0x219c69989b11681) (w 0x1234279841f084a 0xd5c38e83e91ce6 0xd444b889b10ea 0xacc10c826886af)) (q (w 0x1d44402808b04de 0xf2415e82d50592 0xec469986db0d46 0x22445b688671e0e) (w 0xfa43fd8e7287d3 0xff60b18ec487d3 0x4dc1fe8df51ce5 0x22441ab83e90e3a)))))) (q (q (q (q (q (w 0xd5e01a88471136 0xfa60bc817d0e39 0xd40c181850e39 0x1aec4c443fd86ae) (w 0x103e1648087190a 0xaf429588b10791 0xaec15b85090416 0x103c402859d1b56)) (q (w 0x219c22f83e11666 0x1fa419e887518be 0x2392207c897111e 0x36845fe81010262) (w 0x103c24383db1bf2 0x5fc3da8795076e 0x2244030805900be 0x219a030c8471136))) (q (q (w 0x66c03780870782 0xb241e486991166 0xf046a088048783 0x236473f43c1908e) (w 0x1e541db83c1178e 0x18438e89af0f6a 0x5ac1fe88331ce6 0x211c44d889106ae)) (q (w 0x73c3ca4061806a 0x18601a884700c2 0x364a1abc30b14d5 0x17a21e0c16304e2) (w 0xff64cb86f3051a 0xad2207cd950e9d 0x10ce2cb82dd0432 0x18c320c0091661)))) (q (q (q (w 0x36b2031c75b1b5a 0x335441b465397e6 0x12640bf81d28d17 0x3bc07885d683a7) (w 0x1dae5a880608dc7 0x1e2e0eb81d50e59 0x22e40be81cf1249 0x20060e7870e8ff7)) (q (w 0x1cf2402c8ab103d 0x7362268781039a 0x18c3ad805b1239 0x9de241827680c7) (w 0x143a241c1371be9 0x166c50b8ad307ea 0x1d521fac003084a 0x39ea450c7b11d26))) (q (q (w 0x22ae15c82bb049a 0x28456381811239 0x22c609f8005044a 0x113c1ad81290715) (w 0x7ec0fb81eb03de 0x146c28e85b69173 0x23be09b8c3e91cb 0x255a1fdc40d07f5)) (q (w 0x23e247fc90b0592 0x7c462a48f99446 0x24961f88b4517da 0x19024abc2c90b55) (w 0xb545b84989884e 0x27c61ae8d8c93df 0x2daa494cc051251 0x4ac55c4a238276))))) (q (q (q (q (w 0x29ae2628764947b 0x1ca2508c1271421 0xa540364a818d46 0x2aee06480cd052b) (w 0x1c02569c3eb113d 0x12b256bc17902fa 0x291c4044ad98812 0xac01384b295e7)) (q (w 0x20dc0eb87409663 0x6c43d04b4590b6 0x1d4a5b5c7810ec2 0x4ec61e4b798376) (w 0x2ee61b48c389743 0x1e4517ca2f0a09 0x7443a24be588c2 0x2ad20e8c78b0ed2))) (q (q (w 0x388c531478b8ab2 0x5a627e816894c7 0x2fce0de81091bf5 0x3a5bcc1b516f1) (w 0xfb44894c0580f2 0x1e240da87a8987f 0xae262ac3211076 0xb7c23a4c5f85be)) (q (w 0x284e2c48a1288eb 0x32063d2845f0f61 0x2e1a66ac36d0c3d 0xb241e24b87827e) (w 0xedc5af8ab29aa3 0x7440af883a96bf 0x746381883682bf 0xf2a381c90f1085)))) (q (q (q (w 0x117c2f8490f888a 0x1d540e387749b1b 0x249a5b5cb6b16f2 0x98c3934b7984b6) (w 0x13f451e4d93860e 0xeac6c983a8947b 0x365e4dc892a9b27 0x36d62d0821d1d71)) (q (w 0x754711cb9d1699 0x20dc431880d0eca 0x94415a4e7b90b6 0xaf41d88cb49cff) (w 0xd9453a4e85878e 0x3ac60df8b4894eb 0x3ae644982111031 0x29d24b3c9671d8d))) (q (q (w 0x19d2766c69d0a7e 0x1cf45ea846300f2 0x4244b34ed39086 0x3a1674283ca9dbf) (w 0x21f20e8c1d110b5 0x1bda770c791039e 0x145610485150d66 0x32a359c5091db5)) (q (w 0x93437c447788ee 0x1be66c3897a8def 0x17e5dd805f1b31 0x3822318c3b10c61) (w 0x218c0cc897b916a 0x24fa76dc8370f4a 0xefc7024ee38762 0x341409b81ec9dd7)))))))) (q (q (q (q (q (q (w 0x33641aa4ef186b6 0xd626a1cd431b12 0x184c6a1821919b6 0x7bc01382ba9a87) (w 0x36a2779c30b069e 0x22ac0004da9804e 0x3bde15b80009deb 0x24a66f589290f39)) (q (w 0x26d2018c0311b35 0x3a342dd4d9b810e 0x25a42524ef98b16 0xac010841c9df7) (w 0x203464e87a49dff 0x327440b4f0590b2 0x8ca783c86f0f5e 0x37c44374f0d8052))) (q (q (w 0x1d0a6f8c7a7101e 0x1dc0ce4e2f9c5e 0x2d8e5b184409e1f 0x3c4e03b82d5127d) (w 0x3c5626484cf0d59 0xd7415e8ca90001 0x3c5e1e48e09078e 0x3c660b88e49189d)) (q (w 0x211278dce49078d 0x21c2204f1d8386 0x3c864dc8c9e9e3f 0x66a2b0cc650ac1) (w 0x13d44774c6582e2 0x306e2cb8c1a91df 0x672791c24d1411 0x240a14ca19942)))) (q (q (q (w 0x1ddc7634f258006 0x6c11c8c448eef 0xaac15480d9009e 0x19444bb819d0336) (w 0x164c5524c45863e 0x6c0278624954b 0x66c15582a901b2 0x21c45988db1d8e)) (q (w 0x30b62c78c2c8037 0x2d1e5a382971549 0x3c9e00287351499 0x1522794c58b080d) (w 0x31141e445498486 0x662622c6a30796 0x34e081814901a6 0x11be351897708dd))) (q (q (w 0x1bea795c1cf0f25 0x2112796c1270242 0x5f45fd4f2b9e56 0x3cae795887e97f7) (w 0x3cbe2ce82711469 0x2eda798c06f0002 0x19440ce4bb788be 0x141c22f88649e67)) (q (w 0x3cee5ce890a9e6b 0x117c5974f3d86ea 0x177c33e82fc965f 0x3d0630386788cfb) (w 0x3d0e208840b0161 0x2272456c2cb1159 0x12dc51884bf1d9e 0x23844224f4590fe))))) (q (q (q (q (w 0x23860cc88b30d9e 0x8641a98ef306b1 0x34627a3c59d04e2 0x34664468cab1b12) (w 0x40449f81a10f65 0x1974422806f0762 0x336c7a382bd1206 0x350c68c89a30432)) (q (w 0x6861388613111a 0x1d3c42281bf0f65 0x3d1c16d89030136 0x6844d1821919b6) (w 0x184c1388bab1a32 0xd740378f1a8343 0x184c10c8a090572 0x34665ff889c8cbb))) (q (q (w 0x3c6e1bd837d0ee2 0xc041f0871f0ee1 0x317465486fb112a 0x18843a78e511e36) (w 0x271432e8cab1e8a 0x13dc4328613108a 0x21fc78e84f510e6 0x1ecc418879302e2)) (q (w 0x143a32ec1a109f2 0x163415a8e25044e 0x1976309865d04ce 0x317630984e11d19) (w 0xaf43c98b211089 0x3c8c62e8cab1e8a 0x13d4439887f0cba 0x3b5a0d0c1a11062)))) (q (q (q (w 0x1c94536465d89f2 0x394611289028e4b 0x3b5e61a809f03dd 0x3c6e18580e9075d) (w 0xaea7a3c30b06aa 0xd3c6c482b5147e 0x58a51fc59d04de 0x28d40054f498306)) (q (w 0x10fa7a5c26f19da 0x17647214f4d8d6a 0x3d3e1c083549c87 0x20ea517c461145d) (w 0x4d43e2405380a6 0xdec1aa4f518276 0x184c1158b069ea7 0x3d5677d819e960f))) (q (q (w 0x543008da709b5 0x15642dc82dd049a 0x21c77a4f578c26 0x2f2a77ac61300de) (w 0x2b125e5c6130ab2 0xbde17b8ac582e2 0x3d662f38e950bfd 0x3d6e1498299019d)) (q (w 0x35e600580071af1 0x306e6bc82671835 0x3d761c383851bb1 0x17f2631cc630a1d) (w 0x43c4044f5f882e 0x11145794f618ec2 0x3d8e0dd8ec895e7 0x1f8a7b2c9210bf5)))))) (q (q (q (q (q (w 0x25244f14f6782d6 0x216c5a282d90fea 0xb8420384570e82 0x20dc6ee858f168e) (w 0x2c5c2f38ae90b26 0x256a203cb5d06ba 0x340058007164a 0x101c5028b471b0e)) (q (w 0x2c5c574851f0bce 0x23945058932880f 0x1ca43c4495b8b2a 0x254a592c83b104e) (w 0x359c1d881d7057a 0x20fc43c898d0e92 0x165422b8473140a 0x17ea3a4c95b08e7))) (q (q (w 0x256e42f89539416 0x282e2cb82d9196d 0x21943028c9b1045 0x37744ad85e10a1e) (w 0xf6a4adc78b1366 0x1d244ad4b4790be 0x392c339495b880e 0x9c43fa8de1054e)) (q (w 0x34f4411885b168a 0x19c30282bd08ae 0x2d1c432825b1426 0x162442f83130de6) (w 0x17844a94b458b22 0x256c42f8b450a1e 0x15fa203c4070e92 0x37742c6892f09ca)))) (q (q (q (w 0x1744189837d04aa 0x1d264c989b70bc2 0x1a641e581d510b5 0x378416482a711b6) (w 0x208c12d82710fea 0x314a4a9c7650c0a 0x4241a087a50302 0x71c34c896312ba)) (q (w 0xb241d88785078a 0x38943fa8baf1bc2 0xd74714876512a6 0x219430288231632) (w 0x157455a8601101a 0x101c43188371bba 0x208c42f83db1632 0x254e3a488650c0a))) (q (q (w 0x9ac1df8d770afd 0x2194302882312a6 0x33646ee49538e92 0x18241ed8a7b0bfe) (w 0x258a4adc58d10be 0x208a5a2c1090376 0x1d24432860512b6 0x27c42d5495b92a6)) (q (w 0x27c634c86fd0796 0x37844d98a8b0521 0x7444f888db054e 0x9c43fa82c90c12) (w 0x254c2c1895b04b6 0x1d2443286051046 0x101c431885f106e 0x1bf46f08ce292a7))))) (q (q (q (w 0x160c2c685ab1b8e 0x1e6a4adc50910c2 0x149c2818de10706 0x22bc4a28df710b6) (w 0xf1434c86a103a2 0xb244ad8d110762 0x143c2848861106e 0x35023cdc53d06ba)) (q (w 0x3a546c389e109c2 0x167412a895b9a22 0x1a8c0e883ca9367 0x26cc2c185ab0e0a) (w 0x26ce29e835d106e 0x216442d84c108e1 0x139c26f8de50376 0x1d942ea87a51bee))) (q (w 0x38a4194880d19f2 0x15ac2b68d871b8e 0x95428785e10b1a 0x26cc15e895b0b3a) (w 0x298c3cd87f50b3a 0x264c4db85e104aa 0x218c41b89530a1e 0x79b880e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,14966702233),(11,117660227911766),(13,8377647825138995449960361045000223),(14,1085497268072161446),(15,14362820694),(18,1026919682966642856),(24,109413756493959),(26,614090803521227667738425499745),(30,511804786735002196602422955491146026328098),(34,136905507004598),(35,1433759),(41,122607827943471),(42,15168037003),(43,133054732910670),(47,1094478076094898315),(48,74962256289212361784475745),(49,4908892826287560379854581924978822),(50,386577385510921004679042050606237191643142),(51,9187564047075276095689),(53,968376736504135827),(61,122406174417886809864421391),(78,842273747041992851),(87,927837191354318991),(88,13960339654),(91,1040455773703315625),(93,133605830926517),(95,1085497268072161425),(105,708186330525489717430808944659),(109,68623707732133345900019043124610875426),(110,282270278373146871828672757766),(111,1085490119702847633),(112,7969822201140747640968),(113,12080865429),(123,133605160050823),(124,123615100178952994481725446),(125,136125575894832257351907518491613175422997),(130,13097638680886774136866),(131,1012654900665982928595003260938),(143,16175104176),(162,963870386017198219),(166,8412544060560386654376),(167,36573585103541737924001824),(171,14965915678),(175,10201727009),(177,842273747377537171),(180,1040450275608092807),(187,163425615864559321056148537350),(195,113262180851790),(199,1121530463808970980),(200,133605830877331),(202,1967611635298214628990811881299983),(203,2089306092920087586909012038434833),(208,1089993717652512882),(217,86871620321313),(220,79167052046361),(226,9150548929847785488473),(228,86867928686625),(230,9664471073),(232,13825064993),(233,968374535870177414),(240,1445722007349682208),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(260,23757471843),(263,2089335797133173826439968242941962),(265,1121515066954801321),(266,927820694585745436),(267,10847144907794660253702),(278,71939609680754869359984774),(279,1035927981531660455),(280,1035923583082487942),(281,1035927981128999046),(282,1035927981531652230),(288,11843201539279130247199),(295,1932106369059119136),(299,9150422813660022513722),(303,16175055023),(304,1342104577746755594),(306,601694174053664785228046057536),(308,8412557571358463312011),(315,19109680895795185690677187267669344262),(319,1103507265045233832),(322,25942769221037435847080815516898551768567796441114),(323,36574286156377732552261664),(328,1067478468093370536),(330,11879424138),(334,15905955978),(336,108202698242195238399959087),(338,1121529912375025817),(368,1121528814339727505),(372,131953275027600),(373,6288294749438710112992674367979542),(378,1396214294466838550),(379,284752505349182113926925770781),(381,11289920813158069854226),(382,11289920815357093109778),(384,828762948898070675),(393,136905506963638),(394,1089971177462849682),(395,599232499111769452597506064552),(400,10603995169),(401,7932924206644854997131),(413,16624574905800796888285198),(424,19647258394225192691089440),(427,69520134534379144305860742),(439,132507124908255),(443,96768768483467),(444,8855279413732316332144),(464,106394327382951211756339232),(480,6899906538516784431238),(491,14794739153262386675778),(495,3579060206902842753046),(498,1085489570417098953),(500,9150427321111833264248),(501,127008895590599),(506,8929156479064548163719),(509,1049465170840576134),(510,9150675064176080535726),(515,136905372663886),(519,73148904205551995882192912),(522,7600896314764337471503),(529,181424519471114),(537,1085468127255675049),(538,14905428604010761609222),(540,12483190848),(541,12618099930801560543254),(546,1116992773347090489),(550,79171347292193),(551,828762946549137542),(553,8781618567368733237383),(564,113652751966364216383176756),(567,1072111387911702669827462397966),(568,549706433878633453079281008662),(569,16174948559),(570,1085494517279613073),(571,594273485916183028096438468744),(575,71635164107590728847581198),(577,1094500068206502035),(578,1522279351851835410),(586,828762948696744074),(596,6752197464743073595478),(599,133605830910133),(613,136349643120727),(645,96218408804491),(647,16242229475),(648,1004414329884655786),(650,513470287548350508),(651,69823805015486530030190735),(674,8781690634857973473415),(675,1400667318371532822),(676,297137347494716231541116469282),(677,2434166482744992868098160277864488),(679,34156139337725794375295008),(687,1117024664621465768),(688,72544146395566073649102998),(689,614091106047893552814687387848),(690,74962256325246109491724454),(691,15906660574),(692,34155069304946488477171729),(706,111611772813446),(707,32946918275615548856664098),(719,69823804979453883109982342),(724,122609371627598),(728,133053390503966),(736,130856850415789),(739,93696068076206599713513494),(740,124825834094778407486939215),(749,13872496542212319518776),(750,8191183131674529751187),(751,1675403390463148084),(756,1117025764669620397),(760,1080947480969617441),(771,26106282042),(779,14351864145614343323654),(780,87421577379936),(781,237501021880352),(782,14647012050793696149510),(783,14315123789751604543522),(784,3579064710499651502097),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,1508763056686546982),(789,3023169),(790,3514655),(791,3547451),(792,57127316186261854995341326),(793,9187500967539139477657),(794,601708682786989298892510929030),(795,3481873),(796,1026924631440031898),(797,3547409),(798,16174940336),(799,3547417),(800,8929224048454000926859),(801,12618036865563303231567),(802,3416349),(803,828762948495417479),(807,1121530462063755417),(808,3547423),(809,6936818045462168944774),(810,14647165183078376472610),(811,26576044090),(812,963869287847886934),(813,26844479546),(814,1089988770118492299),(815,1445717609303105568),(816,75264487744095128357609640),(818,1117025762857664601),(819,11031603344631304355874),(822,3023151),(824,3481903),(826,34155991687194967395319822),(827,282280554095039643588122443794),(828,14315123807345938333762),(830,35365286459710967164330002),(831,1589801458478759958),(832,113643491624268673533354039),(833,136353804386393),(835,3547447),(836,13208332681419566997542),(837,1035945575864393792),(838,34155733428283682555559965),(839,3383611),(840,3416379),(842,13872496542762075086873),(843,80273610948675),(849,3547457),(850,3187043),(851,34458075653734221088358466),(852,27381350458),(853,72846193351496097525465233),(854,15052993570294320398402),(857,1589895470011703334),(858,3023183),(860,24181431311140196295327758),(861,3514703),(863,3318099),(865,3383639),(866,3449175),(868,3514711),(870,1116992767508553756),(872,8523395679932774531207),(875,4169450606599229530144),(876,999886538786586657),(878,3285347),(879,711649014735487006),(880,1035908187906162790),(881,133605830647955),(883,2941281),(884,2941263),(885,31435871654542306642878486),(888,9150512902143969075257),(889,16175087786),(890,927820695659610193),(891,9187573055373639557289),(892,9187573048773214306472),(893,1089951383434608754),(895,1080962878159519856),(896,1080944184179867760),(897,131948912025659),(901,222109201236019),(903,80273610948636),(905,4464634536726706454560),(906,3449191),(907,83569393541151),(910,1116972981198831736),(911,3579060201952221806617),(912,5829855740962542395422),(913,126455515504777),(914,8486326530506415587471),(915,1026919683100868776),(916,11806208973589243494429),(917,3383631),(922,1035943925054292115),(923,1121523313292009641),(931,86871619936289),(932,9187573047676118876238),(940,684627416971264024),(941,103366643761311),(949,9150621010532305518689),(955,279803768576604364068803043350),(956,1445717610041311280),(957,708163969013848118374596984864),(965,1121528812863414441),(972,34156139261156903793066016),(973,1121522765549649998),(982,93698687838172068329078806),(987,87971601793166),(988,842273746773524627),(990,4503145590547870250863577975439414),(992,837749804301860922),(994,80273610948672),(996,1004381884895191055),(998,927821796849270862),(1000,64684431147823790921138262),(1002,80273610948704),(1003,8855473044873370263623),(1004,34155991763778153507848224),(1005,125903880405126),(1007,1544778107864006670),(1009,23879015370781403396653070),(1011,16175128798),(1013,8296213655892576140887563882962958),(1015,9150512885652569923662),(1021,6899798441129268748321),(1022,1121529912375042229),(1023,133606166421685),(1024,5387070839945555353633),(1026,16241868864),(1042,963872582959571002),(1090,1080966725309087856),(1103,133605160050886),(1104,39880044870635198900265773264640671774),(1105,12322934001327489499206),(1106,15302598865),(1107,8781650092016033931406),(1108,9150233644884560453681),(1109,589328374371474593181169139854),(1110,11142342353119804121105),(1111,3383655),(1112,8929192506212366934151),(1113,3383583),(1114,2629919),(1115,1445673074652561430),(1116,9150409306712719835270),(1117,31435871654537908059422734),(1118,1117019159009239136),(1119,1017927327722881162),(1120,1117024659184681049),(1121,103366643605651),(1122,1589806406348177440),(1123,2941215),(1124,1292568830941724704),(1125,102816283074587),(1126,3449209),(1127,299615645461891771489036132384),(1128,12550774938),(1129,36574286156377732283760672),(1130,136354006179992),(1131,133606233923782),(1132,125358889951385),(1133,3383599),(1134,299615645461932312132019552281),(1135,36574286124865180886564896),(1136,4908625403732359422215206635520022),(1137,13872496542763753201752),(1138,132507124932816),(1139,1589788262728384526),(1140,3088695),(1141,1950141653927059482),(1142,36573843430029008950460454),(1143,8486470661088258187398),(1144,589316285113278448538689577094),(1145,136904835916004),(1146,3481959),(1147,100617260703894),(1148,74962256325246109492125894),(1149,1508768004556062768),(1150,125358353014929),(1151,34154552733070276633559054),(1152,1094477526137757862),(1153,102816082608270),(1154,11142297321521979711530),(1155,106394622792125097779666976),(1156,103366643761179),(1157,11806425149669892284448),(1158,14206428078128464511811598),(1159,96723215973969593341706272),(1160,770202401591640094),(1161,8412715214939620581511),(1162,10604380193),(1163,111225640025567413313937456),(1164,1020099166546597742856454406176),(1165,1094477525801844870),(1166,968374535870169230),(1167,11437526296992653131814),(1168,70428415494743934782554318),(1169,999917328803635350),(1170,69823657410009292784877702),(1171,14508844018487257410519054),(1172,963870386419859479),(1173,10551974489564368805902),(1174,837771247731761298),(1175,16375980203),(1176,2629947),(1177,16175136976),(1178,8781690634856899731625),(1179,9187564043226314105007),(1180,1121523864993988761),(1181,136905506832562),(1182,132507124908234),(1183,19647258394216945615552526),(1184,1121530463808848073),(1185,963850593868234838),(1186,3514721),(1187,2892097),(1188,176478126473248),(1189,3481935),(1190,24181431311148993462222862),(1191,3449143),(1192,157786428801056),(1194,8781690611216795689130),(1195,13577312604388730609711),(1196,1876154),(1198,3383607),(1199,36574286084320138514333728),(1200,240186664156269352916145717279),(1201,19647073926779507122053142),(1202,2810167),(1203,195611453197918226425913270294),(1204,2810143),(1205,1292581477405999126),(1206,3088727),(1207,10588822942266880737311),(1208,1035929630799093894),(1209,1292563332980850710),(1210,819735405792378934),(1211,3547439),(1212,26599578134329822517215302),(1213,10588940040805330313248),(1214,1117010367546572857),(1215,1040432131183337622),(1216,1117010367546597430),(1217,2892119),(1218,9187573042176412975271),(1219,136351656443961),(1220,8929224048454336471179),(1221,103366643761291),(1222,1876156),(1223,87971601784979),(1224,8191196629828960985235),(1225,136905506881720),(1226,133606032556210),(1227,1085491767493902508),(1228,3579064702805016444960),(1229,999901932284985486),(1230,999917878961684627),(1231,716152614697943104),(1232,824241204979908742),(1233,842273747444818089),(1234,8191196638075298168971),(1235,129755929600175),(1236,255042247670909137507758366745),(1237,133606502359210),(1238,19647258394225192422604814),(1239,9150301218122102784120),(1240,2892111),(1242,26599578080260235488075790),(1243,136905507012824),(1244,2744607),(1245,13893156945),(1246,569519521387309359251695526038),(1247,1044962120432017583),(1248,1040432130981970062),(1249,1035930175722233917),(1250,1089973372055986237),(1251,13208413754460270542886),(1252,19647110820264355939139598),(1253,1466517),(1254,16309215382),(1255,8781492448984833335435),(1256,14508844000472858901004302),(1257,74962293218737005958398120),(1258,1035930179480633371),(1259,16711983288),(1260,842274297670213779),(1261,1085498366644265136),(1262,3481969),(1263,1089975025887764626),(1264,130855441244333),(1265,11806208971939372072977),(1266,4169432588351288246304),(1267,103366643761203),(1268,8929151952371149709393),(1269,71939277589826895831220359),(1270,102816753819802),(1271,34155991687204313848086545),(1273,2028404384168011861222355525255174),(1274,1896143544348737592),(1275,13872496542762679066649),(1276,716157562165182528),(1277,19647258394225192691040270),(1278,4464580488031405129753),(1279,1116976274834137143),(1280,134156593365165),(1281,73146911988722182323912850),(1282,132506453680335),(1283,9150512885651294593079),(1284,8929061902373466005673),(1285,1085470876840091821),(1286,999886538785611791),(1287,13208332681418425950255),(1288,932333094467477639),(1289,16174882992),(1290,130857051578507),(1291,13893157006),(1292,130857051480203),(1293,96718529974000387191210001),(1294,927784408285929501),(1295,927803650880184337),(1296,13872496541113814548536),(1297,8191322730618527293575),(1298,711635265403674654),(1299,130857051963581),(1300,999917328333758611),(1301,1022632166377712273343293677590),(1302,19647258430258388293386262),(1303,3579024175354293133326),(1304,1089954680358510679),(1305,1071960626908471438),(1306,1071952929991499918),(1307,1071980969685639307),(1308,102816283967647),(1309,13208954238642357551174),(1310,968370137823649937),(1311,564557181948514960797456326795),(1312,1026919682631073959),(1313,1080959577744744497),(1314,1080943079768596527),(1315,136349642858551),(1316,8191106557286322126983),(1317,69521425950599287017750671),(1318,69521425950599287017750662),(1319,133605092835482),(1320,1040449725315760270),(1321,999917328870465671),(1322,1026942775261274262),(1323,747680009636225049),(1324,8781618568468245332103),(1325,136351858401432),(1326,133056746307754),(1327,13872496542762007986201),(1328,11142189240628413808657),(1330,1292595222710714416),(1331,122059885076619),(1332,1080982122230399088),(1333,7600743172038122463310),(1334,8486326530506415587462),(1335,151046518514938761147261861910),(1336,9150584977888807944342),(1337,8191075032088930558091),(1338,1042418959786412277015595376678),(1339,1094477526070509718),(1340,1094477526070542490),(1341,1121530462131003561),(1342,977398780709625990),(1343,12987016787981636993041),(1344,15975173134247602159645),(1345,1094496769738989718),(1346,1099011912359174291),(1347,1585320400987095065),(1348,1121530462063894697),(1349,136905573990569),(1350,1080982122229792827),(1351,26599578134303431016529942),(1352,10551929440923711389721),(1353,1094498968359362743),(1354,122060152815702),(1355,134156727935186),(1356,16926990841650492131688462),(1357,103366643826847),(1358,1022428728394137754),(1359,1022432576684834975),(1360,136904500256983),(1361,4169401058206027431950),(1362,1121528813870252208),(1363,9187573055373639614631),(1364,29319698144468883111936022),(1365,134702725243050),(1366,1292586425275514912),(1367,29319698112917294823981070),(1368,4888650045273050160963861810184224),(1369,10551803340134145040406),(1370,1121523865061089449),(1371,8781650092566124912779),(1372,8191142586083274047633),(1373,7674566190327676354696),(1374,29319698112943136233275424),(1375,1544765462205054998),(1376,54101496710806484809859086),(1377,1071953480082833547),(1378,215419400557778545337688121373),(1379,8929061901822569136274),(1380,26599578134303431016497166),(1381,29319698112917294823981078),(1382,91281500151093737711550502),(1383,26599578080260235488083990),(1384,26599578080272879938953242),(1385,1094501718346629335),(1386,1094477526070411403),(1387,8855279415932480438384),(1388,8191327264458147504329),(1389,100616656593031),(1390,1121523315305275561),(1391,111225640025575111036100625),(1392,1121523865061040297),(1393,1035937327380496551),(1394,8929264565456209174663),(1395,34155733428283682287116320),(1396,136905372663977),(1397,29319661219450040407744537),(1398,999917878962176135),(1399,1071978771065200775),(1400,3579028655864109285398),(1401,136351656902713),(1402,69521425955105635693084872),(1403,111225344855148633803726895),(1404,16174096465),(1405,8781690634856362746022),(1406,103916332589228),(1407,10551929453568162258970),(1408,13208413754460270772294),(1409,824256049930616982),(1410,8929066404872709161106),(1411,8523413698177427456135),(1412,9187550532427432263849),(1413,11806461178467179749408),(1414,8781668103662005731462),(1415,1121529913046130869),(1416,8966162581944348033224),(1417,71939646596776410226475208),(1418,8781690634858376061063),(1419,1121530463808970968),(1420,136905036882101),(1421,1080992019110232231),(1422,1121529911972389045),(1423,3579064714900986707990),(1424,3579064702804949336093),(1425,36574286156395326617550880),(1426,1441254141782851616),(1427,184174707867680),(1428,3579028681705518268430),(1429,436892599530545169),(1430,927828394320977935),(1431,34155733468823776454246414),(1432,999917878961627271),(1433,3579060207452397232153),(1434,11437373169657520209951),(1435,129757540376778),(1436,74962293209726508034818248),(1437,130304678641818),(1438,36573843362462369485094944),(1439,63169953139574876915941408),(1440,100949475365906288218857546),(1441,851278747542053002),(1442,2398324453952576544793),(1444,10551893412126692425745),(1445,1504311682318065678),(1446,96718234826095207838384153),(1447,8855401009271242760281),(1448,1974494),(1449,34155069322960886986653713),(1450,1094475876803010707),(1451,75264635322574957228515506),(1452,7896044216647773003834),(1453,963853889651286044),(1454,1121528813870317752),(1455,19647221536757595215470614),(1456,130857051963501),(1457,827011049595584393299989028878),(1458,71939646596776410427867342),(1459,8781442908838840983698),(1460,2271889873848535090615370251567138),(1461,10604445729),(1462,1818831),(1463,1085498367650693293),(1464,34155991687204313848217632),(1465,13208337187768711700559),(1466,999917328870269063),(1467,16175014089),(1468,51683349887643250088689678),(1469,136904500256921),(1470,11806461196059701379097),(1471,8892402627248079315142),(1472,1085498367919333575),(1473,1085498367919333552),(1474,1026938925829316761),(1475,8191327264457543311495),(1476,133606502359242),(1477,1949911),(1478,133605830860978),(1479,8296332496021207130562548075782162),(1480,103375628089503363965288518),(1481,136904768413877),(1482,12323911273100780077126),(1483,6774522901905032740218755923238930),(1484,1974487),(1485,132506789404900),(1486,176478126538784),(1487,3579064702805016510496),(1488,968372336846889098),(1489,846844682865367743344960528406),(1490,1892567),(1491,1892574),(1492,977398780709626007),(1493,14966808749),(1494,87971601719435),(1495,8929070911221921120426),(1496,74055635742983640613028010),(1497,8191178615430451437703),(1498,999899733328912531),(1499,11843318655411645177888),(1500,4827785482278861670450123669446678),(1501,1094478076094898330),(1502,1121529911972421813),(1503,123616834470152191827386402),(1504,10551929453568162258958),(1505,134156727894231),(1506,133603213631627),(1507,8966117537701804040339),(1508,16175104217),(1509,9187577559522553233577),(1510,1094477525197996179),(1511,9150512881256066572303),(1512,34156139369260888915304480),(1513,12987052816778589241376),(1514,131951059410991),(1515,1121523315305160857),(1516,1892559),(1517,34155991763778151360233489),(1518,13577348635934461657136),(1519,8191178615430451511443),(1520,1094493471136932041),(1521,136903694680245),(1522,3579024175355299889169),(1523,16926990841650492131713038),(1524,133606502006965),(1525,8191178615430451503246),(1526,8191327264457341853834),(1527,8191322730068435910791),(1528,130307363078312),(1529,34155733428278184124866585),(1530,237501021814816),(1531,102816284008602),(1532,133606166577322),(1533,102816283877515),(1534,13960339598),(1535,544988885588344857),(1536,1445681871819456526),(1537,123615100291544634567647238),(1538,44131105699797614385815567),(1539,11806208973589042167833),(1540,122105197422654854925770786),(1541,999914579554689183),(1542,851283146058317978),(1543,102816485294234),(1544,819754099772031030),(1545,102816284008587),(1546,8781442908838773792903),(1547,103366643802266),(1548,1090001967144059050),(1549,72846562308880176355016846),(1550,87421443268750),(1551,71939277553795349765021835),(1552,8781695141208057569449),(1553,29319698112943136232964110),(1554,1094478076094660755),(1555,73450582312183234219262006),(1556,1040428282691272873),(1557,103366643761299),(1558,1085498366040187053),(1559,226505905602592),(1560,4827763193918320661489088323436598),(1561,13245271208861257801798),(1562,932341341542989959),(1563,72846562281873423809978566),(1564,4827785482278861670450123736801302),(1565,1117025214175502509),(1566,98416425255046),(1567,8412715214939821908103),(1568,133605831139506),(1569,8966135551548611543186),(1570,71946493676246668789299004826024402958),(1571,8929066404873044705419),(1572,1040432681274695830),(1573,8781438389294415822982),(1574,119309428072592),(1575,11806208973588706598929),(1576,968376734960574611),(1578,1294369),(1579,8781677124059494170763),(1580,8228072111824878878862),(1581,130857052004522),(1582,14966726829),(1583,8892402596457726746766),(1584,8375664084311025746090),(1585,9187568544626247278776),(1586,10551803340134145040398),(1587,1445686270402904102),(1588,8191322754260644618390),(1589,1071983720074961031),(1590,1040456872678277270),(1591,1657452763561164848),(1592,34154552751084675411476494),(1593,57128054056024804384047118),(1594,999917328065019993),(1595,824246153117778006),(1596,67102135213099909569921110),(1597,828762947891486858),(1598,1035927976296177703),(1599,9187564047074940698790),(1600,8855364983771751915550),(1601,999886538786652175),(1602,12322888959833724805134),(1603,13577312602188029493265),(1604,34155733468823776722681870),(1605,255042247670909129261354000398),(1606,12617969311018801094687),(1607,716156463526002742),(1608,927843788423544859),(1609,1080966175754420251),(1610,52780517810203),(1611,4868288392393466748074087856472091),(1612,160949132097932079029763121166),(1613,132506319282349),(1614,26296202859679909463449614),(1615,12322934001327489499150),(1616,14508844018487257410486286),(1617,927803650880184367),(1618,279805884750272098667825020966),(1619,927828388952268815),(1620,1040432681274704047),(1621,1089970077414260850),(1622,837768498281513018),(1623,8191142586633432539271),(1624,71939498793112749145948328),(1625,846779545692659851),(1626,8781496958631842013354),(1627,8781496958631842013357),(1628,810742502202261534),(1629,1117025764334076084),(1630,98967590600768),(1631,824256600088977543),(1632,788217355763310656),(1633,1085464278964977830),(1634,8191196629278802469006),(1635,8228076619823022727334),(1636,64987511270063823201181838),(1637,842260551895662656),(1638,102816283992218),(1639,999910180568653971),(1640,71939609680763667063554182),(1641,1094505566838505638),(1642,960678044181140015910979174434),(1643,1094505566905884838),(1644,102816753819818),(1645,1071958427885191337),(1646,927844337978490958),(1647,136355683721389),(1648,999886538719502471),(1650,8929066404873380405418),(1651,1071952930192801934),(1652,130857051840685),(1653,15168037037),(1654,8781492448434943377550),(1655,127558852591782),(1656,1080977169931051089),(1657,716157561896435770),(1658,103916131229846),(1659,16175136944),(1661,601708380518645410685210747014),(1662,788217355763310608),(1663,8191142586083341156487),(1664,8191322738864864575623),(1665,7932924197847889428614),(1666,968374537145409671),(1667,12986944725439192760337),(1668,7932924197847889485967),(1669,968383331963191431),(1670,73146948904731627220058258),(1671,8191201148272062488715),(1672,136905507045564),(1673,7600878270131204579382),(1674,8486321976872633163830),(1675,73451025160138496763117707),(1676,74962329553702372451516441),(1677,1071980969685639343),(1678,8781690636508918890702),(1679,1071959528067948713),(1680,100949106403997718168330257),(1681,549710667370013839713662861458),(1682,8781690634856295686279),(1683,788223404620783751),(1684,73451025232216983602512006),(1685,1071953480082710663),(1686,68915745411550324989280394),(1687,130857186222222),(1688,134702725259445),(1689,1585329197751590944),(1690,13577348635934797389872),(1691,931039112868091513011654033446),(1692,1085490118293561498),(1693,1121528809910419486),(1694,132506453680273),(1695,133606166700233),(1696,1818799),(1697,564568062428483459448483168406),(1698,16376537276),(1699,1116946039875231808),(1700,127004197142558),(1701,255041945181199821217651351566),(1702,1071984816164249742),(1703,68915671624570731414888598),(1704,11806425149670160793647),(1705,1044952773643403353),(1706,6936818041062713122950),(1707,15503966383),(1708,134702725243055),(1709,8855364996965891448886),(1710,7600878300365559554063),(1711,12987016787981637378080),(1712,3579028674007930372125),(1713,207),(1714,2398346971400487747601),(1716,2398328957001978265617),(1717,100949106403997718168084494),(1718,9150675058121249792105),(1719,53330609184793),(1720,1949855),(1721,8191178615430451511449),(1722,55012581810496695578968118),(1723,111613048217770),(1724,71939498793112199188775054),(1725,1116991675178483832),(1726,842269348726972551),(1727,6715326496793754263686),(1728,968375087236792473),(1729,8892402627797902033067),(1730,8929224048452993933451),(1731,124806650757288),(1732,8412557571359201657000),(1733,824252750724522122),(1734,8855121755855695503393),(1735,103366643810479),(1736,115462614106266),(1737,73450656103665879947215002),(1738,1085463728873414798),(1739,12359755408787904864270),(1740,1094478076094898346),(1741,217903743965704388027491803161),(1742,1094477526137757831),(1743,68915671629080378624761991),(1744,1026942775261282454),(1745,12618036865013211848726),(1746,101167351849095),(1747,136903225057464),(1748,8781474434036232544391),(1749,124258371362986),(1750,6936818045460759527558),(1751,968376736571383955),(1752,1040432681274720431),(1753,69823878640316744065187990),(1754,1121523314097250473),(1755,8486430102296889712670),(1756,968375087236694151),(1757,8781492448984833540251),(1758,102264246001680),(1759,15973671119),(1760,133053390389264),(1761,11437499272096421175318),(1762,102264782872600),(1763,1121521114201645228),(1764,102816485359770),(1765,133605092581515),(1766,133053390454808),(1767,19647258430254539801411598),(1768,810742502202212376),(1769,8523413698176957669511),(1770,3579024152264481914897),(1771,824254950418882710),(1772,1026919682631098536),(1773,86441406101644783734988825),(1774,927840490828922958),(1775,15680196381248863199246),(1776,8486430115490425069607),(1777,136905507012792),(1779,98967590600800),(1780,7896044219949998620695),(1781,963870386016215063),(1782,1089973376486047912),(1783,1035926881885814886),(1784,38219645765129442846264554911344803854),(1785,9150620988537844391975),(1786,133605965357206),(1787,133606300901577),(1788,133605092892873),(1789,34155733428273785071722518),(1790,12322780866295170981919),(1791,100949106358957323512569887),(1792,11437373169657520111647),(1793,3367548648892260790728930442054176270729756678),(1794,1094478076094898349),(1795,100949475365900790123339790),(1796,11806425149670160719904),(1797,117570471175457090184601610),(1798,68915671629080378624622727),(1799,11437247068317056942099),(1800,968367938397724810),(1801,188030850195478),(1802,927794302950825999),(1803,23878056036510077672480790),(1804,16241868896),(1805,4827785482884358016825210912997544),(1806,122608164495538),(1807,842273747645841542),(1808,122601989398551),(1809,279803768576541318073073008665),(1810,129757540114602),(1811,1080965627274182828),(1813,1099011913835569335),(1814,8781442908838773768327),(1815,7895918111459421577231),(1816,708171223601909578369843642400),(1817,52778772979737),(1818,51683312953622706023219214),(1819,83569393803297),(1820,91284893901607603404111910),(1821,7896017208799139078230),(1822,1040432681274515591),(1823,6863017558368784269427),(1824,614090803816416128956676489358),(1825,1094477526070108243),(1826,1071953480082890894),(1827,126456320385126),(1828,1445673074652561422),(1830,133056343523430),(1831,8191142586633432547473),(1832,842273747377438855),(1833,71939609680763667063554191),(1834,1950089428668399654),(1835,134156727500947),(1836,131953878524016),(1837,122609908498510),(1838,133057014612080),(1839,8892294512816187367510),(1840,1117024663345430617),(1841,13577312602188029632529),(1842,1292624905967648790),(1843,1071953480082833423),(1844,7895994680903249608720),(1845,132506654736553),(1846,136351925076083),(1847,1121529913180356761),(1848,1693488165703065656),(1849,136355683713144),(1850,136905506939058),(1851,529895163227535145601818878086),(1852,9187582048275350749270),(1853,72543150055174819788996655),(1854,133055269781590),(1855,8781699614017601216678),(1856,299615645461932311582263738393),(1857,188022327369750),(1858,792353563128780953336347557920),(1859,1071953479478657070),(1860,9187442420744721891414),(1861,1071986467243679917),(1862,130855441146029),(1863,100949475365906288218857486),(1864,157794482004000),(1865,299615645461891771488432029721),(1866,15839207605),(1867,463043377573595008880301309966),(1868,108202661326189092844003375),(1869,125358755668167),(1870,95665095450673),(1871,5608467799828595679289),(1872,1121529912039489715),(1873,14965522460),(1874,1121515067961442473),(1875,1121521666037842089),(1876,102816082411559),(1877,122607760752670),(1878,1071952929924194439),(1879,62870636585526976587088008),(1880,10551893430268634284049),(1881,1585333595798167584),(1882,6457076578413041164321),(1883,837753100084658209),(1884,8855473083357954695207),(1885,26296534923593984359268377),(1886,1121530461996646552),(1887,9187564047073396727953),(1888,8781438404139701903502),(1889,73450729886136376067539078),(1890,69521167570066619963170950),(1891,10551893420373096783894),(1892,86441406191725022686732313),(1893,8781474434036165386382),(1894,794830951929376754432416866342),(1895,136903694655641),(1896,8191196629278802469009),(1897,72540862307588775084417062),(1898,75263602025642968384438417),(1899,62568515887658852229988495),(1900,103916399558752),(1901,4868288383928034315515768151949334),(1902,8892357563211104788625),(1903,195611453197918226425913270297),(1904,131948912058401),(1905,57124143269711187126960142),(1906,129754922934453),(1907,15369650290),(1908,9039449585004812107808),(1909,133603213631661),(1910,23878683284360327426474001),(1911,122608164495530),(1912,64986515114354248252702858),(1913,589315982734222566295573029002),(1914,4624941567414210309292962447876111),(1915,1071953479747092526),(1916,1085498366040293549),(1917,1292580927314640918),(1918,74960337634152471336386714),(1919,8560262142083443318919),(1920,8707890146113576337576),(1921,36573585103541737923993632),(1922,4340945741489597362302450498011150),(1923,4665484102188652763256395961466894),(1924,157786428866592),(1925,1292599620019085344),(1926,1035927981128999055),(1927,10551893412126692392977),(1928,136904835891369),(1929,279798327561780294207553060881),(1930,123314123386405014953541657),(1931,96722588789153246367678496),(1932,160950038533970314825782403086),(1933,842273747041968275),(1934,1089933788496273439),(1935,12322785372643577421855),(1936,10588940058398791647246),(1937,8929061901823307538601),(1938,963857191877664907),(1939,569519521387291332208130965651),(1940,1121528813869990061),(1941,16241279009),(1942,8928940288138948984946),(1943,102816082632846),(1944,102815678971919),(1945,1950076232918024206),(1946,871582935269566429448825929760),(1947,11806208971939774726173),(1948,12987624773931265163296),(1949,34155733468816078933450784),(1950,299615645240530842603917410329),(1951,12323366350190788861966),(1952,34458075586175828362805306),(1953,14564319433),(1954,1089970623277113431),(1955,842274297670353043),(1956,102816619552915),(1957,589328374371452072432843735179),(1958,1661872248267030542),(1959,1121496924475957398),(1960,968361341193633856),(1961,824258249557745814),(1962,26297162157915291007500302),(1963,75264524664626316098281641),(1964,136905037119669),(1965,7674696810111240904840),(1966,9187505471138766872729),(1967,1121530462198112440),(1968,819738700904136727),(1969,86441406191734919298015257),(1970,616567892525618061064776859854),(1971,46848790428935384109146126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e23a4c50d0e91 0x16846dd8cb51852 0x256e66c85fe92a7 0x155457049b38bce) (w 0x2eac4a989b31bba 0x181441182711a82 0x254e42f874910ca 0x23ce2f388f30bf5)) (q (w 0x9ac52e84e1174d 0x219430288230b1a 0x216a3a4c79b0e92 0x21643b28e7b0982) (w 0x1804123853907d6 0x37742aa8add17ae 0x1fd42cc88f30e92 0x217c203879b12a6))) (q (q (w 0xe0410c8cc687d7 0x1e6e1648b708e93 0x14ce58984090a65 0x20da3facca310c5) (w 0x42c25049538de2 0x353429a49f1898a 0x145e30985650a2e 0x2a4229ac2671d81)) (q (w 0x19441e388cb0376 0x1752465c1bb0d46 0x3c3a19cc3390656 0x33ba531c7530216) (w 0x39a43d34add87ba 0x21a2570c1b50396 0xad472f8871193e 0x13e4279841f0b3a)))) (q (q (q (w 0x1bc1d7832b01e6 0x2b841e486990e56 0x5e405388591072 0x26c0508943003e) (w 0x26c05089431856 0x167415a4ae1803e 0x3642589c0ab1c76 0x3cc5898b47884a)) (q (w 0xebc19580050012 0x66c0b5801f0756 0xf2434c88b30f4e 0x269a589c06f1072) (w 0x1a42c34c538b06 0x16b418f83bb0472 0x242c1e482ab017a 0x1a8c4bb863b0dfa))) (q (q (w 0x1a60e586bd0e56 0x18ee1ac8ba90c01 0x16d62da852d0569 0x19625d4c50510d1) (w 0xad4614852d16de 0x21a2296c2711cbe 0x2dbe3c38839039e 0x66a651c3b10755)) (q (w 0x164c2de48c99192 0x169c2834cc78aa2 0x1a6436785f70796 0x169e32588b3119a) (w 0x30021fcc02b07f1 0x3006164890b010e 0x9440378b4b0a71 0x8742d08c290576))))) (q (q (q (q (w 0x338e2d08d709697 0x2ec1d484ed0bad 0x3cf43b340bb860e 0x21d443480150d06) (w 0x11441c8b6f0fee 0xa5c6c74cf9974e 0x2bec6144d678536 0x26ac6b38659043a)) (q (w 0x166405d8cf904e2 0x2bee00b850d174e 0x14fc5b8846d10d1 0x20e45b7887512fa) (w 0xad25b8c83905aa 0x364a67cc2b71e1a 0x21b41498e8d09de 0x17526c8c0170c26))) (q (q (w 0xc1c5558bf709da 0x19626f2c01704e2 0x378c5b84d919b22 0x1d0c6c88cdb04a2) (w 0x184c4378de51c76 0x2dc600b8afb04e2 0x25f443a8ecd1d09 0x203c5b78aa71072)) (q (w 0x91c105886f0b4a 0x9c45b88cf9056a 0x2a9e57d8613002e 0x20e457dc2c91689) (w 0x13e43d380150ece 0x2d163fb880f0422 0x1d9c4b181011335 0x258e164806f16de)))) (q (q (q (w 0x76467087d10351 0x25f448547d1998a 0x141436d89930d46 0x49c0a989431312) (w 0x21640c081ad0352 0x1f443a1846d00f2 0x8445b78963198a 0x2d1403787f7101e)) (q (w 0x1a1c1754153802e 0x54c41c41a992ee 0xd040f982fc82a7 0x1a6446d895d1c72) (w 0x30620f9c2c91216 0x7cc2cd84250b7e 0x44403d866b0cf6 0x2574153834504b6))) (q (q (w 0x1f3c485869911b6 0x8442908b6f1096 0x7ce164808710b2 0x1bc43688fd17f9) (w 0x1e9c04388591c5e 0x54e43487f702a6 0x37c40cd816f1c15 0x2dbc42587cf0f4e)) (q (w 0x343c4a142eb901e 0x76400a899119c2 0x1e1c1dd861f05d6 0x19cc1d887670c5a) (w 0x26b41b1836106be 0x20e416488ff0556 0x2dbc3e7886b002e 0x1fdc40782110a42)))))) (q (q (q (q (q (w 0x141217ec15305d7 0x1f46434866b88da 0xaac33989450cd5 0xbf43a188690596) (w 0x203c5b7821102a6 0x13e45d341538fee 0x54c435c86f05fb 0x24a41b189c892c7)) (q (w 0x1e9c4078b6f0ece 0x264607983149313 0x396a0a9c1531529 0x1fdc00a8989010e) (w 0xb244b181530f4e 0x1d0a0a9c7f71072 0x242c35089450fa2 0x2dbc3fb815306ba))) (q (q (w 0x96c1778a388fa3 0x21ac10882a70682 0x257446d82c9101e 0x54c1ae890b0d32) (w 0x21ae00b8b6f0fee 0xbaa4b1c015174d 0x5c1c6880f03e6 0x7ce3fb815306ba)) (q (w 0x1e9c0f9896310dd 0x2162175c7d110d6 0xbac4948ec717b2 0x21ac3d381f310de) (w 0x242c34c88b30fa2 0x54c1ae87f716de 0x2a9c6a041539072 0x3a120f9c15310e6)))) (q (q (q (w 0xf6a175c2710b3a 0x2ec23e8ce2518c6 0x2dec3e885ff1366 0x16fc0a9886d04e2) (w 0xd8c3b3897d06ba 0x21ae00b8839101e 0x278467c8447174d 0x7f45d782931466)) (q (w 0x111e2ce82710406 0x398a0f9c86b03e5 0x9c44f3486b8a7a 0xbaa4b1c95d0682) (w 0x20e40f98b6f0d32 0x240a4c4c01702a6 0x1e9c122819b00de 0x2fdc0b581811b76))) (q (q (w 0xefc1de82ef0cb2 0x258c1a082710b3a 0x2dbc4c488b312ba 0x7cc00b8153101e) (w 0x258e1148c3483e7 0xbb24c4c19b0f4d 0x111c04c84491b6a 0x29f2223c59d0c2a)) (q (w 0x154c677860107de 0x111c5d58c6107b6 0x240c2d2886d0a1e 0x7cc1058271056a) (w 0xfbe00b81530b3a 0x9c41f784e10b01 0x2a9c0a980170b3a 0x2c4a1f7c1531a82))))) (q (q (q (q (w 0xec44ef878715c2 0xad415e890316de 0x7cc105801704e2 0xbb2223c1530b3a) (w 0x250c0ff82031afa 0x305c6158baf00b2 0x9c415a89030b4a 0x16740f9820b002e)) (q (w 0x2843d3444982a6 0x1640cd89431367 0x1bc4ef8bf702d6 0x22cc0f9820b1206) (w 0xfbc4be82eb0d32 0x5c5b781531072 0x5e44c449e78892 0x2fda0bccb6f02d6))) (q (q (w 0x11244f38179088e 0x7cc105890300de 0x25f417586991166 0x2dbc0a9883907de) (w 0x2a9c30a4179802e 0x54e0a9859d02f2 0x5e61de8aab0c21 0x32ea0f9c2710de5)) (q (w 0x8fc5b443ef9d2a 0x14dc20483f8847f 0x154410e8cc70572 0x2dec30143f98b2e) (w 0x21c40f980168813 0x16240bc444782a6 0x111c287852d04e2 0x54c43880170b2e)))) (q (q (q (w 0x1a844a28ba8888f 0xaf441c84570792 0x154473583b11266 0x5e46728659175e) (w 0x162400b850f16de 0x284a224c15310e2 0x14b61ed8d3d05ca 0x16dc15e853d11a5)) (q (w 0x25f429685378b76 0x2dbc32c85e710ea 0x18442ec883910da 0x14b60a988710b12) (w 0x162465d88a515d1 0x143c2a8893303fe 0x3bb450288588b6f 0x24cc3a185b70762))) (q (q (w 0x21b45b7855105c6 0x14b22dbc8390a1e 0x14b600b8659077a 0x1fdc29685b71cd5) (w 0x54c4388591088e 0x1124135825b0a1e 0x27d434e4449802e 0x21a45f287428b6f)) (q (w 0x107c21288591a7a 0x21b45b785890af2 0x111c3fb815310e2 0x94429648d38892) (w 0x1bcc31e893304d6 0x1124223815310e2 0x21c42c888d3002e 0x162474a444782a6))))))) (q (q (q (q (q (q (w 0x250c49589b28893 0x176436d8a850ca2 0x21a434188df0a0e 0x1bc3b3887516de) (w 0x364c27385d491a7 0x234a4c4c1ff060e 0x7744ed846102c2 0x21641ed886901fa)) (q (w 0x8405080a50e86 0x250c6958e2d0122 0x196472f8cb504de 0x165c4368a851312) (w 0x397c1388cb481fb 0x25f407e85970bca 0x21c400b8447101e 0x22945e540fd82a6))) (q (q (w 0x138c6c948d39516 0x3f42f0825f11a6 0x111c0a9887110da 0x234c12f40fd802e) (w 0x115c5d4498990da 0x1a844a2860f0b76 0x2dbc4c4897d078e 0x397c1d885971072)) (q (w 0x54c4388017077a 0x16e42db83c69313 0x1784305887512fa 0x196472f89890bb2) (w 0x165c07e83b1077a 0x54c4388b6f002e 0x286a07ec839088e 0x34f43a188691292)))) (q (q (q (w 0x21b45b7853708ae 0x185400a86828a6f 0x1a7446685f50b6f 0x26262f088750bb2) (w 0x1d0c15e8d3d0b79 0x26243a1ca1b0796 0x21d44be83db0ab6 0x21b44078b6f0bc2)) (q (w 0x20e4223815310e2 0x1d0a4c4c0fd0fee 0x18523a1c86d16de 0x16dc28149b3802a) (w 0x1d0c350894510d2 0x21b45b783db0ab6 0x18522adc5eb0fee 0x16de436887511a6))) (q (q (w 0x21c42db83650ab5 0x262441c880f02a6 0x14b22adc0fd0cb2 0x164407e855b03fe) (w 0x175a07ec15310e2 0x14da296c3a909ce 0x1fdc43a897d0b22 0x28045058d110bb2)) (q (w 0x203c07e83bf0b1e 0x5c223815310e2 0x181440d40179072 0x12e425e86ac81fb) (w 0x2074510881682a7 0x12442e18b90888f 0x141a25ec6c1093e 0x28d411945378982))))) (q (q (q (q (w 0x111e57984468ab7 0x2e5a2c7c605100d 0x36c24f83d50902 0x141c367872b0d86) (w 0xc944f9448187c2 0x52411e80130506 0x6740a583cb01a6 0xb341688cd4847b)) (q (w 0x1b52141c3c9078e 0x2f605e85070c6e 0xc9643e81c31085 0x1c022dbc1b50e51) (w 0x194c6158637830a 0x9bc1bc4743844a 0xde611286530e86 0xde41de83bf0dfd))) (q (q (w 0x1d0e1ac83798432 0xad466d82930dfd 0xde42ce87f78662 0x194a407c74304de) (w 0xc2ce82bb00b2 0x194e1bc826f101e 0x1a6445989091691 0xad43fb82bd0796)) (q (w 0x6fc052886306ba 0x2443a680a10f62 0x1d0c17f83791156 0x194c18587011112) (w 0xd6c2ce82711086 0xdfc37f437986f2 0x8f41e3465386f6 0x1bfc12689a2847b)))) (q (q (q (w 0xaec04582ec8e87 0x4cc73b47f79586 0x1ae1bc802700d6 0x7ec13780590749) (w 0xd2c1a6802700d6 0x1d0c481833106f2 0x1ae3298379069a 0xe9a0fdc8b7078d)) (q (w 0xd2c0358263077e 0x18da035c35306f2 0x3c6c1d7806b044a 0x6fc49f406b86f2) (w 0x26c3a688430f62 0x3bcc037808b057a 0xd3c2ce82bb056a 0xde408083b100d6))) (q (q (w 0xaec02c8ef280d7 0xeac2ce8263869e 0x9c41bc806b074e 0x4dc09f870080d7) (w 0x20cc1b2881e869b 0x7e40fb82e686f3 0x211c0da879483ef 0xe9638b883a85cf)) (q (w 0x18de5fd82751405 0x30a2329c2c9054d 0x2f24203471785ba 0x18ae3158af6880f) (w 0x1a844a28d3310fd 0xe4448247439c12 0x203e35189770792 0x27ea436c1710f25)))))) (q (q (q (q (q (w 0xf22455c9270726 0xe441cc88b79c92 0x37b21ccc0871156 0xb241cc48d38aba) (w 0x25f62128c569213 0x22ac0cd839112f5 0x3d342d649898592 0x276e1388d949347)) (q (w 0x592315c62b1c11 0x26c4283403b8076 0x18f412889329363 0x27ce6a0800093cf) (w 0x123c07680e702c9 0x1045bd83871272 0x166c45340418aba 0x311436d40e7884a))) (q (q (w 0x229e04382c91a66 0x32624fac60f1855 0x107c6294a0186c6 0x282e45a82ea9407) (w 0x16ba254c12d0951 0x6ec5f34a1b9ada 0x5ac5bc4a7d86c6 0x108a542ce97074e)) (q (w 0x25ec0cd4a9588b6 0x3a5c542816b0762 0x10ec52f497b8592 0x2a9e13a8cb2950b) (w 0x102254aca951bf9 0xd12204c3850bce 0x1c6c69b4aab86c6 0x3bec5e04ac38dde)))) (q (q (q (w 0x1a9c2924ae18236 0x23d4220845d08b2 0x6fc789445d9296 0x2c4e16c87268d4f) (w 0x2d1617f84331986 0x240a5b4c59d1a35 0xd2c70f8da5069e 0x76c14a80c896e3)) (q (w 0x21a464587688193 0xba214ac87b0f52 0x369412c80c91266 0x1a064c4171b4e) (w 0x33bc28780c919d2 0x4e41a7830d082e 0x275c309802f0046 0x387c096834b16e2))) (q (q (w 0x143c67440c985fe 0x18042ae8553000e 0x275c309830d0192 0x32617f8e1f0696) (w 0xba61f081bd1b35 0xf6a1a7c1bb0749 0x3261a589d70192 0x13ca1d2c4c10e59)) (q (w 0x183424783ab0aea 0x13a452e4b719d7a 0x2dc41d18ebd0c12 0xd2c185830d0c2a) (w 0x387c064813f025a 0x1ec416487a08193 0x2e461378b4496e3 0x50a5cbc59318fd))))) (q (q (q (q (w 0x21f25d4caa116f6 0x4f432e4bb1969e 0x2ea25e5c0c9061a 0x262c0644bd98006) (w 0xe8c78882689317 0xc2c5ec86011316 0x2f2c1a589d70192 0x18345d485fe9317)) (q (w 0x2f2c4c589d70006 0x3261a5830b0192 0xd2e76389b91bf9 0x21f24c5c0870f5d) (w 0x328a5d4ccf10dea 0x9c47124bcb82d6 0x306626f85d097b3 0x67261ac3031ea5))) (q (q (w 0x118c2204c538216 0x91c4f68dd898af 0x31fe08784a298c7 0x8843dc4c8b8982) (w 0x1e1c03a8c529933 0x31943ba872f0ea6 0xd6203ac19d1bd2 0x361c4ca4c538192)) (q (w 0xc3453c828d18c6 0x7b24cac331048e 0x2a4a659cd991186 0x32d678d80ed0ae6) (w 0xd541ad89951775 0x14bc7614995861a 0xd6c4ca86e30b3a 0x2eee1868005196a)))) (q (q (q (w 0x1d9442c815d17d9 0x66406381030226 0x18743d28b2d036a 0x38e402586690302) (w 0x1e1445988db0ca6 0x9e414c82930d32 0xec46c38dcf078a 0x20dc6cc8cd90592)) (q (w 0x15cc42487cb10c6 0x1c94001801116da 0x44b8872315c6 0x2d441c6859d0a5e) (w 0x91c1ae820b0c2a 0x5ac186835b06aa 0x139c549404b932a 0x7b2025c04b132a))) (q (q (w 0x604063ca7915aa 0x18540258bbb0272 0x1bc47e80cc82bb 0x5540da893f001e) (w 0x1c3c1648d6502a2 0x168c00081f7089e 0x1c043ed86df0f9a 0x2eec0a181010f8a)) (q (w 0x2d4402583b1030a 0x3b6a007c61502ba 0x3362ce800116da 0x3320a8c60b0afd) (w 0x2d441d8810116d6 0x4c40b5861502ba 0x2eec063804b001e 0x390c4f8400f8c2a)))))))) (q (q (q (q (q (q (q (w 0x1a6426286c312be 0xe040dd83c510ce 0x1e943b288590592 0xd7443188371bba) (w 0x16746ce80010b36 0x3674096813f0662 0xec41df815d001e 0x3e025861516a2)) (q (w 0x366418685730a59 0x3392007c615001e 0x61437d404b8406 0x3360ed80ce818f) (w 0x25ea0aac4bf11c5 0x60c063415d810e 0x7de1df8caa818f 0x16f2296cc671215))) (q (q (w 0x21c622452f8b2e 0x182e62983528b7b 0x6b221dc6c30875 0x156429740a38146) (w 0xf6c5508b868a5f 0x87c1c0860a8ab3 0xb545328b488e1f 0x17e02f8cb28e47)) (q (w 0x50a148c51d0521 0x2c92392c48d090e 0x20840bb47db950e 0x12400981890f7e) (w 0x34c0a581490726 0x194431f83c7033a 0x2a3c25086cb0d46 0x2009c10b0376)))) (q (q (q (w 0x13e45da414b9216 0x6262f085d082ef 0xd3a4afc59919ad 0x6c46ed4147828e) (w 0xc061bd83008363 0x30da1a7c0051d89 0x168c60f45958b2a 0x23be00288ee92e3)) (q (w 0x28a532c4f91815 0x168461040a389fe 0xd5e0028356951f 0x280256ac5911df1) (w 0x359c5ec4a018376 0x158e472856295c7 0x1aaa472c98d07b5 0x13ec49246ab93ce))) (q (q (w 0x2db60e08dd4924b 0x8fa5dac1b51e31 0xe8c131423f8a26 0xe8e2cd897c84c7) (w 0x16d2020c2010081 0x81c20445938b26 0x18e0be80628813 0x3d2a2dac5911835)) (q (w 0xb741fc417d82fa 0x9de1e8827687f3 0x1c8a31bc0090c6d 0x70c453472388c6) (w 0x9c42ce82b6914f 0x2fb62f5876a92fb 0x198260dc3d9187d 0x2468b466186fa))))) (q (q (q (q (w 0x18e27c8062983f 0x5f2610c1371e4d 0x6fc391417d8136 0xd62f580348e47) (w 0x33fa61bc0870001 0x35433e4c3f824e 0x5241a1831d092e 0x131408783690d2a)) (q (w 0x1c4436586870c7e 0x12fc38940d58d86 0x4e2628012892f 0x19f61df83bd1b0d) (w 0x1e72629cf210339 0x53c3d44a25944a 0x46c6d1414f8f42 0x32ce6af87a898cf))) (q (q (w 0xee4024801901b9 0x2f0457f8e01166a 0x1a8c3288687078e 0x32d615e8e668033) (w 0x5a60b483f711f1 0x114a2d1c5a31b7d 0x3914000445391fa 0x1d3247cc06f010e)) (q (w 0x18a46424cc580f2 0x3adc413462987c2 0x4fc09b81f8998f 0x1d1c719876899ab) (w 0x1d7c1ba883299af 0x2a3c1288c2899cb 0x33fe1338cf8951f 0x343e24583110bad)))) (q (q (q (w 0x2aa581c2451605 0x37268bc0050012 0xc943d840dd8636 0xc9651287b48637) (w 0x226a1bcc379100d 0x206468dc84306ca 0x23761ba88dc9a57 0x20243b08ca717cd)) (q (w 0x1d84740884297cf 0x20ec41b8841108e 0x216c600887c9a6f 0x2f9c3d04d658f52) (w 0x1ebc45087b497cf 0x10fc64f86f49143 0x23e416b873a8deb 0x23e6309819d1e1e))) (q (q (w 0x305616d86131829 0x3a4a6b3ce150f51 0x218c3b288670fde 0x21c43147ef90c2) (w 0x3cc40ce4d918f62 0x36561b48e809b27 0x6e60dc8f0f0e89 0x395a589c2dd1625)) (q (w 0x3b5c15d4d9b8622 0x369e24784f29b47 0x1602479c20711e5 0x271a6ddc5790522) (w 0x27e26dfc4410dd2 0x151c1a349f982fe 0xc04323844e8a8f 0x1f5c431430186f6)))))) (q (q (q (q (q (w 0x205c08d87ae8faf 0x3f607e88069b9f 0x81c10082051bd9 0x376e3678d5e9bab) (w 0x117c0878f2b1551 0x37545bd8e191b9a 0xd9c21a4de5896e 0x1a1c59a83470c46)) (q (w 0x1b6c1cb817302ea 0x6f46af88e10eee 0x46c22f8b7b1b9a 0x2e9c27c85b11c32) (w 0x37941f083e3112a 0x1f9442a84b71baa 0x37545e443679062 0x16c44848000886b))) (q (q (w 0x211441884f90342 0xf842408aa89bcb 0x7546f28ba71c9a 0x2dec70c8dcd08be) (w 0x22641b3881b108a 0x1f9455084351cfa 0xd9e25b8dd510aa 0x1fc217854104ed)) (q (w 0x190c2e48af7010a 0x39340008c851682 0x1efc25b8ba71a82 0x117c1b386051052) (w 0x277436786c30e56 0xd9c302881f0daa 0x9dc6638d5e84ef 0x2dec5508e7d096e)))) (q (q (q (w 0x20bc6ea83670c0a 0x18146ea8e191792 0xd7475e427786ce 0x179c40f823d085f) (w 0x23e4037807d1af2 0x1a8c328863f033a 0x20b436d80011b6a 0xf741f08d5f0eee)) (q (w 0x37a422f8b33037a 0x2f245bd882f1b9a 0x20843df84b71baa 0x13e43cf86131052) (w 0x13d473e83670c0a 0xf6a13bc2771c32 0x9dc02b83679e86 0x36d472642779baa))) (q (q (w 0x1bc4da83dd07c2 0x37345b582b90982 0x18047ae8247049a 0x99c6f683db0aba) (w 0x15c30982771baa 0x39f427c85b109ee 0x397221ace1909ea 0x115c2308dc10d56)) (q (w 0x1ddc45986cf0a0e 0x130408581bd1d92 0x375400080151b9a 0x13e42d884f700ae) (w 0x150670c84f51cfa 0xd1c3318239042d 0xf8c3438623166a 0x5d41cb817307c2))))) (q (q (q (q (w 0x141c4708aa90db6 0x18143f288550236 0x163446983da82e7 0x9dc6ea86010fa2) (w 0x36ac66d8bf0842f 0x150421a821714ba 0x1c7a10bc4e10c26 0x130429e83e1192e)) (q (w 0x373466b85fb1c9a 0x179c47985830b12 0x386410b8f591d9e 0x13d402b85b11cfa) (w 0x85e13b84f709f2 0x1b5c79586051d6d 0x103405880571cba 0x35142c18e190826))) (q (q (w 0xcc474a853d07b6 0x37547678be30bf6 0xf6a11cc5e704ee 0x13046e643319baa) (w 0x1b3c07e85010706 0x2d04652872b0422 0x107c27284ad1cfa 0x9dc49785ff14ba)) (q (w 0xf8e22f858d042e 0x329400b84e51241 0x107c18b80fd0422 0x386429e8e5d14ba) (w 0x42c680571c9a 0xc5e2878ded19d6 0x3f45f9813b0b61 0x122466a8dcd03f2)))) (q (q (q (w 0x397449085611c22 0x143c675800100ae 0x32c6e041f984da 0x315221ac06f00f2) (w 0x1b3c07e850518f6 0x18a4395820b0422 0x7e473e8435190a 0xc5c1368025051e)) (q (w 0x117c00083e30bf2 0x2c46f6805719d6 0x106c2ae850f1c9a 0xcc42a98413081a) (w 0x9dc6ea853d1c32 0x3f672e8239042e 0x1dfc40f81cf15cd 0x27143a141f98c0a))) (q (q (w 0x38640fc8f2b108a 0x358c6a080570002 0x180410b835d1cba 0x180202bc27701fa) (w 0x1b6c35183cb06ba 0xaf470c844d0a0a 0x19c5c184571a7a 0x162440283db0aae)) (q (w 0x375413b80570b22 0x15c5e489b680af 0xf6a033c55707b2 0x7e603380fd92b2) (w 0x210bc7ff0089 0xca46c342398b3a 0x3a7213bc1891276 0x2ec47b085ab1a82))))))) (q (q (q (q (q (q (w 0x1b2437e849f094a 0xf8429286ed115e 0x1e3c0e786d6851f 0xa3c449884110f6) (w 0xe141f583130a12 0x2c423e86f906fa 0x104c2068277003e 0x2a2c29e8df70aa6)) (q (w 0x15c2f089b71326 0x43c238428f87b2 0x74442d880d0eca 0x140c6c68500862f) (w 0x1da40e38b248663 0x1b3c19887891076 0xcc636586c30d46 0x128440b810f0ed9))) (q (q (w 0xc5c19883e38c86 0x9dc23e84e509ce 0x7e402b81ff1726 0x159c189431786ba) (w 0x3af418b86f90702 0x134c20b8f43003e 0xa3c25b8d3f09b2 0x15c2f081f90b1a)) (q (w 0x34442c180fd07b2 0xe1c37c428f80ae 0xc5e1ec84d91d9e 0x194019808f0e89) (w 0x13cc2a1816b0c32 0x14242b883490a4a 0x40408681891276 0xf8432184a308fa)))) (q (q (q (w 0x1ea443d885b0c2a 0x21f40d88ba71e86 0x1e2443b884d0fa6 0x19144a28503104e) (w 0x1a8445986c3115e 0x12dc02b86990d36 0x134c00f84190816 0x117c24084a280cb)) (q (w 0x210441b868b021b 0x1b3c5d38f430d86 0x1f6c42188350f86 0x16fc03283c7164a) (w 0x7c25b835d00ae 0x3d6c0af406589a6 0x2e7c3b44189835e 0xe240c480650ec2))) (q (q (w 0x104420c8afd03fa 0x3f40fc84b709b2 0x183c74a835d0762 0x2b9c0004065851e) (w 0x1da40588d4107d6 0x1452198c76f0ec2 0x1e6c29285ab08b6 0xfac00083e10592)) (q (w 0x21f443d80b11a82 0x22bc4ee8945150e 0xf1c34c869f0d42 0x15c4db853d0b7e) (w 0x1a2c361810c8817 0x130405886cf07d6 0x20ec3e18841150e 0xcc42058843106a))))) (q (q (q (q (w 0xec40fc85bf0312 0x1034209855306ba 0x2a2c37c82790836 0xf643078e950bc2) (w 0x3f46fb801f051e 0x43602b8065136e 0x1a2c69986e70a49 0xc4c058850907d6)) (q (w 0x14f4421883b1082 0x11720c4c057136e 0x214c44987d700de 0x2ea422f80cb110e) (w 0x141425c80b107d6 0x2dcc43d40cb8a06 0x1a8445789450196 0x6241e386990d3e))) (q (q (w 0x7c4db853d0b7e 0xfac02b83130a12 0x72c3a240cb8162 0x6260e687891076) (w 0xe0c06581af1eb6 0xec40fc8df7021a 0x1034209855306ba 0xa6414989b70836)) (q (w 0x17840328a8b0df2 0x3f41ec860f1d2a 0x264a032c28f00ae 0x3f40328de3082e) (w 0x117c41b406580ae 0x156c15d40cb9086 0x7361778ac4821b 0x1942f0850d1831)))) (q (q (q (w 0x278468841f980ae 0x13dc41142798b1a 0x7c0fc882d07c2 0x20ba0fcc06509ea) (w 0x9e418b428f88be 0x117c599875f1cde 0x19c411879f105e 0x3f427b84f9104e)) (q (w 0x13d400f861303f2 0x138402b882b00ca 0x2a2c13b41f980ca 0x1e4214cc5e11326) (w 0x2f5414a8ae71642 0x473d8be7165a 0xa742b680cf19b6 0x2dac0ed80091a22))) (q (q (w 0x371c4968afd0dee 0x106475e835d04ee 0xa6425b88a516f6 0x13d4309850d04f2) (w 0x178460c851903f2 0x19c27084f909ee 0x137c49d82ef01fa 0x14ba02bc05700ca)) (q (w 0x3bc49d406585ba 0xd8c516406781e2 0x218c6a5889281fb 0x32346898dce83f3) (w 0x127c6db84a1093e 0x218469a886684ef 0x190a14ac5ad08be 0x1fda14ccd5f1306)))))) (q (q (q (q (q (w 0xb24637429d84e6 0x1d541ba87b4862f 0xa1620182848663 0x7a201cd9d1d85) (w 0x102e25b84bf01ee 0x10d629f88fb1909 0x11361f0811b0dd5 0xb2e03c82cb1a95)) (q (w 0x210c4208bdd108d 0x59c199816088bb 0x59e2f08a8a82c3 0x52a252cb4d0001) (w 0x3b246c9414b85d6 0x14be50e87848a2b 0x184c03780871ded 0x156e10e85168a83))) (q (q (w 0x1d3a2b3c1670df1 0x172642288991cc6 0x39aa2fcc2210c15 0x6d43c8466385ba) (w 0xb242d6469b8f62 0x16ec2c9857a8dcf 0x140a2bdc6130b72 0xf241e38505050a)) (q (w 0x22cc32286990d9e 0x35ea142c3b70c92 0x1d447398535186a 0x219c0d88b490ee6) (w 0x316427a84f710ea 0x1bc0b881990202 0x184c3ca883318ca 0x2bfc27a801e8b27)))) (q (q (q (w 0x20cc0b88593103a 0x6c43b945938f2a 0x219c27d8875002a 0x31942c98001010e) (w 0x220227dc7951066 0x75c3a84593839e 0x6bc0d180951102 0x1427a8cfa8347)) (q (w 0x564199838a8b73 0xd6c1238bdf01ea 0x353a0accb550266 0x45470743339bae) (w 0x25742e384a08e87 0x166c69747858d86 0x20ec5da88268f37 0x1b8a3e8c7890f52))) (q (q (w 0x24d42b246e38a1a 0x1da40e787608fb7 0x71c3c447538ea6 0x1dc6ef864c838f) (w 0x207a3fbcf0f08c2 0xd146e1806f1d52 0x42432886871256 0x202442384d10c36)) (q (w 0x186e3b0814715e6 0x20ae0a384d10a05 0x27dc2ed807b0e15 0x233449580d30686) (w 0x1b4c328863f0d0e 0x186c000882b0db6 0x1f0c41a81470212 0x2024423876109a2))))) (q (q (q (q (w 0x4bc3e240d395e6 0x9ac6314147824a 0x2a243b5883a8bb7 0xd246c483db1b66) (w 0x20fc03183af0c1a 0xa427e813d132a 0x1743e24063923a 0xa6c6268a5d1662)) (q (w 0x20fc6c4826b0756 0x186c1bf81de8c37 0xd6c4ca84fd034e 0x4f43dc8d0906b2) (w 0xa6c52e461b923a 0x16c02e8063154e 0x186c09e8995123a 0xc2c2ed83ae80c7))) (q (q (w 0xa403187c51b5e 0x18e48e883f0c36 0xb9631e89e705c9 0x267c246817b168d) (w 0x162405f45db906e 0x327c22188430d16 0xb842b3461b886e 0x211c2c88057177a)) (q (w 0x141475984b70196 0x186c39586cf0a06 0x126441f8a2f0e7a 0x2dd44fc42e1886e) (w 0x20ae27c8a4f090e 0x14ec63582b10159 0x16645fc850d00b6 0x10dc1ee882b0d16)))) (q (q (q (w 0x1b3c0c485049057 0x1bc41584410e56 0x20ae41d873d08c2 0x20ac20f8189145d) (w 0x20ae41d806f0e7a 0x234e48d8a9f0bad 0x2a8c4218edd1425 0x3ac6fa8839097e)) (q (w 0x3a62470c83f0612 0x186e41c861b0dd2 0x210430d8f511be9 0x20242eb85090a1a) (w 0x211c1ed88e102b2 0x13cc20f88d300ae 0x1f144fc8001091a 0x20ac0478089012a))) (q (q (w 0x20ec27c806f107e 0x166466941598bb6 0x202453c80568bb7 0x22b45e0845d04b6) (w 0x1b544bb865113ba 0x14144218bd50db6 0x1cf421283db0b2a 0x227c41c80b108ae)) (q (w 0x20fc27b883b06ce 0x5ac4a8819a8b2b 0x422b85950c37 0x29404980b11076) (w 0x176c0ac87a100de 0x20e2374c0290056 0x2abc64284b7113e 0x20ae0cd864d1296))))))))) (q (q (q (q (q (q (q (q (w 0x22b627a848716e9 0x2b540718ed5000d 0x211c25b8057177a 0x20fc2798eb30a06) (w 0x211c53b805681c7 0x190c57084bf1012 0x1d8400a80e308fa 0x46ff871f083e)) (q (w 0x32c230873d0122 0x252c367882b08ae 0x192c32688b30d8a 0x1e84013806f0336) (w 0x20dc420883902b2 0xac2ed88ad0d16 0x190a071c6e90052 0x1ac40a984230fbe))) (q (q (w 0x190c02b8d4682a7 0x116464286b70d8a 0x207c601817502a6 0x20f4570880914ee) (w 0x140a0a9c7c3106a 0x1944367819d0936 0x107c22186bd0e56 0x1cf23efc47d09e6)) (q (w 0x1fdc02b80151afa 0x130424d88470ec2 0x26c4642449b897e 0x54048873d08c2) (w 0x1f7c24d89b50ec2 0x1bc071816b02a6 0x5643d080270022 0x1a2c41b88411072)))) (q (q (q (w 0xa401585db115a 0x56462a883b0dd2 0x54e48d8bf681c7 0x127c02b8d471075) (w 0x207c632864b0d8a 0xf745708809001e 0x27c48a80010b2a 0x1e840378437011a)) (q (w 0x11f43c0852102b2 0x3212046c05d09e6 0x1934211894b085a 0x31540b88c650fc6) (w 0x44c08c86250d62 0x1f0c41a81711eaa 0x2b8204fc7810f42 0x207c53c880918aa))) (q (q (w 0x23441b868b013e 0x16c02e84f308fa 0x5643d0806f0086 0xb82046c5210932) (w 0x107c41d83db0642 0x12345a384f3106e 0x20fc037808d0f8a 0x20ea046c15901c6)) (q (w 0x22cc36780571e72 0x1bc62a881f18ca 0x1f140c187810f42 0x564071808d00b2) (w 0x1cf416f863c811b 0x115c23080cb002a 0x5c438f882b0ec2 0x13dc34588371076))))) (q (q (q (q (w 0x32a04fc4990a42 0x321429e84571266 0x82438a894b0a4a 0x1fac36e864b0c9a) (w 0x1f0c41a86a90cb6 0x1264290868b106e 0x1bc3c08c55013e 0x20ec0ac87a10b7e)) (q (w 0x38c04684f707fe 0x32f2046c4990a42 0xac410e89ab0b1a 0x175c66880b3065e) (w 0x12343718b47152e 0x16642868a190f8a 0x38c24c808d1082 0x3ac6fa408d82b2))) (q (q (w 0x143450c8c410f8a 0x20e4071883f0b32 0xd9c525409f811a 0x1643e280e91506) (w 0x121c27a80e3107e 0x27e04f808d1072 0x20ec26887470e25 0x15c2ec884715e6)) (q (w 0x54c24187610baa 0x2cc3e28147187a 0x37d45278b4700ba 0x23441c8487013e) (w 0x236071883f02b2 0x27e2f08e6f1d79 0x2ce2bc847f0b01 0x24941f8842912e1)))) (q (q (q (w 0x56669f83da828f 0x127a158cdf908f1 0x2f4c43d42e1897e 0x36221f8c86f112e) (w 0x146c1ac835b04aa 0x10a6749876887ff 0x2bba216c2c90fb1 0x27223cc59b09ee)) (q (w 0x2762c081f10306 0x316a23fcc990a1d 0x1b0c24f44838b36 0x3b40748b468937) (w 0x1ba61ee8c8a8b2b 0x2b823a3c181182d 0x39023efc3dd00de 0xd623f5cc6b0452))) (q (q (w 0x242a3edc22b0fb6 0x9bc606482b976e 0x2e5a137cd5502fa 0x2bd2469ca411b0e) (w 0x2840f748e195b2 0x2fdc0b1850b1206 0xabc56e844082c7 0x1ad464342af80de)) (q (w 0x1da44fe88808a17 0x1afc24246b59022 0x46c43946bf8e16 0x23ce4c786fa8e17) (w 0x200a45fc3a3117d 0x21141ba81d51e76 0xec46a248f989a2 0x1c4c5ff89258bb2)))))) (q (q (q (q (q (w 0xdd426888f91132 0x23e6422877103aa 0x21cc27c8f630f65 0x358c5c5861510ca) (w 0x24b642288030b22 0x153c14486270d51 0xdc41b58d6310ca 0x22641b5c90b1c12)) (q (w 0x1b6c3518651125a 0x200c44587e50a06 0x15c1c6884503aa 0x222c3f2836a86e3) (w 0xdae42281d51006 0x1a8c1b58b511131 0x3d021b5c057071a 0x14145a8889908ca))) (q (q (w 0x21cc27a836b0db6 0xdc42648a31099e 0x222c42a8057071a 0x2274422877103aa) (w 0x358c432436b91f2 0x119627c8b5086e3 0x229a1b5c36b10fd 0x21fc44588550fca)) (q (w 0xdc61b88803108a 0x1bcc15e825b1941 0x12fc25144c98c7a 0x26cc1b544cf87c2) (w 0xdc444c88f98b22 0x13cc20f8b2886e3 0x17a230dc61b125b 0x23ca172c2e5185a)))) (q (q (q (w 0x540ec8ce1175a 0x17a61b887b306d6 0x23ce2f488f908f5 0x60479680a30df5) (w 0xec44e28aa7199e 0x1ecc1b58015108a 0x38221b5c42506e2 0x281444c836b1292)) (q (w 0x3cac43f888d11e6 0xdae401884508ae 0x24cc1ed855705c9 0x19ac44c42e58b22) (w 0xf24350894505ca 0x22342f4874f058e 0x2114795887f1006 0x1b6c335437186d6))) (q (q (w 0x1aa41c689c491e7 0x277437382890c4e 0x1f9412185050daa 0x278c18f846d1116) (w 0xb9444c88f30d46 0x3cac43f888d06d6 0x17a43a78803108a 0x226423689e506e2)) (q (w 0x3cac43f888d05ca 0x17a43a782c706d6 0x152a172c803108a 0x90e12184050bde) (w 0xec417287471389 0x305c418436b908a 0x82c1b08e5486e3 0x16ac6be881b0e0a))))) (q (q (q (q (w 0x8dc2a1874f1b12 0xeec432861f0e46 0xbbc2c184250772 0xaf40b580c70f26) (w 0xe9c5ec8b690c0e 0xe341388d8f182e 0x223444587e5138a 0x21141728ceb0762)) (q (w 0x22541b587b31132 0xf2063cba70a1e 0xf644587e50786 0xdcc1b5c4310b0d) (w 0xf41e585ab0b5e 0x222c3f283b50766 0xece61e8bf6807b 0x240a218c3c91089))) (q (q (w 0xd122a1c02d004e 0xaf4218454b86d2 0x13162628c7e8863 0x1bea0fbc3bd03ed) (w 0x206c33b822501a2 0x18bc1e3839b06ca 0x82429386ef0d46 0x2efc16782d30dca)) (q (w 0x82c172888b0fca 0x29c0cd87b28a4f 0x47a2c3c2e500de 0x2c44f445ab911a) (w 0x1e4c5c08d6108ae 0xb7c42283db10fe 0x165c2c485ab057a 0x2ff22cbc2e5111a)))) (q (q (q (w 0x115c22f88650b0e 0x21fc3c982851ac2 0x226444588550fca 0xaf42c3c8450b2e) (w 0x17be1c183548bd3 0x21fa303c38d00ad 0x22746b188651b2a 0x165c44c88950c0e)) (q (w 0x2bfc5c588728c4f 0x1722317c2e50b3a 0x2ae41cd869313ba 0x1ecc27c8f2d018e) (w 0x1dc402a8d6d0c5e 0x181c172850f0c4e 0x358c43285971132 0xe6c01e88448c4f))) (q (q (w 0x1a4446689dd0d32 0x1924325864d1166 0x181c44e8d6d0c4e 0x21fa01ec5971132) (w 0x149c15c8091006a 0x172439483c906da 0x1a4c34789dd0d32 0x2114063839b0f26)) (q (w 0x15401e881b0342 0x143c2f482e50b3a 0x35b46b18865112a 0x165c44c8607113a) (w 0xae404886fa806b 0x19dc293874f01a2 0x8ec1b682d5059e 0x17a444587290792))))))) (q (q (q (q (q (q (w 0x181c44e8d6d112a 0xd41c785971132 0x211428780550b3a 0x357a01ec2e50f26) (w 0x1dc46c0887f0cca 0x211444e835d06ea 0x1c345df8586818f 0x17cc249831d0bbe)) (q (w 0x23344a280c70bee 0x211401e869d0d42 0xe3444587e51036 0x22746b68d6310ca) (w 0xbbc2cb88990c0e 0x10041eb403d806a 0x82450d8b0108b6 0x1c2438686a5177e))) (q (q (w 0x17cc23484930e0e 0x22bc46689dd0bee 0xf1c34c869d0d3e 0x222c42a87e506ca) (w 0x211444e8d6d112a 0x21942cb889905e2 0xd41c786071ac6 0x1c2c40d4035807a)) (q (w 0xf617281a109ea 0x206c15c82270069 0xb940cd8aff00de 0x13dc79a40358bd2) (w 0x22cc36780570cca 0x21fc3098499006a 0xd641885971132 0xd4063c4f510e5)))) (q (q (q (w 0xb9412d8271006b 0x15ec64f8898859f 0xa4c14d841f00de 0x2ebc28789e11466) (w 0x184c172820315c6 0xb9438b81f685e3 0x22746ac85fe83ef 0x2d2c25b84bf1956)) (q (w 0xc76172845f1abe 0xc7444c81f71ddd 0x32aa0fbc4f710ca 0x184c1728cd919b6) (w 0x15042d98898863b 0x12dc3f18b410c02 0x2f6444e8ad1083e 0x143c26783e10b02))) (q (q (w 0xbc418e81f7112a 0x22cc362894b0d9e 0x664432864b0c9a 0x68401e84f71036) (w 0xb3c43f861305ca 0x15c44e40c7818e 0x103a0fbcd5f097e 0xb940cd8b4900de)) (q (w 0xe4421885aa85e3 0x20c417888b30d32 0x194401e819885e3 0x7dc44c43d78db6) (w 0x13dc43241f785e2 0x13d443983d703ee 0x21fc16780c7006a 0xb94138831c806b))))) (q (q (q (q (w 0x3c7401a81711062 0x39940ce40c790fe 0x2fdc03782b505de 0x206c08d897d04e2) (w 0x305437d89d903ef 0x184c17289cf02d6 0x5c441884f510e6 0xb3e43f8f1d006a)) (q (w 0xb3c655830103ed 0x13d44e78873018e 0x1d3c3c981711062 0xd40b5861305ca) (w 0x3c3a063c87f1e3a 0x21944f481f792a2 0x31c05a803d09ee 0x7da05ac87f1e3a))) (q (q (w 0x3d1443940c788c2 0xcac60b41f789ea 0x5cc41882cf97ee 0x2264655845f03ee) (w 0x31c3a782df05b6 0x13dc40d887310ca 0xa7c0d084f5007a 0x3c7401a816b05ca)) (q (w 0x2d605a817390fe 0x5ac172839306e1 0x3c7401a81f78762 0x21b441842f190fe) (w 0x2112195c3bd063b 0x305c41883971d76 0x68427a881b10e6 0x3c7401a816b05ca)))) (q (q (q (w 0xcac1b8c77110fe 0x21fc78e803505e2 0x2d41b842f1816a 0x21fc78e803503ee) (w 0x15c1778bf683ef 0x206c0848363145a 0xd40b582e50e92 0x2d43b8887f1e3a)) (q (w 0x34641788cab02e6 0xec405a877110fe 0x226205ac84503ee 0x107c432857b18a6) (w 0xf44f084f719f2 0x7f443f8f1d0342 0x1bc14d828d0526 0xb9405a86131466))) (q (q (w 0xb9465b831c807b 0x21fc78e80350c26 0x2d462e803d016a 0x1c5c2a88d82806b) (w 0xf616e861307f2 0x1eca05ac32912fd 0x167430a803509f2 0x29422a403585ca)) (q (w 0x2962ce842507e6 0x31820b9c2291af9 0x332c03141a18526 0x36c466c8cbc83ef) (w 0x20fc5a2871705b2 0xa6e2d08227056a 0xad46d881a1074d 0x23ea0d0c5a1044e)))))) (q (q (q (q (q (w 0x118c677843f0a7a 0x23c420f873d0056 0x36241498e8d05ae 0x240c037883f049a) (w 0x368c41b82b5057a 0x210c113830b0b42 0x2d2a172c2710536 0x24542318f0f1372)) (q (w 0x113c0458a3f0e7a 0xb946248da50202 0x368c66088370f42 0x240c2d0883f0616) (w 0x9c414d8843044e 0x36a450a87c48537 0x25fc5fb81a101d2 0x6862d082710536))) (q (q (w 0x26fc12f84ab1e49 0xbb465e85b306f6 0xad44bf857d1d1a 0x16846d88cdb044e) (w 0xa6e4e0805d0116 0xabe643853d055d 0x2704660829b0f89 0xb5c2ca80aa8537)) (q (w 0x175440242e58012 0x3b41728cbd066a 0xad466d829b0266 0x6842d082271382) (w 0x3aca14dc97f1b62 0x211c41d8b6b11ce 0x16845a38cd11b8e 0x20e413381011b62)))) (q (q (q (w 0x3a407682271de2 0x362c3d087c50246 0x1bc4bf829b04e6 0xcd454b880485cb) (w 0xb9415c824d1bb2 0x99c13987c501da 0x1684113883f0536 0xa6e6d8897f0342)) (q (w 0xa6c01785db1009 0xa6e0d0822712fe 0xad4692825504c9 0x9562d082271952) (w 0x9465e82971355 0x1434181825504a2 0xa6c113883f12be 0x6863f881a1100a))) (q (q (w 0x34a212ac50b18ad 0x253c17a42658b32 0xa6e155866f075e 0xd2172c08713e5) (w 0xc4c01a42ed8bb6 0xbd6620803485e3 0xc4e39c80771019 0xc763a8807710cd)) (q (w 0x216a195c6bd0881 0x20443a2887d0596 0xdc65d487f910f6 0x192c12d894f0f59) (w 0xf5e108819d121a 0x21ec43e853f0d69 0x20621f9c88118fa 0x2aa21fcc76f021e))))) (q (q (q (q (w 0x369a200c3e108c2 0xaaa207c181199e 0x253c1068e010476 0x83632686710c96) (w 0x20643a6807903f1 0x292c0d641f9886e 0x147c13f423b89fa 0x1d60d9807484ff)) (q (w 0xd20d9c5d70069 0x2a8475344319276 0x7e4431445593ae 0x116e5508be283f3) (w 0x23c2165c4630595 0x2c0c6248d7b0526 0x252c15744698b42 0x4040ce864d13ba))) (q (q (w 0xbfc44d846308d2 0x89c00188911722 0x1d440df82bd00de 0x68404d87b50116) (w 0x293c43a42af853e 0x226c35384698236 0x1745898751108e 0x219c15d82b50116)) (q (w 0xeac1d883af1ac6 0x2244607817d0f6a 0x3c3a249ca79103a 0x219c0df846912e6) (w 0x5f43da83af05de 0x82c40e8891181e 0x273c3a882b700ba 0x29e40018233048a)))) (q (q (q (w 0x16744238d630926 0x244454889a82fb 0x11a615e82b31986 0x86c249c3bf1af5) (w 0x12ae6fa88748437 0x1bc013893f0236 0x224410d82b308d2 0xec453c881d181e)) (q (w 0x404255421b8756 0x22cc18e819d1782 0xf246bd86991a4e 0x224410d82bd0526) (w 0x20743da83b11ac6 0xb9c53c8c0f0756 0x28b210dc7b5108e 0x6b461f810115e6))) (q (q (w 0x211c0508a350c26 0x184c52442e7903a 0x2841498a330566 0xb9c30986d88527) (w 0x2841498d7b146a 0xec40be891b0436 0xebc60783ab05de 0x350c0d6417d94f2)) (q (w 0x86e05081390526 0x118c3cc85831c49 0x39440488751037e 0x11a444d821b0f6a) (w 0x277c1128847168a 0x358c43388910762 0xeac002817d0a1e 0x86c615871c8437)))))))) (q (q (q (q (q (q (w 0x143c3078e248437 0x143c02a821b02fa 0xeaa0bec3af02fa 0x35ea10dcc0f0926) (w 0x303c2ce8f2f19da 0x9c410d429384e2 0x150c62489de8437 0x2202159c0ab1a2e)) (q (w 0x26440d184f9125a 0xacc0508163187a 0x1bc1d58c0f075e 0x211c2ce8cdb0526) (w 0x118c10e825112be 0xb6c3a887171136 0x219c10d817d1852 0x311a0b1c2711ac6))) (q (q (w 0x9444af8163055e 0xa4c10d8c29043a 0x358c433817d075e 0x35646a2416384e2) (w 0xe7c6c788911626 0x280c391417d82c6 0x226c42381bf16a6 0x58c433816b02fa)) (q (w 0x2446b187510f6a 0x164077871d0142 0x6fc45b417d82c6 0x345c5b382bd108e) (w 0x358c2ce806f0f6a 0xe9c1d8816302d6 0x5f63a8827102fa 0x1c720d1c0a107d1)))) (q (q (q (w 0x1640be80910306 0xd20bec1630346 0x16e401a41a3979a 0x16d406584808437) (w 0x42c62c8761186a 0x20d43e185bf0202 0x20dc27a8839107e 0x32c4ed881e8527)) (q (w 0x1fdc55481710e7a 0x1a2c0468293159e 0x20e43c08d63106e 0x31543d084f51076) (w 0x14c0d088410002 0x38429a81dc8527 0x157420d808d197a 0x1ff41c1860107b6))) (q (q (w 0x12fc26088470ec2 0x14c0008293096e 0x20ec41c883f0c26 0x11442040e189ea) (w 0x20e4404811b0fee 0x353430041dd89ea 0x1cf429a8cbd070e 0x13dc046883703ba)) (q (w 0x1d8400a82a50c26 0x12dc25f84c1108e 0x20e40708c551076 0x1a2a0eec7a109ea) (w 0x5c456783dd11ae 0x184c6a68f2f103e 0x1cf2149c4f51072 0x184c65e8535018e))))) (q (q (q (q (w 0x207a063c4f7106e 0xabe0b58171059e 0x1a2c065847507b5 0x18845678acb0e7a) (w 0x20fc14980c7055e 0x20e427b8837011a 0x115c26440c789ea 0x1b3c42085070a1a)) (q (w 0x1d84459884305d2 0x546538ec70eee 0x13dc41b80c70002 0x384404811b03ba) (w 0x1e043d08c551076 0xe22063c4f51072 0xa5c65b809f002a 0x184c6c3867d0c22))) (q (q (w 0x35e204fc4f50a32 0x38630982db05ae 0xcea0eec61312a9 0x79e0f281e703c6) (w 0x1c6c4f88e4314bd 0xd418688cb0d96 0x20bc580882c8527 0xabe60287cc852f)) (q (w 0xd2159ccc510c5 0x1c843da42cf9356 0xcee243803485cf 0xd2181c3030069) (w 0xc2401a4307860e 0xe7e2f180348613 0xd21f4c5e50069 0x174401a44698ba6)))) (q (q (q (w 0x121e2ea803488eb 0xd2249c50d0069 0x173c01a44ab9236 0xc562df83148993) (w 0x123a285c5e10069 0x123401a448f8b7e 0x122e2458034891b 0xd2186c30d0069)) (q (w 0xc3c01a43118622 0x14364c28034861f 0x143a293ca4f0069 0x2a4c01a450f8b7e) (w 0x15ee53b80348aa3 0xd22c3cb1d0069 0x2e2401a459791ae 0x16ce44f80348b57))) (q (q (w 0xd22dcc5bf15c9 0x1ff401a45c9978e 0x17465f080348b9f 0x2b1a2e9cc430069) (w 0x16fc62345d58b7e 0x176e61380348baf 0x34322efcc250069 0x16fc66f45e18b7e)) (q (w 0x179658880348bc7 0xd207bc0f70069 0x367401a45e99786 0x181e6cc80348be7) (w 0xd2313c9010069 0x2e3401a462f9a22 0x1a3e2df8cba8cef 0xd2348ce2b0069)))))) (q (q (q (q (q (w 0x2ef401a46939bc6 0x1a9e6e580348d4b 0xd235ace050069 0x12bc01a46d99bea) (w 0x1b962df8a5c895f 0xd237dc9930069 0x2c3c01a47078ffe 0x11602280348e13)) (q (w 0xd2385cbf90069 0x16fc5d7470d9cea 0x18d631a80348e2f 0xd2390ca970069) (w 0x16fc5044723939a 0x1d3e2df8d848e8f 0xd23b8c5bf1c31 0x64401a47939d86))) (q (q (w 0xff62df83fc8323 0xfd22d8c5bf0b61 0x16fc45843f58b7e 0x1eb660f80348f33) (w 0x1902332c5bf0cc9 0x3bac01a46418b7e 0x1f962df89de8f67 0xd23fccad30069)) (q (w 0x3a8401a47fd94ea 0x1bde37b80348fff 0xd232ec5bf0cb9 0x16fc791480394f2) (w 0x2ee05d8034900b 0xfba40dc95f0069 0xce401a43ef8b7e 0x18de2df86368673)))) (q (q (q (w 0xd2020c5bf0081 0x306401a400f801e 0x21164ca80349063 0x2c1202fc05f0069) (w 0x2eec01a48558b7e 0x1c96392803490cb 0x369a025c5bf0095 0x19c01a486d8b7e)) (q (w 0x9e613c803480cf 0xd237cc6f90069 0x59c01a45678ace 0x102e205803482cf) (w 0xd2439cd0f0069 0x100c01a487f9b36 0x222e2df8dd48807 0xd2371c6e30069))) (q (q (w 0x23401a415982b2 0x11fe2df847e811b 0xd20a9c1530069 0x2a0c01a488d978a) (w 0xac615880349123 0xd244ac5bf1321 0x22b401a40e381c6 0x99613280349133)) (q (w 0xd2207c5bf081d 0xa9401a45bf97d2 0x227661a8034854b 0xd2063c0c70069) (w 0x85c01a409f813e 0x85e381882e806b 0x137425384190065 0x60468044a794e2))))) (q (q (w 0x7b442a44dd89fa 0x56c19b80fe913f 0x177c24584b101ea 0x13f409a8c510622) (w 0x143c3078bd881eb 0x13f40a98c171aae 0x9ba07fc18109ba 0x137419d8ee70b3a)) (q (w 0xc8c2eb84fd134a 0x2a07fc18101fe 0x31b2005c2db05ae 0x9cc086415b8912) (w 0x4362ce80030136 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,8412526042863006523531),(6,1026919682631073939),(7,999901933895303246),(9,460550267830307604527801688089),(10,14966702233),(11,14362787926),(12,589388002770738417019819339684221330645021),(13,8377647825138995449960361045000223),(14,1085497268072161446),(15,14362820694),(18,1026919682966642856),(24,109413756493959),(26,136904701288562),(29,65289410679054060817121415),(30,72846304031963840062546089),(32,9187428918740993122419),(34,136904701296754),(35,1433759),(37,842273197487636595),(41,122607827943471),(42,15168037003),(43,2039994),(47,6936818045460558168178),(48,74962256289212361784475745),(49,7932942225441410990144),(50,1121528812326477993),(51,136899600736370),(52,455997149047937053395895111328681188007950),(53,1080966727188471920),(58,5801299041202072351840430887002126),(61,122406174417886809864421391),(70,9597501504),(78,71938539593949961595732102),(79,5050924174663205554397294424817778),(81,932332544376094855),(82,999917328669204615),(87,927837191354318991),(88,13960339654),(89,589327770461642793920592470030),(90,8523229028602338467990),(91,1040455773703315625),(93,1017936123883069554),(94,240186966941090537341242687500),(95,1085497268072161425),(99,122606150631488),(100,1121499123834839191),(101,1080977166776803392),(102,62870636585526976587071624),(105,74960116115560210897567775),(106,849263441162063704976221536281),(109,68623707732133345900019043124610875426),(110,282270278373169389826809610246),(111,1085490119702847633),(112,68916999776635988869259406),(113,78624142016576),(115,122059683864718),(122,7932942212246935855218),(123,118761685311602),(124,123615100178952994481725446),(125,136125575894832257351907518491613175422997),(126,19647258425752038678929430),(127,118210050777247),(130,13097638680886774136866),(131,1012654900665982928595003260938),(134,1035927981598695563),(143,16175104176),(162,963870386017198219),(163,69823657410009292785180806),(165,11806758442431200821280),(166,8412544060560386654376),(167,47757034378689846800810014),(168,1103506167077249194),(169,6899870498173819601010),(170,113643491678320666228826199),(171,14965915678),(172,127008895606898),(173,1040456872677785747),(174,463043376061025054576750100511),(175,10201727009),(176,7969808679346279465096),(177,1116995523670392952),(179,136903694557298),(180,614090803816416128959360786567),(185,1040434330005020807),(187,100616052662419),(188,129754922918058),(190,1116995523670302840),(195,113262180851790),(196,1179681),(199,1121530463808970980),(200,124257096065138),(202,1967611635298214628990811881299983),(203,2089306092920087586909012038434833),(208,127005874454574),(209,842266599142613106),(212,1072112596985051201050039861270),(216,10551929455767118389273),(217,124258908258418),(220,86443509197128211359801366),(226,9150548929847785488473),(227,52780920479769),(228,86867928686625),(230,443208830377710789114013671453),(232,13825064993),(233,968374535870177414),(238,8523400165387843002538),(240,1445722007349682208),(243,247723820377620494),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,132506319282351),(250,14905419600110310195234),(251,7932942225441410826304),(252,39881505337842623694847602782835703855),(253,19647258430245742634549270),(260,23757471843),(262,86743637538542289527496718),(263,2089335797133173826439968242941962),(265,1121515066954801321),(266,927820694585745436),(267,131953878499389),(269,8486470661086043594866),(278,71939609680754869359984774),(279,1035927981531660455),(280,1035923583082487942),(281,1035927981128999046),(282,1035927981531652230),(284,1957934),(285,69521167673662054769836182),(286,239478555724302879372056982676053456799775627191435274),(287,277330306866150144393750085666),(288,11843201539279130247199),(289,277330306792439746886575341625),(295,1932106369059119136),(298,34155991682703462462791694),(299,9150422813660022513722),(303,16175055023),(304,1342104577746755594),(305,71937986173611153112129687),(306,8523359645634908962930),(308,8412557571358463312011),(315,846820507706706249576388157522),(316,1121527162656366706),(319,134702188298408),(321,7870367244415686452791706793541649),(322,47688082829924539403196348378600677402),(323,36574286156377732552261664),(327,8855274878243026100282),(328,130304208887976),(329,3793263718511453111298992850067481),(330,911198830801286066893874798640),(331,886437612163849164542370693178),(332,279805582297415733729571758112),(333,3793231542041892811781556156940302),(334,72544330615281340294414475),(336,108202698242195238399959087),(338,1121515066619011186),(343,62265066808017147323080719),(344,968388832675364978),(345,8855364976076176875535),(357,34155954825249060334985233),(359,129757875617906),(368,12618117935304398225478),(370,122051092537359),(371,9150296712870456139806),(372,255044967790932804961032200217),(373,11806758476516061282336),(374,127006881923186),(376,136904365752434),(378,124259243802738),(379,284752505349182113926925770781),(381,11289920813158069854226),(382,1892511),(384,824258249356419210),(385,100617462112370),(387,102816485367922),(388,99517816004722),(390,102816619585650),(391,100617327632498),(392,102816350888050),(393,7600878292668978028559),(394,819754100241612915),(395,13577853039093062574127),(397,131951999451169),(398,9150512881256066441231),(400,10603995169),(402,1116992773749678110),(405,1945599024791339022),(408,9150296712868308394014),(409,68915671624572380950765718),(412,115461405974642),(413,14430134386),(421,23879015370789649801011222),(422,8855405529915917942896),(423,8486470650642897944723),(424,19647258394225192691089440),(427,8486344547653704138899),(435,15302598863),(437,32946918298133546993516578),(439,132507124908255),(440,594280739692488682296818008151),(443,96768768483467),(444,1116994974383554617),(460,23878683279857277890461727),(463,136905640812658),(464,106394327382951211756339232),(465,125359493865611),(466,5608458770086332391440),(473,6899870498174692049030),(480,6899906538516784431238),(491,3813556026193075980536481566605326),(495,3579060206902842753046),(497,846820506821127387566534443087),(498,1085489570417098953),(500,16443154546),(501,136903694860366),(503,1117022462577942643),(504,106394622747093496196890656),(505,614090803521047506708350033967),(506,7637789811713487462515),(508,8855256894083166822423),(509,1049465170840576134),(510,9150670552327431503987),(511,8597025012095827361942),(512,255044967790932804960025493521),(513,69520134538887693346193522),(515,136905372762190),(516,136904768397465),(517,6862796847897752903769),(519,67103279104905958256795763),(522,7600896314764337471503),(529,181424519471114),(532,3083225875400515832252913238269984),(534,279805884528870633537433624608),(535,1121530461996384313),(536,136903291977842),(537,1085468127255675049),(538,299615645461887276137289482254),(540,12483190848),(541,15237537589268316872726),(546,1116992773347090489),(547,931005871429744086342016106550),(548,16174751925),(550,257522661221303457866307723295),(551,828762946549137542),(553,8781677118012179751047),(554,136903627571369),(557,1121521665970733237),(558,111230326070596803785916464),(562,1974431),(564,134155586650226),(567,1072111387911702669827462397966),(568,549706433878633453079281008662),(569,16174948559),(570,134155586912370),(571,594273485916183028096438468744),(572,13960339591),(575,68613440169665423645761651),(576,155185875094005305429377127046687840534551),(577,15168299178),(578,1522279351851835410),(579,134154512908402),(582,14161174642),(583,117661905338483),(585,15504007282),(586,828762948696744074),(587,4464634536726639345696),(589,1860035030454779974),(594,96720485545050480612474905),(595,5030587292675215535707412459798663),(596,824242854582894678),(597,842271545871089778),(599,124257364779122),(606,15054083459546891345990),(610,12618117929805699014681),(612,124808731189362),(613,136349643120727),(615,103367622153040725921095702),(637,86447346691911525467422751),(645,16712114290),(646,9187451427393482580082),(647,15436898419),(648,1004414329884655786),(650,5801232187299396441460599062470678),(651,5030631862748276263157399928823974),(659,118211057238130),(662,279794095989347741577211330592),(663,113254932652091),(665,71939646596776410226499790),(666,1071952930192629902),(667,12986944724889504055321),(672,8228040583872667443215),(673,102816082485383),(674,8781690634857973473415),(675,26297162157928486757777430),(676,297137347494716231541116469282),(677,11437526291493953937430),(679,34156139337725794375295008),(680,1017928977057505394),(684,9187505491482617766023),(685,5030631862748276263157399928823977),(687,1117024664621465768),(688,72544146395566073649102998),(689,74962293218737005958660296),(690,74962256325246109491724454),(691,9187505488181733982322),(692,34155069304946488477171729),(701,842273746773524594),(706,111611772813446),(707,1121511768218574962),(711,102266796138550),(713,1116958682647896093),(714,13892771987),(715,127558852591730),(719,69823804979453883109982342),(721,14430101679),(723,710614156725252678529719926816),(724,122609371627598),(725,129757875880050),(728,102265185525790),(729,118761685827698),(730,8892357563210836279438),(731,11806208973589243486237),(732,8523233532200489115763),(734,71946493708433412669367604883407241247),(735,129754990026866),(736,130856850415789),(739,93696068076206599713513494),(740,8191327264456335057010),(743,1121515066753458290),(744,972895730905194610),(745,8338896697503398379634),(746,6863013045421294633075),(749,68311208710241123220471862),(750,8191183131674529751187),(751,846779544618819698),(752,56826413437437135541125235),(753,136351992619123),(754,8560329699376724770930),(756,134155586953330),(759,1121496924475826326),(760,1080947480969617441),(761,842274297670066290),(764,9187518983037966016681),(771,846779546565165170),(773,1121499123901980838),(779,14351864145614343323654),(780,87421577379936),(781,549708849627267291789582917646),(782,14647012050793696149510),(783,14315123789751604543522),(784,3579064710499651502097),(785,14942159955973048975366),(786,15089733908562725388294),(787,842274297670320242),(788,31435871731116696058249230),(789,279807093454649707523289243680),(790,3514655),(791,136905036890226),(792,57127316186261854995341326),(793,9187500967539139477657),(794,571995703660423508267468111986),(795,6899902026121064046707),(796,1026924631440031898),(797,616564265157791339876579729574),(798,16174940336),(799,3547417),(800,8191318250110523105395),(801,12618036865563303231567),(802,3416349),(803,828762948495417479),(807,1121530462063755417),(808,3547423),(809,11142342363015744405542),(810,14647165183078376472610),(811,26576044090),(812,963869287847886934),(813,26844479546),(814,963873135265931379),(815,1445717609303105568),(816,9187559539074045223080),(817,132506654728361),(818,1117010367815245913),(819,11031603344631304355874),(821,1585329197751205905),(822,3023151),(824,3481903),(826,34155991687194967395319822),(827,124256962101362),(828,14315123807345938333762),(830,124807254859944),(831,1589801458478759958),(832,113643491624268673533354039),(833,136353804386393),(835,3547447),(836,13208332681419566997542),(837,1035945575864393792),(838,34155733428283682555559965),(839,1117022462577901683),(840,1098993770350174322),(841,136904768422002),(842,13872496542762075086873),(843,80273610948675),(845,1080950779504238625),(849,3547457),(850,1121511768487010418),(851,118208976740466),(852,27381350458),(853,8892357586852550967441),(854,15052993570294320398402),(857,1589895470011703334),(858,846779546565189746),(860,24181431311140196295327758),(861,3514703),(863,4317051569790614134802),(865,3383639),(866,3449175),(868,3514711),(870,1116992767508553756),(872,8523395679932774531207),(875,4169450606599229530144),(876,125358755201138),(878,3285347),(879,711649014735487006),(880,1035908187906162790),(881,127003996086386),(882,129755929460851),(883,13577312604387119996975),(884,12618469216075332902937),(885,31435871654542306642878486),(888,9150512902143969075257),(889,16175087786),(890,100952906644960378473758734),(891,9187559539073642471538),(892,9187505468389987778674),(893,136903694680178),(895,1080962878159519856),(896,1080944184179867760),(897,131948912025659),(899,127005875413106),(900,1121520564311597170),(901,127007150391410),(902,136904164393074),(903,1121499123834757255),(905,4464634536726706454560),(906,3449191),(907,6936818044912748806259),(910,1116972981198831736),(911,3579060201952221806617),(912,134155922456690),(913,14429634674),(914,7785237651419573567602),(915,1026919683100868776),(916,11806208973589243494429),(917,3383631),(922,1035943925054292115),(923,1121523313292009641),(929,11437373171306787553299),(931,6863017558368448749683),(932,9187482952041386860713),(935,8191318241861233107059),(937,10200817688),(940,684627416971264024),(941,103366643761311),(949,9150621010532305518689),(952,12483190880),(955,279803768576604364068803043350),(956,1445717610041311280),(957,708163969013848118374596984864),(962,1022573837773095336522956595222),(965,1121528812863414441),(969,69520134534379144305754226),(972,7932924206644854841459),(973,15302516878),(982,8781618549774399660146),(985,102816619536498),(987,87971601793166),(988,842273746773524627),(990,4503145590547870250863577975439414),(992,837749804301860922),(994,80273610948672),(996,1004381884895191055),(998,927821796849270862),(1000,6862900416940857237518),(1002,80273610948704),(1003,8855473096552094556231),(1004,34155991763778153507848224),(1005,614090803816416128957213229191),(1007,60149335686491133622616095),(1009,23879015370781403396653070),(1010,851280397144834163),(1011,16175128798),(1013,74962256325246109491781767),(1015,41210936217151951820151936521968410656),(1018,1080977165501472815),(1019,255044967754003262176997064721),(1020,1040456872745427058),(1021,6899798441129268748321),(1022,1042382087290659613793833115686),(1023,1121512317907263602),(1024,5387070839945555353633),(1025,842273747041992818),(1026,6863013051470286495859),(1031,1072087206259336866963938205728),(1037,127558852329586),(1042,963872582959571002),(1045,279803768576604373966018437152),(1048,134155587018866),(1058,842273745968218226),(1066,6899902032168378056819),(1074,1076463127560872050),(1077,13577853039091116417041),(1078,8191318250108308570227),(1081,1017931725836279922),(1087,134152969150578),(1090,1080966725309087856),(1093,15369453683),(1094,102816619257970),(1096,999917878961684594),(1098,950359589014364275),(1100,118207097659506),(1102,824258247879999602),(1103,56523997375461360420307059),(1104,41210936217137444710276021427191939102),(1105,12322934001327489499206),(1106,15302598865),(1107,2292159902539861842452735504695327),(1109,160950038534037874867708354574),(1111,3383655),(1113,3383583),(1114,2629919),(1116,9150409306712719835270),(1117,31435871654537908059422734),(1118,1117019159009239136),(1119,1026944973747470510),(1120,1117024659184681049),(1121,103366643605651),(1122,1589806406348177440),(1123,2941215),(1124,19647110820264355939172366),(1126,3449209),(1127,299615645461891771489036132384),(1128,12550774938),(1129,75264524642111064458494120),(1130,136354006179992),(1132,125358889951385),(1133,3383599),(1134,299615645461932312132623532057),(1135,36574286124865180886564896),(1136,69521425955105635693109454),(1137,13872496542763753201752),(1138,1638588),(1140,3088695),(1141,1950141653927059482),(1142,36573843430029008950460454),(1143,1035946125621125267),(1146,3481959),(1147,100617260703894),(1150,125358353014929),(1151,34154552733070276633559054),(1153,102816082608270),(1154,11142297321521979711530),(1155,106394622792125097779666976),(1156,34155069282443334821085215),(1157,11806425149669892284448),(1158,14206428078128464511811598),(1159,96723215973969593341706272),(1160,770202401591640094),(1161,8412715214939620581511),(1162,10604380193),(1163,111225640025567413313937456),(1164,1020099166546597742856454406176),(1166,968374535870169230),(1167,11437526296992653131814),(1168,70428415494743934782554318),(1169,999917328803635350),(1170,16174194749),(1171,14508844018487257410519054),(1172,963870386419859479),(1173,10551974489564368805902),(1174,549708851730272677939047038990),(1176,2629947),(1177,16175136976),(1179,9187564043226314105007),(1180,1121523864993988761),(1182,132507124908234),(1183,19647258394216945615552526),(1184,1121530463808848073),(1185,963850593868234838),(1186,3514721),(1187,2892097),(1189,3481935),(1190,24181431311148993462222862),(1191,3449143),(1192,157786428801056),(1193,1117005969499996217),(1195,13577312604388730609711),(1197,9187577545776241746090),(1198,3383607),(1200,240186664156269352916145717279),(1201,1040445325121503367),(1202,2810167),(1203,195611453197918226425913270294),(1204,2810143),(1205,1292581477405999126),(1206,3088727),(1207,10588822942266880737311),(1209,1292563332980850710),(1210,819735405792378934),(1211,3547439),(1212,26599578134329822517215302),(1213,463043376060961994285355622414),(1214,102816149790862),(1216,1117010367546597430),(1217,2892119),(1219,136351656443961),(1220,279794096099992167325771186190),(1221,8486213898727913283599),(1222,1876156),(1223,87971601784979),(1227,1085491767493902508),(1228,3579064702805016444960),(1229,999901932284985486),(1230,999917878961684627),(1231,716152614697943104),(1232,824241204979908742),(1233,34156139261164601313984526),(1235,129755929600175),(1236,255042247670909137507758366745),(1238,19647258394225192422604814),(1239,9150301218122102784120),(1242,26599578080260235488075790),(1245,13893156945),(1246,569519521387309359251695526038),(1247,1044962120432017583),(1248,1040432130981970062),(1249,1035930175722233917),(1251,13208413754460270542886),(1252,19647110820264355939139598),(1253,1466517),(1256,14508844000472858901004302),(1257,74962293218737005958398120),(1258,1035930179480633371),(1262,3481969),(1264,130855441244333),(1267,16174940329),(1269,71939277589826895831220359),(1270,102816753819802),(1271,34155991687204313848086545),(1273,1818670),(1274,130304678641811),(1275,13872496542762679066649),(1276,87421577379904),(1277,19647258394225192691040270),(1279,1116976274834137143),(1280,2398324453952106733582),(1283,9150512885651294593079),(1285,10589273367651230875680),(1286,999886538785611791),(1287,13208332681418425950255),(1288,932333094467477639),(1291,13893157006),(1295,927803650880184337),(1296,13872496541113814548536),(1297,8191322730618527293575),(1298,819742001720664094),(1299,130857051963581),(1300,999917328333758611),(1301,1022632166377712273343293677590),(1302,19647258430258388293386262),(1303,3579024175354293133326),(1307,1071980969685639307),(1308,102816283967647),(1309,13208954238642357551174),(1310,968370137823649937),(1312,1026919682631073959),(1313,1080959577744744497),(1314,1080943079768596527),(1315,136349642858551),(1318,69521425950599287017750662),(1320,1040449725315760270),(1321,999917328870465671),(1322,1026942775261274262),(1323,747680009636225049),(1324,8781618568468245332103),(1325,136351858401432),(1328,11142189240628413808657),(1329,708147644862472143941228789777),(1330,115462278439071),(1331,122059885076619),(1332,1080982122230399088),(1333,7600743172038122463310),(1334,8486326530506415587462),(1335,151046518514938761147261861910),(1337,8191075032088930558091),(1341,1121530462131003561),(1342,2398324455051618361358),(1343,12987016787981636993041),(1344,15975173134247602159645),(1346,7627032798534148470356282938957846),(1347,1585320400987095065),(1349,136905573990569),(1350,1080982122229792827),(1351,1040455770481967273),(1352,10551929440923711389721),(1354,6775141882200729405055887107940362),(1356,16926990841650492131688462),(1357,103366643826847),(1358,1022428728394137754),(1360,136904500256983),(1362,1121528813870252208),(1363,103366643671179),(1364,29319698144468883111936022),(1365,11437274089914821189654),(1366,1292586425275514912),(1367,29319698112917294823981070),(1368,4888650045273050160963861810184224),(1369,10551803340134145040406),(1370,1121523865061089449),(1371,8781650092566124912779),(1372,8191142586083274047633),(1373,7674566190327676354696),(1374,29319698112943136233275424),(1375,1544765462205054998),(1376,54101496710806484809859086),(1377,130568453148416927244681254),(1380,26599578134303431016497166),(1381,29319698112917294823981078),(1382,91281500151093737711550502),(1383,26599578080260235488083990),(1384,26599578080272879938953242),(1387,8855279415932480438384),(1389,100616656593031),(1391,111225640025575111036100625),(1392,26297162157928485549760526),(1393,124257364730029),(1395,34155733428283682287116320),(1396,136905372663977),(1397,29319661219450040407744537),(1398,999917878962176135),(1400,3579028655864109285398),(1401,136351656902713),(1403,111225344855148633803726895),(1404,16174096465),(1405,34154552728566677006180377),(1407,10551929453568162258970),(1408,13208413754460270772294),(1409,100617193595030),(1411,8523413698177427456135),(1412,9187550532427432263849),(1413,11806461178467179749408),(1414,8781668103662005731462),(1418,8781690634858376061063),(1419,1121530463808970968),(1420,136905036882101),(1421,1080992019110232231),(1423,3579064714900986707990),(1425,36574286156395326617550880),(1426,1441254141782851616),(1427,184174707867680),(1429,436892599530545169),(1430,927828394320977935),(1431,34155733468823776454246414),(1432,999917878961627271),(1433,3579060207452397232153),(1434,11437373169657520209951),(1435,129757540376778),(1436,74962293209726508034818248),(1437,130304678641818),(1438,36573843362462369485094944),(1439,63169953139574876915941408),(1440,100949475365906288218857546),(1441,851278747542053002),(1443,14094557338),(1444,10551893412126692425745),(1445,100953829121806994521063503),(1446,96718234826095207838384153),(1447,8855401009271242760281),(1448,1974494),(1451,75264635322574957228515506),(1452,7896044216647773003834),(1453,963853889651286044),(1454,1121528813870317752),(1455,19647221536757595215470614),(1456,130857051963501),(1457,827011049595584393299989028878),(1458,71939646596776410427867342),(1460,124258371461295),(1461,10604445729),(1462,436892596644823057),(1463,14362001441),(1464,1080950775276232734),(1467,16175014089),(1468,51683349887643250088689678),(1469,136904500256921),(1470,11806461196059701379097),(1471,8892402627248079315142),(1472,1085498367919333575),(1473,1085498367919333552),(1474,1026938925829316761),(1475,8191327264457543311495),(1477,1949911),(1479,8296332496021207130562548075782162),(1482,12323911273100780077126),(1484,1974487),(1485,132506789404900),(1486,176478126538784),(1487,3579064702805016510496),(1488,968372336846889098),(1489,846844682865367743344960528406),(1490,1892567),(1491,1892574),(1492,131955220938833),(1493,14966808749),(1496,1080981568514555993),(1497,8191178615430451437703),(1500,4827785482278861670450123669446678),(1503,123616834470152191827386402),(1504,10551929453568162258958),(1508,16175104217),(1509,102815746203675),(1511,9150512881256066572303),(1512,34156139369260888915304480),(1513,12987052816778589241376),(1514,131951059410991),(1515,1121523315305160857),(1516,129757540212911),(1517,34155991763778151360233489),(1519,8191178615430451511443),(1521,136903694680245),(1522,3579024175355299889169),(1525,8191178615430451503246),(1526,8486502173637977514081),(1527,8191322730068435910791),(1529,34155733428278184124866585),(1530,237501021814816),(1531,102816284008602),(1533,102816283877515),(1534,13960339598),(1535,544988885588344857),(1536,279798327561762288056119066655),(1539,11806208973589042167833),(1540,122105197422654854925770786),(1541,999914579554689183),(1543,102816485294234),(1544,819754099772031030),(1545,102816284008587),(1546,1004398935513636999),(1547,103366643802266),(1549,999917328266371207),(1550,87421443268750),(1552,69521425950597086451187859),(1553,29319698112943136232964110),(1556,1040428282691272873),(1557,103366643761299),(1559,226505905602592),(1560,4827763193918320661489088323436598),(1561,13245271208861257801798),(1563,95662813470735),(1564,4827785482278861670450123736801302),(1565,1117025214175502509),(1566,98416425255046),(1570,71946493676246668789299004826024402958),(1572,1040432681274695830),(1573,8781438389294415822982),(1574,119309428072592),(1575,11806208973588706598929),(1576,968376734960574611),(1577,279803768244540444497489870862),(1578,1294369),(1579,12322933991431280402446),(1582,14966726829),(1583,8892402596457726746766),(1584,8375664084311025746090),(1586,10551803340134145040398),(1587,103366957998188231465033759),(1588,8191322754260644618390),(1590,1040456872678277270),(1591,1657452763561164848),(1592,34154552751084675411476494),(1593,57128054056024804384047118),(1594,999917328065019993),(1595,824246153117778006),(1596,67102135213099909569921110),(1598,1035927976296177703),(1600,8855364983771751915550),(1601,999886538786652175),(1602,12322888959833724805134),(1604,34155733468823776722681870),(1605,12618009843414642122777),(1606,12617969311018801094687),(1607,716156463526002742),(1608,927843788423544859),(1609,1080966175754420251),(1610,52780517810203),(1613,132506319282349),(1614,26296202859679909463449614),(1616,14508844018487257410486286),(1617,102815746965565),(1618,279805884750272098667825020966),(1619,927828388952268815),(1622,837768498281513018),(1623,8191142586633432539271),(1624,71939498793112749145948328),(1625,106391301806169801298804766),(1626,1071952929722081295),(1628,810742502202261534),(1630,98967590600768),(1631,824256600088977543),(1632,788217355763310656),(1636,64987511270063823201181838),(1637,842260551895662656),(1638,102816283992218),(1639,999910180568653971),(1640,71939609680763667063554182),(1642,968374536809668746),(1646,927844337978490958),(1648,999886538719502471),(1649,15503581343),(1650,9150422813657874776121),(1651,1071952930192801934),(1652,130857051840685),(1653,15168037037),(1654,8781492448434943377550),(1655,127558852591782),(1656,1080977169931051089),(1657,716157561896435770),(1658,103916131229846),(1659,16175136944),(1660,71939572589096243238879400),(1662,788217355763310608),(1663,71939572589096243238903976),(1665,7932924197847889428614),(1666,968374537145409671),(1667,12986944725439192760337),(1668,7932924197847889485967),(1669,968383331963191431),(1674,8486321976872633163830),(1675,927828394523099279),(1677,1117024656499875895),(1678,8781690636508918890702),(1679,1071959528067948713),(1680,100949106403997718168330257),(1681,549710667370013839713662861458),(1685,1117024661197946937),(1686,68915745411550324989280394),(1688,134702725259445),(1689,1585329197751590944),(1690,13577348635934797389872),(1691,614090803521155593097259188256),(1692,1085490118293561498),(1693,1121528809910419486),(1694,132506453680273),(1696,1818799),(1697,564568062428483459448483168406),(1698,16376537276),(1700,127004197142558),(1701,255041945181199821217651351566),(1704,11806425149670160793647),(1705,1044952773643403353),(1706,6936818041062713122950),(1708,134702725243055),(1709,8855364996965891448886),(1710,7600878300365559554063),(1711,12987016787981637378080),(1713,207),(1714,4868288383928698420825368641749024),(1715,927828391099752463),(1716,2398328957001978265617),(1717,100949106403997718168084494),(1719,53330609184793),(1720,1949855),(1721,8191178615430451511449),(1722,55012581810496695578968118),(1723,111613048217770),(1724,71939498793112199188775054),(1726,842269348726972551),(1727,6715326496793754263686),(1731,124806650757288),(1732,8412557571359201657000),(1733,824252750724522122),(1735,103366643810479),(1736,8855364983772758269967),(1738,299615645461932311582196629529),(1739,12359755408787904864270),(1743,68915671629080378624761991),(1744,1026942775261282454),(1746,101167351849095),(1748,8781474434036232544391),(1750,6936818045460759527558),(1752,1040432681274720431),(1753,69823878640316744065187990),(1754,1121523314097250473),(1755,8486430102296889712670),(1756,968375087236694151),(1757,1071980969685581992),(1758,102264246001680),(1759,299615645461855750389538013198),(1762,102264782872600),(1763,1121521114201645228),(1764,102816485359770),(1768,810742502202212376),(1769,8523413698176957669511),(1771,824254950418882710),(1772,1026919682631098536),(1773,15200626076826783572000),(1774,927840490828922958),(1776,8486430115490425069607),(1779,98967590600800),(1780,7896044219949998620695),(1781,963870386016215063),(1783,1035926881885814886),(1785,9150620988537844391975),(1789,34155733428273785071722518),(1790,12322780866295170981919),(1791,100949106358957323512569887),(1792,11437373169657520111647),(1793,3367548648892260790728930442054176270729756678),(1795,100949475365900790123339790),(1796,11806425149670160719904),(1797,117570471175457090184601610),(1798,68915671629080378624622727),(1801,188030850195478),(1803,23878056036510077672480790),(1805,4827785482884358016825210912997544),(1806,122608164495538),(1807,842273747645841542),(1808,122601989398551),(1809,279803768576541318073073008665),(1811,1080965627274182828),(1816,708171223601909578369843642400),(1818,51683312953622706023219214),(1819,83569393803297),(1820,91284893901607603404111910),(1822,1040432681274515591),(1823,6863017558368784269427),(1827,126456320385126),(1831,8191142586633432547473),(1833,71939609680763667063554191),(1836,131953878524016),(1840,1117024663345430617),(1846,136351925076083),(1848,1693488165703065656),(1852,9187582048275350749270),(1853,72543150055174819788996655),(1855,8781699614017601216678),(1856,299615645461932311582263738393),(1857,188022327369750),(1859,1071953479478657070),(1860,9187442420744721891414),(1861,1071986467243679917),(1862,130855441146029),(1863,100949475365906288218857486),(1864,157794482004000),(1866,15839207605),(1867,463043377573595008880301309966),(1868,108202661326189092844003375),(1869,125358755668167),(1871,5608467799828595679289),(1873,14965522460),(1874,1121515067961442473),(1877,122607760752670),(1878,1071952929924194439),(1879,62870636585526976587088008),(1880,10551893430268634284049),(1881,1585333595798167584),(1882,6457076578413041164321),(1884,8855473083357954695207),(1885,26296534923593984359268377),(1886,1121530461996646552),(1887,9187564047073396727953),(1891,10551893420373096783894),(1892,86441406191725022686732313),(1893,8781474434036165386382),(1895,136903694655641),(1896,8191196629278802469009),(1897,72540862307588775084417062),(1898,75263602025642968384438417),(1900,103916399558752),(1903,195611453197918226425913270297),(1904,131948912058401),(1905,57124143269711187126960142),(1906,129754922934453),(1907,15369650290),(1908,9039449585004812107808),(1914,4624941567414210309292962447876111),(1918,74960337634152471336386714),(1919,8560262142083443318919),(1920,8707890146113576337576),(1921,36573585103541737923993632),(1922,4340945741489597362302450498011150),(1923,4665484102188652763256395961466894),(1924,157786428866592),(1925,1292599620019085344),(1927,10551893412126692392977),(1930,123314123386405014953541657),(1931,96722588789153246367678496),(1935,12322785372643577421855),(1938,963857191877664907),(1940,1121528813869990061),(1943,102816082632846),(1945,1950076232918024206),(1947,11806208971939774726173),(1951,12323366350190788861966),(1953,14564319433),(1955,842274297670353043),(1956,102816619552915),(1959,1121496924475957398),(1960,968361341193633856),(1963,75264524664626316098281641),(1966,9187505471138766872729),(1967,1121530462198112440),(1968,819738700904136727),(1969,86441406191734919298015257),(1970,616567892525618061064776859854),(1971,46848790428935384109146126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19820cfc973033d 0x117c55e426f83fe 0xcde0e788088647 0x2245c8151541) (w 0x20245798ae705d6 0x13547a18819101a 0x1b6c35183db1792 0x205440884b70a06)) (q (w 0x1df42458811066e 0x321440b43378b1e 0x9c415b8c2900de 0xaf416480010b3a) (w 0x26641d8840e8917 0x1ce451782d5083e 0x7640378819101a 0x69c0d68bc906ce))) (q (q (w 0x205432e8181191e 0x1df440481cf0b1e 0x2f2207c4b7066e 0xb545b689990316) (w 0x20644068cf10626 0x205439c8bc906ce 0x7ba05ec4b7039e 0x30ac40b818502e6)) (q (w 0xec429f83a7182e 0x1b544ee89990b5e 0x5ce13884b70a06 0x122c6c783bd1821) (w 0x9c40258173057a 0x207422f88a70002 0x204c5e48b7b1032 0x1cac40a880b0f76)))) (q (q (q (w 0x163c05e85030d9e 0x12dc19b8017039e 0x345205ec77d1012 0x2f449484a3174e) (w 0x140c36786c30326 0x20240e78367101a 0x12dc19b80170efa 0x107c6054173902a)) (q (w 0x205c1f18b4108fa 0x5cc3ce840f174e 0x1b3c361872b0b1e 0x20345e488190a06) (w 0x1df440481cf06ce 0x205425b8337002e 0x5ac31c8c1682e7 0x1d746f58a910a2a))) (q (q (w 0x5c2c78815017a 0x140c36d8651066e 0x12dc3be8809039e 0x5cc27b880d1d56) (w 0x54764875c817b 0x13dc40680bd0002 0x1b6c32881731d56 0x12dc40481cf0a06)) (q (w 0x204419b80170efa 0x5ce1648808817b 0x1df440481cf1021 0xcde27c825e8317) (w 0x1e52207c4f50959 0x209a245c8470b26 0x12b640f877f039e 0x20da26ecb8116fd))))) (q (q (q (q (w 0xa1e4a98867050e 0x71a2c9c12f0fa9 0x35bc41d41c783aa 0x1e3a0e3c753038e) (w 0x175e43d8841039e 0xffc3878cef08b9 0x1d6c37e83bf197a 0x253421f825b0e56)) (q (w 0x27b4031886d083e 0x1bc2bd80530302 0x2f54014802b004e 0x118c66087f10b4a) (w 0x18e4cf808f0e7a 0x107c436891303bd 0x20fc42a825b129a 0x38c27c8181034e))) (q (q (w 0x2f54015802700de 0x118c66087f10b4a 0xae4cf808f0e7a 0xa4015806306b1) (w 0x1904401402b804e 0x18e665805303ee 0x16c02e88550e15 0x17402d80631996)) (q (w 0x33043f8802b0f8a 0x29343ff884681c7 0x14fc08083af10aa 0x20e4769829b09fa) (w 0x38c42082cb0422 0x1cf45ea80631012 0x332c044805d00b6 0x1fc421b802b0f8a)))) (q (q (q (w 0x1bc2d28cc1133e 0x14242ec85e88057 0xf7440b8b0111c6 0x16e40a85b30ff2) (w 0x16c0ac88d9088d 0xf6c19d83e51032 0x233436788af102a 0x20740c585030da6)) (q (w 0x36c248864280b7 0x1b6202ec6c308be 0x18e2e982f501d6 0x2a8407b8a6712e9) (w 0xbd4188833b09ea 0x368206dc81500c6 0x204428186db11d6 0x176c3ce80f7096e))) (q (q (w 0x13d40c581850302 0x38e40a80630676 0x13d407b84b700b5 0x35da06dc0db1022) (w 0x183406d89750d4e 0xbd418885e90a4e 0x38a06dc81500c6 0xf6a06dc0db02d6)) (q (w 0x16c40840e3902a 0x13d407184d3096e 0x38e559877c80b7 0x5fc22b8af10f39) (w 0x166c0b589751862 0x62c4088b470b2a 0x224408080f70676 0x204214dc4f500b6)))))) (q (q (q (q (q (w 0x22cc36789330742 0x201c3ce877d1566 0x3a44ba8a6702fe 0x224408080f70316) (w 0x124c4708921101a 0x13d402d829b01b6 0x189478a42cb8676 0x140c22c808300fa)) (q (w 0x252c367843d0886 0x201a188c64d1166 0x3b1c3f6815301c6 0x202c3dd88130622) (w 0x203408083dd0316 0x34420f829b0b66 0x4d43ce81250eba 0x149c21580db03e2))) (q (q (w 0x3dc27a88910596 0x260202dc81100b6 0x204459780db80ae 0x20643f683e1010e) (w 0x16442ce8817101a 0x5c0c585990b36 0x1eec06d848081c7 0x16c00b818b1016)) (q (w 0x260424d415388be 0x121469982f10d9e 0x1ac4360842307aa 0x228c2208b8f009a) (w 0x5c0c5880b0f76 0xa6e249845f00b6 0x1cac36780db1abd 0x62c0a988170536)))) (q (q (q (w 0x13741ed40db80b6 0x20540a9c4930b12 0x142c5bb89408537 0xe643f642cb87b6) (w 0x1ce415e82df1012 0x120422b84610c7a 0xa6c40b82cb1302 0x202c3dd80db1032)) (q (w 0x38c40388150316 0x204402d80170226 0x16ac272872081b7 0x2f4459185830bb2) (w 0x11440e881108be 0x14f424e818b1032 0x5c1f088170b2e 0x2e6c06d83dd00b6))) (q (q (w 0xf741f088170b2e 0x16c00b881501b6 0xf840a9881681b7 0x16c0718017102a) (w 0x28475a87d481c7 0x99c15a409b8136 0xa6e1138cb10c26 0x1f12188c61306fe)) (q (w 0x9cc62543999002 0xe8628c8d1c84e7 0x1d121eac0530341 0xe8414d43a5874a) (w 0xcd4469429b8c26 0xb7416c8b5d162e 0xdf46e38e1a87ff 0x21d0c3a10702))))) (q (q (q (q (w 0x10fc42d442399c6 0x11762d08b14888f 0x118e0bd817f0f81 0x266a242c28104c1) (w 0x109459b449b89f2 0x1e3224ec51d0a32 0x32f44c683b10d1a 0x21e410282070402)) (q (w 0x24144bb8ac289bb 0x137442f45958a7e 0x2f6400082c9093a 0x80465e851d0a32) (w 0x12764448205040e 0x37bc14c81cf0f19 0x11f46b1885f0bca 0x17a47738659038a))) (q (q (w 0x146424e80571116 0x32f428d851f07b2 0x21e410282070402 0x13845a841c59112) (w 0x146410385911b76 0x17da0e2c1c50402 0x34c3d0420192da 0x151c177846881a7)) (q (w 0x81610583dd0a62 0x81e0e28aa11a45 0x22921ecc1c507b5 0x71446c43db838a) (w 0x13760e28a54893b 0x3228cc1c51225 0x714003400d838a 0x146e0e28aa0800f)))) (q (q (q (w 0x2dea28ec1c51791 0x7145c2451f838a 0x151e0e287268a63 0x36222cbc1c518d9) (w 0x7146cf45b3838a 0x17960e28da08ba7 0x36ca2f4c1c51a59 0x7147064625838a)) (q (w 0x19860e28f008cbb 0x1aaa31cc1c50c71 0x7146ec468d838a 0x5360e2814c8d57) (w 0x9a20c7c1c5031d 0x71474d4269838a 0x1b660e28b388d83 0x3bd22dac1c50b69))) (q (q (w 0x7147ae4727838a 0x1fb60e28d3c8f1b 0x35e23f8c1c51a85 0x71401247f9838a) (w 0x20060e288fc804b 0x101a1d1c1c50745 0x7142294407838a 0x20560e28a4088a7)) (q (w 0xcca2acc1c50ab1 0x71437c4333838a 0x159e0e285668df3 0x5623cdc1c50f35) (w 0x71408f4159838a 0x20fe0e288be823f 0x3821b3c1c506cd 0x71422d40e1838a))))))) (q (q (q (q (q (q (w 0x2e0e2800a88b7 0x18a0adc1c502b5 0x7140a94063838a 0xb2e0e282ca82a7) (w 0xffa188c1c50621 0x43c2a541c5838a 0x1d1403b86f487ff 0x261c59a454b90b6)) (q (w 0x6d408d8b5e8deb 0x31f41b18ede836b 0x1da442d883b0f52 0x182a42fcb6b1022) (w 0x21e6101837d0ba6 0x2226425811b1c25 0x2da445c60d090d 0x13d470940b78ada))) (q (q (w 0x229e27a884a914b 0xb7c559897d1041 0x1dc365873f0ca2 0x46c5708e8300de) (w 0x6dc45383d1079a 0x213427b88490f06 0x37f46cb8762836f 0x6dc3f98015010e)) (q (w 0xf3442684f71092 0xaf408f41b7879e 0x22a61b283cb114f 0x1e8a0dbc1b7174d) (w 0x18520dbc1b705fa 0x1e6a17ec59109fe 0xf3457088ad80de 0x11cc5fe48b187a2)))) (q (q (q (w 0x1cfc0df8834916f 0x1e8c45888b70132 0x14920dfc84b05fa 0x252c47a843d15f2) (w 0xf3470982fd8d8e 0x214445fc3d3079e 0xf3417e48cb836e 0x16d217ec3d3079e)) (q (w 0x12fc42b82a500ca 0x28ea032c4b7109a 0x1bc22186b70e2a 0x127c1e983cf00ca) (w 0x1961e683d105fa 0x1cfc1e581cb0f05 0x33dc15e82df106a 0x1a8c38a85250a7a))) (q (q (w 0x115c21e86bd0d6e 0x232c087876300ca 0xf3442581bf1092 0x6dc42883d3079e) (w 0x13740808af080cb 0x72e02b8856837f 0x1962c88b8b00c9 0x7cc41044dd8c0a)) (q (w 0x6dc032850f09ba 0x1376302882080cb 0x20841ca88a7054d 0x10f43cd8848854f) (w 0x1bc1e783cd08ae 0x37f424d87a28b6b 0x1bc2da8bfd1092 0x1e8a2dac3cf079a))))) (q (q (q (q (w 0x2244425811b1472 0x10942c083670a1e 0xab4424825b09ee 0x16441e785b50886) (w 0x40417786ed0d76 0x1a1c1a082a7068a 0xf4c29586ef12ee 0x1943f98211079a)) (q (w 0x1802032c1b710a2 0x155c1ec41b78a3e 0xd8c42b8763036e 0x1941ae883506ca) (w 0x6de6b887a280cb 0xa9e1e983cd141d 0x21222dac1c31099 0x234e6fe88cb9ac6))) (q (q (w 0x1a7c1e783cd1296 0x214c16485b50796 0xd940db869f80ca 0xf3446941b790ae) (w 0x2122469c72b079e 0x16bc42680b108be 0xf6429e840d0826 0x39c42444139272)) (q (w 0x2b841ec834b00de 0x54209884b0236 0x1a7c5a6835d0ec6 0xf441e783cd0b6a) (w 0x1a6403288530592 0x1e8c3f988d30dfa 0x28341554413906a 0xa9c37789770352)))) (q (q (q (w 0x6045d388510422 0xb240db841309f2 0x1fcc0328853106a 0x6de451884c8353) (w 0x104e15386ed0d76 0x16642cd88511092 0x214c3f983cf079a 0x21420d4c1a900ca)) (q (w 0xf3403184930826 0x214c3f9833d079e 0x208430281a900ca 0x6a426e44138352) (w 0x127c25f884c89bb 0x16d642583d1079a 0x1a7e363894b036d 0x104c02b88570b6a))) (q (q (w 0x19442983cf079a 0x124c41f44138352 0x1fcc26e82a710a2 0x23d420988490352) (w 0x6a402b48d38d8e 0xf441e682e08353 0x124c0b4859e85c3 0x39c1ec41698b36)) (q (w 0x1bf456f873f012e 0x5a442882a7115e 0x6a442b82e11096 0x1fcc19e84dd11a6) (w 0x212427f806510a6 0x1742073c84d0826 0x22240b4c3d91e86 0x39c3d184dd11a6)))))) (q (q (q (q (q (w 0x168c073c4131092 0x39c053879a8353 0x70404c873e854f 0x15c42688b11206) (w 0x2c0429588570416 0x1e8c44486c711ea 0xf340d4884b054e 0x214c42880e707a6)) (q (w 0x16745c5409980ca 0x117c0e78b268353 0xf3442687831146 0x21240e0c835079e) (w 0x26603288530132 0x108c3d1869f1111 0x19442983cf079a 0x2e940738099053e))) (q (q (w 0x27d434b42a78132 0xd9c0a389a70c82 0x21244b184f7084a 0x18144108271054e) (w 0x15920a3c09901ce 0x12bc6748a8f102a 0x124c2d08271008a 0xf3c1e681b6854f)) (q (w 0x1b8c2468b46836f 0x6dc424845d0d2e 0x1542da86c71296 0xa9c02b885700c6) (w 0x194429833d0926 0x19604c814701ce 0x17ba04ccb5110a5 0x384c3b188570202)))) (q (q (q (w 0x25e436284c1097e 0xf34451845f0d6e 0x19440583d1079e 0x13dc00740e79096) (w 0x202c18680e71092 0x72a073c84d00ca 0xf3422f8979097e 0x39c46583d1079e)) (q (w 0x39e429884b109a 0x6fa0a3c1c110a5 0x3a442e441b788ae 0x2adc03786970336) (w 0x1e8c0e181b717fa 0x2d1c52c816b03a6 0x202c41a859b084a 0xcec27a884d00ca))) (q (q (w 0x39e0a3884901ce 0x119407341479732 0xb844c18eb2836f 0x7065a880e6837f) (w 0x361a0e5c58b1d15 0x74e0e585810866 0x74c35582dd0e91 0x184c032880b0396)) (q (w 0x1d8c085834a8397 0xf3c1e687f3002a 0x190a0e9c4f71092 0xd425b885105fa) (w 0x19440583d10b9e 0xd607381471096 0x1a5a16ec493126d 0xe0c2f78647061e))))) (q (q (q (q (w 0x384c26081010ec6 0x214421582fd093e 0xf3401a82dd0396 0x74c27b884907a2) (w 0x202c41a81c30382 0x1e8c073884d00ca 0xd60a3884b036e 0x70c0a381bf1095)) (q (w 0x213441a81b70f46 0x39c01a885681cf 0x13e41918098806b 0xf3c1e68d631092) (w 0x326a04cc835039e 0x1e2c5ae85470a1e 0x19440582ff006a 0x228c22f8b2681cf))) (q (q (w 0xf3c1e680e710a6 0x17bc6b180571092 0x215c3b181290706 0x26425b84bf0982) (w 0x1944058835039e 0x117c034873e8133 0x1bc6848a451146 0x2d4448e87f310a6)) (q (w 0x20840c0830b01fe 0xf346b186051092 0x20d43e3884f079e 0x13f4032880b006a) (w 0x21343c180991096 0x37241df86aa80d3 0x20840c08a9b1472 0xd6c12380350c0a)))) (q (q (q (w 0x212c09e806906aa 0x19440587830132 0x13d445f4069909a 0x2664288d631092) (w 0x228c35b86c51149 0x358c424809910a6 0x26642683cf079a 0x20841388ae30fe1)) (q (w 0xd4032880b0c0a 0xd428780990202 0x13d40e9884a8133 0x20d403487a30386) (w 0x26604c80e7909a 0x1542a18f490d2d 0x2124410834b0fe6 0xf340808d630c0a))) (q (q (w 0x1a43d181c3079e 0x2134032880b106a 0x214a07fc0350a1e 0x2d440a3c46f0592) (w 0x1fcc0438dfd0d7a 0xf346b188491a82 0x1a43d181c3079e 0x2134032880b106a)) (q (w 0x67204cc0ff0132 0x1a8c32883cb196a 0x214c62f873e81ff 0x110c451846100de) (w 0x6de1e783cd087a 0x1a8c3f18bcb0791 0xad435e806f057a 0x89c13881b71206)))))))) (q (q (q (q (q (q (q (w 0x1e8c0e183cf079a 0x2124426883500d2 0x208404c85991ac6 0x19440580350c0a) (w 0x1af40808146806b 0x37f41a580870fce 0x212401a87f301ce 0x1e8c0e180991ac6)) (q (w 0xf3c1e6884d00d2 0xd6032880b106a 0x1541e0818303d5 0x2e3c25e4065844a) (w 0x199422f8155099e 0x1aec36487110ee2 0xf8429486ed115e 0x23bc736801f0a7e))) (q (q (w 0x1f0402b818701a2 0x82c11280650f7e 0x148428780550c0a 0x170c5914069806a) (w 0x26622f853f0532 0x18143b88665095a 0x61c00f80571cda 0x33741e040e78352)) (q (w 0x1fc430a414780aa 0x9c467481470a86 0x3d9c3d441478b3a 0x2541f083c118aa) (w 0x117c5d488690122 0x1bc15e81471346 0x240c15a8583083e 0x9c45ec8b691716)))) (q (q (q (w 0x167402a806901ce 0x1a6290850f0b4a 0x39e01a8103020d 0x1bc2a08c0f01c1) (w 0x41e3f685ba8207 0x20ba0a3c70f000d 0x98c651415580d6 0x1a641a983590792)) (q (w 0x66c46488b306ba 0x240c15a806f057a 0x89c14f81a104e2 0x1a40aa41b78b3a) (w 0x6fe7238d630c0a 0x89c2c4801d07b1 0xec400e88e48383 0x229c15583c90416))) (q (q (w 0x140c43e401d8b12 0x54367811f1762 0x13d425841cb853e 0x98e27a8c7483a7) (w 0xa660dd836312cd 0x9d413585d303d9 0x122409b859685bb 0x171433f42e19842)) (q (w 0x6f417ec7130a06 0x27aa0dec3690212 0x6045f743c18b36 0xf3e04781ac879b) (w 0x320a1e8c1810276 0x1b4428743d389ea 0x15c27a83fd0a3a 0x1dc42568ae68827))))) (q (q (q (q (w 0x338467284390c0a 0x396403c84390e76 0x41fa8413030e 0x266c1e9846300ae) (w 0xfd627a806f0c0a 0x28f47238d951b89 0xb5415c873b0452 0x10e41bc83cb057a)) (q (w 0x197c3cc858f0b3a 0x61c02b8e6d0c0a 0x181441384f5014a 0x13d40d581af1336) (w 0x2945a8882e814b 0x266c1e9846307ea 0x29603784f50c0a 0x143a1e9c4e50bc9))) (q (q (w 0x1054212883f14a2 0x6a403786050002 0xf4a1fac0a50353 0x76c55d43d389ea) (w 0x3782209c06f165a 0x21c45044239316 0x8a428744338fde 0x16744818c4b16d2)) (q (w 0x306c01c8412887b 0xf041ec8b2d1246 0x28a421e8001014a 0x13d41fa83d300de) (w 0x1f342cd8b0c8783 0xf040f886df010e 0xf4c514843d0002 0x1bc27a80a507ea)))) (q (q (q (w 0x1f344818c368783 0xf4e03786df03d6 0x6f21fac181113d 0x37143b881bd89a2) (w 0x49421ec58f0f3e 0x39b43e08137026a 0xeba09bc60500ae 0x30f451484438aea)) (q (w 0x166c04387cd19ba 0x28a4075844288bb 0x340c1fa44438306 0x422e84430dbe) (w 0x13d409b8b8b0b3a 0x84456641378782 0x2b321fac7b10f5e 0xfd404388631bc2))) (q (q (w 0x115c28286db12ee 0x96c62a8d670826 0x4bc011800510aa 0x4ec2a180011aba) (w 0x4fc037802f142e 0x16642c883c1026e 0x104c1ed8d2287eb 0x4ec09f800509ce)) (q (w 0xbc50b812f0046 0x4dc2a1800100de 0x2e2c1fa84f50782 0x15c21e8e6c8047) (w 0x4fc09d812f0046 0x8e30283c1026e 0xda43b8825705f9 0x4046e281c70b1e)))))) (q (q (q (q (q (w 0x5fc052812b123a 0x181402b8e6d0352 0x1b92017c02300de 0x9d40c280a59676) (w 0x8e011842b005e 0x3cbc6768c0f0ff1 0x1b92017c59d04e2 0x163466a803118d2)) (q (w 0x9ac0c284f50096 0x4de21285268063 0x3720d4c1fd19fd 0x2f041a38e010092) (w 0xd4328868715fe 0x95e3098d1e81bb 0xbf608083591251 0xe04110863b0a71))) (q (q (w 0x10c21e0c5550c26 0x12841a1847d05de 0x2c221edc6c312ba 0x39fc30043f58926) (w 0x184c12b82710a1a 0x2314335441383fa 0x39c423441d783ae 0xbbc10584931036)) (q (w 0x253c4668343068a 0x13d40ac8890887b 0xfdc19d84b48887 0x107c611445d89ea) (w 0x95616a825488cb 0x51a234c2750de5 0xefc1d5414790f2 0x12d61f48720893f)))) (q (q (q (w 0x78c0f486890fb9 0xb645c183d883d3 0x1cc216cc6130b16 0x38c403a87a91a42) (w 0x400a8b2d0ef6 0x13d400f84f909ee 0x1dc15e87d080eb 0x1d1427b885b0f52)) (q (w 0x87429d44bd89f2 0x381c1f883dd0926 0x184c43e8ba90ad2 0x1b3c326894b00ee) (w 0x216c3a28b491166 0x279c79f887a89a3 0x252c03b84d1007a 0x216c3a28b490c9a))) (q (q (w 0x16240a989d289a3 0xc240f544dd8c26 0x14ec02a8dbb0cee 0xf7420f84930fd6) (w 0x15a42a58e0707e2 0x134426e887d1752 0x252c3678771097a 0x1dc5a4864d1166)) (q (w 0x1e243a2805702e2 0x184c42d87a9104e 0x245427a801f09ee 0x9fa25ec01509f2) (w 0x123423a81b319d6 0x1fac02a856503d6 0x2aba13fc6130926 0x134644b89d5097e))))) (q (q (q (q (w 0x19443678bd309f5 0x134227fc6bd0e56 0x120456744d1990a 0x1cbc25f83e102e2) (w 0xc743a5873b0e66 0x141601a84d100ee 0x12fc29f8a1f17b5 0x21843a0886710c6)) (q (w 0x13d400f84ff0a0a 0x13dc5d484f9122a 0x148624084008a1b 0x1ed43cb8731097e) (w 0x7c28687af02ae 0x2ea427c891509ea 0x9fa286c03509ee 0x13dc28684930ab6))) (q (q (w 0x9fe25e801509ea 0x543a388050621 0x1dc6de431183fe 0x14a62d8818709a2) (w 0x14ae64986210e99 0x163c4df886b0341 0x1dc62b8bc107ba 0x19444ee852b1b7a)) (q (w 0xa7c28386db0daa 0x2ea429485b10cca 0xa0a295c01f122a 0x185c40681a10a5e) (w 0x1c408d81130d46 0x2abc56586db00e6 0x219c43184bf14fe 0x1f2c4118c910e82)))) (q (q (q (w 0x13fc294852b10ba 0x245427a801f0b62 0x12f400a829f09f2 0x9fc01a84f71752) (w 0x39b42c485aa80e3 0x13fc26886b9083e 0x1d4418e817108c2 0x13dc41987b50f2a)) (q (w 0x13e448a84f5003e 0xbb2039c071097a 0x38e1ee80e3044e 0x110407181c10b1d) (w 0x1b6c3288bc109a2 0x12fc28386cf0e56 0x36f40a9850481c7 0x1b3c39580e300ee))) (q (q (w 0x1eba071c4bf0a0e 0x1e5c3988d490a42 0xd425f80e30b62 0x245427b861301c7) (w 0x12f4038801509f2 0x68627a801f00e6 0x9fe3098dbd02a5 0x22742c48c3b0cc1)) (q (w 0x1ce40808dd71b7a 0x1d2c1f08ad1159e 0x1cec398817104fe 0x12fc0d0821508c2) (w 0x13d400f84f700e6 0x12f400a84f9122a 0x22746ee407380e2 0x20346eb818705b2))))))) (q (q (q (q (q (q (w 0x13d400f81010236 0x68627b8157002a 0x66213fc6cf1d65 0x1c448a81a11e16) (w 0x219c27c8c9102ae 0x7c25e84f700e6 0x3a8a038c05709ea 0x31946f4407394c6)) (q (w 0x14da0d0c0771e1e 0x1ea40ab875508c2 0xb4407d818c8507 0x313c60380b9059a) (w 0x1a643248645076e 0x2e641b80351166 0x1a6441d83751649 0x216c0dc88811166))) (q (q (w 0x42c02b84f70a6e 0x13e448a80710506 0x54a07dc4f5003e 0x5c40cb887b0ee2) (w 0x42c42d88270f12 0x1dea0c6cba9003e 0x1f2c4118c910172 0x854233846b10ba)) (q (w 0xa0c07d818d08c2 0x245400f84f70c26 0x1c402b868309f2 0x18146a440b989ea) (w 0x1434071807481f7 0x1ed4230860501f6 0x1cc0d087a90f3e 0x1b3c328872b0ef6)))) (q (q (q (w 0x7c27b86130db6 0x1c402b84f9122a 0x341c3b2407389ea 0x1a0c03980b90ed2) (w 0x245427a84f700ae 0x6c2039c07109f2 0x1cec398872f1e12 0x1cc3a283a50e5a)) (q (w 0x7c27c891500e2 0x92c305407389ea 0x250a03ac381156a 0x12ac2ed82f50322) (w 0x135c27a899c8173 0x5ac01740e3824a 0x2f0457f80fb80de 0xfe45d88470831b))) (q (q (w 0x1b920cbc87d0932 0x1c135858d09d2 0x21f20d0c70f10f2 0x324c0fd41b19d66) (w 0x15c44d8375042e 0x6e642187b10376 0x61421582750149 0x22340dc40a59cb2)) (q (w 0xd3409e8101014a 0x294a098c1310ede 0x1ac2bd8a6d0676 0x4c422184f5061a) (w 0x6e453485e48373 0x3320dcc13109ea 0x1b42378a4307a2 0x106452d86db1c4e))))) (q (q (q (q (w 0x2e1c60d84d3120e 0xf6443e8ee11246 0x6ee03580011086 0x8c0988d6306b2) (w 0x396427a80a51c3e 0xc424f42158372 0x87c1a4854705ba 0xc2c70f82ff042a)) (q (w 0xc60dc8e59014a 0x2940118d630375 0x3964018835509ea 0x7aa0ddc1310372) (w 0xc41ad81bb05c2 0x6e472c80a500d6 0xc627a8d630262 0xa62035c3f705d9))) (q (q (w 0xb403540a58212 0xc9c11f406b88ba 0x9ac38b4131857e 0xf744dd87d68373) (w 0x6ee085871f1596 0x1b8a10ac1831cb1 0x8fe0c1882f0c0a 0x14141c29f14d9)) (q (w 0x218a14cc0ef01d2 0x3a343a684251d62 0x319403782b70a6a 0x16dc13386991166) (w 0xd7419a8247102a 0x210c2ce835506b6 0x99c14c800084cf 0x3bc074816b090e)))) (q (q (q (w 0x60c41787b101e2 0x5ec421869b0f22 0x86a077c1831cb2 0x3a427a889106ce) (w 0x1b3c0d8889a81e3 0x21c457f88b300ae 0x1ec40c1816b01e2 0x854077881902f6)) (q (w 0x3be11f817b18aa 0x226c43e88c10e25 0x15c3b7889b06d2 0x3ac24385d90636) (w 0x12343918135024a 0x210c10b8f0281d7 0x21f4438889b1032 0x3b8402b881901d6))) (q (q (w 0x124c03040eb9086 0x644002843110fa 0x3ae24680eb061e 0x142558a9d0365) (w 0x3bc24684f301d6 0x222c2ef40eb8012 0x3bc00480050956 0x23a42fa40f1891a)) (q (w 0xc3c40c8d2b166a 0x13e43d8887105de 0x13d402b8e611136 0x85607885d901d6) (w 0x1b0c3888d2b0be9 0x226c19e811b099e 0xdd424a876e847f 0x125c421800906ba)))))) (q (q (q (q (q (w 0x8fc40c88430386 0x8540d984931126 0x13dc431848d0bb2 0x13e43d8887d10e2) (w 0x3c402b8e611136 0x149210ac0eb09ea 0x1a1c47a8b350bda 0x8fc26786cb0d8e)) (q (w 0x224c3eb88190236 0x1c84177830f0a12 0x398410a848708ea 0x1ec407880571136) (w 0x13e4431887110fa 0x123407584f709ea 0x32342e185f481d7 0x1a144ae86c90e22))) (q (q (w 0x226c7308d1b166a 0x13e43d882ef01d6 0x3962078c4f510e2 0xaf4037800112fa) (w 0x70c1e58c9d1d8e 0x21f427b886301d6 0x1a64342862d0236 0x13e43d88b3512ba)) (q (w 0x85642184f510e2 0x210c1b1851f0edd 0x3c410a835d0bfe 0x345c67340f185de) (w 0x184c14d822705ae 0x206470f8e58842b 0x1400480eb01e2 0x8fe72c80ea81e3)))) (q (q (q (w 0x240028c3d0bc9 0x3b52133c0f101e6 0x3c0c3b7889b0a3e 0x12c1d886ff1d76) (w 0x184214cc8190e2e 0xbbc14c839d0ade 0x210c43e81cf09e6 0x45f2874d0f22)) (q (w 0x21f442181cf1a82 0x218c13388710f22 0xc14279841f1ac6 0x3cc078823f0616) (w 0x2400280e5187a 0x1852072c0eb01de 0x13cc1d780f18aea 0x2fb20e7c0e501de))) (q (q (w 0x99e7818819174e 0x226c0208f4f032d 0x141d884e504ce 0x21c407680e501d6) (w 0x21f407783d90912 0xea46e4826b0dfe 0x73c42180e5075e 0x3b84421419781de)) (q (w 0x22cc0e54197832e 0x210c74b8f63057a 0x21c418d87b10ede 0x13e400a88631b22) (w 0x40cb84f709ea 0x39607280ef17ee 0x3cc11f80ef17ed 0x14054879a832f))))) (q (q (q (q (w 0x392054c1970012 0x2a454d80e58c1a 0x1f7c05840a981e6 0x72e23e81978f36) (w 0x289a0e7c0970935 0x27414686ff08fe 0x36b467a84250b36 0x3ac0778009000a)) (q (w 0xc6c0e5409d81da 0x3b440081cf0f62 0x27440c848910e2 0x2d1c0758e590152) (w 0x3c4279409d81de 0x210a054c0f301de 0x1ec46c8876f14fa 0x36b440c84f9002a))) (q (q (w 0x27417780050012 0xeac05480ef0002 0xea40778c1701de 0x396404ec0e501de) (w 0x8441ff40a981d6 0x2c2c45a8bc081cb 0x3be432861481d7 0x188a078c0350c39)) (q (w 0xd433c40f3806a 0x73e01a86ac8397 0x83a11fc0350c2d 0xd407c420f806a) (w 0x99e01a8e0281f3 0x382a03dc03500f5 0xd4622428d806a 0x6e01a801a8533)))) (q (q (q (w 0x120211ec0350479 0xd400c429b806a 0xade01a85bc8033 0x90a142c0350509) (w 0xd402e4243806a 0x24ac0248198806b 0x1a8c328863f047a 0x1dbc28189ff0db6)) (q (w 0x4fc09782071032 0x1f8444387230202 0x12dc054833b09ea 0x210c0e1819301ee) (w 0xf343d8404990fa 0x12627a88990092 0x17c417783b101f9 0x4ac51c875b0ede))) (q (q (w 0x1c8c080887d1086 0x1c0435388031032 0x17602488850152 0x303c005859d0f59) (w 0x103c1ee834b0002 0x504595849d0e9a 0x218c02e87b10636 0x1a9c20f84271006)) (q (w 0x1c8c38084f30202 0x13d443e8049110a 0x7a005c0a90676 0x13d44484049871a) (w 0x3f627e8a2280bb 0xc82097c5130485 0x13d451441c38ff6 0x6a62ce81a8840f))))))))) (q (q (q (q (q (q (q (q (w 0x18d2121c6391df9 0x130417442cd89ea 0xb5e2d087ea85a3 0xa7216cc10b0a29) (w 0xb2c26e429d8b3a 0xc940a787b48597 0x2f0422b8950829f 0xbe41a34197832e)) (q (w 0x1b2c328818c85bb 0x72a170c11b0946 0x17c1aa41cb847e 0x1fda02fc30d0be6) (w 0x171c2fa42e98236 0x150c62442f586ca 0xc6e11f861e85f3 0x29e04a80a70e81))) (q (q (w 0x36ea190c4f91571 0x117c30d43279b0e 0xf8426089b48693 0xd3625f8aac8697) (w 0xd6e3b787d70989 0x15220adc13502b5 0xf2c6af831f080a 0xd9e34c86cf0792)) (q (w 0x2aba05ac0b51891 0x184c75f43a588ae 0x1cdc1c085f8879b 0x84e03a821287ef) (w 0x121a202c1250b25 0x1f52194c3350652 0xe346288cf314e6 0x62207ec0fd09ea)))) (q (q (q (w 0x13d409d81ab011e 0x92047cc55035e 0x9615c82bb049a 0x1792126c80108a1) (w 0x49410d42b989ea 0x86e16f8000824b 0xcd60e3812b0e45 0x315419a86050959)) (q (w 0x103e18a83ac866b 0x4ac07e81c3034d 0x6bc27a81c70312 0x23e19a8c55011e) (w 0x14e207ecba11471 0x12c2128c24504a2 0x14da19ac489026a 0x1b3a20cc457128a))) (q (q (w 0x34c42ff44278f0a 0x5c00f845186fa 0x9ac372445d89ea 0x142c30484e100ae) (w 0x2b02233c4f50d06 0xbdc5ac8e1d0e4e 0x2d6c6a9835d048e 0x1d943aa89290aba)) (q (w 0x183427b84f907b2 0x142c2f38769038e 0x1a0c109875d0ece 0xf62123c4b709ea) (w 0x374212bc2571d4a 0x1a0c2f38467048e 0x2d8436b424789ea 0x155c2a98bb10a1e))))) (q (q (q (q (w 0x13dc27083d90eca 0x17ec29e8613038e 0x13d43418769048e 0x15c34142f7896e) (w 0xa44303446789ea 0x139c352429186fa 0x1844148809f13da 0x151a04fc8310cfa)) (q (w 0x1384218832904f2 0x17fc54582f709be 0x1a0c25b8613048e 0x278435a424789ea) (w 0x184c13ccccd09de 0x27b42ff4291861a 0xbde352839f09da 0x9a2235c4e31a71))) (q (q (w 0x6844684269830a 0xc2c13489430343 0x117432c83bf1c3a 0x130400b801f00ea) (w 0x12dc27a8683048e 0xc2c0d081ee88bb 0x3b6413481a19c3a 0x1a0c23384511bce)) (q (w 0x7be22e84b709ea 0x11465f184e313d9 0x3b6422881b91bcd 0x1a0c0f78057096e) (w 0x21f20dcc4f508ba 0x2ba434c8257094a 0xb6441d88111166 0x216c3d4805700ea)))) (q (q (q (w 0x21a40dc84f709f2 0x13d434184b708ba 0x13e45b541b9848e 0x27a0dcc1b903df) (w 0x196212bc6fb0a16 0x7c2e780750522 0x1a0c25b84c1002e 0x91e0dc824709ea)) (q (w 0x1a0c0dc825708cd 0xfd212bc4b709ea 0x442f82918c26 0x119c12b80750826) (w 0x1a0c25b84f709f2 0x6e627a82470372 0x256a123cdb50001 0x212bc2711ab2))) (q (q (w 0x305c32883f59d8e 0x2ffc28183b10db6 0x16a400f841389c6 0x13e427a87a709ee) (w 0x184405b83aa88a3 0x27b41d885d90486 0xdd42718bff0e26 0x40400f80b78c4a)) (q (w 0x13d443a883908a2 0x11765a185e88487 0x143c740836f10e1 0xdd42f1824310de) (w 0x7c43485a91072 0x13dc27a861310ea 0x43288ec88487 0x138c54381630db6)))))) (q (q (q (q (q (w 0x13e43da84f710ce 0x40b5816286df 0x20ca233cec91522 0xdbe302888106de) (w 0x16c400985c30e25 0x1b3a238c3750ee2 0x10ee54384970876 0x2a1223ac3750372)) (q (w 0x223fc8cd0d8a 0x11d43d482eb1d92 0x11fc325869d09f2 0x216a23ac1b906ea) (w 0x11c423ac4750876 0x6e41ea836f06ea 0x25aa1b7c4f909ee 0x20cc44b846707c2))) (q (q (w 0x10ea238c8670f6a 0x6e43b8843919ca 0xdd423a447f8c0a 0x13dc27c860508e2) (w 0x7cc06544818372 0x14c34580011666 0x11fc240883b0f42 0x6e41b7850f08e2)) (q (w 0x181427c84f709ea 0x1ed40dc80b680a7 0x2de2f184f90f42 0x1bcc772845d0d1d) (w 0x1ec42c4846903e6 0x2dc28787af0132 0x37a43d481570f6a 0x181402981010216)))) (q (q (q (w 0x13e40dc84f50486 0x253c3628ba280a7 0x119c3258af3016f 0x219c3da8833103a) (w 0x90e3028929002e 0x1dc42c781bd0b61 0x34e069883a837b 0x90c0de8af308ea)) (q (w 0x6e402980171252 0x2dac27c84f709ea 0x18fc11e405389f2 0x1b6c0ba86a30ca2) (w 0x2ac20bac5371596 0x106435041bd88ae 0x184c2c488a91562 0x163413682ce847b))) (q (q (w 0x1c1c13282cd102a 0x942121c00309ea 0xa6c554425187ba 0x1b6c3518b7c84db) (w 0xa4a166c5370762 0xb5c000429386ea 0x226c38e82cf8eee 0x124c12181530322)) (q (w 0x1ed427b88670c26 0xb7c165436f89f2 0x422f8ecb1136 0xb44599806f063a) (w 0xdbc44b83e10696 0x42c27b88670c26 0x13d443a84f90f6a 0x2e2165c0530372))))) (q (q (q (q (w 0xc3419e8493160e 0x2e627a801f111a 0x2ac403e816f0749 0x1aa4228858901ce) (w 0x1f3c02486130f0e 0x16a427c84f50f4e 0x3a04438837509ee 0x16a40dc80b910de)) (q (w 0x20e41ba805309ee 0x1c82024c2cb09ea 0xdd4009847d1dd2 0x6e41ea8d490027) (w 0x2ac43f680728173 0x5d2073c6130b12 0x117c41688830fba 0xdbe08583751d02))) (q (q (w 0x6ee27c8c930375 0x6ec2d3836f0ef5 0x39c27b84f90172 0x14c165804906ea) (w 0x23743d743a58372 0x39c1d287b11902 0x12405c81b906ea 0x14c27b84f90596)) (q (w 0x2e602984f9018e 0x2ac470e84570599 0x1ebc74087b10b12 0xdd414987a51a92) (w 0xc3427c84f70c26 0x14c0dc80b9018e 0x12602482cb09f2 0x6443ea854507b1)))) (q (q (q (w 0x13dc30984930486 0x21a464a8ace8173 0xb2e27c87a909ea 0xb2c1f080b910f5) (w 0x1ea40858293104e 0x6e427b84f910b6 0x220427a886900a6 0x1260f780491076)) (q (w 0x2bfc6458397157d 0x10f45dc864b07ba 0xda408786130926 0x1c443438a2a8173) (w 0x124c61c42938e36 0x322c3618c2e859b 0xb3630982cc86eb 0xe9617588b50319))) (q (q (w 0x4c073845f0375 0x14c0dc844502ea 0x13d427c8929002e 0x201c40e88130f76) (w 0x13dc024880d1d56 0x1e520bac0491012 0x13e441987b5036a 0x21841498a208833)) (q (w 0x4c0dd836f1046 0x4e0dc823d09ee 0x35246db8c811551 0x111420c823d0026) (w 0x13dc00b80530372 0x12427a84f91252 0x354374401382ea 0x2e61b480b9059a))))))) (q (q (q (q (q (q (w 0x13d405c868b06e9 0x211c27c87a109ee 0x24a400b81b90026 0x12402984f509f2) (w 0x18e460b401382ea 0x104a0bac16b0002 0x13d427c89290372 0x13dc4068eab103a)) (q (w 0x6ee02480131012 0x226a070c0e112f9 0x119c0a988b31bb6 0x13dc30980b910ce) (w 0x2f0421980008173 0x8f41ad85a7031a 0x111405c847101aa 0x13dc00b80530372))) (q (q (w 0x12427a84f91252 0x2e60dd8013071a 0x1f5a11ec4f9018d 0x2e411e436f9abe) (w 0x35464540b980a6 0x2e43da8d491b6e 0x13e427b801700a6 0x4c1c6804909ea)) (q (w 0x11f410240138376 0x2e616687211036 0x2e443d83e10595 0x1a542fb85d90a7a) (w 0x13dc42d88270526 0x22041b484f90f52 0x6ee0c683f48173 0xffc262852310f5)))) (q (q (q (w 0x253c362843d0bee 0x2e2102c369119a 0x1ea427b885b0376 0x2204102864b09f2) (w 0x13e449480131022 0x12400b80530372 0x30f2009c1ef09ea 0x72024cdb105f2)) (q (w 0x22cc3b786710d32 0x3b1c3bb80870c9a 0x189479280490002 0x1d943aa81b909ea) (w 0x37143a9876909ee 0x115c772868c803b 0x1dbc554872d0b12 0x1db404c83e10802))) (q (q (w 0x13d43b387730372 0x145a024c0131b8a 0x704113827118c2 0xf62029c5e309ea) (w 0x1dbc3968589017e 0x14c000882b1ad2 0x178c024801d06ba 0x1d943aa81b91b8a)) (q (w 0x4c3a9876909ee 0x1b1417a84a0803b 0x192c024c8cd129e 0x2fe6e281bb0173) (w 0x6e405f801d0eb9 0x1d543b984f50ece 0x4c3a984f70eca 0x3b1c10d863c803b))))) (q (q (q (q (w 0x115c22f86510ede 0x100455486cb0e5a 0x1d6205fc3e1099e 0x90c0c8876f059e) (w 0x2fc3b6849302a6 0x13d43b381b90c26 0x1da427b87650ee6 0x183434842058026)) (q (w 0x17cc02f83550e4a 0x8143aa421b861a 0x81600e80130ea6 0x54c3698d5f0edd) (w 0x2bcc05f876d087a 0x184c00e82050eba 0x13d43b387730372 0x1da427b87650eaa))) (q (q (w 0x7600987610ea6 0x143c70f8585146d 0x18942e985b30616 0x40430982fd06aa) (w 0xe2a05fc4f51252 0x1dbc08f84491606 0x6e402980011056 0x1d4c3b484f70eca)) (q (w 0x13d449481010ec2 0x37142f180bf06ba 0x17a2102c013003a 0x1bcc23483ef073a) (w 0x143c04c876f0b12 0x178c05f82050eda 0x1dcc3b381b91b8a 0x1d4c3b484f70eca)))) (q (q (q (w 0x7449481010026 0x8ac74f420589ea 0x1a343b7422b8486 0x115c230845f0e5a) (w 0xc3c115876d0536 0xd7417e83550606 0x1dcc3b387570372 0x1d4c3b484f70eca)) (q (w 0x7449481010026 0x1d62115c20509ea 0x54c12181910fb6 0x13dc00986130926) (w 0x23dc74a838a82a7 0x1624073830d0436 0x1d843a987730372 0x7449481010026))) (q (q (w 0x39e115820509ea 0x117c367803511bd 0x1db4073876f1abe 0x6e4102822b02a6) (w 0x1d943b387730eae 0x4c3a9876909ee 0x13d400e89290202 0x39e40c7401389f2)) (q (w 0x13dc1e0801f08d6 0x2b2a00ec4f5002e 0x21c422f877702ea 0xf0400f81b9003a) (w 0x13dc42c80170026 0x189200ec4f510d2 0xd600f80171d12 0x7cc28e80750461)))))) (q (q (q (q (q (w 0x11ac74481470c16 0x13d400f80170026 0x1a400040758a1e 0x21bc03a88710eee) (w 0x6e427b8859003a 0x7627a8869002e 0xd413483bf0341 0x7c00b801307ee)) (q (w 0x3a2405f403589ea 0x40401a850f19d2 0x64c0098613003a 0x7627a801f002e) (w 0x372201ac0570025 0x16cc312844f01d2 0x184c0a383a1029a 0xfdc13483f709ea))) (q (q (w 0x2c64330407589ee 0x37bc393834a81cf 0x1624137814d102a 0xdbc25140e981ce) (w 0x192c45986c50d9e 0x3a410982d90a3a 0x42c00981b900ea 0x3aba074cbab09ee)) (q (w 0x1bc3e483d90822 0x82c122824913a2 0xe04000860b0592 0x218c4308ddd00d2) (w 0x2eac28e807504de 0x4c074883707d6 0x7408584f70326 0x3ec0004069806a)))) (q (q (q (w 0x26a44da8acf01d3 0x2eac03a887b07c2 0x13dc01a806910b6 0x7408580130372) (w 0x67476480e880d3 0x2a1a074c10b1522 0x3a607488b30d9e 0x179c27189ed1d79)) (q (w 0x2b2207dc01309ea 0x54e0c98f050b9a 0x1bc7978e230001 0x101c4318ddd02a6) (w 0x3a441b880d06c6 0x13dc08581b909ea 0x54e07d80131756 0xb641b180b70c95))) (q (q (w 0x379c41d885b1022 0x13dc5d580fb02a6 0x740858069006a 0x1c34009401d8372) (w 0x13d400b801f061a 0x137c2c34069803a 0x2d5a05bc0130df2 0x5341cf87090606)) (q (w 0x54e27a86130742 0xdf42fe841707b1 0x54c6f785cf073e 0x7c20a9c4f70026) (w 0x22341cf870910fe 0xf4c1a58de682eb 0x51c0ba8ddd001a 0x4c0a98057111a))))) (q (q (q (q (w 0x1a4a006c4f70326 0xe0402b860b0496 0x740348013001a 0x54e1868278801b) (w 0x74309800d006a 0x13d42858ebc801b 0x27b47af41758026 0xbdc35284ed09b6)) (q (w 0x63e00984f5073e 0x151c35585111b75 0x6460c786131b0e 0x218c1ed86990295) (w 0x20dc406840706c6 0x13dc0dc805701d2 0x4c034810b001a 0x2d9414840e9803a))) (q (q (w 0x13d430985550926 0x41f082e08217 0x216c408885f10f6 0x64c0c8810b01d2) (w 0x3427b8057003a 0x1a60dc801300d2 0x63c0fe838902e9 0x4c006805700d2)) (q (w 0x8640a6400d803a 0x3ec01a401d8c16 0x20ac1ee824680d3 0x34ec64087b115d6) (w 0x32e41e0879d06c6 0x6e401a87a91756 0x1e9427a87a70026 0x1e8427b806909f2)))) (q (q (q (w 0x2fa01ac00d09f2 0x320455489290702 0x15c5d58cb91a76 0x13e43d487a71b6e) (w 0x3400981b900d2 0x2fe27b84f5006a 0x142c75e809f00ad 0x3af204fc01309ea)) (q (w 0x13d428580b70702 0x7f404f40b78026 0x32e204fc0bf016e 0x1cc40c783cd01be) (w 0x100422b8c8100ae 0x1ebc6db892915d6 0x55c75587a90f42 0x13d404f801709f2))) (q (q (w 0x2fc00680130372 0x360f784f7006a 0x24cc2c48f571ba1 0x3427a80571756) (w 0x6ea01ac0130a9a 0x1d4328875d1252 0x357c02b86db1756 0x1d9403480350ede)) (q (w 0x1da400981b909ee 0x1d5427a87670ea6 0x39a01ac00d09f2 0x15c2c4851d15d2) (w 0x2da400040698026 0xc8c597841f010e 0x15c5d580690ede 0x143c27b876507c2)))))))) (q (q (q (q (q (w 0x13e43aa80350eda 0x13d43b380130372 0x1a600687530ed2 0x1d6009818f00ad) (w 0x3d1c08080871c69 0x1d647a780010416 0xc3400e81470c4e 0x37441c08057111a)) (q (w 0x1d427c87550026 0x7600684f70eca 0x184c00e815300ad 0x3403487530026) (w 0x1b2c32881ba803b 0x1d7449484a300ae 0xd43b683e1003a 0x13dc27c87650eaa))) (q (q (w 0x1d9c00981b90ea6 0x9ca006c00d09ea 0x270471e8c490246 0x67407f806f06ba) (w 0x4e113800d0c26 0x355432f83b11e2d 0x1fc4730816b1c7a 0x21640e081b700a6)) (q (w 0x5c3d3883910d2 0x178c13884f709f2 0x3400a84f50cca 0x355415e8ee2803b) (w 0x5ac71e806f0202 0x14c4e087f103ba 0x5413883d5036e 0x7aa01ac5e3001a)))) (q (q (q (w 0x240c0c181850452 0xbaa034c17d02c6 0x6344598699130e 0x5401a898100eb) (w 0x20ec27a8665001a 0x7403484bf0f52 0x5427a84f70cca 0x1e9a00ec4f9001a)) (q (w 0x13d400b801f006a 0x32b204fc4f709f2 0x40405a85d5042a 0x357c36d86510026) (w 0x5541888771030e 0xf5411381c1006a 0x13e4006801509ea 0x20ba009c4f70c0a))) (q (q (w 0x1a7436988a91abe 0x163c73684390092 0x40c18940358c0a 0x6640ce81bb02d6) (w 0x1a478580b584e2 0x63201ac4f7006a 0x20dc40681870172 0xd627b803510ce)) (q (w 0xf42c481791821 0x163c13884f709ea 0x1a62718c0e807b 0x206422f8b4b1822) (w 0x178c13f872b007a 0x163c40e880d04e2 0xd627b80350236 0xbac08d80490d39))))) (q (q (q (q (w 0x20ec4c38811104e 0x5400980351102 0x27c302801d001a 0x16cc1288aa88027) (w 0x7741a98c810202 0x89c0e080530666 0x244427b800d0c26 0x16c42f18605053e)) (q (w 0x2514759403589f2 0xc940f082ea807b 0x1e843d485b1006a 0x7404f80130f6a) (w 0x4e27c800d002a 0x15340e285331549 0x18ca00ec4f50c26 0x7145ae801d1e52))) (q (q (w 0x394a00ec00d17ae 0x95c3fc8d87102a 0x13dc5d5851f17ae 0x13d4309801300ae) (w 0x13e462a800d002a 0x5c50580b48027 0x12a4199403589ea 0x14e00684f5003e)) (q (w 0x3471f837f1959 0x13d40298016813f 0x32b410c809e80a7 0x36a40558902813f) (w 0x27c13880650666 0x15400686130602 0x201c174873a813f 0x345c42a40ab905a)))) (q (w 0x9c45b484ef005e 0x2dc0558822816f 0x64c04f81930a1e 0x33ac287805500a6) (w 0x1814287800d002a 0xab8026 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425454),(3,98967590600839),(5,1080982120619196528),(6,1826968),(7,999901933895303246),(9,15503974515),(10,14966702233),(11,14362787926),(12,71946777681974601931646337049015083037),(13,1022662088029581465168818470943),(14,75264524642108318095622319),(15,14362820694),(17,14429347855),(18,8781483443984602022030),(21,6899798436182070534208),(23,102816082509966),(24,131955825238128),(26,303566102707629829943639157027575490142230),(29,65289410679054060817121415),(30,1932110767105695776),(32,9187428918740993122419),(34,136904701296754),(35,1433759),(36,1042382087327481035551121268758),(37,842273197487636595),(41,1004398935714906198),(42,15168037003),(43,2039994),(45,118209714733110),(46,118761685434482),(47,846779546632380530),(48,74962256289212361784475745),(49,1017931725769457778),(50,1017916332405285031),(51,136899600736370),(52,122608097337514),(53,127008022519922),(56,122608029999248),(57,14966800528),(58,41209861130591343269040568151990075423),(61,14942074387581001416719),(70,9597501504),(71,1761313),(76,2454456322406842629050850762940448),(77,788217355763310625),(78,131953945895024),(79,37555214368352098730996264038472507450),(81,932332544376094855),(82,23878683261842329021177881),(83,788217355561451536),(84,16107331696),(85,67405215150655519594905631),(87,927837191354318991),(88,13960339654),(89,589327770461642793920592470030),(90,389320084166575529671576128827720416354326),(91,4584376753949378407603003722956915),(93,1017936123883069554),(94,119309226369078),(99,122606150631488),(100,1121499123834839191),(101,1080977166776803392),(102,62870636585526976587071624),(105,9150404802563739115584),(106,849263441162063704976221536281),(109,56221765740376878754291735),(110,71946777681972486200700469567958466566),(112,8228090128972570042510),(113,136903627317395),(114,93696215596118192817561625),(117,299607786041985620508739362830),(119,999901933895573618),(120,1787947744971800582),(121,1823976541990764550),(122,7932942212246935855218),(123,118761685311602),(124,15089589791726120427526),(126,7932942218294585385098),(130,13097638680886774136866),(131,1085498367919128721),(134,1035927981598695563),(143,1974448),(146,8486470661086244921458),(151,4132543599405718667321),(152,19442231328228242143259605249863049250),(155,118211392782450),(162,963870386017198219),(163,1121499123834781831),(167,74960116142566413015711774),(168,1103506167077249194),(172,15503925362),(173,127008022716563),(174,463043376061025054576750100511),(175,10201727009),(176,7969808679346279465096),(177,1116995523670392952),(179,136903694557298),(180,14430101618),(185,819717258212679727),(187,100616052662419),(190,1116995523670302840),(195,113262180851790),(196,1179681),(197,12214255649),(202,1967611635298214628990811881299983),(203,512536495925375882799347916814),(207,16624574865262352122691598),(209,842266599142613106),(212,1035927981665935533),(216,12987588758330063642656),(217,124258908258418),(218,26296534919090934823247901),(221,708158222963393784590958321686),(222,4888650045269840278872400354279456),(223,8855473085561743728755),(225,842258351462817825),(227,1245217),(228,86867928686625),(229,247613398103517339262421909510),(230,443208830377710789114013671453),(231,1837523629186318408),(232,13825064993),(233,118761685926038),(235,4169401045560099995665),(243,247723820377620494),(244,1612415116274950179),(246,94018043199622),(248,124804368777350),(249,132506319282351),(250,14905419600110310195234),(251,7932942225441410826304),(252,39881505337842623694847602782835703855),(253,19647258430245742634549270),(256,1544801199621603384),(259,118211057508499),(260,23757471843),(262,86743637538542289527496718),(263,255045873156951779398740230154),(267,131953878499389),(278,71939609680754869359984774),(279,1035927981531660455),(280,1035923583082487942),(281,1035927981128999046),(282,1035927981531652230),(284,1957934),(285,69521167673662054769836182),(287,1751918947952836614),(288,11843201539279130247199),(294,8781650092016033472654),(295,1932106369059119136),(298,34155991682703463603642382),(303,16175055023),(304,1342104577746755594),(305,118210788769881),(306,8523359645634908962930),(307,411077715827796721407849408258558233034758),(308,102816619495563),(310,18943588268311194510422012579209822240),(311,1121528264047124661),(315,846820507706706249576388157522),(321,8486326530504804843567),(322,5821299173574735955843252532518938),(323,614080525880396087319354376224),(326,14351814606019314769930),(327,8855274878243026100282),(330,911198830801286066893874798640),(331,886437612163849164542370693178),(332,8782530966035846037480816169443342),(333,18943588268311194510422012576793886743),(334,8855225379884650250379),(336,108202698242195238399959087),(338,1121515066619011186),(339,8855477589711059804274),(343,62265066808017147323080719),(344,968388832675364978),(345,8855364976076176875535),(347,8782530970267713599941270992846879),(348,14430126230),(360,31133418915283602346598425),(363,9150666051479267565703),(366,11437499269896189689875),(370,122051092537359),(371,9150296712870456139806),(373,11806758476516061282336),(374,127006881923186),(376,136904365752434),(381,11289920813158069854226),(385,100617462112370),(387,102816485367922),(388,99517816004722),(390,102816619585650),(393,7600878292668978028559),(394,819754100241612915),(395,13577853039093062574127),(397,247603725516224686323537100806),(398,9150512881256066441231),(400,788217356233130129),(402,1116992773749678110),(403,1071967774069588136),(404,115461137539186),(405,1945599024791339022),(408,9150296712868308394014),(409,6899906538517992513686),(410,999917878961758355),(411,16174669983),(412,115461405974642),(413,14430134386),(420,549708850217639663341953867790),(421,255044967754003262176997089294),(422,10588976087196347531296),(423,8486470650642897944723),(424,19647258394225192691089440),(427,8486344547653704138899),(429,6937178365188563638535128731017271),(435,4594116865210905763658227894359473756846702624),(437,32946918298133546993516578),(440,594280739692488682296818008151),(443,96768768483467),(444,1116994974383554617),(460,657601420891791393),(465,15168299147),(466,463042468407366596429923745823),(473,6899870498174692049030),(487,8191070525740255682695),(488,8191322745461934268551),(489,62266579504085984605159439),(491,3813556026193075980536481566605326),(492,200),(495,3579060206902842753046),(497,846820506821127387566534443087),(498,1085489570417098953),(500,16443154546),(501,136903694860366),(504,106394622747093496196890656),(505,614090803521047506708350033967),(508,8855256894083166822423),(509,1049465170840576134),(510,9150670552327431503987),(513,69520134538887693346193522),(514,968358042658750560),(516,136904768397465),(517,6862796847897752903769),(519,465521978768795551508016021619),(522,7600896314764337471503),(529,569514684466311547505743290383),(531,874021033058849703535061688342),(532,3083225875400515832252913238269984),(534,279805884528870633537433624608),(535,1121530461996384313),(536,136903291977842),(538,299615645461887276137289482254),(540,12483190848),(541,2454456317570585903216530626387990),(545,127008022642802),(547,12323352835543146250254),(550,257522661221303457866307723295),(551,828762946549137542),(553,1071974922706886791),(554,136903627571369),(557,136903627571381),(561,837756952268292154),(562,61356564410153483244929038),(567,1072111387911702669827462397966),(569,16174948559),(571,594273485916183028096438468744),(572,13960339591),(577,15168299178),(578,1342132616232787978),(579,134154512908402),(581,16643981345),(582,14161174642),(583,117661905338483),(585,15504007282),(589,102815008735374),(590,14564384921),(591,102815948423322),(595,5030587292675215535707412459798663),(597,842271545871089778),(598,12482723873),(599,124257364779122),(602,127007687352434),(610,12618117929805699014681),(612,124808731189362),(613,136349643120727),(615,103367622153040725921095702),(637,86447346691911525467422751),(645,16712114290),(647,15436898419),(651,5030631862748276263157399928823974),(652,999917328065044615),(653,16711885015),(654,1974489),(655,16711884953),(659,118211057238130),(662,279794095989347741577211330592),(663,113254932652091),(664,118210788843673),(675,98968060395688),(679,34156139337725794375295008),(680,1017928977057505394),(684,1121518367435841671),(687,1117024664621465768),(688,72544146395566073649102998),(689,74962293218737005958660296),(691,1121515066552057970),(711,102266796138550),(714,20106906193156853304402915175497547814),(728,102265185525790),(729,842273747646120104),(732,8523233532200489115763),(735,129754990026866),(736,130856850415789),(745,6899911046515666509959),(746,6863013045421294633075),(747,15435874337),(750,8191183131674529751187),(752,56826413437437135541125235),(753,136351992619123),(754,122060220809366),(759,1121496924475826326),(761,842274297670066290),(773,1121499123901980838),(780,87421577379936),(781,549708849627267291789582917646),(783,14315123789751604543522),(788,31435871731116696058249230),(789,279807093454649707523289243680),(790,3514655),(791,136905036890226),(792,57127316186261854995341326),(795,6899902026121064046707),(798,16174940336),(799,3547417),(807,1121530462063755417),(808,3547423),(809,11142342363015744405542),(810,14647165183078376472610),(811,26576044090),(813,26844479546),(814,6899911046515666370695),(815,1445717609303105568),(817,132506654728361),(818,1117010367815245913),(819,11031603344631304355874),(822,3023151),(824,3481903),(826,34155991687194967395319822),(830,124807254859944),(832,113643491624268673533354039),(833,136353804386393),(835,3547447),(837,1035945575864393792),(839,1117022462577901683),(849,3547457),(850,1121511768487010418),(852,27381350458),(853,98967590625448),(857,1589895470011703334),(860,24181431311140196295327758),(861,3514703),(863,4317051569790614134802),(864,14430101703),(865,3383639),(866,3449175),(868,3514711),(870,1116992767508553756),(875,4169450606599229530144),(876,9150670557827942711496),(878,3285347),(879,711649014735487006),(880,1035908187906162790),(882,129755929460851),(883,13577312604387119996975),(885,31435871654542306642878486),(888,9150512902143969075257),(889,16175087786),(890,767597784472799113673240363039),(891,9187559539073642471538),(893,136903694680178),(895,1080962878159519856),(896,1080944184179867760),(897,131948912025659),(901,127007150391410),(906,3449191),(907,6936818044912748806259),(910,1116972981198831736),(913,14429634674),(916,11806208973589243494429),(917,3383631),(922,1035943925054292115),(929,11437373171306787553299),(935,8191318241861233107059),(937,10200817688),(941,103366643761311),(949,9150621010532305518689),(952,12483190880),(956,1445717610041311280),(962,1022573837773095336522956595222),(966,1121498023584948377),(969,69520134534379144305754226),(973,1695886),(985,102816619536498),(987,87971601793166),(988,842273746773524627),(990,4503145590547870250863577975439414),(992,837749804301860922),(994,80273610948672),(998,927821796849270862),(1002,80273610948704),(1003,8855473096552094556231),(1004,34155991763778153507848224),(1009,23879015370781403396653070),(1010,851280397144834163),(1014,16174948497),(1015,41210936217151951820151936521968410656),(1018,1080977165501472815),(1019,255044967754003262176997064721),(1022,1042382087290659613793833115686),(1023,1121512317907263602),(1024,14027448465),(1025,842273747041992818),(1031,1072087206259336866963938205728),(1034,98967590600871),(1037,127558852329586),(1042,963872582959571002),(1045,279803768576604373966018437152),(1048,134155587018866),(1055,124258706997422),(1058,842273745968218226),(1066,6899902032168378056819),(1078,8191318250108308570227),(1081,1017931725836279922),(1087,134152969150578),(1093,115461405950066),(1094,102816619257970),(1098,950359589014364275),(1100,118207097659506),(1107,1974321),(1108,11807001641209125330976),(1109,160950038534037874867708354574),(1110,1695759),(1111,3383655),(1113,3383583),(1115,16174932110),(1116,9150409306712719835270),(1117,31435871654537908059422734),(1118,1117019159009239136),(1121,103366643605651),(1123,2941215),(1124,19647110820264355939172366),(1126,3449209),(1127,299615645461891771489036132384),(1130,136354006179992),(1133,3383599),(1134,299615645461932312132623532057),(1135,36574286124865180886564896),(1142,36573843430029008950460454),(1151,34154552733070276633559054),(1154,11142297321521979711530),(1155,106394622792125097779666976),(1156,34155069282443334821085215),(1157,11806425149669892284448),(1158,14206428078128464511811598),(1159,96723215973969593341706272),(1163,111225640025567413313937456),(1164,1020099166546597742856454406176),(1167,11437526296992653131814),(1170,16174194749),(1171,14508844018487257410519054),(1172,963870386419859479),(1174,549708851730272677939047038990),(1176,2629947),(1177,16175136976),(1182,132507124908234),(1183,19647258394216945615552526),(1186,3514721),(1187,2892097),(1189,3481935),(1190,24181431311148993462222862),(1191,3449143),(1193,1117005969499996217),(1195,13577312604388730609711),(1198,3383607),(1200,240186664156269352916145717279),(1202,2810167),(1203,195611453197918226425913270294),(1204,2810143),(1207,10588822942266880737311),(1211,3547439),(1213,463043376060961994285355622414),(1216,1117010367546597430),(1219,136351656443961),(1220,279794096099992167325771186190),(1223,87971601784979),(1227,1085491767493902508),(1228,3579064702805016444960),(1232,824241204979908742),(1238,19647258394225192422604814),(1239,9150301218122102784120),(1246,569519521387309359251695526038),(1249,1035930175722233917),(1251,13208413754460270542886),(1252,19647110820264355939139598),(1253,1466517),(1256,14508844000472858901004302),(1258,1035930179480633371),(1262,3481969),(1271,34155991687204313848086545),(1273,1818670),(1275,13872496542762679066649),(1276,87421577379904),(1277,19647258394225192691040270),(1279,1116976274834137143),(1280,2398324453952106733582),(1283,9150512885651294593079),(1287,13208332681418425950255),(1288,932333094467477639),(1296,13872496541113814548536),(1298,819742001720664094),(1302,19647258430258388293386262),(1308,102816283967647),(1315,136349642858551),(1318,69521425950599287017750662),(1323,747680009636225049),(1328,11142189240628413808657),(1330,115462278439071),(1331,122059885076619),(1333,7600743172038122463310),(1335,151046518514938761147261861910),(1341,1121530462131003561),(1344,15975173134247602159645),(1350,1080982122229792827),(1354,6775141882200729405055887107940362),(1356,16926990841650492131688462),(1363,103366643671179),(1364,29319698144468883111936022),(1365,11437274089914821189654),(1367,29319698112917294823981070),(1368,4888650045273050160963861810184224),(1370,1121523865061089449),(1377,130568453148416927244681254),(1381,29319698112917294823981078),(1382,91281500151093737711550502),(1387,8855279415932480438384),(1389,100616656593031),(1392,26297162157928485549760526),(1393,124257364730029),(1395,34155733428283682287116320),(1398,999917878962176135),(1400,3579028655864109285398),(1401,136351656902713),(1403,111225344855148633803726895),(1405,34154552728566677006180377),(1407,10551929453568162258970),(1409,100617193595030),(1413,11806461178467179749408),(1420,136905036882101),(1421,1080992019110232231),(1423,3579064714900986707990),(1430,927828394320977935),(1431,34155733468823776454246414),(1432,999917878961627271),(1438,36573843362462369485094944),(1439,63169953139574876915941408),(1440,100949475365906288218857546),(1443,14094557338),(1446,96718234826095207838384153),(1447,8855401009271242760281),(1448,1974494),(1457,827011049595584393299989028878),(1460,124258371461295),(1461,10604445729),(1463,14362001441),(1464,1080950775276232734),(1468,51683349887643250088689678),(1470,11806461196059701379097),(1477,1949911),(1482,12323911273100780077126),(1484,1974487),(1486,176478126538784),(1487,3579064702805016510496),(1491,1892574),(1492,131955220938833),(1497,8191178615430451437703),(1503,123616834470152191827386402),(1504,10551929453568162258958),(1511,9150512881256066572303),(1513,12987052816778589241376),(1514,131951059410991),(1519,8191178615430451511443),(1525,8191178615430451503246),(1526,8486502173637977514081),(1529,34155733428278184124866585),(1530,237501021814816),(1531,102816284008602),(1533,102816283877515),(1536,279798327561762288056119066655),(1540,122105197422654854925770786),(1543,102816485294234),(1544,819754099772031030),(1545,102816284008587),(1546,1004398935513636999),(1549,999917328266371207),(1550,87421443268750),(1561,13245271208861257801798),(1565,1117025214175502509),(1566,98416425255046),(1573,8781438389294415822982),(1574,119309428072592),(1575,11806208973588706598929),(1577,279803768244540444497489870862),(1578,1294369),(1582,14966726829),(1587,103366957998188231465033759),(1591,1657452763561164848),(1592,34154552751084675411476494),(1593,57128054056024804384047118),(1595,824246153117778006),(1596,67102135213099909569921110),(1598,1035927976296177703),(1600,8855364983771751915550),(1604,34155733468823776722681870),(1605,12618009843414642122777),(1608,927843788423544859),(1616,14508844018487257410486286),(1618,279805884750272098667825020966),(1619,927828388952268815),(1623,8191142586633432539271),(1625,106391301806169801298804766),(1628,810742502202261534),(1630,98967590600768),(1631,824256600088977543),(1636,64987511270063823201181838),(1639,999910180568653971),(1640,71939609680763667063554182),(1648,999886538719502471),(1650,9150422813657874776121),(1652,130857051840685),(1653,15168037037),(1660,71939572589096243238879400),(1662,788217355763310608),(1666,968374537145409671),(1669,968383331963191431),(1680,100949106403997718168330257),(1685,1117024661197946937),(1689,1585329197751590944),(1690,13577348635934797389872),(1691,614090803521155593097259188256),(1696,1818799),(1698,16376537276),(1700,127004197142558),(1701,255041945181199821217651351566),(1704,11806425149670160793647),(1709,8855364996965891448886),(1710,7600878300365559554063),(1711,12987016787981637378080),(1713,207),(1714,4868288383928698420825368641749024),(1715,927828391099752463),(1716,2398328957001978265617),(1717,100949106403997718168084494),(1721,8191178615430451511449),(1722,55012581810496695578968118),(1723,111613048217770),(1726,842269348726972551),(1727,6715326496793754263686),(1731,124806650757288),(1733,824252750724522122),(1736,8855364983772758269967),(1738,299615645461932311582196629529),(1746,101167351849095),(1750,6936818045460759527558),(1755,8486430102296889712670),(1756,968375087236694151),(1758,102264246001680),(1759,299615645461855750389538013198),(1762,102264782872600),(1764,102816485359770),(1769,8523413698176957669511),(1771,824254950418882710),(1774,927840490828922958),(1776,8486430115490425069607),(1785,9150620988537844391975),(1789,34155733428273785071722518),(1791,100949106358957323512569887),(1792,11437373169657520111647),(1796,11806425149670160719904),(1803,23878056036510077672480790),(1807,842273747645841542),(1808,122601989398551),(1819,83569393803297),(1820,91284893901607603404111910),(1827,126456320385126),(1831,8191142586633432547473),(1836,131953878524016),(1840,1117024663345430617),(1846,136351925076083),(1853,72543150055174819788996655),(1859,1071953479478657070),(1863,100949475365906288218857486),(1868,108202661326189092844003375),(1878,1071952929924194439),(1881,1585333595798167584),(1884,8855473083357954695207),(1886,1121530461996646552),(1891,10551893420373096783894),(1895,136903694655641),(1896,8191196629278802469009),(1897,72540862307588775084417062),(1903,195611453197918226425913270297),(1904,131948912058401),(1919,8560262142083443318919),(1921,36573585103541737923993632),(1922,4340945741489597362302450498011150),(1923,4665484102188652763256395961466894),(1925,1292599620019085344),(1927,10551893412126692392977),(1935,12322785372643577421855),(1945,1950076232918024206),(1947,11806208971939774726173),(1960,968361341193633856),(1968,819738700904136727),(1970,616567892525618061064776859854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54413809f016d 0x5461d8605001a 0x2ac0c9850f001a 0x22f412a409f8026) (w 0xf8403b809f10fa 0x20ec42d887b0e8a 0x4c27a80ab10d2 0x18f420f8b3e80ef)) (q (w 0x208c41283e1127a 0x14c309882d1066 0x143c27a80551876 0x1814413800d002a) (w 0x4c28782df03e6 0x14e03b800d002a 0xccc2778d7d0765 0x345718b6900ca))) (q (q (w 0x3400a81bf00aa 0x26441740658a1e 0x20b44198823104a 0x32244a98f04813f) (w 0x12fc03782ef013a 0x58c0178bf710aa 0x9c45b4841f09de 0x143c0068015013e)) (q (w 0x14c03280170326 0xbe27a801300ee 0x20ec41380751021 0x13d40328017005e) (w 0x1dc009800d002a 0x2a4380402f80a6 0xbe302802e80a7 0x19639c83131ad5)))) (q (q (q (w 0x2a437f8ead0e01 0x15c01740758c26 0x1de2708b68805f 0x143c0068015005e) (w 0x13e42d8402f8026 0x3400a8077005e 0x4e27b80130a1e 0x4e00984f918a9)) (q (w 0xbe0f281e30559 0x184c003881519a1 0x6d43c4407789ea 0x20c204ec811130e) (w 0x41a04fc01307d2 0x2de30980ab85be 0x7b416b82df1ba5 0x154275848d0e16))) (q (q (w 0x540098493096a 0x15c0068071001a 0x124c675807680ab 0x3427b80150026) (w 0x87460a82648173 0x3400a801309ea 0x3403880b909ee 0x198c28b405580aa)) (q (w 0x13dc00984f50926 0x1c60068015043a 0xc0c1f484df090d 0x13ac0d940b98026) (w 0x184c6c38547064e 0x2e42e080bf8026 0x2e600680150c26 0xb6c1bb81ed0569))))) (q (q (q (q (w 0x37e00680150c26 0x1ca073c7f70ea1 0x2b6c10c812301be 0x3400a80b91bae) (w 0x46c06d880c8173 0x542c480b681b7 0xc2424340b7801a 0x27c14e81f1091a)) (q (w 0x54009820307d2 0x31740d440df801a 0x37a074c00d002a 0x37e07480bf0466) (w 0x1b5410b89dd0529 0xec25b85031332 0x33e415d82bd005a 0x16fc19685830ada))) (q (q (w 0xf6419c8329090e 0x27c1f4861309be 0x37c04880e9017e 0x31c62a800d002a) (w 0x2e403980b709f2 0xee27b80550026 0x1e2440889870399 0xec24388270f52)) (q (w 0x7c27c8c5509be 0x3a405f83e909ea 0xee02a80b90026 0x27e6998eb310cd) (w 0x13ec64884cf13a9 0x13dc00980db0332 0x194427a801f09f2 0x37e36786c30db6)))) (q (q (q (w 0x1e743d7853f0d01 0x1b4c46680df0f6a 0x27c27a801f09f2 0x1d427b84f5003e) (w 0x1cc16d8377016e 0x31c62a800d002a 0xec0ff84f90026 0xee02a80b901d2)) (q (w 0xec413809d0f51 0x7c27c8013018e 0xa1a01dc0b909ea 0x15643088670a7e) (w 0x4c006851f0df5 0xe1c1c280be80e7 0x1ce00680e900e6 0x200a01dc0570075))) (q (q (w 0x7c40f6855109da 0x60c42240758026 0x304c65f80750246 0x3400a8013061a) (w 0x2b8c05d807680eb 0x54009849300e2 0x3c3a038c4f7001a 0x35d203bc461069a)) (q (w 0x38204ec0e10122 0x22c25540b782fa 0x22e00980e10122 0x72038c0710075) (w 0x5400982a702b2 0x1c403a84f7001a 0x25a405a401d8076 0x13dc0068015099e)))))) (q (q (q (q (q (w 0x1c627a8075002e 0x1cac23086cf17a5 0x1a2032c0650e72 0x1a6006801504e2) (w 0x1a404e81830345 0x3400a801304e2 0x5c40e881700ca 0xec27b807509ea)) (q (w 0x39c44b4065803a 0x1dc038874a8123 0x13d403a80170122 0x2341d880ea80e3) (w 0x38405b83a700de 0x9c403480710116 0x7400680150026 0x1d400b80650236))) (q (q (w 0xe92009c4f50076 0x4c41b880d12a6 0x5c27b800d002a 0x4e01d807509ea) (w 0x14f422b89331901 0x23344a285f717a6 0x54175869d0d42 0x12fc27c84f7001a)) (q (w 0xc9427a8075002e 0x13e400987a10f6a 0xd2009c03b00ea 0x216c40889871c42) (w 0x54009883b0f52 0x1d427c84f7001a 0x1d400e80730076 0x3627c8c550076)))) (q (q (q (w 0x73a009c96f1781 0x22a44064015898e 0x350200ec83710ce 0x11b448c4035801a) (w 0xd9c2d7403b85aa 0xd4000406588be 0x1b6c0418f3280d3 0x5b4699828d047e)) (q (w 0x133400a407182de 0x1f435c8aaf0842 0x187c0388af1051a 0xeec1dc82d3177e) (w 0x2e9a00acb0b0796 0x27c44d4071801a 0x3430a40739d66 0x1de08b819c80eb))) (q (q (w 0x1f8203ec723003d 0xff2045c1e30ca6 0x246038850f006a 0x175204ec1710f29) (w 0x105416486750416 0x2fb40008005025a 0x1d7c29f8193037e 0x20b4411845f11ba)) (q (w 0x5204fc00d105e 0x197c04f880706f2 0x39b4411845f0efe 0x24441787bf1052) (w 0xb540eb401580e2 0x18146b180148123 0xa241b540158ee2 0xdcc1e18d350b5e))))) (q (q (q (q (w 0x10e204fc53f06da 0x3412f4015802a 0x2de454805a816b 0x2e6006813f17d9) (w 0x20bc078808318a5 0x4dc1f286571046 0x209c3bf816f02da 0x149c1ec8101083e)) (q (w 0x1efc0b5833b0e46 0x3e435440bb801a 0x2fb400887bf0efe 0x544198827001a) (w 0x65459740bf80e2 0x22a2063c4bf08be 0x20cc41384bf173a 0x1dfa06fc807003e))) (q (q (w 0x209c340871b0032 0xde406f882f0a7e 0x2ec00f80bf100e 0x540388833105a) (w 0x2ee05c87228033 0x2fb420588a71331 0x1e543c4800d0726 0xf8406340bf82e2)) (q (w 0x64c4ea8c910f22 0x1e240b880bb003e 0x2fc6b18171013a 0x27600c801500e2) (w 0x28b4080811b00f9 0x2f4a03ec6cd0efa 0x1a8c3678b0b1ab6 0x12fc13b86cb0d86)))) (q (q (q (w 0xe4c04e807c8177 0x5400c8171072e 0x1a6404f83c88033 0x27632f8b0a80fb) (w 0x9205fc46d13dd 0x89468283590606 0x158a012c13f0b3a 0x31e2c48933081a)) (q (w 0x7ea06fc2df023d 0xf9436c40e194de 0xf62073c00d0b12 0x3a619d800d07ca) (w 0x209c07cc00d0691 0x94030882681f7 0x1bc20a8001001a 0xcec074882f01f6))) (q (q (w 0x966b188230326 0x18f42be82bd16f1 0x3c7c22b85890b22 0x1f8c326841f1296) (w 0x2d400080870336 0x208c012801f07c2 0x196a07dc82d1ac6 0x1c5414b82090dba)) (q (w 0x1a207fc19b0c96 0xf8407d80ff082a 0x20b44118025003e 0x966b181931066) (w 0x229c45583910791 0x40cd88b30d32 0x102c5f640fb816a 0xaf46b3852f1332))))))) (q (q (q (q (q (q (w 0x3ec0438867023e 0x64c6b180b50002 0x1c400a8019004a 0x2e415c40fb801a) (w 0x24244c48d6710ce 0xcec01880350002 0x27ca07fcd630326 0x3444d81039312)) (q (w 0x448481b08217 0x3fc00f810b006a 0x42e0cd88b30d9e 0x358c085810310c5) (w 0x341724103801a 0x22cc4ee807c8217 0x24c41cd407d8c9a 0xbec1da825d1c12))) (q (q (w 0x44c03d867b03ea 0xdb41b9807d0332 0x359c030840b119e 0x1f2c01a80010592) (w 0x219c431886110ba 0x3fc00f81030216 0x940c98d63067a 0x6403880fb001a)) (q (w 0xa143ca4025802a 0x7c08d80e1130e 0x5400c819b01d2 0x207441987e9111e) (w 0x2ac0004035804a 0x164401a8087063a 0x204201ac4370b12 0x22a406d8817099e)))) (q (q (q (w 0x7c32586c5086e 0x544598699016e 0xac4073407b80e2 0x7c06f807d8676) (w 0x10dc00a807101b6 0x6640cd80870002 0x9400c803500f6 0x2c42c880c6806b)) (q (w 0x76038801d08e6 0x1c8c00f88b701b5 0x6640cd806f0202 0xd400e86991166) (w 0x760128019002a 0xd644d80f91101 0x42402e849d0ee5 0x1b6c32881990202))) (q (q (w 0x1ee44d88811a66 0x3844138d33105d 0xd9436787230202 0x4042f240ab80b6) (w 0x1ec05588b30332 0x1ee006833b00b6 0x10dc00e80731101 0x640cc88b30d9e)) (q (w 0x133c6af889280e7 0x261c07040ab897e 0x1cc05588271022 0x192c45986c50d9e) (w 0x1ec00f80db0332 0x9400c8071086e 0x219a00ec01d002a 0x12743b240739ac6))))) (q (q (q (q (w 0x384080810900ba 0x16c0b483651046 0x254c06d80e080f7 0x358c00a880d1046) (w 0x74039807b003e 0x6600a80250032 0x7640f81710f01 0x3a40cd8f0b003d)) (q (w 0x211c05a8001010e 0x5400c8837003a 0x1a2012c0191076 0x64c19d80f9194e) (w 0x6441b8843002a 0x12fc14d8aca80e7 0x1ec039801e80f7 0x20dc01280cb003a))) (q (q (w 0x210442387c3002a 0x358c00c883b00e2 0xa6200ac19318aa 0xf2a00cc977005e) (w 0xa3c411401d85a6 0x761b0801c804b 0x672017c08300ed 0x1cac36d865116c6)) (q (w 0x1d92039c00d0d9e 0x15c00a40778a3e 0x265c145811e80f7 0x146c7b240838de6) (w 0x2ae006833b0a16 0x65a05aca6b10cd 0x80426240b788fa 0x281c05a8a2081b7)))) (q (q (q (w 0x2d6431886110ce 0x240bf842b10d9 0x1acc03140e1801a 0x35c35f40639a66) (w 0x35e24881490686 0x281c087878513ed 0xf8413640e98eca 0x43c06b89f681f7)) (q (w 0xf8c3b6889706d2 0x233405a81e901f6 0x18fc34386c3115e 0x141c36d86cf0da6) (w 0x12ca05ac01f0d06 0x3422540d7801a 0x40e00684f281ff 0x6b2085c00d0355))) (q (q (w 0x340d34117801a 0x4de00681a48247 0x14620a4c00d0f79 0x34576414b801a) (w 0x54e0068b50829b 0x31e20aac00d17bd 0x346574157801a 0x58e0068a4c82b3)) (q (w 0x299a0b4c00d19c1 0x342ee4171801a 0x5e60068cce82eb 0x1d3a0bec00d1379) (w 0x345d9418d801a 0x6460068bec831f 0x35ca030c00d00c1 0x347684193801a)))))) (q (q (q (q (q (w 0x65e0068b30832b 0x393a0ccc00d1835 0x343b541a1801a 0x69600685608347) (w 0x1562007c00d001d 0x3443641a7801a 0x6ae006892c8353 0x186a0d6c00d17d5)) (q (w 0x3425341b3801a 0x6de00683d0836b 0x3ba0dcc00d079d 0x3412640ef801a) (w 0x360068334837f 0x396072853f0edd 0x8ba0e0c53f06b5 0xa7c11a41c5853e))) (q (q (w 0x2860508000839b 0x2056c29f0159 0xa7c1184095812a 0x75e14f8734839f) (w 0x8b20eecc4b0001 0x56400041e1853e 0x7a667e800082b3 0x1e4a057c29f015d)) (q (w 0xa7c1a741eb853e 0x7ce14f83fc83df 0xd5a0fdc29f107d 0xa7c04141fd853e) (w 0x80619b80008107 0x2023c0470001 0xc8400041a18342 0x81614f84028407)))) (q (q (q (w 0x2109c29f06e1 0x26c000410d821a 0x29e05380008137 0x2dba000c0df0001) (w 0x40458f40df811e 0x140210ac17b0246 0x14fc2fb8719128a 0x2741db8774842f)) (q (w 0x320410b84bf01be 0x1e7c3d88d630f4a 0x1e843d787b50f52 0x27619e8015064a) (w 0x1ea210cc0150b61 0x5a0e4c7a10392 0x1ea4000807d1d66 0x72445486a1128a))) (q (q (w 0xcf404e82191ac6 0x600a87b50f42 0x2e2c2848e99002d 0x1a6445780010106) (w 0x1e8419e81c91152 0x2746b187a50b22 0x600a87b50f5e 0x5628781fb008d)) (q (w 0x3a1a04ec3dd138d 0x20e4c20b057a 0x118c0d04015802a 0x37146de816903b2) (w 0x197c6ca890b017e 0x20bc411853f095a 0x10e41b28827105a 0x39b400a80010c0a))))) (q (q (q (q (w 0x143c0f98200802b 0x1a7200ac001002a 0xde440f890b0ffa 0x844419853f067a) (w 0x3ec5c588388343 0x23460e87c50816 0x32c41b8d950ec2 0x1f0c420883b1086)) (q (w 0x5a409081dc83e7 0x1d7c39d80950406 0x9429f88dd017e 0x7241e541fb905a) (w 0xe3c3518687123e 0x12fc3408b3d0e36 0xd9419e8b8b002e 0x5ec24681aa8393))) (q (q (w 0x2540f480a71752 0x14fc05f81c900de 0x8e45c540a786ca 0x1b6c540878e817f) (w 0x218422f80bf07e2 0xd940fd80a71ac6 0xcf4086801503e6 0x29e0008d630472)) (q (w 0x1a0c3c483b71679 0x1d120bdc1dd183a 0x36a0f4cba913de 0x36e43487690d06) (w 0x36c04a816902f5 0x2e2c43483e103d2 0x209c43d885b117a 0x4340f98365014e)))) (q (q (q (w 0x546b18239067a 0x4ec15c40958002 0x1e42053c82f151a 0x70436586a30e52) (w 0x5c07d8ba902d2 0x2840e4840b014e 0x2a444988630e02 0x254417887d0fc2)) (q (w 0x358c00a81f306ca 0x8e4000833d021a 0x71c0938398812b 0x12fc04682150216) (w 0x6bc41d80cb0d16 0x772050c0df011e 0x1d4c0ac898f0136 0x62204dc1af03aa))) (q (q (w 0x5643ea81210406 0x216c45e83e101b6 0xd9404d887b10fa 0x6bc04780df0142) (w 0x4346b18015012a 0x25611c8001067a 0x1bc60e80bf0169 0x26bc38e848d0356)) (q (w 0x226c440886708be 0x400a8d63021a 0x1d4204dc095067a 0x2fc05a81690122) (w 0x219c22f88470136 0x546b1889b1102 0x24604a833d0002 0x123460e806f0355)))))))) (q (q (q (q (q (q (q (w 0x313a04dc9af0e3a 0x1d443ca82d50cbe 0x2444ff809b02d2 0x419e810d002a) (w 0x219c22f88471066 0x25444d88811ac6 0x3ea048c0950916 0x18c41c8095897e)) (q (w 0x32c41b853f0422 0x1f0c420883b1086 0xe542964063867a 0xb2410881a1120a) (w 0x26e485869911b6 0x251404d8d3310c1 0x358c00a890b0d42 0x29c38040a18122))) (q (q (w 0x25941ad40a78152 0x2ea40b4889301ca 0x5c1f080fb11da 0xd94380840b014e) (w 0x3ae444980a90fc2 0x5a053c863067a 0x10ac29387031e06 0x28441780a702fe)) (q (w 0x5403183650002 0x28619e80911ac6 0x28443d809b10f9 0x358c00a806306ca) (w 0x3c435740638122 0x1a1c35d8b950e86 0x21437786ed1866 0x329431489c7009a)))) (q (q (q (w 0x20dc345853f0422 0x210441d88430196 0x247a026c81f0f86 0x208c6a8809b871e) (w 0x1c6c1f086a30d0e 0x14fc108868111da 0x175c77084bf06ca 0x18c04780df009a)) (q (w 0x72a050cd630122 0x1fc61984bb0986 0xa844768115023a 0xb241f086eb1176) (w 0x21f463e885b117a 0x2843e9887710f6 0x23c06f804d06ca 0x2446b1833d00c6))) (q (q (w 0x203c36d8d32809b 0xb2444b88671066 0x220424588471136 0x1366b18091009a) (w 0x18e25f81bd17a5 0x24602682010001 0x1f419d87ed01cd 0x3a6401e86ec80fb)) (q (w 0x358c41b807d002e 0xcf442088471076 0x2440418509002a 0x5403e403d809a) (w 0x3a6442d40a1809a 0x28400b806310f6 0x1a8445789451ac6 0xcf445483650d32))))) (q (q (q (q (w 0x20c28485890b22 0x28601e804d0122 0x5c40786ef1d31 0x219c08f807d057a) (w 0x28441988971ac6 0x142400a833d007a 0xf602680910106 0x7144fc841b0065)) (q (w 0x4dc49980c70db2 0x23408f87ed05c6 0x3484267873d0202 0x3a6437686bb0d92) (w 0x211c41d8d63106e 0x54000833d1082 0x20c28485910b12 0x37c0d7804d0122))) (q (q (w 0x24942fa4001807a 0x22bc3518711078a 0xaf40e88e990dde 0x175c08f836501be) (w 0x20c28480df097e 0x1a1c04d83c4802b 0x47c37782bd0d46 0x21ec63e885b1d32)) (q (w 0xd946b18015104e 0x2440418509067a 0x401e80df009a 0x2b0a000c03d0916) (w 0x5629f890b0d46 0x2da01ec4551979 0x1363cd8b4700de 0x2041c4b9025d)))) (q (q (q (w 0x18a000c07100ae 0x122031c8a9128e 0x7640a24091821e 0x28603d879e8137) (w 0x3822053c3dd01ad 0x160c2a740b58cbe 0x2d605a83b10c5e 0x1e843d487b10f4a)) (q (w 0x2fe000858e816f 0x10a2063c07b0f39 0x36e43e887b0d06 0x282063c001018d) (w 0x1ec3d040a18c0a 0x14fc20587d881bf 0x1e9422f87b500c2 0x2dc3d787b11ac6))) (q (q (w 0x1ec43d48d490592 0x28406380df00f6 0x11c03dcd6300d2 0x242c48b8d5e808f) (w 0x11bc32f86db0e0a 0x18140c38023004a 0x11c21c82c91cda 0x2fc03d813d1ac6)) (q (w 0x11bc195402580ae 0x31e6b181868143 0x39b433280991c8d 0x37e01280c7003e) (w 0x764072c0ad1839 0x38423187c102aa 0x19944158ce51ac6 0x37c2dc80c70c0a)))))) (q (q (q (q (q (w 0x9405f804700f6 0x1dba012c0570872 0x210c0b4870316fa 0x960128e58817f) (w 0x2ea43a280790141 0x1e643e82c910b6 0x16a012c0250ee1 0xd740be40c78002)) (q (w 0x358c205833b042e 0x358c06588471082 0x1fba06fc061027a 0x332425b835d1056) (w 0xcec02e889902fa 0x31c06f8061027a 0x358c023807b004a 0x2d44c040c780ae))) (q (q (w 0x20346ad881701f6 0x358c00088090f76 0x31c00f8047004a 0x210404a8846816b) (w 0x358c3e188370196 0x5a45d4842c812b 0x1fbc43084bf0a7e 0x5a45e740df90ce)) (q (w 0x1fa2073c4bf0d06 0x39c07d842d0a7e 0xb2409c83e10142 0x270c70440e788be) (w 0x39c1f886db0d46 0x18404a80df08be 0x7c6b18047004a 0x15c03d80b5018e)))) (q (q (q (w 0xacc237404780e2 0x210c35180bf17aa 0x206409c8d63105e 0x3acc00f40958002) (w 0x18404a86db0062 0x1a4000881900f6 0x15c03880471136 0x12dc1ae88ce808f)) (q (w 0x25619d805d02fa 0x5a40ec86190325 0x7c06d83e100f2 0x216c43e883b012a) (w 0x4408807b1ac6 0x2204034887b004a 0x4a406d401f808e 0x1ec440801f027a))) (q (q (w 0x11c41d80011022 0x7e038805700d2 0x62400f402598aa 0x1640bb88b8808f) (w 0x63c0e38193035a 0x7c0c58025035e 0x88440a40018002 0x60008046803f)) (q (w 0x966ff8b410f51 0x113a000c0570001 0x64c0d6817500b2 0x6bc0c781c70706) (w 0x15e0c887d4808f 0x16608181d70351 0xe34000c1530001 0x1ee17f800080f3))))) (q (q (q (q (w 0x204ac3050001 0xef400040b5860e 0x31e1358000817f 0x206fc2750001) (w 0x61400040e78956 0x3ee0c1800081e3 0x2085c1810001 0xeb4000410d8756)) (q (w 0x4561d48000821f 0x98208ec3af0001 0xc34000412180f2 0x4de1858000825f) (w 0x209ec39d0001 0x1e40a44145877e 0x55603c86a88293 0x20acc75b0001))) (q (q (w 0x178c00041758bc2 0x5ee58c800082ef 0x20bec7b90001 0x5c4000417f8b66) (w 0x6062e9800082e3 0x20c1c8c30001 0x1e471c417982f2 0x61e3528000830b)) (q (w 0x20c5c65d0001 0x12bc000418f9b92 0x6ae6bb80008343 0x20c6c18d0001) (w 0x7bc00041ad83d6 0x7060fe8000837b 0x20cac1950001 0x2b5c00041c99b5a)))) (q (q (q (w 0x74640180008397 0x20eac7170001 0x18dc00041dd97f6 0x7ae553800083d3) (w 0x20f7ca650001 0x19f4000400f801e 0x7ee674800083e7 0x20fec60b0001)) (q (w 0x211400040c98192 0x80e42a80008403 0x35210ac97b0001 0x57400040d580f2) (w 0x12e025800082bb 0x210cc8730001 0x814000421b90fe 0x8764468000840b))) (q (q (w 0x20fbc1f70001 0x1ecc0004221981e 0x89e51c8000844b 0x20e1c1c30001) (w 0xf5c00042298be6 0x8b603c84848457 0x207ac0f50001 0x387c000402b8056)) (q (w 0x51e0a38000845f 0x2103c2070001 0x126c00041b7836e 0x8ce1e980008463) (w 0x203cc07901b9 0x3bc00040dd893e 0x2e005800081df 0x202fc05f0001))))))) (q (q (q (q (q (q (w 0x103c00041bb8376 0x8e61348000846b 0x85a000c0fd0001 0x1ed46408325097e) (w 0x219a07ec7b10f5e 0x12fc3da889718ce 0x85e00b82771302 0x131202bc0570e39)) (q (w 0x70c30c423d81aa 0x8fe6c581168387 0x380403c802f12a5 0xc6a03cc11b0d0e) (w 0x2c2c44d402f805e 0x2042121c8191086 0x8842a342458dea 0x9041e342218096))) (q (q (w 0x886110811c8483 0x222a123c3650025 0x15741ec4249891a 0x7b2125c60d0bfa) (w 0x219a126c1a90332 0x6ec6b38ca70176 0x91205dc11b1782 0x5c4a786c5042e)) (q (w 0x382405d88088377 0x53c0dd869d0c96 0x2b9c3f740bb802e 0x93457980d31aca) (w 0x11f41ec80bb040e 0x1d46b185750206 0x96c1d88c5501be 0x6641ec40bb80d2)))) (q (q (q (w 0x34a0ddc48903da 0x1a2c57040d398e2 0x53c0ae80871012 0x934069414f802e) (w 0xf640a78023040e 0x15d42e685c500aa 0x37c03a8d630176 0x96c1d8813d18aa)) (q (w 0x8c156405580d2 0x1a6412088db002e 0x3ae412188431a56 0x315402a87b11032) (w 0x15612d80690762 0xc540bc856f0d1d 0x202202ac055022a 0x329c34587a115c2))) (q (q (w 0x241421140bb802e 0x34e16486530552 0x1c5424e80a7138d 0x46c3378761002e) (w 0x243456681010212 0x211c4048ca70422 0x29e03487a11082 0x43c04388950069)) (q (w 0x242c1d8895306ca 0x34c46d86991c12 0x27a09ec50f0906 0xadc60089fb0e0a) (w 0x205c40e880d1aba 0x120c09e87bb1026 0x165209ec2c90a1e 0x1e743da8a250422))))) (q (q (q (q (w 0x29c164813d0f5e 0x143c02a80690906 0xec434c8242827b 0x3644156823511b6) (w 0x120c09e8eb90152 0x4f6287805500d2 0x20ec1ee845f1b7d 0x5c080849d01ae)) (q (w 0x3b7c22689670ec2 0x14fc03488090422 0x14402786b8829f 0x3e444a811c80a3) (w 0x1e8465388371076 0x143c02a80690906 0x84432f887a82f3 0xd9448588ff1bc2))) (q (q (w 0xec40ea420780d2 0x120c1038df3135a 0x90603482c90a1e 0x5c4a9896110b5) (w 0x90401182a3010e 0x4f428780550906 0x90603481790592 0x90e2d78d5b1021)) (q (w 0x357414c853f0e0a 0x9044098817103a 0x79428780550906 0x1a40bc82c9027a) (w 0x28941088014827b 0x4f43d7879d0f6a 0x80a00ac06902f2 0x315402a80150152)))) (q (q (q (w 0x8d40688266802b 0x9f4333818480ab 0x424020876081a3 0x1e6c037890d07b2) (w 0x115209ec069168e 0x1d840bcc0170f1a 0x329c48681090236 0x96c0638cbd027a)) (q (w 0x210410887a1002a 0x32f209ec0691012 0x8d41ec81450082 0x5c28f80e303a6) (w 0x404084811b0ec2 0x51401e41859012 0xbbc2e6810f0176 0x192c1ae894f068e))) (q (q (w 0x20dc0c28ec712ce 0x2024108813d0906 0x143c03487a11082 0x13643b2403d802a) (w 0x1bc043879b07d6 0xd7422a80171782 0x18b434c890b07b2 0x241457d867311b6)) (q (w 0x4f603482c90422 0x28041ec80410ed9 0x6165a3879b00de 0xeec0b6816f005d) (w 0x18b44fd892706be 0x19cc0438c010f1e 0x220c0c280d310c2 0x1aac11b813d0fba)))))) (q (q (q (q (q (w 0xb2400a825b018e 0xae2017c069007a 0xec400b82350912 0x27444d681010236) (w 0x1dc1f540d380d2 0xb2457d80d3010e 0xcfc650407780d2 0x34e04382c91802)) (q (w 0x38e00b80e30405 0x24fc13e806518f9 0x38c5e0811b1166 0x643b6870501a6) (w 0x84404388831402 0x120c03b81e31bc2 0x542f5850f005e 0xbe034803d0592))) (q (q (w 0x7d400b811901e5 0x5bc06c83bb08aa 0x32843be835d063e 0x357460089fb124e) (w 0x304411b8d63101a 0xb2400a825b018e 0x204c3dd8069007a 0xec40864065805e)) (q (w 0x1a416489fb00ef 0xf7454a844081a7 0x13c00d80d70d62 0x272446486990202) (w 0xd74027c2c91216 0x1eec034801708aa 0x38c747881081c7 0xadc35e80d30442)))) (q (q (q (w 0x194241880d1aba 0x1eec4098817017a 0xb2400a850f005e 0x92017c069007a) (w 0x2d1c08187a5083e 0x1d5422a8041002e 0x242c5a683d906ba 0x19cc46d86bb0d32)) (q (w 0x96c06389051972 0x1ebc01e82c9002a 0x96034802f0f3a 0x1a416480771359) (w 0x251469987a88083 0x1a416489050ce6 0x172c4578a0e80cb 0x844485852d0d32))) (q (q (w 0xa04333822c80ef 0xec44bb805481a7 0x34c373862b0e0a 0xd7c1b087a91902) (w 0x5c6db806500ee 0x104011807f010a 0x84401284830f4a 0x1e5c3d587af0f3a)) (q (w 0x143c01e82c9005e 0x46c0bc402580d2 0x3644052890d0ede 0x31c37f8d6310c6) (w 0x20643d8801504b6 0x9403488431d72 0x5601280a90406 0x96179835f0681))))) (q (q (q (q (w 0x560a98c550029 0x17ec1a281010349 0x7fc22d851b06ba 0x14f4204402f8bce) (w 0x1064ab876d007b 0x179c2c18c6f0c05 0x1eec04f881d02f6 0xb7202ac35d1026)) (q (w 0xcbc0c740658222 0x102042c0bf1a8a 0x160c00c8a010e0a 0x220c034817b1082) (w 0x120c10340419126 0x1a6446d82a904b6 0x225c42083651216 0x27e44980690082))) (q (q (w 0x1bc043879b10c1 0x21404f40e380d2 0x210204fc7af01c6 0xaf408f88930592) (w 0x211a04fc069013e 0x127476780d7013a 0x3fa04ec8430ec2 0x10941f380b308ae)) (q (w 0x7fc11040b38b36 0x37c0dd803481c7 0x1dcc05986f101c6 0xd741b2845b1136) (w 0x5c1ec809d0796 0x42408d87150d32 0x274433788db0202 0xd603482110556)))) (q (q (q (w 0x25844a9851f07d5 0x20dc57d876510b6 0x21c3cd801710c6 0x143c01a806f0046) (w 0xc5a01ac0690422 0x1d540bd84090b06 0x1e8447f8b4d064a 0xaac46d86990dfa)) (q (w 0x2763d880690422 0x5ec2c1854f0f51 0x36dc3d08077064a 0x8c3cd80170f4a) (w 0xd43d8809d00de 0x5404f8069010a 0x1b0400b40358a1e 0x13602688010162))) (q (q (w 0x2fcc36b803d0ec1 0x160c41d804d106e 0x20ea01ec06902f6 0x32c41d409d809a) (w 0x20dc053812100a2 0x1954334803d013a 0x1f0c41e82c50582 0x1a45ea83191086)) (q (w 0x5c08d822a807b 0x2943b783850c9e 0x179c43e804d10c6 0x13605f80690422) (w 0x120c1d1845303d9 0x31420e40518b36 0x10c38083ed0066 0xa3426a803f02c2))))))))) (q (q (q (q (q (q (q (q (w 0x2944b3876f0202 0x5c1ec805110c6 0x157c44d8d2b048e 0x221c054861f009a) (w 0xb2416182bf0fc2 0x7fc0e28319007a 0x1a45ea809f0422 0x21c3cd87f48067)) (q (w 0x5408f803300de 0xd415e80690a1e 0xcc08f8b708067 0xce0348035057a) (w 0x3640b783bb041d 0x249c4fd8ca10efa 0xd6409848304b6 0x5ec2c18af71021))) (q (q (w 0x207429f8242807b 0xf640c880d007a 0xd44d6805511fd 0xc6400c8705007a) (w 0x357200cc8191026 0x1a401ac06f0f36 0x1a400c8808807b 0x206401e8173017a)) (q (w 0xcc40b879d010a 0x315403480150a1e 0x2f5404981be802b 0x109449e816b124e) (w 0x120c0f6825b0b36 0x22b403480f101f6 0x13a449e40338a1e 0x194133403d8b22)))) (q (q (q (w 0x3824164801d004a 0x329c6f0885d0f96 0x9604380811b22 0x225a01fc14b148d) (w 0xb2410383150082 0x224c430884102ba 0xf401980fb00d2 0x3a62020c50f002a)) (q (w 0xaac0cf87f50b96 0xcc03480410422 0x1c5408d850f007a 0x2bfc32686710c96) (w 0x1a64012801502d6 0x1934459894f0ce2 0x5ac0348aff0c96 0x143c00a803d0066))) (q (q (w 0x6640cb8476804b 0x2943b7849d006e 0x2f5415e88430e02 0x29ea01bc0690fea) (w 0x75400384f102a2 0x146c017814d07b2 0xbe025850f007a 0x271c0a783dd007d)) (q (w 0xb243e2802f108e 0x96c025806d006e 0x84415582ad0fea 0x253c38a86710082) (w 0x8c0cd864b0c9a 0xcc01e8025002e 0x143c03480fb01e2 0x3822012c01502d6))))) (q (q (q (q (w 0xb2400e865301a2 0x241433685ac803b 0x15e412d84570b06 0x166c212848308f2) (w 0xce74787a8805f 0xf640198199002d 0x19cc1b186bb0eaa 0x1e9410882ab11fe)) (q (w 0x1a43d082c9005e 0x7406987788067 0x19ca00ec2c90ca6 0x1ea4640801d049e) (w 0x36dc03b836106be 0xcc011807f002e 0x1ec4164802f0f4a 0x3ec078803d0dbe))) (q (q (w 0x1eac3d782110f42 0x143c03480250f2e 0x143c01e401d802a 0x6418a8214804b) (w 0xb2440b80bd0a1e 0x202401a80691032 0x743ce802501f6 0x1f0a00ac01500d2)) (q (w 0x32ca00cc1e50116 0x1c400a401d896e 0x9645389c8802b 0xbe21580df0dc9) (w 0x32c28d80731a65 0x210c41b8ca71076 0x2ad411c403380d2 0x35c0d383fb1342)))) (q (q (q (w 0xc410a851b0192 0xcc03481bd0046 0x295a019c01500e2 0x34dc3b0835d0302) (w 0x64405c83d90332 0x2ba01ac8471076 0x13c46a81b5019e 0x94c47f8c0103c6)) (q (w 0x36e40ed86bd06ba 0x87c56d846f1606 0x6f402b806d027e 0x43201bc0690592) (w 0x37c078802f0c1e 0x2b6c3f7885a805f 0xd410a817f006e 0xbc02b802302ee))) (q (q (w 0x540198069037a 0x31c06e403380e2 0x540198030806b 0x7f42ae8b1a8063) (w 0x123a019c381156a 0x329c41d80f903ae 0x1b9201bc843106e 0x31c0a2858d0356)) (q (w 0x60c1c0824a807b 0x8540ae82331bba 0x540a3822f00d2 0x51c117828300a6) (w 0x1a40178037007a 0x1c400a826f0062 0xfe25f8098806f 0x20dc423883b1072)))))) (q (q (q (q (q (w 0x2202020c8411086 0x123c07c404381b6 0x151c56d80870086 0x57403d8137045e) (w 0x10e034802f02ee 0x4b4467835d0315 0x21643f78061097e 0x10c430885b10ce)) (q (w 0x10e020817700d2 0x3cda025c6db0361 0x302415b404d86da 0x44c0b780f3009a) (w 0x1a8c3288ec70336 0x1e4402980110096 0x3644431889b10e2 0x10402188870fc2))) (q (q (w 0x1c400a8069005e 0x357a008c0370062 0x28436d83dd04c6 0x8c36f813f08de) (w 0xc63d082c9037a 0xe0407d824b0229 0x51c65c86df045e 0xde017826f007a)) (q (w 0x1e9c01b803f0f69 0x1a400a802f0062 0x1ec43d280710f5e 0x443d480111902) (w 0x3b1c4b484ce8023 0x460a98010802b 0x42018c1a31075 0x7f2008cc551ac6)))) (q (q (q (w 0x15dc08740378706 0xfe0f68202807b 0x5c0db851b001a 0x2682006c0110216) (w 0x3463b81b90382 0x36008810b00d2 0x1edc09180270159 0x45c68580ac8083)) (q (w 0x10e034812b0a62 0x55c0198da5039d 0x10c00b8383006e 0x3402081df0a3e) (w 0x1a4085802f00e2 0x4ec0dc400d8022 0x32c2608aa88067 0x20ec34587611ec2))) (q (q (w 0x93c6f040378932 0xf241a886a118fa 0x89c1d8825b0087 0x1a41648c3d0306) (w 0x89c63981148097 0x31f45738de0809b 0x157412c89ad06ba 0xb240ea82210762)) (q (w 0x1462ba8074809f 0x13444a81ef009e 0x30c02680950592 0x45c091806f0182) (w 0xf6401b82c90096 0x73401f80a9032a 0x7a4038800d00d2 0xb24021404b8022))))) (q (q (q (q (w 0x2d3c1b18b9e8087 0x10c43e876f1032 0x5ec18a81150762 0x6a401b825b0ade) (w 0x12c00281690406 0x3424c801100d2 0x10e008810b00e2 0x2b401f8c1d03bd)) (q (w 0x12e03480110082 0x45c77f855d0d55 0x49c28f817b07b2 0x31c0d481df0ade) (w 0x10402580050406 0x1264008806903d2 0x42c021847b001a 0x15d408e40418022))) (q (q (w 0x1a40178059045e 0x10c01a81468087 0x1c402080750216 0x36008800d0932) (w 0x22408b809b0f6d 0x1060158842806b 0x7ba006cd630019 0x30f4076822700a2)) (q (w 0x9c047818d007e 0x440d781230f6e 0x57a021c00d004f 0x48c0218129008e) (w 0x340d780110216 0x440f4803e801b 0x56c244823a807f 0x237a021c011026a)))) (q (q (q (w 0x6547b08af30f0a 0x2f4c25f86cf0096 0x20ec40480cb108e 0x11e004800d0022) (w 0x219c40688cd01d1 0x243c41586990d3a 0x12e16484cb15e6 0x26004819501c9)) (q (w 0x220440880910ed1 0x132c487804b0d3a 0x2a400680470592 0x11e03480110012) (w 0xfc0238043002d 0x2f4c21388de807f 0x49c00b868315e6 0xac08b81010276))) (q (q (w 0x20ec40480cb108e 0x592015c0051086 0x12743f289cb02ea 0x48c026802103be) (w 0x4ec0198023022e 0x86002801100d2 0x236c433803b0e81 0x45c03782a9129a)) (q (w 0x12c0b481271752 0x12201dc02b0592 0x45c0b481010996 0xaa4530806f0e8a) (w 0x242c34c869d11b6 0x216c44089871022 0x5c0d4841f0076 0xac03482c90042))))))) (q (q (q (q (q (q (w 0x14101825b001a 0x8201dc011007e 0xac034803317aa 0x86008800d007e) (w 0x226c1fc843b0edd 0x2ea4159894c8057 0x107c015816917aa 0x8400b81a91cc2)) (q (w 0xec431887d1a56 0x14034820304b6 0x358c008800d007e 0x7a010c0110216) (w 0x4cc0be818f028a 0x38445c822f0392 0x34018801103ee 0x8bc026401f8042))) (q (q (w 0x440348023005e 0x89c037823e8047 0x8c070822f009a 0x1c02011c01100d2) (w 0x8c16480a9005e 0x7e00f802100d2 0xa40cb8c4d1b71 0x219c25f88588047)) (q (w 0x1af436d843f0a0e 0xec412d81588053 0x1a8c4bb8e090552 0x1af401484468057) (w 0x8c0d4841f0056 0x6e409180a3000a 0x2f5409c811700de 0x10405181b91752)))) (q (q (q (w 0xa60028139022e 0x8c73084650351 0x218c5d4806f000a 0x48c0dc802910fa) (w 0x7c09c80a3022e 0x84006801100d2 0x9a002c0110216 0x3600880050216)) (q (w 0x340d78193038d 0x1600280110216 0x366f08aab0ec9 0x622002c1530009) (w 0x460d787b7012e 0x37c0b884c90239 0x142c178821b03e2 0x10bc4e4401f800a))) (q (q (w 0x2dc2858b2d17aa 0x86002806916d6 0x7c03380f103e1 0x43a00fc00505e2) (w 0x15ac2b681030992 0x332011c50b0c22 0x159c03686f70822 0x8c05f814503e6)) (q (w 0xc00283d90072 0x2044168875c8007 0x39ec0438a991e0e 0xd741c48167096e) (w 0x1a405b850b1d7a 0x61c5b580171252 0x2ac002843105de 0xa011c005008a))))) (q (q (q (q (w 0x8400f802309ce 0x2ac00b8929006e 0x145b5804505e2 0x51c0a181ac8007) (w 0x1c411280ef0156 0x43a00fc00500d2 0x2d40c3856d09ce 0x59c0f983890c22)) (q (w 0x86178850b0df6 0x7c010851d0005 0x92401e4003800a 0x5c40a08c3d0432) (w 0x1419d85270e46 0x110c10c8140803f 0x6c00e40218926 0x3dc0aa8101001a))) (q (q (w 0xb24002872300b6 0x251400c895d00d2 0x242c34c86a111b6 0x7c006c06b1a6e) (w 0x2dac0018af300d2 0x58a00cc0050016 0x140108d7f0676 0x14005800d0032)) (q (w 0x1a45b5800315e6 0x1e46ae819c801b 0xf7425186cb0ca2 0x352413281e10416) (w 0x1403485990926 0x3ae40094019802e 0x20ac3d88d911032 0x2bcc69b83f30fde)))) (q (q (q (w 0x17dc433401396d6 0x1b0c32887111d8e 0x14f41ee84a30d96 0x1c111881b05da) (w 0x352400c81a103f6 0x1a0c00985990926 0x1a400680171252 0x2dac0018af3000a)) (q (w 0x4e002807c801b 0x14009806b0041 0x1d8416888408027 0x663d0883b106e) (w 0x322a00dc0870049 0x1e746db87b501aa 0x2ac200ec7550f52 0x6c3a088670fda))) (q (q (w 0x1c400c801d1ad2 0x4c00b89290d06 0x2dac00685910b12 0xc579800500d2) (w 0x34dc1ae8228801b 0xb9c41540138062 0x5ac0e840198f52 0x21c60088c904b6)) (q (w 0xb24002800f0032 0x21c318401980d2 0xd74198820500be 0x3c03482c90032) (w 0xd2c4494019800a 0x364443e876f10e2 0x4c00c800b0f62 0x14007806916d6)))))) (q (q (q (q (q (w 0xc006815300e2 0x1c8c0b88f508007 0x3600280030676 0x42c046802d022d) (w 0x124c1ee82ed03c2 0x1a401b8aa90b32 0x3400b84c11ec2 0x140a980cb0ec2)) (q (w 0x360e3883b0006 0x3e02089f90f6d 0x802009c10b0401 0x4bc08582271b16) (w 0x4bc00181dd000a 0x36002800d0033 0x5c409d81ed0001 0x42c19d80f50e46))) (q (q (w 0x6e00280030003 0x42c08187ff044d 0x1d417885710ae6 0x241a001c0050006) (w 0x7648586a1128a 0x226a000c0050001 0x20643b787d7047a 0x1a41f98005003a)) (q (w 0x1a403883f31c6e 0x5c0018af3001a 0x1400c81530036 0x18c3da40039ac6) (w 0x362c4879d0f52 0x159c0f9858d0c5d 0xc00282a502ce 0xc00282f10a3e)))) (q (q (q (w 0x1b7c6fd87cc8033 0x274200dc101080a 0x31f46b3887d0592 0x378200ec7a91076) (w 0x7e4b089c9010e 0x224c5e088c7141d 0x863d88d910fae 0x20dc05d847d01f1)) (q (w 0x412011c069194e 0x259c104827b06be 0x2f04106890d1c2e 0x3ae444380210236) (w 0x210c6c887e110c6 0x8603480050f62 0x874077812d089d 0xc09785ef0706))) (q (q (w 0x6a012c019000a 0xc034805d01ee 0x1274002833b02e2 0xc002800b024a) (w 0x37cc70b401b80e2 0xb2400f895306ca 0x1a408d801d0046 0x3f43d4401d802e)) (q (w 0x6c00b8021003a 0x5a00dc02500e2 0x35741648d5b086a 0x207440c880d102e) (w 0x6c404881100b6 0x94038800500d2 0x54420401b9ac6 0x17d200ac837108e))))) (q (q (q (q (w 0x3ac340801f0262 0xf7c44b8365097e 0x192c466808703ce 0x128a00ec11b1d8e) (w 0xf8415089670106 0x6cc22c801d0422 0x1b1438a821708fa 0x1a40438ec70c96)) (q (w 0x7a00ec0170236 0x5400e8953114e 0x5c08d85a500d2 0x1c4012801b1732) (w 0x31f44b3885a802b 0x1a408d8015130e 0x9400d8b99002e 0xc94006401580e2))) (q (q (w 0x5c2c880150f42 0x36012801b1732 0xaf416381070e71 0x1b6c759401580d2) (w 0x1a42c48015056e 0x203440987bb0b22 0x1e744048811103a 0x945cc8017001a)) (q (w 0x1a006cd630036 0x8a456d837b044a 0x3410e80ef00ae 0xc0028071004a) (w 0x210c29f8ed2800f 0x1e62a8006801b 0x56164802b17e9 0x5a40e580350e01)))) (q (q (q (w 0x28440e1401b8152 0x1a008c1af0022 0x117c6a540018002 0x1b843e6814900de) (w 0x76403480350f6e 0x5c001819502d2 0x42c00ec0350faa 0x400d800f0592)) (q (w 0x1a40ec8169032a 0x7e03880070006 0x211c41b82110019 0x132006c8091082) (w 0x42c00282af01ce 0x2603480030012 0x37c264860f0afd 0x7740f581710856))) (q (q (w 0x8c403780148043 0x1a40108009024e 0x2f540038003000a 0x5c109800d1752) (w 0x7c03480190002 0x400b81f900e2 0x1a400f8bd51752 0x6a000cd6300e2)) (q (w 0x2600180050016 0x70c00181690039 0x5a4004800f0592 0x44047807100d2) (w 0xc00081af131e 0x54c0008189000e 0x409480128003 0x18005000e)))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h61 h95 h96 h97 h109 h110 h117 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R u34 Z1800 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z317,(R Z4139 u112 112),Z317,Z317⟩,(R u18 Z1083 18),Z2068,Z3575⟩,⟨Z512,Z1264,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3830⟩,⟨(R u109 Z660 109),Z1429,(R (R u117 Z2752 117) u125 125),(R (R Z3946 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,Z952,Z1856,Z3324⟩,⟨Z343,Z1135,(R (R Z2193 u47 47) u59 59),Z3618⟩,⟨Z539,(R u18 Z1302 18),Z2594,Z3868⟩,⟨Z768,Z1481,(R u127 Z2850 127),(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z187,(R Z4073 u96 96),Z187,Z187⟩,(R u18 Z984 18),(R (R Z1983 u47 47) u55 55),Z3445⟩,⟨Z384,Z1186,Z2230,Z3706⟩,⟨Z559,(R (R Z1363 u31 31) u59 59),Z2653,Z3906⟩,⟨Z786,(R (R Z1547 u78 78) u96 96),(R u61 Z2917 61),Z3986⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1048 u53 53),Z2020,Z3500⟩,⟨(R u65 Z434 65),Z1224,(R u110 (R u109 Z2304 109) 110),Z3771⟩,⟨Z613,Z1399,Z2696,(R Z3925 u96 96)⟩,⟨Z830,Z1763,(R u126 Z2992 126),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4035 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),(R u126 (R u110 Z3220 110) 126)⟩,⟨⟨Z328,Z4146,Z328,Z328⟩,(R u18 Z1094 18),(R u109 Z2103 109),Z3581⟩,⟨Z518,Z1271,Z2488,Z3847⟩,⟨Z677,(R Z1441 u96 96),(R u126 (R u117 Z2781 117) 126),(R (R Z3952 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,Z962,(R u117 Z1894 117),Z3333⟩,⟨Z347,(R (R Z1153 u31 31) u55 55),Z2211,Z3637⟩,⟨Z544,(R u82 Z1316 82),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨(R Z774 u95 95),(R (R Z1496 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4079,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z999 82),Z2002,Z3462⟩,⟨Z401,Z1191,Z2236,Z3722⟩,⟨Z588,Z1369,Z2671,Z3911⟩,⟨Z790,(R (R Z1630 u31 31) u64 64),(R u61 Z2929 61),Z3991⟩⟩,⟨⟨⟨Z262,(R Z4115 u112 112),Z262,Z262⟩,Z1057,Z2028,Z3521⟩,⟨(R u65 Z443 65),(R Z1232 u96 96),(R u110 (R u109 Z2311 109) 110),Z3787⟩,⟨Z617,Z1404,(R u117 Z2730 117),(R Z3931 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,(R Z3015 u106 106),Z4013⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4041 u112 112),Z88,Z88⟩,Z935,(R u98 Z1836 98),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z332,Z4150,Z332,Z332⟩,(R u82 Z1109 82),(R u34 Z2125 34),Z3591⟩,⟨Z524,Z1280,(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R Z695 u46 46),(R u61 Z1456 61),(R u127 (R u117 Z2834 117) 127),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,Z966,(R u34 Z1917 34),Z3341⟩,⟨Z351,Z1167,(R Z2219 u123 123),Z3670⟩,⟨Z548,(R u82 Z1325 82),Z2636,Z3897⟩,⟨Z778,Z1500,Z2895,Z3977⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4091,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1009 82),Z2008,Z3467⟩,⟨Z406,Z1199,Z2242,Z3759⟩,⟨Z597,(R Z1388 u95 95),Z2680,Z3916⟩,⟨Z794,(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨Z302,Z4120,Z302,Z302⟩,(R u117 Z1064 117),Z2044,Z3540⟩,⟨(R u65 Z450 65),Z1236,(R u109 Z2320 109),Z3794⟩,⟨Z621,Z1411,(R u117 Z2738 117),Z3937⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,(R (R Z3092 u59 59) u64 64),(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,Z948,(R u98 Z1840 98),Z3318⟩,⟨⟨Z336,Z4162,Z336,Z336⟩,(R u82 Z1119 82),Z2170,Z3614⟩,⟨Z530,Z1288,(R u98 (R u82 Z2577 82) 98),Z3863⟩,⟨(R (R Z747 u31 31) u47 47),(R u61 Z1467 61),(R u127 (R u117 Z2843 117) 127),Z3962⟩⟩,⟨⟨⟨Z174,(R Z4068 u96 96),Z174,Z174⟩,(R u18 Z972 18),Z1959,Z3397⟩,⟨Z369,(R Z1180 u95 95),Z2224,Z3684⟩,⟨Z555,(R u82 Z1332 82),(R Z2645 u123 123),Z3901⟩,⟨Z782,Z1512,(R Z2907 u128 128),Z3982⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4103,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1021,Z2013,Z3493⟩,⟨(R u1 Z417 1),Z1212,Z2269,Z3763⟩,⟨Z603,(R (R Z1392 u95 95) u123 123),Z2691,Z3921⟩,⟨Z808,(R u98 Z1737 98),Z2965,Z4003⟩⟩,⟨⟨⟨Z310,(R Z4134 u112 112),Z310,Z310⟩,Z1076,(R (R Z2059 u102 102) u112 112),Z3559⟩,⟨Z471,Z1251,(R u127 (R u109 Z2424 109) 127),Z3817⟩,⟨Z656,Z1418,(R (R u117 Z2747 117) u125 125),(R Z3942 u78 78)⟩,⟨(R u82 Z902 82),(R Z1794 u97 97),Z3112,(R Z4025 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),(R u34 Z1810 34),(R Z3123 u128 128)⟩,⟨⟨Z318,Z4141,Z318,Z318⟩,(R u18 Z1087 18),Z2080,Z3577⟩,⟨Z513,Z1265,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3831⟩,⟨(R u109 Z663 109),Z1430,Z2753,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4053,(R u65 Z116 65),(R u65 Z116 65)⟩,Z953,(R (R Z1877 u45 45) u53 53),Z3325⟩,⟨Z344,Z1141,(R (R Z2195 u47 47) u59 59),Z3619⟩,⟨Z541,(R u18 Z1303 18),Z2604,Z3869⟩,⟨(R Z771 u95 95),Z1490,(R u127 Z2852 127),Z3967⟩⟩,⟨⟨⟨Z194,(R Z4075 u96 96),Z194,Z194⟩,(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),Z3446⟩,⟨Z387,Z1187,Z2231,Z3716⟩,⟨Z560,(R (R Z1364 u31 31) u59 59),Z2654,Z3907⟩,⟨Z787,Z1617,(R u61 Z2918 61),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1051,Z2021,Z3505⟩,⟨(R u65 Z437 65),Z1227,(R u110 (R u109 Z2306 109) 110),Z3773⟩,⟨Z614,Z1400,Z2697,Z3926⟩,⟨(R u18 (R u1 Z833 1) 18),Z1764,Z2995,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u98 Z1827 98),(R u126 Z3221 126)⟩,⟨⟨Z329,Z4147,Z329,Z329⟩,(R u82 Z1103 82),Z2106,Z3582⟩,⟨Z519,Z1273,(R Z2513 u53 53),Z3848⟩,⟨Z679,(R Z1446 u96 96),(R u117 Z2783 117),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,Z963,(R u117 (R u109 Z1898 109) 117),Z3335⟩,⟨Z348,(R (R Z1154 u31 31) u55 55),Z2214,Z3639⟩,⟨Z545,(R u82 Z1319 82),(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R Z775 u95 95),(R (R Z1497 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),Z3973⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4081,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1000 82),Z2005,Z3463⟩,⟨Z402,Z1192,Z2239,Z3724⟩,⟨Z590,Z1370,Z2673,Z3912⟩,⟨Z791,(R (R Z1631 u31 31) u64 64),(R u61 Z2930 61),Z3993⟩⟩,⟨⟨⟨Z267,Z4116,Z267,Z267⟩,(R u117 Z1058 117),Z2029,Z3524⟩,⟨(R u65 Z446 65),(R Z1233 u96 96),(R u109 Z2313 109),Z3789⟩,⟨Z618,Z1406,(R u117 Z2732 117),Z3933⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,Z3071,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4042,(R u1 Z89 1),(R u1 Z89 1)⟩,Z936,(R u98 Z1837 98),(R u127 Z3260 127)⟩,⟨⟨Z333,Z4154,Z333,Z333⟩,(R u82 Z1113 82),(R u34 Z2131 34),Z3594⟩,⟨Z525,Z1282,(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨Z724,(R u61 Z1457 61),(R u127 Z2837 127),(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,Z967,(R u34 Z1918 34),Z3352⟩,⟨Z352,(R Z1176 u95 95),(R Z2221 u123 123),Z3672⟩,⟨Z550,(R u82 Z1328 82),(R Z2641 u123 123),Z3898⟩,⟨Z779,Z1501,Z2898,Z3978⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4095,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1010 82),Z2009,Z3488⟩,⟨(R u1 Z411 1),Z1200,Z2257,Z3760⟩,⟨Z598,(R (R Z1389 u95 95) u123 123),Z2681,(R Z3918 u78 78)⟩,⟨Z795,(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z305,Z4121,Z305,Z305⟩,(R u117 Z1065 117),Z2047,Z3542⟩,⟨(R u65 Z452 65),Z1239,(R (R u109 Z2328 109) u125 125),Z3799⟩,⟨Z630,Z1412,(R u117 Z2739 117),Z3938⟩,⟨(R u18 Z894 18),Z1790,(R (R Z3093 u59 59) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,Z949,(R u98 Z1841 98),Z3319⟩,⟨⟨Z340,Z4163,Z340,Z340⟩,(R u82 Z1120 82),Z2174,Z3615⟩,⟨Z531,(R u18 Z1290 18),(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1468 u31 31),(R u127 (R u117 Z2846 117) 127),Z3963⟩⟩,⟨⟨⟨Z176,(R (R Z4070 u96 96) u112 112),Z176,Z176⟩,(R u18 Z981 18),Z1971,Z3399⟩,⟨Z374,(R Z1181 u95 95),Z2226,Z3686⟩,⟨Z556,Z1337,(R Z2646 u123 123),Z3902⟩,⟨Z783,Z1514,(R Z2909 u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4105 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1023,Z2014,Z3495⟩,⟨(R u1 Z421 1),Z1214,(R (R Z2271 u106 106) u112 112),Z3764⟩,⟨Z604,(R (R Z1393 u95 95) u123 123),Z2692,Z3922⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106),Z2968,Z4004⟩⟩,⟨⟨⟨Z314,(R Z4135 u112 112),Z314,Z314⟩,(R u18 Z1077 18),(R (R Z2061 u102 102) u112 112),Z3560⟩,⟨Z472,Z1259,(R u127 Z2425 127),Z3823⟩,⟨(R u109 Z657 109),Z1423,(R (R u117 Z2748 117) u125 125),(R Z3943 u78 78)⟩,⟨(R u82 Z903 82),(R Z1795 u97 97),(R (R Z3118 u123 123) u128 128),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R u34 Z1813 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z319,Z4142,Z319,Z319⟩,(R u18 Z1088 18),(R Z2089 u45 45),Z3578⟩,⟨Z516,Z1267,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3832⟩,⟨(R u109 Z664 109),Z1436,Z2769,(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,Z960,(R u117 (R u109 Z1892 109) 117),Z3327⟩,⟨Z345,(R Z1150 u31 31),(R (R Z2196 u47 47) u59 59),Z3620⟩,⟨Z542,(R u18 Z1305 18),(R (R Z2615 u55 55) u59 59),Z3870⟩,⟨Z772,(R Z1494 u95 95),Z2859,Z3969⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4076 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z997 82),Z1997,Z3452⟩,⟨Z388,Z1189,Z2233,Z3719⟩,⟨Z562,(R (R Z1366 u31 31) u59 59),Z2665,(R Z3909 u112 112)⟩,⟨Z788,(R (R Z1628 u31 31) u64 64),(R u61 Z2919 61),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z249,Z4111,Z249,Z249⟩,Z1052,Z2025,Z3506⟩,⟨(R u65 Z440 65),(R Z1229 u96 96),(R u110 (R u109 Z2307 109) 110),Z3774⟩,⟨Z615,Z1401,Z2699,Z3928⟩,⟨(R u18 (R u1 Z836 1) 18),Z1765,(R u126 Z2998 126),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R u98 Z1828 98),(R u126 (R u110 Z3222 110) 126)⟩,⟨⟨Z330,Z4148,Z330,Z330⟩,(R u82 Z1107 82),(R u109 Z2109 109),Z3585⟩,⟨Z521,Z1274,(R u117 Z2525 117),Z3849⟩,⟨Z692,Z1447,(R u126 (R u117 Z2788 117) 126),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,Z964,(R u34 Z1906 34),Z3337⟩,⟨Z349,(R (R Z1155 u31 31) u55 55),(R Z2217 u123 123),Z3641⟩,⟨Z546,(R u82 Z1322 82),Z2624,Z3895⟩,⟨(R Z776 u95 95),(R Z1498 u125 125),(R (R Z2883 u55 55) u64 64),Z3974⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4085 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1007 82),Z2006,Z3464⟩,⟨Z404,Z1196,Z2240,Z3756⟩,⟨Z592,Z1375,Z2678,Z3914⟩,⟨Z792,(R u34 (R u1 Z1663 1) 34),(R u61 Z2931 61),Z3994⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z4117,(R (R (R Z298 u66 66) u78 78) u102 102),(R (R (R Z298 u66 66) u78 78) u102 102)⟩,(R u117 Z1059 117),Z2031,Z3536⟩,⟨(R u65 Z447 65),(R Z1234 u96 96),(R u109 Z2315 109),Z3791⟩,⟨Z619,Z1407,(R u117 Z2733 117),Z3934⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,Z3086,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,Z938,(R u98 Z1838 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z334,Z4155,Z334,Z334⟩,(R u82 Z1114 82),(R u34 Z2132 34),Z3596⟩,⟨Z528,Z1285,(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨Z735,(R u61 Z1465 61),(R u127 Z2840 127),(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4065 u96 96),(R Z165 u2 2),(R Z165 u2 2)⟩,Z969,(R Z1929 u46 46),Z3355⟩,⟨Z353,(R Z1177 u95 95),(R Z2222 u123 123),Z3680⟩,⟨Z551,(R u82 Z1329 82),(R Z2642 u123 123),Z3899⟩,⟨Z780,Z1502,Z2904,Z3979⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4097,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1011 82),Z2010,Z3489⟩,⟨(R u1 Z414 1),Z1202,Z2258,Z3761⟩,⟨Z599,(R (R Z1390 u95 95) u123 123),Z2682,Z3919⟩,⟨Z796,(R u34 Z1723 34),(R (R Z2961 u123 123) u125 125),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z308,Z4122,Z308,Z308⟩,(R u117 Z1069 117),Z2056,Z3543⟩,⟨Z455,Z1247,(R u127 (R u109 Z2420 109) 127),Z3800⟩,⟨Z632,Z1413,(R u117 Z2742 117),(R Z3940 u78 78)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1791,(R (R Z3094 u59 59) u64 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,Z950,Z1850,Z3321⟩,⟨⟨Z341,Z4165,Z341,Z341⟩,(R u82 Z1121 82),Z2179,Z3616⟩,⟨Z532,(R u18 Z1297 18),(R u98 (R u82 Z2586 82) 98),Z3865⟩,⟨(R (R Z749 u31 31) u47 47),Z1478,(R u127 (R u117 Z2847 117) 127),Z3964⟩⟩,⟨⟨⟨Z184,(R Z4071 u96 96),Z184,Z184⟩,(R u18 Z982 18),(R (R Z1979 u47 47) u55 55),Z3422⟩,⟨Z377,Z1182,Z2228,Z3688⟩,⟨Z557,Z1341,Z2647,(R Z3903 u96 96)⟩,⟨Z784,(R u126 Z1533 126),(R Z2910 u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4106,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1025,Z2016,Z3496⟩,⟨(R u1 Z423 1),Z1215,(R (R Z2275 u106 106) u112 112),Z3765⟩,⟨Z610,Z1394,Z2693,Z3923⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),Z1746,Z2969,Z4005⟩⟩,⟨⟨⟨Z315,(R Z4137 u112 112),Z315,Z315⟩,(R u18 Z1081 18),Z2064,Z3561⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),Z1260,(R u127 Z2427 127),Z3826⟩,⟨Z658,Z1424,(R (R u117 Z2750 117) u125 125),(R Z3944 u78 78)⟩,⟨(R u82 Z906 82),(R Z1796 u97 97),(R (R Z3119 u123 123) u128 128),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u34 Z1814 34),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨⟨Z320,Z4145,Z320,Z320⟩,(R u18 Z1089 18),(R u109 Z2102 109),Z3579⟩,⟨Z517,Z1268,(R (R Z2460 u47 47) u64 64),Z3842⟩,⟨(R Z665 u78 78),Z1440,(R (R Z2778 u53 53) u62 62),(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4056 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z961,(R u109 Z1893 109),Z3328⟩,⟨Z346,(R (R Z1151 u31 31) u55 55),Z2198,Z3632⟩,⟨Z543,(R u18 Z1306 18),(R (R Z2616 u55 55) u59 59),Z3872⟩,⟨(R Z773 u95 95),(R (R Z1495 u95 95) u125 125),Z2878,Z3970⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4077 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z998 82),Z1999,Z3460⟩,⟨Z400,Z1190,Z2235,Z3721⟩,⟨Z565,(R (R Z1367 u31 31) u59 59),Z2670,Z3910⟩,⟨Z789,(R (R Z1629 u31 31) u64 64),Z2922,Z3989⟩⟩,⟨⟨⟨Z261,Z4112,Z261,Z261⟩,(R u117 Z1053 117),Z2026,Z3517⟩,⟨(R u65 Z441 65),(R Z1230 u96 96),(R u110 (R u109 Z2309 109) 110),Z3784⟩,⟨Z616,Z1402,(R u117 Z2727 117),Z3929⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,(R u126 Z3004 126),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4039,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z924,(R u98 Z1829 98),(R u126 (R u110 Z3223 110) 126)⟩,⟨⟨Z331,Z4149,Z331,Z331⟩,(R u82 Z1108 82),(R (R Z2114 u97 97) u106 106),Z3589⟩,⟨Z522,Z1277,(R Z2538 u97 97),Z3854⟩,⟨(R Z694 u46 46),(R u61 Z1454 61),(R u126 Z2794 126),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,Z965,(R u34 Z1911 34),Z3339⟩,⟨Z350,Z1161,Z2218,Z3665⟩,⟨Z547,(R u82 Z1323 82),Z2633,(R Z3896 u78 78)⟩,⟨Z777,(R (R Z1499 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),Z3975⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4087,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1008 82),Z2007,Z3465⟩,⟨Z405,Z1197,Z2241,Z3758⟩,⟨Z596,Z1381,Z2679,Z3915⟩,⟨Z793,(R u34 (R u1 Z1666 1) 34),Z2958,Z3995⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,Z1063,Z2043,Z3539⟩,⟨(R u65 Z449 65),Z1235,(R u109 Z2317 109),Z3792⟩,⟨Z620,Z1410,(R u117 Z2736 117),Z3936⟩,⟨(R u82 (R u65 Z864 65) 82),Z1782,Z3091,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4044,(R u1 Z99 1),(R u1 Z99 1)⟩,Z940,(R u98 Z1839 98),Z3317⟩,⟨⟨Z335,Z4156,Z335,Z335⟩,(R u82 Z1115 82),(R u34 Z2137 34),Z3613⟩,⟨Z529,Z1286,(R u34 (R u18 Z2561 18) 34),Z3862⟩,⟨(R Z746 u47 47),(R u61 Z1466 61),(R u127 Z2841 127),Z3961⟩⟩,⟨⟨⟨Z172,(R Z4067 u96 96),Z172,Z172⟩,Z970,Z1958,Z3395⟩,⟨Z357,(R Z1179 u95 95),Z2223,Z3683⟩,⟨Z554,(R u82 Z1331 82),Z2643,Z3900⟩,⟨Z781,Z1503,(R Z2906 u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4099,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1012 82),Z2011,Z3491⟩,⟨(R u1 Z415 1),Z1211,Z2259,Z3762⟩,⟨Z600,(R Z1391 u123 123),Z2690,Z3920⟩,⟨Z797,(R u34 (R Z1729 u2 2) 34),(R (R Z2964 u123 123) u125 125),Z4002⟩⟩,⟨⟨⟨Z309,(R Z4133 u112 112),Z309,Z309⟩,Z1070,(R (R Z2058 u102 102) u112 112),Z3553⟩,⟨Z460,Z1248,(R u127 (R u109 Z2422 109) 127),Z3813⟩,⟨(R Z643 u45 45),Z1415,(R u117 Z2745 117),(R Z3941 u78 78)⟩,⟨(R u82 Z901 82),Z1792,(R (R Z3096 u59 59) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4050 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z951,Z1852,Z3323⟩,⟨Z342,Z1129,(R (R Z2191 u47 47) u59 59),Z3617⟩,⟨Z534,(R u18 Z1299 18),(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R (R Z750 u31 31) u47 47),Z1479,(R u127 Z2849 127),Z3965⟩⟩,⟨⟨⟨Z185,(R Z4072 u96 96),Z185,Z185⟩,(R u18 Z983 18),(R (R Z1982 u47 47) u55 55),Z3439⟩,⟨Z378,Z1184,Z2229,Z3704⟩,⟨Z558,Z1349,Z2652,Z3904⟩,⟨Z785,(R u126 Z1535 126),Z2912,Z3985⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4107,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1046 u53 53),Z2019,Z3498⟩,⟨(R u1 Z426 1),Z1218,(R u110 (R u109 Z2303 109) 110),Z3769⟩,⟨Z612,Z1395,Z2695,Z3924⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z1751,(R Z2990 u62 62),Z4006⟩⟩,⟨⟨⟨Z316,(R Z4138 u112 112),Z316,Z316⟩,(R u18 Z1082 18),Z2067,Z3572⟩,⟨(R (R (R Z511 u66 66) u78 78) u106 106),Z1262,(R u127 Z2428 127),Z3829⟩,⟨(R u109 Z659 109),Z1428,(R (R u117 Z2751 117) u125 125),(R Z3945 u78 78)⟩,⟨(R u82 Z907 82),(R Z1798 u97 97),(R (R Z3120 u123 123) u128 128),Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
