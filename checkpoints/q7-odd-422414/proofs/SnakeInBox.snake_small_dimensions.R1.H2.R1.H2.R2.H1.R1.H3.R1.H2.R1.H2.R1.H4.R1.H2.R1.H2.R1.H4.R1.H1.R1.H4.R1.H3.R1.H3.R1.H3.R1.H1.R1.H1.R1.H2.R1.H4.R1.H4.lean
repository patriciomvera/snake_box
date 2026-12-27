import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2360768 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 105563719991326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12953329809) (lf 11953940565911115726914) (lf 9150666052579048063144)) (node (node (lf 17043571204107) (lf 15033172026) (lf 17043571204107) (lf 17043571204107)) (lf 32438747504683) (lf 8707854109071898132620) (lf 1693419988130267224)) (node (lf 12147925139) (lf 132504104607917) (lf 48934106587159) (lf 3391803)) (node (lf 7969822190145161576584) (lf 66524816023577) (lf 68725987057749) (lf 3211631))) (node (node (node (lf 4764917767) (lf 1335354) (lf 4764917767) (lf 4764917767)) (lf 1859747) (lf 118210990497927) (lf 68726792233005)) (node (node (lf 10671480971) (lf 12885917760) (lf 10671480971) (lf 10671480971)) (lf 11611234445) (lf 12396716465226405969936) (lf 3187075)) (node (lf 30238650327047) (lf 819754100241744018) (lf 48934106603545) (lf 3293509)) (node (lf 12684845197) (lf 106115288604825) (lf 123709622460577) (lf 3539321))) (node (node (node (lf 92919001325703) (lf 16644333688) (lf 92919001325703) (lf 92919001325703)) (lf 88859811084653856798556166) (lf 15638012103) (lf 7584161841)) (node (node (lf 97316510998665) (lf 15033172058) (lf 97316510998665) (lf 97316510998665)) (lf 3154436111) (lf 132506252353681) (lf 3227925)) (node (lf 118209782145171) (lf 12685058197) (lf 119311441764505) (lf 3490135)) (node (lf 88521357582479) (lf 35738222026805) (lf 2007269) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 12214288438) (lf 13624254603) (lf 13624254603)) (lf 3288670217) (lf 5436448843) (lf 203417436569650)) (node (node (lf 5570453523) (lf 16643981413) (lf 5570453523) (lf 5570453523)) (lf 35737416605713) (lf 6241820755) (lf 3326245)) (node (lf 101715094462613) (lf 101167352135830) (lf 9150593986187843240088) (lf 3539297)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 1044962122311188646) (lf 105563317338136)))) (node (node (node (node (lf 1204363) (lf 123155906297886) (lf 1204363) (lf 1204363)) (lf 123705863905425) (lf 1745101) (lf 1941731)) (node (node (lf 25840603750407) (lf 16107044922) (lf 25840603750407) (lf 25840603750407)) (lf 11611234443) (lf 13960298694) (lf 136904835801273)) (node (lf 954862087250813074) (lf 132503030800529) (lf 1540278906820018198) (lf 3522875)) (node (lf 50029859659795) (lf 106115288719541) (lf 15101305045) (lf 3359091))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (lf 1482915) (lf 127008023044231) (lf 15906480301)) (node (node (lf 11745222791) (lf 15435874371) (lf 11745222791) (lf 11745222791)) (lf 15906250925) (lf 15101206729) (lf 3326211)) (node (lf 84023517546404981246148614) (lf 4094074931) (lf 66526426882121) (lf 3342663)) (node (lf 846764701211852940) (lf 7084382990303170461848) (lf 123709555343520) (lf 3391869))) (node (node (node (lf 756688309946753158) (lf 11677417518) (lf 756688309946753158) (lf 756688309946753158)) (lf 127005875314855) (lf 14027399305) (lf 132507057856689)) (node (node (lf 114910844690577) (lf 16107044954) (lf 114910844690577) (lf 114910844690577)) (lf 97318524477583) (lf 6107603027) (lf 3424537)) (node (lf 118209782145159) (lf 1499191) (lf 136903762043081) (lf 3440987)) (node (lf 87971601793174) (lf 68723570860077) (lf 7047274567) (lf 123154966773776))) (node (node (node (lf 11476885643) (lf 12214550582) (lf 11476885643) (lf 11476885643)) (lf 11879653543) (lf 7315529805) (lf 8389599349)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 62126769446929) (lf 7852433429) (lf 3440943)) (node (lf 101715094462601) (lf 35737953558581) (lf 51133398278171) (lf 3309923)) (node (lf 10805829777) (lf 106115288670369) (lf 66528037642343) (lf 123155503644696)))) (node (node (node (node (lf 1105927) (lf 131951999451166) (lf 1105927) (lf 1105927)) (lf 1335331) (lf 1630279) (lf 15906463915)) (node (node (lf 9731956875) (lf 117660629778496) (lf 9731956875) (lf 9731956875)) (lf 3288703019) (lf 13960265870) (lf 136904768684216)) (node (lf 17044108140551) (lf 8855234388183685070992) (lf 118761685926086) (lf 3440961)) (node (lf 50031738707987) (lf 106115288719513) (lf 53332555800657) (lf 3539315))) (node (node (node (lf 11208417415) (lf 15033172003) (lf 11208417415) (lf 11208417415)) (lf 1482925) (lf 5973286983) (lf 925743)) (node (node (lf 44533509398537) (lf 14362034262) (lf 44533509398537) (lf 44533509398537)) (lf 1433647) (lf 15101206673) (lf 3482023)) (node (lf 87421443301511) (lf 4094074901) (lf 53332287332377) (lf 3342667)) (node (lf 990895282450497676) (lf 33539064487979) (lf 126459139874978) (lf 3539325))) (node (node (node (lf 1812062219) (lf 11677679662) (lf 1812062219) (lf 1812062219)) (lf 127005875298439) (lf 8560262142083443769480) (lf 132506990739632)) (node (node (lf 7674638256168252850312) (lf 15369764960) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 96768768655502) (lf 102157552558725185994768402) (lf 3408159)) (node (lf 7896026205551422750854) (lf 1396146674501828630) (lf 123709622493337) (lf 3244381)) (node (lf 1318945) (lf 12953559213) (lf 6912794663) (lf 136349106503696))) (node (node (node (lf 95117487743115) (lf 126456051843126) (lf 95117487743115) (lf 95117487743115)) (lf 12416589993) (lf 15906480331) (lf 8389566517)) (node (node (lf 12013756563) (lf 16107143280) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 14295916693) (lf 3309875)) (node (lf 119309428007061) (lf 66524816023607) (lf 1558296054712582170) (lf 3211625)) (node (lf 106113677910169) (lf 106115489988768) (lf 108807456308923179341512744) (lf 131951596797976)))) (node (node (node (node (lf 1543626759) (lf 11678277678) (lf 1543626759) (lf 1543626759)) (lf 811043) (lf 14430052551) (lf 1663147)) (node (node (lf 96217938927759) (lf 15369502784) (lf 96217938927759) (lf 96217938927759)) (lf 7315267629) (lf 53331750395921) (lf 1711436585663037500)) (node (lf 47832447000599) (lf 3959873587) (lf 118211594469526) (lf 3178821)) (node (lf 86871821664394) (lf 136901614297241) (lf 1585320401323098144) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 15436374118) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 7047159881) (lf 7584194665)) (node (node (lf 97316511015049) (lf 126458199326806) (lf 97316511015049) (lf 97316511015049)) (lf 3288719399) (lf 132505178579089) (lf 3211529)) (node (lf 118207768879239) (lf 16443154611) (lf 66526963769369) (lf 3359063)) (node (lf 1288047087694594070) (lf 1414163272303001626) (lf 958565) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 126455514972206) (lf 5033385995) (lf 5033385995)) (lf 1384489) (lf 13758980235) (lf 7852548147)) (node (node (lf 3422724115) (lf 15033401440) (lf 3422724115) (lf 3422724115)) (lf 35737416622121) (lf 14228807826) (lf 3178789)) (node (lf 84628054252196339615170568) (lf 101717107859607) (lf 136904298930329) (lf 3440993)) (node (lf 35736342749201) (lf 35738221944865) (lf 128108608413863) (lf 10939990040))) (node (node (node (lf 13758505101) (lf 12885426234) (lf 13758505101) (lf 13758505101)) (lf 15637881001) (lf 14027432077) (lf 136355885383860)) (node (lf 1220629) (lf 106114751783057) (lf 16443482325) (lf 3506487)) (node (lf 6789122479188201341064) (lf 35737953542169) (lf 53332555817037) (lf 3244397)) (node (lf 123708011454623) (lf 614467) (lf 136904835915977) (lf 10940039198))))) (node (node (node (node (node (lf 1138823) (lf 10603749406) (lf 1138823) (lf 1138823)) (lf 15100813457) (lf 1679561) (lf 8855486620552901755048)) (node (node (lf 17043571204103) (lf 827450) (lf 17043571204103) (lf 17043571204103)) (lf 32438747488267) (lf 14027415751) (lf 1693419988130267192)) (node (lf 14295408787) (lf 132503030833297) (lf 1540279456911474758) (lf 3440955)) (node (lf 7969822190145161560200) (lf 66524279021593) (lf 68725987057741) (lf 3244399))) (node (node (node (lf 4765048839) (lf 12885426211) (lf 4765048839) (lf 4765048839)) (lf 10773348927599370633250) (lf 15503909063) (lf 13429734148748914294828)) (node (node (lf 11745222795) (lf 14362001475) (lf 11745222795) (lf 11745222795)) (lf 15906218155) (lf 15101206733) (lf 3195139)) (node (lf 47830836371463) (lf 98968060313746) (lf 53332287348809) (lf 3342661)) (node (lf 12684796045) (lf 136902151184553) (lf 123709823844560) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 1015843) (lf 110511187370119) (lf 110511187370119)) (lf 100617059377319) (lf 13490512009) (lf 7583965233)) (node (node (lf 114910844559501) (lf 827482) (lf 114910844559501) (lf 114910844559501)) (lf 11142049619144025096206) (lf 8855446076609772716176) (lf 3277077)) (node (lf 100615985488007) (lf 16443220149) (lf 123709622509769) (lf 3539287)) (node (lf 87421577519247) (lf 35738222026797) (lf 1892455) (lf 9664225296))) (node (node (node (lf 10403045515) (lf 105565330604086) (lf 10403045515) (lf 10403045515)) (lf 7046832169) (lf 6241755211) (lf 203417436438578)) (node (node (lf 10134659219) (lf 16644874360) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 7852433491) (lf 3309863)) (node (lf 119307280507029) (lf 101167352037526) (lf 9150562459341049888920) (lf 3162467)) (node (lf 53330676293657) (lf 106115557171377) (lf 127558852591782) (lf 10201096216)))) (node (node (node (node (lf 1335435) (lf 10604027934) (lf 1335435) (lf 1335435)) (lf 123708011454617) (lf 1876173) (lf 15906660555)) (node (node (lf 9961448974183116652550) (lf 16643981370) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 11745452171) (lf 114362766901390) (lf 136905574121688)) (node (lf 1237015) (lf 132504104607889) (lf 119311441748119) (lf 3350935)) (node (lf 32437673615371) (lf 101717107974297) (lf 15101305037) (lf 3391859))) (node (node (node (lf 10134610055) (lf 14362632278) (lf 10134610055) (lf 10134610055)) (lf 1417385) (lf 1035945575462789254) (lf 132507057627309)) (node (node (lf 11745353871) (lf 16107044931) (lf 11745353871) (lf 11745353871)) (lf 12684992653) (lf 16174948553) (lf 3350935)) (node (lf 87421443301523) (lf 7852171315) (lf 48934106505241) (lf 3162443)) (node (lf 990879889287708812) (lf 9150449853405433594024) (lf 1013430876934635680) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 105564793733166) (lf 900812294115631238) (lf 900812294115631238)) (lf 100617059360903) (lf 15638143177) (lf 132507057660081)) (node (node (lf 6493974569610265067656) (lf 16643981402) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792729753094504590) (lf 6107619411) (lf 3490073)) (node (lf 6715326495144419672198) (lf 31339772796967) (lf 119311441666201) (lf 3473755)) (node (lf 87971601793166) (lf 68723839311925) (lf 7047274535) (lf 15369109520))) (node (node (node (lf 13624369291) (lf 123157516910646) (lf 13624369291) (lf 13624369291)) (lf 12416524455) (lf 7315628109) (lf 8121131093)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 14564368595) (lf 3457327)) (node (lf 119307280507017) (lf 66524279136309) (lf 51133398212635) (lf 3342691)) (node (lf 12953329823) (lf 869298094524989600) (lf 66527500755017) (lf 10201374744)))) (node (node (node (node (lf 1006706695) (lf 136350046027806) (lf 1006706695) (lf 1006706695)) (lf 319523) (lf 56630687899719) (lf 1859787)) (node (node (lf 87420906365063) (lf 12885639232) (lf 87420906365063) (lf 87420906365063)) (lf 4094009387) (lf 13557612686) (lf 1121530463204868280)) (node (lf 30238650343447) (lf 8855301943827363070096) (lf 972895731106496662) (lf 3506497)) (node (lf 50031738707979) (lf 136902151184567) (lf 53332555800609) (lf 3342709))) (node (node (node (lf 13355901063) (lf 15033720928) (lf 13355901063) (lf 13355901063)) (lf 1876141) (lf 5973352521) (lf 843823)) (node (node (lf 82209907429036952849072136) (lf 123159664394326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941189349415) (lf 16174948497) (lf 3514795)) (node (lf 100615985504407) (lf 12416622771) (lf 66526426865689) (lf 3211601)) (node (lf 990895282853150860) (lf 33539064487963) (lf 827491) (lf 3383707))) (node (node (node (lf 2885804043) (lf 123156980039726) (lf 2885804043) (lf 2885804043)) (lf 6715398561535624495238) (lf 1663051) (lf 1085497268139327664)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96218677297294) (lf 118211795902611) (lf 3440927)) (node (lf 1253401) (lf 1396146674501730326) (lf 136903762026649) (lf 3318163)) (node (lf 18144022437905) (lf 105565801316524) (lf 13208337187768711561254) (lf 9664692240))) (node (node (node (lf 11610988683) (lf 131953610063926) (lf 11610988683) (lf 11610988683)) (lf 11879653513) (lf 13758980237) (lf 112434676557187076642734132)) (node (node (lf 14161240211) (lf 16644014200) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 14832836821) (lf 3359031)) (node (lf 101715631349897) (lf 31339772715033) (lf 1558295504352788506) (lf 3309929)) (node (lf 123705863954585) (lf 106115221553312) (lf 136905372803303) (lf 136349643374616)))) (node (node (node (node (lf 2617368583) (lf 12214255651) (lf 2617368583) (lf 2617368583)) (lf 1368227) (lf 15503794375) (lf 129757540335786)) (node (node (lf 10671497359) (lf 126456722931776) (lf 10671497359) (lf 10671497359)) (lf 7315365933) (lf 62128917192777) (lf 1711436585662906428)) (node (lf 30238650327059) (lf 3691405331) (lf 1777753) (lf 3195205)) (node (lf 10403094669) (lf 106115288703129) (lf 1585320401323032608) (lf 3424633))) (node (node (node (lf 40134926082057) (lf 16107044899) (lf 40134926082057) (lf 40134926082057)) (lf 30239724216359) (lf 7047028745) (lf 7584194641)) (node (node (lf 114908697059465) (lf 131955757547606) (lf 114908697059465) (lf 114908697059465)) (lf 3288719375) (lf 132506252353737) (lf 3244303)) (node (lf 118209782161559) (lf 12685090997) (lf 66526426767385) (lf 3408215)) (node (lf 1288047087694594062) (lf 1414163272302936090) (lf 1876195) (lf 95667175669776))) (node (node (node (lf 5033517067) (lf 131953073193006) (lf 5033517067) (lf 5033517067)) (lf 3288670247) (lf 13758980235) (lf 7852417075)) (node (node (lf 1812127763) (lf 15436914790) (lf 1812127763) (lf 1812127763)) (lf 35737416622097) (lf 14363025554) (lf 3195173)) (node (lf 84628054252200188107210760) (lf 100617327796375) (lf 136903761928345) (lf 3473761)) (node (lf 53328528793617) (lf 1441187618913452080) (lf 127008828350631) (lf 95667712540696))) (node (node (node (lf 13758734477) (lf 548922) (lf 13758734477) (lf 13758734477)) (lf 15637749897) (lf 15906611405) (lf 134705476960436)) (node (lf 1243039680132456466) (lf 132504104607919) (lf 16443416725) (lf 3522871)) (node (lf 7969714099905612644488) (lf 66524816023605) (lf 68725987057755) (lf 3309933)) (node (lf 10805780625) (lf 680003) (lf 136904835915945) (lf 95668115193886))))) (node (node (node (node (node (lf 1204359) (lf 117658348077086) (lf 1204359) (lf 1204359)) (lf 15101075617) (lf 1745097) (lf 9150634525732254580904)) (node (node (lf 25840603766799) (lf 1876026) (lf 25840603766799) (lf 25840603766799)) (lf 10994466657705893576714) (lf 14027415695) (lf 1693419988130136120)) (node (lf 12147957909) (lf 106114751733905) (lf 1540279456911474710) (lf 3473723)) (node (lf 1269787) (lf 94298575369917379513745432) (lf 12839366271999406669900) (lf 3285391))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (lf 1384611) (lf 14430036103) (lf 16175177933)) (node (node (lf 96217938911367) (lf 737347) (lf 96217938911367) (lf 96217938911367)) (lf 12685025453) (lf 16174948557) (lf 3227907)) (node (lf 47832447049751) (lf 100067571941522) (lf 66526963769431) (lf 3162439)) (node (lf 14832279693) (lf 136902151184537) (lf 123709823844512) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 1335420) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 14564335817) (lf 13577312604388730732592)) (node (node (lf 114909770817673) (lf 1876058) (lf 114909770817673) (lf 114909770817673)) (lf 97318524510375) (lf 1728595) (lf 3211543)) (node (lf 118208171532423) (lf 16443154581) (lf 136904298930391) (lf 3359067)) (node (lf 720663361889681550) (lf 68723839311931) (lf 7047274595) (lf 117657408552976))) (node (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (lf 3825541129) (lf 7315497035) (lf 203416228479026)) (node (node (lf 10403094675) (lf 1015909) (lf 10403094675) (lf 10403094675)) (lf 35737416572945) (lf 6241853525) (lf 3244331)) (node (lf 101715631349911) (lf 100617260679318) (lf 9150593986187843141784) (lf 3195235)) (node (lf 53330676293649) (lf 106115557171361) (lf 127008761233574) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 15369224222) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 1876181) (lf 1941707)) (node (node (lf 87420906365067) (lf 1015866) (lf 87420906365067) (lf 87420906365067)) (lf 783720904639398026) (lf 114362766901390) (lf 136905574121656)) (node (lf 17044108140563) (lf 7084346957107568115856) (lf 119311441649815) (lf 3375425)) (node (lf 50029859659787) (lf 136901614297269) (lf 123160135106764) (lf 3424627))) (node (node (node (lf 11208351879) (lf 737315) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 1646665) (lf 1080994217999302828)) (node (node (lf 6420178585566483398790) (lf 16643981379) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906349229) (lf 14027399313) (lf 3416479)) (node (lf 100615582834835) (lf 4094107701) (lf 66526426882073) (lf 3195211)) (node (lf 990895282853200020) (lf 9150418326558640242840) (lf 1859683) (lf 3441021))) (node (node (node (lf 900812294652502150) (lf 11677491246) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875364007) (lf 14564270217) (lf 132506789224625)) (node (node (lf 7674566190327676371080) (lf 1015898) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96768768688294) (lf 5839151123) (lf 3522841)) (node (lf 7895918115861830975622) (lf 31339772698647) (lf 136903762043033) (lf 3490139)) (node (lf 87971601760398) (lf 68723839311917) (lf 6913024071) (lf 126453501706256))) (node (node (node (lf 13624500363) (lf 12214640694) (lf 13624500363) (lf 13624500363)) (lf 11342766217) (lf 14027432139) (lf 8121131061)) (node (node (lf 12013723795) (lf 15436054630) (lf 12013723795) (lf 12013723795)) (lf 106114751783085) (lf 14832804051) (lf 3522863)) (node (lf 119309428007063) (lf 35737953558569) (lf 1558296054712647754) (lf 3359079)) (node (lf 15100813471) (lf 106115490054320) (lf 66527500754985) (lf 15369175064)))) (node (node (node (node (lf 1543577607) (lf 10604216350) (lf 1543577607) (lf 1543577607)) (lf 352291) (lf 56630687883271) (lf 1859755)) (node (node (lf 96216999387271) (lf 123158187999296) (lf 96216999387271) (lf 96216999387271)) (lf 7315234859) (lf 1712209) (lf 68727329235005)) (node (lf 47830836387863) (lf 1466419) (lf 118761685926038) (lf 3522881)) (node (lf 10671579283) (lf 101717107875993) (lf 53332287299617) (lf 3252619))) (node (node (node (lf 13356032135) (lf 1876131) (lf 13356032135) (lf 13356032135)) (lf 1876149) (lf 7047094345) (lf 201218144911406)) (node (node (lf 79724190736521) (lf 14362124374) (lf 79724190736521) (lf 79724190736521)) (lf 3288719403) (lf 132506252353741) (lf 3547567)) (node (lf 118208171548823) (lf 12685058227) (lf 66526963769417) (lf 3244369)) (node (lf 1302559) (lf 33539064422427) (lf 860261) (lf 83572547584016))) (node (node (node (lf 5033287691) (lf 11677769774) (lf 5033287691) (lf 5033287691)) (lf 8486285992611741450374) (lf 1486229663507824650) (lf 132506990543024)) (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 14363033811) (lf 3490079)) (node (lf 48932092846103) (lf 1396146124410372118) (lf 136904298930377) (lf 3375457)) (node (lf 35736342749209) (lf 1581121) (lf 128108608643271) (lf 86871619387416))) (node (node (node (lf 13758472331) (lf 136351656640566) (lf 13758472331) (lf 13758472331)) (lf 15637815465) (lf 14832771277) (lf 136905641074869)) (node (lf 14161436819) (lf 97318524493969) (lf 16443449557) (lf 3408183)) (node (lf 119309428072601) (lf 66524279136297) (lf 1810525) (lf 3342697)) (node (lf 106113677910161) (lf 869298094524989600) (lf 132506789404873) (lf 10201563160)))) (node (node (node (node (lf 4764852231) (lf 12215148598) (lf 4764852231) (lf 4764852231)) (lf 1400995) (lf 13490512007) (lf 1941613)) (node (node (lf 11745239183) (lf 131954281152576) (lf 11745239183) (lf 11745239183)) (lf 11879686315) (lf 53331750363153) (lf 1711436585126035516)) (node (lf 47830836371475) (lf 92484965266054652776169490) (lf 53332287348821) (lf 3227973)) (node (lf 12684845205) (lf 136902151184565) (lf 1585320401054597152) (lf 3449251))) (node (node (node (lf 9740205152083120300038) (lf 16107462768) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 56628540153895) (lf 14027399367) (lf 7584194609)) (node (node (lf 97317584773263) (lf 136353804124246) (lf 97317584773263) (lf 97317584773263)) (lf 3154468903) (lf 123709085524113) (lf 3522833)) (node (lf 100615985488019) (lf 12416622741) (lf 123709622509781) (lf 3424599)) (node (lf 1288047087694561294) (lf 1414162721943142426) (lf 1908965) (lf 100065222246416))) (node (node (node (lf 9597722763) (lf 136351119769646) (lf 9597722763) (lf 9597722763)) (lf 3825541159) (lf 1663115) (lf 6644457523)) (node (node (lf 3422740499) (lf 16107044965) (lf 3422740499) (lf 3422740499)) (lf 62126769446959) (lf 1744981) (lf 3227941)) (node (lf 84628054252200188107194376) (lf 828762948696850582) (lf 9150593986187843240136) (lf 3490145)) (node (lf 53330676293663) (lf 1441187618913452064) (lf 127558852821190) (lf 100065759117336))) (node (node (node (lf 918828891648401546) (lf 14362001466) (lf 918828891648401546) (lf 918828891648401546)) (lf 8560118009301034123400) (lf 14832738445) (lf 2039929)) (node (lf 10268876947) (lf 132503030849681) (lf 9003002018649834406036) (lf 3211577)) (node (lf 7969822190145161576596) (lf 35737953443865) (lf 68725718605909) (lf 3342701)) (node (lf 12953329817) (lf 811075) (lf 136905372803273) (lf 100066161770526))))) (node (node (node (node (node (lf 1335431) (lf 10603937822) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 1876169) (lf 9150666052578913616040)) (node (node (lf 25840603750411) (lf 15435874362) (lf 25840603750411) (lf 25840603750411)) (lf 11745468587) (lf 14027382927) (lf 1693419987324829752)) (node (lf 14295441557) (lf 132504104607913) (lf 1540279456911376406) (lf 3506491)) (node (lf 32437673615379) (lf 94300641405253634983526424) (lf 12839492374438441812044) (lf 3457393))) (node (node (node (lf 11208302727) (lf 1335363) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 15503777927) (lf 16175177901)) (node (node (lf 10671480967) (lf 15033172035) (lf 10671480967) (lf 10671480967)) (lf 11879686285) (lf 14027432081) (lf 3293443)) (node (lf 47832446984199) (lf 1482805) (lf 53332287348761) (lf 3211591)) (node (lf 14832607381) (lf 136901614182553) (lf 123709823778976) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707719) (lf 15638077641) (lf 132507057856721)) (node (node (lf 114910844559497) (lf 15435874394) (lf 114910844559497) (lf 114910844559497)) (lf 97318524510351) (lf 5839167571) (lf 3375385)) (node (lf 118209782210711) (lf 9002857885867424759956) (lf 123709622509721) (lf 3391835)) (node (lf 720663361889681550) (lf 68723570860085) (lf 57731273482279) (lf 9664413712))) (node (node (node (lf 13624270987) (lf 117659958689846) (lf 13624270987) (lf 13624270987)) (lf 7046897705) (lf 6241787981) (lf 2007157)) (node (node (lf 12013707411) (lf 1876092) (lf 12013707411) (lf 12013707411)) (lf 62126769446953) (lf 6241820693) (lf 3326251)) (node (lf 119307817394327) (lf 1515577) (lf 9150593986187708924056) (lf 3228003)) (node (lf 10805829785) (lf 106115557105825) (lf 1908841) (lf 10201284632)))) (node (node (node (node (lf 89070240874630) (lf 126454441230366) (lf 89070240874630) (lf 89070240874630)) (lf 8265006124671624741008) (lf 125358554317000) (lf 1941675)) (node (node (lf 96216999387275) (lf 12885450816) (lf 96216999387275) (lf 96216999387275)) (lf 1417261) (lf 13960298638) (lf 136905573990584)) (node (lf 30238247673875) (lf 8855301943827497320616) (lf 118211661586583) (lf 3408193)) (node (lf 50031738740763) (lf 106115288719529) (lf 1843297) (lf 3506547))) (node (node (node (lf 13355835527) (lf 1335386) (lf 13355835527) (lf 13355835527)) (lf 1876137) (lf 5436416071) (lf 925799)) (node (node (lf 1187857) (lf 1015875) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 16175079633) (lf 3449251)) (node (lf 118207768879251) (lf 7852204085) (lf 66526963769429) (lf 3244363)) (node (lf 990895282853200012) (lf 9150449853405299277976) (lf 13060754226330580041762) (lf 3506557))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (lf 127005338427527) (lf 15638012041) (lf 132506990739664)) (node (node (lf 7674638256168252850316) (lf 15033213024) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 96768768688270) (lf 6107586579) (lf 3359007)) (node (lf 7896026202252887867526) (lf 1396146674501828646) (lf 136904298930389) (lf 3539291)) (node (lf 87421510402190) (lf 12953559221) (lf 6913024039) (lf 131951059927056))) (node (node (node (lf 9731940491) (lf 15369420854) (lf 9731940491) (lf 9731940491)) (lf 15637749927) (lf 14832738507) (lf 8389566549)) (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 97318524526737) (lf 16443416787) (lf 3211569)) (node (lf 101715094446217) (lf 35737953558553) (lf 1558296054712647706) (lf 3178857)) (node (lf 88521357598865) (lf 106115490054304) (lf 66528037642281) (lf 126454038577176)))) (node (node (node (node (lf 2617319431) (lf 11677319203) (lf 2617319431) (lf 2617319431)) (lf 417827) (lf 12027736542807803314182) (lf 15235375275)) (node (node (lf 9731956871) (lf 12885729344) (lf 9731956871) (lf 9731956871)) (lf 4094042157) (lf 62128917192781) (lf 1711436585663037532)) (node (lf 47830433718279) (lf 3959857203) (lf 118761685827734) (lf 3547567)) (node (lf 10671579275) (lf 136901614297257) (lf 1585320401323098192) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 15435874339) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682631073954) (lf 5436416009) (lf 1974385)) (node (node (lf 88520417992841) (lf 15369683030) (lf 88520417992841) (lf 88520417992841)) (lf 26941189316623) (lf 123709085556881) (lf 3383707)) (node (lf 100615582834823) (lf 12148170901) (lf 53332287234073) (lf 3162451)) (node (lf 18144022454295) (lf 1414163272303001642) (lf 893029) (lf 86871082516496))) (node (node (node (lf 2885902347) (lf 15369355310) (lf 2885902347) (lf 2885902347)) (lf 8486322021408760414342) (lf 1679563) (lf 132506722107568)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 35737416622125) (lf 117661972979858) (lf 3522847)) (node (lf 84628054252200188107210772) (lf 101717107957911) (lf 123709622395033) (lf 3408225)) (node (lf 53328528793625) (lf 35738222010417) (lf 128108608643239) (lf 10200834072))) (node (node (node (lf 11611021453) (lf 12214829110) (lf 11611021453) (lf 11611021453)) (lf 12416524425) (lf 15906513101) (lf 136355885383892)) (node (lf 7748434236364146507923) (lf 132503030849705) (lf 14564368533) (lf 3424567)) (node (lf 119309428007049) (lf 66524279136281) (lf 53332555817045) (lf 3178861)) (node (lf 123705863954577) (lf 581699) (lf 132506789404841) (lf 10603487262)))) (node (node (node (node (lf 2617434119) (lf 475171) (lf 2617434119) (lf 2617434119)) (lf 1466531) (lf 127008023060679) (lf 68727060930637)) (node (node (lf 96217938911371) (lf 136352327729216) (lf 96217938911371) (lf 96217938911371)) (lf 12684992683) (lf 62128917192721) (lf 3162371)) (node (lf 47832446984211) (lf 100617462112403) (lf 66526426882133) (lf 3260741)) (node (lf 14832328853) (lf 136901614280857) (lf 123709890961569) (lf 3506553))) (node (node (node (lf 84122371432583) (lf 16643981347) (lf 84122371432583) (lf 84122371432583)) (lf 30239724199943) (lf 14564270279) (lf 7584161873)) (node (node (lf 114910844559503) (lf 14362312790) (lf 114910844559503) (lf 114910844559503)) (lf 3154468879) (lf 132505178546321) (lf 3178773)) (node (lf 118208171532435) (lf 16443187381) (lf 136903762043093) (lf 3473751)) (node (lf 1288046537603203086) (lf 1548349) (lf 1941733) (lf 9664151568))) (node (node (node (lf 10403029131) (lf 11677958190) (lf 10403029131) (lf 10403029131)) (lf 3825606697) (lf 1679437) (lf 203417436569682)) (node (node (lf 5570256915) (lf 16108003440) (lf 5570256915) (lf 5570256915)) (lf 62125695688721) (lf 5973385299) (lf 3309861)) (node (lf 84122774184073) (lf 101167352135846) (lf 8265118743802991411352) (lf 3514795)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 127558852821158) (lf 10201022488))) (node (node (node (lf 1171471) (lf 737338) (lf 1171471) (lf 1171471)) (lf 1400875) (lf 15906480269) (lf 66528305946681)) (node (lf 117108257235091) (lf 106114751766673) (lf 1761367) (lf 3359035)) (node (lf 7969822186296669536392) (lf 66524816023593) (lf 68725718605901) (lf 3162479)) (node (lf 15100813465) (lf 630857) (lf 136905372803241) (lf 10603675678))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb7e16f82e91095 0xb7c3dd82dd0f81 0x216404e87cc85bf 0x103a47ac62f0c62) (w 0x10f424748f7888a 0x18c442c48f98926 0x18cc42d48fb91d2 0x1db247dc8fb0c5e)) (q (w 0x1ecc367476d8f66 0x6e447ec70d0d9f 0x1ba63ce86e891ff 0x1c32480c5390fdd) (w 0x14e43f849038f66 0x6e2482c8ef11aa 0x1940564907831e 0x242e253848e9213))) (q (q (w 0x1ad438a490d813a 0x234a487c3e10e2b 0x1c4a480c8eb1202 0x244636a83e10d66) (w 0x1c44489c79d0f35 0x245e1f08683122b 0x159a48cc18f1101 0x152c207491b888a)) (q (w 0x247e3ce8758923b 0x1a142ce89218f36 0x24960ee859c9247 0x221a2f4c5e90d01) (w 0x1d52493c8c7031e 0x1ecc3cb49298d9e 0x1bfe3d986fe9257 0x24b6474849f0f99)))) (q (q (q (w 0x24be408849f0f6d 0xd82495c92b0de5 0x9bc303493186ce 0x24d601584909267) (w 0x124449bc46d11ed 0x129c256840e9273 0x24f622c840e9277 0x72a36bc6b50dad)) (q (w 0x494483493f832a 0x250e08583609283 0x6ea4a2c1390a2d 0x25260ee8947831e) (w 0x1f2249cc9390925 0x12424a5c1dd03b2 0x51c0e7494d8962 0x25461b8834e929f))) (q (q (w 0x254e22085d90c09 0x19421edc3c507b5 0x145a4aac65708ee 0x103a4abc43d088a) (w 0x6f24acc43d094a 0xc824adc1d70226 0x1bfc38643218666 0x257e0fc81cc92bb)) (q (w 0x25860fe81ff1129 0x1b024b1c4af0c9d 0x13ac49b46c18f2a 0x1d443ca871c926f) (w 0x259e2c289658802 0x6f24b4c24d0bbd 0x8da4b5c3df11fa 0x155c2d4496d8736))))) (q (q (q (q (w 0x1ea43d5875692df 0x25ce25785a892e3 0x7324bac1350391 0x25d44274977826a) (w 0x2ac0e549758ff6 0x25ee415800e92f3 0x1e9a4bec0ab108d 0xe540bc497f8d6e)) (q (w 0x260e3af875c9303 0x261e2cd89858e26 0x238c1d285590d25 0xfca349c5bd0b82) (w 0x12ec2d44989860e 0x263635786f69317 0x24a42cd498f86a6 0x1ea43d5870e9323))) (q (q (w 0x26563d987449327 0x1acc38349978eaa 0x266e3d587009333 0x26643a6499d8da2) (w 0x20be417800e9333 0x3a4cfc845001d 0x20cc0074825904a 0x2086410800e9067)) (q (w 0x1c8a4d0c195032e 0x268e37084010d56 0x169a4d2c4230911 0xe844b649a78946) (w 0x24762a0891c92db 0x20ba4d4c98507bd 0x1ac437549ab8142 0x26b605088328dd7)))) (q (q (q (w 0x103a4d7c0ab10a5 0x20d400749b18946 0x1ecc3794835881e 0x26d648a86849367) (w 0x1c324dbc71507bd 0x26ee1a989b99366 0x1cf24dec6b30df1 0x270636989bf8f3a)) (q (w 0x1e5c4e1c7b30e71 0x271e4c686d2938b 0x272636a89bd06a9 0x5e240ec81d001d) (w 0x1bb24e5c3910266 0xbb41f846ed8d6a 0x219c1b888bc939b 0x9341b249cf9122))) (q (q (w 0x274e18c835493a3 0x21ac433852510e9 0x275e4e1875493ab 0x1b524ecc7ab0f51) (w 0x240c39c46d58d66 0x22541b888d68e73 0x1e9436d490390d6 0x166a4edc2230dfa)) (q (w 0x72a359c6b30eba 0xbb411b475d8142 0x277e05582ce93bb 0x20ae45b882b046d) (w 0x8da4f0c7190801 0x17c2422c8e7108a 0x1b824f1c6310c66 0x722355c2230d56)))))) (q (q (q (q (q (w 0xbcc4ee46e18256 0x27960f889ca93bb 0xd924f3c0a11049 0x73a4f4c21b043e) (w 0x2ac0e749eb813e 0x27be17d83ec93db 0xee44f8c99b0de9 0xc641dc49f386aa)) (q (w 0x27de05587da93eb 0x1cec4fcc7ab0e8d 0x23c24fec56f13f7 0x15ba4ffc8ed0be6) (w 0x17cc45c4a018996 0x17dc2f14a039176 0x1ba437b4a05848a 0x1bde1b3868e8dd3))) (q (q (w 0x1a441a18275046d 0x169a503c2a50d1e 0x2ac251848f08de 0x282e18083f09413) (w 0x283610d821f06bd 0x19f42ac8693140e 0xe4410583ef07e6 0x122403380ac8d27)) (q (w 0x11bc2074a078922 0xd7a507c5a70912 0x128c5074a11866a 0x93450889dc9427) (w 0x6740e449dd941a 0x82c1f781331396 0x93416949cb8722 0x28462658892941b)))) (q (q (q (w 0xe1a50ac9110379 0x3a1c3c8e113b6 0x27a400749db9032 0x2556178895493d3) (w 0x115c14386290c35 0x2564315864e8c53 0x134c28a4a17881e 0x95250dc5411433)) (q (w 0x111c30242558436 0xc8a50ec6550ca2 0x17043464a1f8672 0x112c32b4a218b7a) (w 0x11b42614a23888a 0x28962488493088a 0x2172358c6b10f0d 0x18b23c3c84f0a4a))) (q (q (w 0x130a513c5bf08ee 0x1a12514c4050812 0x109c2484a2b8cd2 0x8ac11883ac945b) (w 0x28ae3cb8a2a945f 0xeda518c2db07c1 0x1e743c647018e02 0x1e22519c7030f1b)) (q (w 0x28d638687b38f66 0x28de09a81e70391 0x28e611582310755 0x1ea451dc6690d35) (w 0x28f638787a98d5a 0x1a6c51fc99307b9 0x290e3d586f49483 0x25fc3c44a458f16))))) (q (q (q (q (w 0x25fe13c84508f13 0x1e6c34d86af0f59 0x51409f800e8d5f 0x291e24a84908f37) (w 0x1942524c9d90f31 0x25741dc4a4b85f6 0x1ba41a74a4d87ba 0x293e3d1869e8dd3)) (q (w 0x294611180010db2 0x1a12529c5e70d05 0x14e43424a558cd6 0x2966334881294af) (w 0x5e23c5c7ab0f15 0x11340254a5b8172 0x296652c881494bb 0x1a7e350869f0001))) (q (q (w 0xd42350c43d0855 0x124252fc6b70de6 0x19a43314a618066 0x2996495868694c7) (w 0x1a8624986a1091d 0x1bcc533c31906a1 0xf141ee870d0d6e 0x86c10e82d28de7)) (q (w 0xdbc1b887f294d3 0x29b64ae83ba94d7 0xef2537c4ab081d 0x1ad43844a718632) (w 0x1c2630e869c8d6b 0x16c252bc37714ad 0x1e9a2d8c2210b76 0x29c0e64a738dfe)))) (q (q (q (w 0x29de22e849294eb 0xb4a53cc37107c1 0xd3a53dc23904fe 0xdc44004a7d93e2) (w 0x2a0618c866494ff 0x2a0e03480650395 0x2a1648e812f0a25 0xb3a4f8c9f1076d)) (q (w 0xa941674a878552 0x9a41674a89853e 0x9a401882569517 0xfb2546c2cf05a6) (w 0x12ac2484a8f871e 0x2a4e2fa864e9523 0x1cda54ac61d0c9d 0x1caa39bc7190f46))) (q (q (w 0x12bc2d14a978f46 0x29c05589da9533 0x2a762f385e09537 0x2a7e42d82db0f9d) (w 0x2a7a16ec2b105ba 0xddc44f4a9f85be 0x106429e840e9543 0x145a551c5190a2a)) (q (w 0x145a552c5430832 0x13ac27685a30906 0x2a9e5528aa3081e 0x1462554c4230925) (w 0x103a555c031006a 0x2ac2474aad89e6 0x2ac620c8488955f 0x1bd413f86ad0e01))))))) (q (q (q (q (q (q (w 0x1c0605389e68d5b 0x145a4f3c2310625 0x9d43024937926e 0x103a559c64f0caa) (w 0x146255ac53d0a86 0x7b42d34ab7884a 0x2aee2aa840e9573 0xeba521ca430e8d)) (q (w 0x2ad428b4abd8456 0x1a4419f867a957f 0x14b43424ac18d16 0x1362562c6691587) (w 0x9e43014ac789da 0xb4a564c68b0d1e 0x12a44d84acb8516 0x2b3605584929363))) (q (q (w 0x952567c4af0911 0x2b461b2836104d6 0xfc23ecc7d9001d 0x1a72569c3f30676) (w 0x1c6235bc6b70f4e 0x293e2008001149e 0xeb2112c225001d 0x2b561f883ef04e2)) (q (w 0x2b0225dc4bb081d 0x72a56bc68b0b82 0x11d42d24ad9811a 0x3ac4af4adb8b52) (w 0x268c1114add8396 0xfcc15283ee9347 0x26a64d4859895bf 0x732570c49f0b39)))) (q (q (q (w 0x24744a24ae38142 0x1a2c13c868e928b 0x2b9e4e0850495cb 0x6e2574c9290b31) (w 0x176c2d84aeb822a 0x2bbe18f836095db 0x56a3d5c7ab0da1 0xd4201cc0390706)) (q (w 0x132c18c856f1486 0x111c21e85e295e3 0x2bd64ce83ba95e7 0x6f257bc5450a29) (w 0xf7257cc351138e 0x1adc3a249b5936a 0x143427e46b78ada 0xc1c32844fd8a1e))) (q (q (w 0xa4221804c8e8b 0x195a57ec27715f7 0x275c2ce4aff8be6 0x7f41f749d78a0e) (w 0x2c0e1e288769603 0x241c3a3c7ab0e8d 0x11523d5c18f0ae2 0x100438c87a30e56)) (q (w 0x155c2a8840e8e57 0xb542f38656960b 0xe041f08687160f 0x2aee2a78aba9613) (w 0x167225ac4b50975 0x2c2e0dd84bb9252 0x15c2586c4230a31 0x2a2c1694b0f8af6))))) (q (q (q (q (w 0x12440168a069517 0x1ac031848e9623 0x15bc4cb85989627 0x197c3af878e962b) (w 0x9dc0254b178e9a 0x1aa438587309633 0x1a7258dc00108aa 0x1d021ecc59b07b2)) (q (w 0x271c1a849bd937a 0x166258ec1b9138f 0x6f239ec73d123e 0x6e248fc5051382) (w 0x65c3fd4b1f8976 0x17dc2ef4b2183ae 0x75c3ed4b238492 0x1c8e3918400964b))) (q (q (w 0x1a72593c03f02f1 0x78c1ee8b299326 0x12542cd4b2b878a 0x2cbe4b88696965b) (w 0x2cc642583c51091 0xfca3a0c75f0e81 0x7ac425496d92da 0x2cd60e487fa9667)) (q (w 0x1bea59bc1d10395 0xcc28a46fb8e2e 0x12542444b398a22 0x122259ec4111677) (w 0x1a0a59fc48f005e 0xcc2494b4186ce 0x2d161b383f29687 0x2cfa5a3c27907e5)))) (q (q (q (w 0x7442d34b49895e 0x2d3637d83549697 0x2d3e3dd809b0ff5 0x2cfe2448b3f0855) (w 0x2b225a8c51b0b31 0xc412a4b538a8a 0x166a5aac35f06c2 0x4940dc4b57932e)) (q (w 0x1d8c3d1871896b3 0x9c41b147198802 0x1f6c185896c96b7 0x76c0eb884b0f76) (w 0x215c40c81d103ba 0x2d764df850492db 0x1a425afc0ef06c1 0x2d862fd85df04d6))) (q (q (w 0x10025b1c2490bbd 0x109c2f2471d8e3a 0x177449985e496cb 0x2d9e2f9868a9267) (w 0x1fea5b4c02d0921 0x1e6c0978b25964a 0x2cfa5b5c819001e 0x9bc3014b6d88ae)) (q (w 0x2dc6333869696df 0x10025b9c18f0ae1 0x7945a747218e42 0x24c0074b4f83ba) (w 0x65c3cd81cd032a 0x7944ba87fb0f76 0x13fc40c81d103ba 0x1cde39b84008f37)))))) (q (q (q (q (q (w 0x76c425830b0f75 0x1d7c3a6481983ba 0x2dd609283508e9b 0xf725bbc07d0361) (w 0xefc1f64b79922a 0x169c27985a896f7 0x2dfe2f3865096fb 0x16725c0c5e70d01)) (q (w 0x108c2884b83892a 0x29ce539869a970b 0x1fea5c3c5f30c9d 0xe044da4b89839e) (w 0x2e361c9868e9717 0x94a191c21f0645 0x170433b42538436 0x19ee2e0867a8cef))) (q (q (w 0x95a146c21d0519 0x87c19242578436 0x254e2de8952864b 0x180233cc5c10cf1) (w 0x16f430146018b7a 0x181e2de86068c07 0x1812316c5bf0c59 0x87c19046058b7a)) (q (w 0x287e10f8a1e8643 0x2a6a54fc3d5153d 0x8541424a9b8142 0x17c62da85f0850b) (w 0x19ca22ac3f908a9 0x85c18e46738b72 0xc762db8622842f 0x902268c3fb09a1)))) (q (q (q (w 0xfdc20b42418426 0x86610c85ae882f 0x286a2d7c5b513c5 0x27c5654623825e) (w 0x286e5348a8c93c7 0xe1a4eec3e313b9 0xfe458d4387907e 0x284e2018a1294d3)) (q (w 0x241a50bc233142d 0x1a9c0004a8d83a6 0x1aa635480008d4f 0x2351c6a30001) (w 0x1b6411140018d4a 0x1b6636d82228d4b 0x88a36dc6dd0445 0x1c6c20042238dbe))) (q (q (w 0x100638f84008dbb 0x18d236fc7830c69 0x1dfc31a471b8f02 0x1b263ce86c88c6b) (w 0x1af2365c75f0d95 0x1c5c36646bd8e2e 0x1c5e3d187628d9b 0x18d238fc7a30e49)) (q (w 0x1e943b246358f46 0x1cb63d2872c8e4b 0x1b62351c7a50d45 0x1e9436e46d98f4a) (w 0x1d7e3ca87668dbb 0x1b6a000c7950001 0x1e5438e46db8f2a 0x10063c284008e3b))))) (q (q (q (q (w 0x1c82353c7530d4d 0x1c2c37347218ea6 0x1aa638586a88dcf 0x3a10dc21b001d) (w 0x88400742298452 0x846108800e8443 0x3a10ec21d001d 0x89c007421f843e)) (q (w 0x1c2e413800e844f 0x3a3a9c7f9001d 0x20f400747639072 0x1d9e420800e8ecb) (w 0x8da007c7b9001d 0x2c11b4007800e 0x3600682368017 0x8662d983fd0431))) (q (q (w 0x284a11bc26f12a5 0x1044244477f8816 0xc861ab83208f03 0x1e0e0058007043d) (w 0x1f6c3fd818f15d5 0x1e160e881ff03da 0x19523cac5750b4d 0xe041f0479d88f6)) (q (w 0x17ac2f689a28f47 0x140778ad08f4b 0x1fe63a381ba8f73 0x209e34289c50a09) (w 0x1aaa41cc6fb06a1 0x1740d5483d879a 0xfc2420c1970396 0xe041ee495387a2)))) (q (q (q (w 0x16b449949a3878a 0x13145864a138822 0x2e3e59483de9637 0x42226bc0ef09ad) (w 0x6ac0d780e30682 0x1aa43b543418392 0x12dc10185a69723 0x24543434b938b16)) (q (w 0xb542f38b9587c2 0x276a5cbc6550c9e 0x2c5ccc00d000e 0xe841cd83011737) (w 0x2e7642b83ef07e2 0x2e3a5cfc3151261 0x193c32b861d05aa 0x14b45ae4b8f8be6))) (q (q (w 0xd9c5bd4b5d8da6 0x5040a489da96f7 0x2e8e134835e9743 0x1a5a5d2c4290a31) (w 0x14125d3c65f0f12 0x2eae2b78ba993f6 0x2eb6265852d022a 0x215c5d7c589081d)) (q (w 0x209e08c88269763 0x215c1ce83a31735 0x2ed63a3856e9767 0xf825dbc6270ca9) (w 0xe0408a85050e72 0x212c3ed87fb0a5a 0x8140ff81ed05be 0x29a239cc1d10406)))))))) (q (q (q (q (q (q (q (w 0x10442844bb98102 0xc6458e4bbb8926 0x2efe0858516977b 0x14125aec11516b9) (w 0x132c39c4bc18232 0xb410d473990b6 0x250e18a89429787 0x1eec16f81df07c1)) (q (w 0x1a143d087150962 0x2f1642583810cd2 0x1a12413c377104d 0x199c32f46af8d5e) (w 0x4540e9891e978f 0x4542824bc98a5a 0x1dea5e5c9c30ff6 0xa6c5e6c31d0e42))) (q (q (w 0x2e465c88218979f 0x140c5e8c5cd0cbd 0x2f5603389da97a7 0x276a5ebc0930399) (w 0x14b45c54bd980d6 0x2f760e98aea97b7 0x124a5efc1f312ed 0x734287814517b2)) (q (w 0x23ea5ecca9b0396 0x2a6439c884f170a 0x119453447398b4a 0x204041810d17c3) (w 0x6ec48385730d32 0x1f6c367899513b2 0xf7c0ff870d0e1e 0x2124334818f078a)))) (q (q (q (w 0x212c0e8881710be 0xb7c3dd85a50ff6 0x2a6442d85a30962 0x1ce4262820503da) (w 0x21445d885a510ba 0xc1c1e78b988e73 0x215c1f983ef0602 0xfbc15283109733)) (q (w 0xefc1f74be387e6 0x1a1431c83670d32 0x2f963cb87a70d02 0x1ecc2818a130cbd) (w 0x217c3348be51386 0x216c42e885711f6 0x284c5e2885e9427 0x217426584af10b6))) (q (q (w 0x1f6c29e884f0a36 0x215c20787390aa2 0x284e4288bb10b4e 0x1a143cb81ed1795) (w 0x217c1c084cb0cd2 0x284c42882051096 0x14f42a8884f0fb6 0x215c20787390a36)) (q (w 0x19341f9473990ba 0x2f1626285149427 0xd9c5e5c6670d1d 0x108c5df4be78d36) (w 0x1f6c3fd884f151a 0x1b3c0ff81ed0f0a 0xb7c1e283df0e1a 0x153c47d82051096))))) (q (q (q (q (w 0x21243dd885b03a2 0x169454c885f0962 0x103c2a78bb10b46 0x1ce6428873910ae) (w 0x1a023c2c0f50f71 0x1d223dcc68302aa 0x2c5c2b64bb18f1a 0x2fa61c88b00977f)) (q (w 0x6cc0d780e50211 0x2e6e42b8b9a97d7 0x14525f6c2670be1 0x16b43324bef826a) (w 0x2fce0f187da97e3 0xe045fac1e307b9 0x2fe64ec869697ef 0x13625fdc79b0fb5))) (q (q (w 0x2ff628b851101de 0x1e6e3cd8b9d1095 0x1a5c34d829b0639 0x2ffe3bc831c973b) (w 0x300620f85f50bb9 0x1a0434b85e71529 0x301618583f09807 0x19825fdc1e317f5)) (q (w 0x4d428b4c078432 0x302e1f0884a9813 0x1a12606c30b0cad 0x2e6a5f6c68117da) (w 0x3842684c0f879e 0x2a070c6610cbe 0xc2c1f944d1879e 0x332609c2011823)))) (q (q (q (w 0x4e45924c1588e6 0x2e92592cb6b028a 0xffc5f64b6b8292 0xc2c1fa4ba5973a) (w 0x2fb64b8859887eb 0x305e1ee89850b31 0x1dee390877b1739 0x9f2070c73701c1)) (q (w 0x1b8c120427d808a 0x179422085de8e6f 0x306e21485169833 0xd824c8c9910371) (w 0x12d42d34c1d81e2 0xfbc0d38182983f 0x307c29e85a4834f 0x308e2d6865e9843))) (q (q (w 0x3096202843d17f9 0x107e202841f17f9 0x300e4ec89131805 0x1a6c1b386670d19) (w 0x1d5c38a89d907ba 0x2e3c24a859b0ec2 0x1b6c3728284971f 0x2e3e2f98b8e8dcb)) (q (w 0x1f6c04681e10f75 0x7244ba81cb164a 0x25d60e8884f0ff6 0x1a72613c39307d9) (w 0x94a4b8c59b12e2 0x30a62ef85dd006a 0xd941b183330645 0x50c616c2511857)))))) (q (q (q (q (q (w 0x212c1d287da985f 0xd9c1f04c318d22 0x30d609f89da9867 0x212a61bcb390a2a) (w 0x17f42074c39874a 0x152429f840e9877 0x30fe034828c987b 0x306a620c5f90bb9)) (q (w 0x14742cb4c1b8292 0x1c546194c438b02 0x156c2a9840e9867 0x311e08a8b1e988b) (w 0x212c624c3a507e5 0x13e45604c4b8fb6 0x313e2f98b67189b 0x23de279847511ed))) (q (q (w 0x314620285fd1581 0x2b02629c6250c9d 0x9c45cd4c558bf2 0x31661d2869098af) (w 0xf7a62dc3c507b9 0x111c5604c5d878a 0xb7c62e4c5f880a 0xd0c33d4c619096)) (q (w 0x2f1e10c8bc698c7 0x31962fd83970d21 0x212a633c0450301 0xa741864bf397e6) (w 0x1014204873898d3 0x180c116867a98d7 0x2e260c78b8898db 0x26a2637c5d706c5)))) (q (q (q (w 0x63c3fd4c71878a 0x31d64cb857098e7 0x314a637c68918dd 0x125432a4c53896a) (w 0x31de2cc85971032 0x2e3a5b0cb611851 0x26142ce4b8f878a 0x31ee08981b898f3)) (q (w 0x1672607c3d1181d 0x260c2ce4c7d83c6 0x32061cc868e98ff 0x1f6c425852718f9) (w 0x2a5263ec3990726 0x1e9c2cb8697092a 0x2fca54ac57b0eaa 0x2fce5cd8bb3073e))) (q (q (w 0x315a641c0770195 0x315e32786570c4e 0xa323c0c4530f01 0x195430d829d00ca) (w 0x123c2d888fb0c4a 0x1fea642c457134a 0x31845f1894703d6 0x24e403f885b1092)) (q (w 0x17ec0f087150dae 0x23ec3dd87610846 0x125425284a70b2e 0x153429f87db190a) (w 0x1a2428d8857187a 0x26c0f481ca990f 0x6140c787fb1913 0x1c9c33786dc9917))))) (q (q (q (q (w 0x18ec24b84170d2e 0x216a646c42f0c5e 0x26c3fd8c8d18ee 0x8424484910c1a) (w 0x140c28285970822 0x26544df87570f4e 0x322c2b7874913f2 0x2124265884d10aa)) (q (w 0x140c3c0856c98ef 0x2cfa3c0c9c3132a 0x17cc5cc840f08b2 0x1f6c425885b0aa6) (w 0x1eec0f081e5093e 0x112c344885718ee 0x1d542cc81d10b2e 0x146c42784cb0f02))) (q (q (w 0x4641d982169733 0x19c42e687db0cca 0x1a5c34e84170aa6 0x119439486f1081e) (w 0x1aa4353845f07fe 0x8406d805914d2 0x140c282856d0ade 0x270c4ca87b313b2)) (q (w 0x85e2cb87550eae 0x213c2658b99092a 0x205c4268857190e 0x217c428844b0a36) (w 0x65454d46f190a6 0x251c3fd81eb0682 0x124c03f884918c2 0x108c0f087150dae)))) (q (q (q (w 0x216c47d87bb0ec2 0x129423c84a70b2e 0x32143ed849511ee 0x30f42a6853f08ae) (w 0x103a5ccc51b10ae 0x154c3278c618c4a 0x127c3ed885b0ab6 0x1eea643c85703c2)) (q (w 0x165c6438c7798ee 0x146c3c087550b32 0x111410b4c878996 0x213c2658c87092a) (w 0x205c42688571732 0x177210bc8510a36 0x2c940e64b998846 0x25d43dd8b210136))) (q (q (w 0x7440eb81e10ff6 0x2c8604d81ca92eb 0x217c42986f1042d 0x122421f8b3e842f) (w 0x25d627f89748de3 0x105a59ac1b71669 0x1aa4534872907fe 0x8402c872981b6)) (q (w 0x1414281856d0ade 0x1d544e18995190f 0x4fc50c4c8b8b2e 0x251c3fd8a9b191f) (w 0x123c20c807f081e 0x1fea648c8570912 0x15b40c784c5186e 0x114c22e8c37961e))))))) (q (q (q (q (q (q (w 0x1d5436b89951922 0x2e6a649c5990ec2 0x1a3c13a82a50686 0x212c1d283ef07e6) (w 0x7444ba8bfb0fb6 0x324e64288491926 0xef261acc350ff5 0x196c22a8c9580b6)) (q (w 0x11844f0877b152e 0x2a5e0c787ab0ade 0x2a5c3fd813f1535 0x2a5e42688550216) (w 0x134c2b78a9b18e5 0x10cc54b8515098a 0x27e44ec87550b36 0x324436886cf1336))) (q (q (w 0x106420784dd091e 0x1e6a54bc8570912 0x2fec3ed884b181e 0x17fc54b81d112ea) (w 0x269442c88fb0c5e 0x2e84129479b9092 0x145c24885e50056 0x1a3a54bc4230bf6)) (q (w 0x2ecc5cd8ba18cea 0x2fec62e4bb38602 0x1d3c38a8bb31096 0x195420782d5186e) (w 0x2a5c47d8c510bfe 0x114c309860d08ba 0x217c42b88490f36 0x1b64377479b990a)))) (q (q (q (w 0x24d428b42eb85d6 0x1e6c64946ef884a 0x315c47d479b90be 0x2b0433a84ef170a) (w 0x215c3cd868b0d22 0x24d604884928f37 0x276a54bc4ef081d 0x2d5a5fdc0970122)) (q (w 0x114c22e856d164a 0x2d9c5148bfb0926 0x2ff428b84ef09a6 0x214c5c28423098a) (w 0x2a6c4844b25892a 0x114c249861b0056 0x145c26284d30ada 0xf1459949098a22))) (q (q (w 0xc6403483b70396 0x51c09f884713b6 0x9fc08589070ff6 0x15bc0c28b8893b7) (w 0x21244ed8515098a 0x109424184870c36 0x1b5c35a89951212 0x12542cd87610eaa)) (q (w 0x25d40f28c4a8907 0x1934323848303a2 0x2fe2484c4b30f76 0x166c24187570c3a) (w 0x7946184483892a 0x1a2c333848312ea 0x12943dd840f1212 0x2c942d888fb0966))))) (q (q (q (q (w 0x214c3cd8c2510ae 0x2cd23cdc85f042e 0x122420885090216 0x1eea484c1d1030a) (w 0x212c0d481e500ee 0x2b941d28bf3020e 0x103c33383bf0d1e 0x217c62f86970d3a)) (q (w 0x276e0e8818510ae 0xa3c173812714a1 0x2e6c42588470c8a 0xe7c1d2839910b6) (w 0x1a3c5728b670bce 0x36c33386710d16 0x119423085090d2e 0x1f6c244872b0822))) (q (q (w 0x1474293845300b2 0x27642b6856f0a46 0x270c4ca87810d62 0x21543aa875b0eae) (w 0x1d6e2658817109a 0x7745a781cb0ff5 0x2122592c3a51096 0x1a3c63e88470632)) (q (w 0x2cce32f86650cce 0x199c1ec8c390d1d 0x216c30f86970c8a 0x1a2a1ecc5e70be6) (w 0xf6438d861f16e2 0x8643b487250e42 0x1ac43c687a71666 0x21543a58749132a)))) (q (q (q (w 0x148c62185c3109a 0x187e2cb85270fb6 0x1ac44ec83d918b1 0x2d3c39f873b1096) (w 0x16424789090e56 0x187c2b6856f08a6 0x165c29185270fb6 0x213442a8c430b36)) (q (w 0x31da1ecc75b0996 0x1916293859903c2 0x126c38e866f174d 0x1d7c38d82190c76) (w 0x16422a872f0e5a 0x21542b6856f08c2 0xe94605449b909a 0x1a5c333868f06ce))) (q (q (w 0x2f1a358c63b0c86 0x216c38d8b670e4a 0x84646472d8b86 0x1ac42ca85030a0a) (w 0x26fc3c687a70e5a 0x1d3c3a489950e2a 0xf6432287db0936 0x132c42688550eb6)) (q (w 0x1ca21ecc85f0b86 0x16428185050042 0x7ec03b81a88937 0x2b941cf8b9b020e) (w 0x1a7433383bf0d1e 0x119420784c30d2e 0x149c39587db08be 0x18dc24d85230a3a)))))) (q (q (q (q (q (w 0x15bc396818500b2 0x26543d989d90ada 0x215c3aa87571386 0x214c40b884d10aa) (w 0x126e42f85c30996 0x2eea322c1d11649 0x5f40c1810b0176 0x130c322868f09f6)) (q (w 0x270c3d9872d0c6e 0x119420789db0f4e 0x61402c872b08be 0x15b42b787db08a6) (w 0x187c0e885230a4e 0x126c621859b0b2e 0x215442b885f18be 0x12542658853109a))) (q (q (w 0x85c3cd884f07b2 0x2edc5f943d990a6 0x212c3478ae51766 0x12445df8b4f0cce) (w 0x166428184110b9a 0x27e43ab8749137e 0x1aaa24dc4cb0ada 0xf741f083cd05ca)) (q (w 0x12841b383a51096 0x199c33887330d1e 0x21543bd87230dba 0x195230fc817109a) (w 0xe7c5cd86270606 0x1a5c333868f15ca 0x187c24c84690f76 0xd3c423461f8b36)))) (q (q (q (w 0x1964347836718fa 0x2d3c0e646458cce 0x20645d987fb1096 0x187432786550bfe) (w 0x142408586450d2e 0x165459985cf0b9a 0x149c3ed861f03a2 0x1d5c3d3849b0a46)) (q (w 0x1c5437d89bf0f1a 0x1d244fc899509ba 0x115c2b6840f0e9e 0x217c6288b3f08a6) (w 0x18bc47d84cb10ae 0x212224dc84f10b2 0x1cac232869d0766 0x21542e684130cca))) (q (q (w 0x129420784dd109a 0xece02c88570956 0x199c34783a51661 0x1f6c23286970d3a) (w 0x140c29185270e56 0x15b42b780590766 0x270c4ca87b313b2 0x213442a87550eae)) (q (w 0x129420784dd0996 0x284a02cc8570956 0x1f6c4258c59074a 0xece0e881e103ca) (w 0xecc2cd805910bd 0x126c24a84b30f76 0x213c1ec885911f6 0x16642982170f36))))) (q (q (q (q (w 0x214210bc5271781 0x2f54248405980b2 0xece21189a50dde 0x10ac019802902fd) (w 0xac0de8c348053 0x15b426285190216 0x1d843aa86d7132a 0x24743ed89750b32)) (q (w 0x114c22b845d00fe 0x215c21189a50922 0x8420b43d98a36 0x217a010c5050a06) (w 0x165c31f86810cd2 0x132c3c087550f2e 0x146c1ec884f0937 0x165602c885d10a6))) (q (q (w 0x108c1d980ef0a2d 0x1e1c24d43b3970a 0x214c2ca83b3109e 0x1a5a1d9c05910ba) (w 0x126e33486810c72 0x217a2cac4cb190d 0x1d644ec89130936 0x217428d85970eae)) (q (w 0x124a30fc49510b6 0x28a42698bfb0c26 0x108c20f8bfd1266 0x322a322c857170a) (w 0x191442787870996 0x170c1d984950c3e 0x1644298817109a 0xece47d885b10a2)))) (q (q (q (w 0x1ddc42f86691749 0x276448986350ede 0x12542cb87570eb2 0x170c31b851b07b2) (w 0x1a5c2328b9c87b3 0x197c5df878d0f5a 0x1c6c3bb87250432 0x187e42f86690c6a)) (q (w 0x170c1ec8b85098a 0x2a521ecc63710a2 0x300c3ac46359702 0x19662cc86458eae) (w 0x321448e87db12ea 0x1ac6334851b10ae 0xc0418a83471735 0x212c32886610e8a))) (q (q (w 0xf142f385c506ce 0x1a04342861d077e 0x276448986970d36 0x1d6427a84f70f66) (w 0x165c20787550eae 0x1ac424a8445094a 0x215c424885f0cd2 0x1ac642c885d0a36)) (q (w 0x1ca6202841917f9 0x1f6c3fd86231535 0x1b5c648897512da 0x189c34b848f0f62) (w 0x2acc207861d0c1a 0x19a44248857190a 0x1cb642e86b110be 0x1fec3118bd917dd))))))))) (q (q (q (q (q (q (q (q (w 0x7444ba81db0fb6 0x12943dd840f0906 0x217c334872d0966 0x1ac42d8885d10ae) (w 0x1cb6032848e8907 0xf6435887290905 0x18d21ecc85110ba 0x1ecc5e944838f2e)) (q (w 0x132c33484831386 0x18dc30f885f0c6b 0xf6442787870996 0x217442988510766) (w 0x244c24d405980b2 0x165c3ab875913b2 0x1a1c32083e08767 0x198418a836087b3))) (q (q (w 0x19060a08b0c8c3f 0x1c9a358c9210b31 0xb9c355472f8dba 0x292434042e385c6) (w 0xecc31d863f0d2e 0x4940de43b38cd2 0x1cfe26587808e67 0xfba3a5c453091d)) (q (w 0xe94580475b8726 0x1dbe2378aac8ebf 0x242a3c0c45d091d 0x11c4327478788ae) (w 0x1e6e25285f3134a 0x29ba40bc4570911 0x12ac5584819894a 0x21562018b6c9093)))) (q (q (q (w 0x195a42cc90f0ec1 0x10242ae490984e2 0x1ac0e5490b8806 0xab41f849218926) (w 0xfc24b6c3010caa 0x17dc3a2497583d6 0x270c4ca859493b7 0x15ba509c5990eaa)) (q (w 0x118453447f98ff2 0x2a56292859c94df 0x124a558c411148d 0x9445b24ae5884e) (w 0x94421385e2964b 0x2cce27584d89663 0x108c28b80ef1709 0x3cc0758b0c966b))) (q (q (w 0x17742258932969f 0x2db63cb868096af 0x6c25b8c7410f1d 0xe9c3484b898206) (w 0x106c62043a78bf6 0x2e9613482529737 0x124223bc477081d 0x15ec4284ba7883a)) (q (w 0x166429805910be 0x3022429c4cb0a09 0x2f062118bb3923a 0x140a5e3c195038d) (w 0x132c2b64bd38996 0x4540de86d113f2 0x126a5eac84f0ff6 0x26c439f87970f4e))))) (q (q (q (q (w 0x216c42b805918d6 0x2f540ea884b181a 0x1fc04d84530ff6 0x213c42884910912) (w 0x112c21f885d0fb6 0x2aec5828ab50aea 0x2e4c2d3851b0e72 0x215c63589b10b52)) (q (w 0x126e02c820310be 0x1ce25ecc6691369 0x123c248843f08ae 0x215c02c8c6b1362) (w 0x454265891e97e7 0x213c6428ab497f3 0x16463589b117f2 0x2fcc03f851b10ae))) (q (q (w 0x7fc3fd87db10a2 0x168c2d381d103da 0x215c02c8c6b1362 0x300e09e81c897e7) (w 0x211c33484cb104d 0x2a6e54d81951806 0x217c428857517aa 0x2c143ed885d0a36)) (q (w 0x1fc55d8ab5109e 0x10fc24484530922 0x2fcc2c587390b52 0x215c02c8c6b1362) (w 0x74c54d87fa97ab 0x1f6c427849117aa 0x2c1455a843f10ba 0x26c42d4851b1576)))) (q (q (q (w 0x1eec42f885718d6 0x21442c587390936 0x142254dc05917e6 0x132c5eac56d13f6) (w 0x106442781151813 0x123c24884530822 0x1ce442b8c6b1362 0x144a605c7db00b2)) (q (w 0x140158c0f89b2 0x2b3a618c419140e 0x142447d84530822 0x27e44df8c550ada) (w 0x2f2436886d310ba 0x213c08a84cb037a 0x16463589b11862 0x1fec42887bb10ae))) (q (q (w 0x1fec3ed8c0b00fe 0x7442cf81ed03fe 0x162c39c88511536 0x126c02c8bf30aea) (w 0x126e22b89a480b3 0x23ea2cfc457091d 0x26641dd4739934a 0x215e27c840e8f77)) (q (w 0x193a54dc11315f1 0x1bc25e4c40f08f6 0x2fce237847b170e 0x2aea605c31913e5) (w 0xe8c3484c318946 0x132c5da8b58986b 0xfbc27c8c62986f 0x1ea43ab4c398d1e)))))) (q (q (q (q (q (w 0x13d433d47a98b32 0x732621c68d1883 0x26c0e64c4b8266 0x315e239807c98ab) (w 0x31ae01880ef0435 0x145a639c1cb0ff9 0x28440e4c77884a 0x31c62bd8c7098fb)) (q (w 0x2072642c57b1425 0x151c28b4c87832a 0x3236318897c9917 0x1f72648c38110e9) (w 0x261c62e4c93826a 0x14e46494c978af6 0x324e2c7887513aa 0xb3a64cc2f905a1))) (q (q (w 0x13ac49c4c9b84fe 0x327655b84250a2e 0x3172643c197190d 0xe0460b4b299652) (w 0x62c3544c178a72 0xf2c1ee4c9f830e 0xcbc34d4ca186f6 0x1a92197c3cb07ba)) (q (w 0x3172651c2d705b2 0x1a9a652c3c514da 0x2eba653c189031a 0x32a62d18baf8b16) (w 0x32ae1e0837907b9 0xb5e16b82d90445 0x207216cc4571219 0x2436437800d0016)))) (q (q (q (w 0x1cba656cc8d0921 0x1654010857f0afa 0x1cbe26589951386 0x2e92657c6690cbd) (w 0x12225d2c02d0592 0x111443885dd0c26 0x193a658c43f0896 0x10fc22584890c1a)) (q (w 0x32c43178873088a 0x19a42bd86589963 0x2436003890c8cb3 0x19541f982ad0742) (w 0x218c18583f1079e 0x76c0ee87dd0f7a 0x32ce0e8886f03ae 0x19a424186350e5d))) (q (q (w 0x1ef460688628c6b 0x24743ee81e103c6 0x179c21a863510ce 0x165c3d689130d02) (w 0x15ec32c86450d2e 0x21b440d886510de 0x1e9a31ac6690a36 0x1fc24846458e7e)) (q (w 0x7440f687fd17f2 0x2ad42d387dd10ce 0x13cc31a886b160a 0x1874312840f10ee) (w 0x1cbe658851b10de 0x7443ee87a310c5 0x21ac2d38547040a 0x5623d1c5750af6))))) (q (q (q (q (w 0x42c1c1803b01f6 0xca428c877b0db6 0x198426284cf0992 0x1c5c36082190cbe) (w 0x1f745ce87770ef2 0x21bc55a854708be 0x146c436881b10ca 0x19a434d86970536)) (q (w 0x1f7424d8bc08077 0x32cc3de87fd03c2 0x21ac43186590616 0x1e8c34d803b078a) (w 0x1c5436687b313b2 0x1a043d087970f32 0x2acc2f382d50b86 0x1cbc334864f0caa))) (q (q (w 0x32c428d886f0cfa 0xee43088770c6e 0xec43a88171879 0x18cc4be403b90de) (w 0x17cc65988710ffa 0x18343aa864f0b32 0x15ec24484910e7e 0x17cc42a415990ee)) (q (w 0x21ac2a78abb18a6 0x219c28d886f02b2 0x2e9424841598076 0x1ecc32f85ad0bca) (w 0x2acc2f386810f2e 0x1cbc334864f0caa 0x219c265815910ea 0x146c43788770076)))) (q (q (q (w 0x321201dc8691962 0x153c433886b03b6 0x103c49987bd0a7e 0x115c309809d0ffa) (w 0x1244656887710d2 0x18c443888470912 0x21bc01d88730c5e 0x32c428d881b10ca)) (q (w 0x5662d68cae8077 0x28ea194c09505a1 0xbf41674659878a 0x21dc64b88608d83) (w 0xb5417d886303ca 0x1864167472f892a 0x2ac566872f0eef 0x12cc3de84af10d6))) (q (q (w 0x29da397c03b10d2 0x51409f881d18fa 0x26542ca88670a32 0x15ec2cb87551386) (w 0x1cbc423863310ee 0x125428d881b10ca 0x21a427584af10d6 0x32c401d84a5081e)) (q (w 0x78c64b459590de 0xbe42a988630fba 0x2184167893305aa 0x130c30c861310ee) (w 0xec24a8cb10b1e 0x211c249862f10e2 0x24e443484090c62 0x21bc2ca8873191a))))))) (q (q (q (q (q (q (w 0x42c5d485728e5f 0x72c0e684cb030a 0x21ac55a85a110ce 0x102422988690e5e) (w 0x21cc64689390926 0xec28d886f0b2a 0x1b5c54688608b2b 0x45426585050e86)) (q (w 0x14f42a888670fba 0x146c25889b10f7a 0x16543fe886f0076 0x63c63a85968e5f) (w 0x114c43b88610af6 0x21823bcc4950a36 0x16743b086d7128e 0x125425987bd03b6))) (q (q (w 0x18c404e88468ef7 0x1fc3bd88730986 0x32c428d87790926 0x21ac2ca87fd0076) (w 0xb3a3bcc4090e5e 0x63c500477b8c96 0x132c53485728f47 0x251c03f893892fb)) (q (w 0x2b843b086d710c2 0x129c43987bd03b6 0x146c437840f094a 0x16543fe803b1962) (w 0xee397886b0ef2 0x21a22cac631108d 0xbc4167403b8076 0x1de605184928e5f)))) (q (q (q (w 0x29de01d85db05a5 0x29dc30d8a87144d 0x21cc31788710516 0x270c5e94a778146) (w 0x7942ce8a878eaa 0x104416782fb10c6 0x2a1c2cb4b9d892a 0x31ca5d2c8770af6)) (q (w 0x1d542ce81d103b6 0x2e740348bd31386 0x104428d842310ce 0x125443480a30076) (w 0x12cc3de84af10d6 0x2a2c12b82d2973b 0x2e745e0c28b1753 0x28c001848f14ee))) (q (q (w 0x169c4354a7788ba 0x15bc0e881db0aea 0x1cec36b89f9128e 0x63c5e984cb0e86) (w 0x1ff43de886110d2 0x1e0403f80a10122 0x108c43384110a36 0x29dc423863310e2)) (q (w 0x2e944344b9d8076 0x2e7424a84af10d6 0x21c4439842310ce 0x29dc42386330c62) (w 0x29de01d84110a36 0x218a2cbc57b0b2d 0x19a45f286850702 0x154443988750fba))))) (q (q (q (q (w 0x21ac25785a11862 0x146c43784950b2e 0x218a5cec7970eaa 0x268e43a87dd1346) (w 0x153c2a8820503a2 0x1ef25d2c4f30b4e 0x1cac3fe849d1912 0x6140c7819308c2)) (q (w 0x15ec2cb856f0ada 0x13745ce8ba510d6 0x1c54265886d10ca 0x27e43a189c30eaa) (w 0x104428d8bd30e76 0x1b843fe4b9d8076 0x15bc0e88185031e 0x163c2bd855f1426))) (q (q (w 0x132c658881b10ca 0x219c5e9873b13f2 0x2e9601d84110a36 0x7440f689470ff9) (w 0x26c4247807f0b4e 0x115c5d2886b0b16 0x1d0c36b8b9d081e 0x109c433881d17a6)) (q (w 0x146c43788710846 0x29dc01d84111962 0x29de434886110ee 0x215431285451565) (w 0x2e744334ba5895e 0x21bc5d2840f156a 0x21a443088771962 0x29dc31788730b86)))) (q (q (q (w 0x2acc30e8634974b 0x18d643a8cb110de 0xf142f38a4b10c5 0x2764489869b0d02) (w 0x2ea43ab87590c1e 0x18d424a84870b2e 0x30f421288750cd2 0x21bc2078b9d10ce)) (q (w 0x218401d8cb10a36 0x211c31788730b86 0x21ac2bd8a770c66 0xee43b8869174a) (w 0x123c30d82c70ca9 0xec22b84a50c4a 0x18cc2d88873108e 0xee53b85c30c5e))) (q (q (w 0x165e5e984cb13f9 0x2aea31ac03505a5 0xb42423c54f18a6 0x7441f849fd85fa) (w 0x29de30786549497 0x12425cec3c517b1 0x13ac26b4ba58156 0x265e4cb856c89af)) (q (w 0x27ec2814be58b32 0x10142b249fb8ae6 0x21bc48645618ac2 0x243625885a68acb) (w 0xc14606c3a107e5 0xf3c1cd83ee98e7 0x31f617f895298eb 0x323617c859510e5)))))) (q (q (q (q (q (w 0xfba656cb931609 0x9cc57d4cb1879e 0xb4257dc0cd019e 0xf3c2b24cb3813a) (w 0x3940d94cb587a2 0x9bc12b40e5835e 0x25c048881c996f 0x32ee12282cc9973)) (q (w 0x6ac0d682ab00f9 0x1d544e18852997b 0xe6c1d08564997f 0xbb417f80ac9983) (w 0x122a661c009000a 0x1242245c425012e 0x1a2a662c425012e 0xc643304c4d989a))) (q (q (w 0x2b046368ac8998f 0x31b625584889583 0x33262888c6b0a2d 0x332e11582f11439) (w 0x1fa2536ca6d07bd 0x26ec1f04ccd86de 0x333e59985169377 0x87a668c1451065)) (q (w 0x24dc2484cd381da 0x109455b8acd126f 0x335e126836299ab 0x336610e821b05a5) (w 0x3356055814519a9 0x24824ddc36f1375 0x9bc12949218142 0x294266dc5dd0bca)))) (q (q (q (w 0xc641a74cdd8bda 0x33865a781c899bf 0x13ac28b4ce3827e 0xee2672c425156e) (w 0x4fc0e44a7d94fa 0x1f9409f87d899cf 0x33ae21185e499d3 0xd82676c42319b5)) (q (w 0x954116826b0646 0x333c28c4cef9856 0x33ce18c866299e3 0x186a67aca2111c5) (w 0x11d42614cf78b62 0x16f45cc88da99f3 0x24dc5864cfb8b76 0xc3249bc4231552))) (q (q (w 0xb46154cfd8966 0x1452680ccef19ff 0xb6c62e4d038ace 0x50c09e897a9a0b) (w 0x1d2e24a874a9a0f 0xd8c1af814319a5 0x342e52486989a13 0x177a548c41d1521)) (q (w 0x12ac2154d0d8be6 0x19a429c86ae9a1f 0x344e2c489b09a23 0x318268ac0a71459) (w 0x11042154d179446 0x346e19a83229a33 0x72a68ec43f0855 0x17f43274d1f832e))))) (q (q (q (q (w 0x348e09285049a43 0x225440081db0f81 0x349e0928af89a4b 0x34a617982ed000d) (w 0x221400580071041 0x4c405281cc9a57 0x87410d82cc9a5b 0x2f0a697c00b000e)) (q (w 0x2f0e16782cd00c6 0x34ba695c00d1a55 0x2c3a94d2f801a 0x2034006880d000e) (w 0x342e68586829a63 0x1c005800d1049 0x2944124d339132 0x27c05282289a6b))) (q (q (w 0x34d604f8d349a6f 0xda358c6b10d09 0x9ac1664d39884e 0x7bc5eb4d3b84e2) (w 0x10e021817a9a7b 0xb4a69fc0f106c9 0x7cc0e64d41850e 0x232c29c87e69a87)) (q (w 0x351e25a86569a8b 0x339a6a4c24b1855 0x27c0074ce7832a 0x333a6a5c0a50132) (w 0x73a555caab006a 0x92c1b24d4d814a 0x35462bd8b149a9f 0x27a26a9c4d3081d)))) (q (q (q (w 0x35560a3808d0126 0x340a678c02f19e1 0x340e201840909b2 0x19b442187a511d9) (w 0x1f4a6abc5b50cd2 0x1cf44294d598cd2 0x6b423e807c8e7b 0xe8c1f94d5b8352)) (q (w 0x28ae4e18a2a9abb 0x12de25b84bd081d 0x357e015803105a1 0x18cc3fd4d6199a6) (w 0x112c5b747fb901e 0x1a426b1c68d0d1e 0x19ec27a840516de 0x11c0bd4b6f9ac6))) (q (q (w 0x359e2f986509acb 0x24226b4c07f059d 0x12d42d14d6b8bfe 0x35be25f840e9adb) (w 0x334a487c2d5121d 0xd7c1b180a30152 0x13bc4d84d7185a2 0x35d622586069ae7)) (q (w 0x201a344c68904f2 0x2c344074d778af6 0x177a6bcc8110c5e 0x14b44134d7b8bf6) (w 0x18942fa840e904f 0x12c404e848e9afb 0x36061c9835e9aff 0x360e43a852d0fb9)))))))) (q (q (q (q (q (q (q (w 0x361600180351991 0x1a426c3c4470c0d 0x92c01b4d898726 0x33d26c5c0a50286) (w 0x1fa26c6c8d10a4a 0x235a6c7c5250a5a 0x36466c787f30a4e 0x364e45985390fc9)) (q (w 0xfca6cac5390fa9 0x34fc6014d97871e 0x111c42b4d3f827a 0x215e2d48adb0b4a) (w 0x111c301864d059d 0x366e26585729b33 0x36766c88d931179 0x1a626cfc33906bd))) (q (q (w 0x2c10d4da18f12 0x369603282cc9b47 0xc8a6d3c4ef09b1 0xd8c1af8da981da) (w 0xb341268a1c9b57 0x36b6115829f055a 0x36be1e883cf1a61 0x262a6d2cda505a1)) (q (w 0x34c26d8c403160a 0x34c26d9c3070602 0x345a6dac3a3073a 0x345e348868d09ea) (w 0x132c4298b710cc9 0x9d413782d09b6f 0x34646cc84909b73 0x146c3488d9c9b77)))) (q (q (q (w 0x16f42af868a9b7b 0x36fe20385c1081a 0x12a398c6e70e61 0x60401a8dc18886) (w 0x7944044dc38a2e 0x15924a5c94b0f6e 0x15926e2c3070602 0x26c26e3c2ff060a)) (q (w 0x16a26e4c5a70a7a 0x4140c14dcb956a 0x20726e6cc45073e 0x135a6e7c12b0262) (w 0x18462b44d78a16 0x2fee04e8bfa98af 0x3302683c1471a0d 0x252c6924cc18722))) (q (q (w 0x31d60fe8c749297 0x364a692c20718e5 0x4cc6e74d8f9b1e 0x1e0e00687829b27) (w 0x34f2255c4ab1a41 0xa1c3974d218262 0x34f60a48d4e8e5f 0x3142612c4451849)) (q (w 0x16fc6be4c51880e 0x1dfe204877e9a9f 0x1caa617c005185d 0x16f442b472b87f2) (w 0x358e5108d6290af 0x1e926bec2351b99 0x19ac6ab47a58b6a 0x37362a487289aaf))))) (q (q (q (q (w 0x305a665c2331995 0x2a2c6dd4c1783c6 0x435d808a9b77 0x22e4428d2a8003) (w 0x73235dca2b17a5 0x6546ad4a2b8062 0x34ae00483cf0202 0x356e01a85d9196d)) (q (w 0x34ba6e7c38907d9 0x2e326e8c38f0712 0x4f45774dd39576 0x2abc6878acc9bab) (w 0xc8c00282549a1f 0x376619a8dd79b56 0x376e2de85bf0ca1 0x17926eec33506c1))) (q (q (w 0x346c1ae4ddf890e 0x300a6f0c0050056 0x9346b14de3832a 0xd7c0768d1a9bcb) (w 0x114c4fd4d1b86c6 0x2f0a6f3c48f0822 0x30643034bc380d2 0x1bf41c246078bbe)) (q (w 0x375400643858db2 0x4f460e8c028db3 0x375604f8d1e8dfb 0x36aa6f4c1330391) (w 0x1c5c6034deb8492 0x7ac6584ded8d4a 0x2a460538a909bdf 0x86a3cac7950e7d)))) (q (q (q (w 0x33626f8cd090496 0x1a326f9c13d0286 0xc8c1ae4df58686 0x2a405187529bef) (w 0x37ee0548a609bf3 0x37f6346833906c1 0x33626ffcdaf07dd 0x34a40058e01801a)) (q (w 0x1d8a701c2ed05e6 0xbb4694800b001a 0x226c1c48e0585e6 0x343b34e0791b6) (w 0x238c704c0070016 0x38360a18c2a9c17 0x1a82707c13d1839 0x27b2708c00308ba))) (q (q (w 0x2ac6f88df31c1e 0x230442988b29c1f 0x385630e8cf69c27 0x22fa70bc22d0645) (w 0x28a42af4e198cd2 0x3876075814a9c37 0x27ba70fc2870599 0x310c6c44e21877e)) (q (w 0x2a3e1838a8e9c47 0x2ad2712c13b06c1 0x16ec6e84e278b16 0x238c33488e69ba3) (w 0x1d9c334899e9c53 0x38a4003800b001a 0x2c00682209c53 0x181a715c5bb000e)))))) (q (q (q (q (q (w 0x3410d4e2d849a 0x19ea718c00b1c5f 0x19a44784e3389de 0x360e6c188669c6b) (w 0x2b9271bc4f91581 0xd42484ae58152 0x19de27a86769c73 0xd8a71dc49f0b35)) (q (w 0x14340a64e3d8066 0x390603187529c7f 0x145428c843f1559 0x391629688529c87) (w 0xd8a54ec4111539 0x1a42723c02d0056 0x532223c447088a 0x3902724c5450ab2))) (q (q (w 0x4ec3ea4e418056 0x39360a083609c97 0x28ea727c24d06bd 0x17fc7114e518f12) (w 0x32ee1798cba9ca7 0x1a4272ac62f101d 0x17ec72bc68d1882 0x9cc0d34e598746)) (q (w 0x69e10583f30b4a 0x198272dc3a30d19 0xe747154da19b42 0xf7a72dc68d1cb6) (w 0x5146744a3d947a 0x50c3ec4ce989fe 0x18c44fb4e5d827a 0x2c00687d893ef)))) (q (q (q (w 0x397e3f680070fda 0x398600680070439 0x30a2731c31f06bd 0x1e343694e658be6) (w 0x1d8a734c6611ccf 0x376c6974e6b8c66 0x1f9454d88669cdb 0x49408987e49cdf)) (q (w 0x39ce31988b89ce3 0x231a73ac6330fdd 0x1c4194e778c66 0x1f273cc00b001a) (w 0x39ee0d981ad00be 0x21f263dc18f18f5 0x39f63ef87ff022a 0x39c43ee811510cd))) (q (q (w 0x74c0eb87c89cff 0x3a0e005800e9d03 0x1d8a73cc8d11cf1 0x2c0068e85800e) (w 0x12cc32b4e8791b6 0x3a2e305864e9d13 0xfc2746c12506a5 0x12cc3294e8f83ea)) (q (w 0xdbc0ea83dc9d23 0x3a562ba8a009d27 0x3a5e16d80851429 0x205a679c4cb19e5) (w 0x15a434d4e998baa 0x1e2c4ec83b90cc6 0x215c34845699336 0x215e0f985590d1e))))) (q (q (q (q (w 0x3a6e22480bb0095 0x17062e085bd0d15 0xb7e16e82df1139 0x2c12187c271061d) (w 0x151c45b8e9d8b16 0x1fbc0ea880e9d3f 0x3a8e17c83f09d43 0x1b02752cda51a11)) (q (w 0xbfc1f846c18132 0x3aa60f9896e9d4f 0x2e9a55ec2311579 0x15c25d3c9b1014e) (w 0x3ec0ae47bb8f76 0x219c73f8bbc82bb 0x63c04281ba9d57 0x81462e88909d5b))) (q (q (w 0x195c2d482d503a2 0x11065678441087e 0x1c3440286cf128d 0x1fc22081ed1162) (w 0x10fc2d481d1091e 0x22dc25a840f159e 0x3abe2c087208883 0x20f2758c6690d31)) (q (w 0x65c4bd483d8796 0x72a75acd2d1d67 0x16043914eb79d66 0x15ec45845818b06) (w 0x3abe2c18eae9d73 0x94475dc13706c5 0x2d961278b649d7b 0xdae1ba836b0d55)))) (q (q (q (w 0x6a275fc45316e5 0x6543704ec180de 0x331e70c8cc69d87 0x72a516c0971459) (w 0xa2c1674ec58132 0x3b267318daa9d8f 0xb3a765c57b0b35 0x92c1684ecd8146)) (q (w 0x65c56c4ecf8152 0x198451983b69da3 0x160c3d980e09da7 0x1c3429785350af6) (w 0x3861ee8bd91482 0x118421982991799 0x166c2cc869d09be 0x1d344c187a70ade))) (q (q (w 0xeec3dd87070dfe 0xf142bd818f194a 0x62c34f44df83ba 0x3b562f9868c8f77) (w 0x35ea76bc5590d1d 0x1b6c5ff4d7b848a 0x22c40c78b0e97ff 0x327c3b54ed988a6)) (q (w 0xee4663801f0432 0x1bfc3d9895114ce 0xf1441488a31366 0x18f45e6401f8632) (w 0xa64272843908d6 0x1a143418a3b0d32 0x1c343cb87a707b6 0x22f44e78e19003e))))))) (q (q (q (q (q (q (w 0x22441e288b51146 0x12c42d4401f90ce 0x12da656ccad1db7 0x3b762d485a50b12) (w 0x2a6276fccad0f89 0x2f64520851b0aea 0x3b7c4594ee19c32 0x22dc0e881dd03b2)) (q (w 0x299c1ee8e7f1dbf 0x1c0c37f898d0e1a 0x3b7c3f24ee390ce 0x63c4584edf83aa) (w 0xc641e28ee30772 0x3b8e448880510ce 0x3b9635080350925 0x124c3338d5b0d19))) (q (q (w 0x359c45d863d0d32 0xb3c30786191dca 0xf7c03f82d505a2 0x1b5438687a7128e) (w 0x63c1dc87070dfe 0x201476f83c51162 0x3b8c4e783670632 0x183e433889110fa)) (q (w 0x42c771c18513d9 0x26cc37f8a670772 0x79c4bc4ee58632 0x12545574ee7830a) (w 0x260c587859b08a6 0x3b9c1dc87070e9a 0x16a2773c8b10af6 0x1f92774c4af03e6)))) (q (q (q (w 0x1f144bd81df1d86 0x74404c80a5013e 0x3bb6034897a9dd7 0x2f1a777cd2d0fc9) (w 0x357c7764ef18256 0x1f92776c0eb059e 0x72c07581df1d6a 0x3ad677581d1039a)) (q (w 0xf141ee8ee50e19 0x22cc1e28ee69dcb 0x273c1b787e510ae 0xc644488ee506ce) (w 0x3bbc4bd485790ce 0xb4c533806906de 0x27cc3818239131a 0x42c0c280eb0772))) (q (q (w 0x74477581cd0396 0xf14307831910ae 0x183e43e88671122 0x380a42bc3d11055) (w 0x7f458083f10736 0x241c4a38e7f00fe 0x1fc64d4ee5916e 0x20aa64dc1bb0776)) (q (w 0xfc41f983d10742 0x3bbe03f82d09dcf 0x3b9e0fe8c751dcd 0x326a779c26b1055) (w 0x215a64dc6d70d6a 0x3bd61f88ad31aba 0x46c090805514dd 0x241c4a38b0f0b36))))) (q (q (q (q (w 0x1c1c36a874d1306 0x29be2bd818f0772 0x118426484330e55 0x15bc2cc859b00b6) (w 0x27e43aa83bd161e 0x3b9436886cf1336 0x22d42bd8a6f077e 0x63c43383191052)) (q (w 0x3bde7738e7e9dcb 0x31d417982ed1055 0x31d473f4ee79dce 0xee438386d5120e) (w 0xbb441588b1031e 0x3bdc4834ef985e6 0x63c1dc87070daa 0x3bde43e88670632))) (q (q (w 0x22c242bc3cf10ad 0xc644028ef91dee 0xfba77bc87d10ce 0x3aac4598367040a) (w 0x22c4773818f1dca 0x21f44028ef7077e 0x26740df4eab8c1e 0x1f9277bc3bb1dcb)) (q (w 0x1f1441581d318ea 0x3be617982f905da 0x39fc69d86ad14cd 0x219c18c8ee710ae) (w 0xd9c1f883bf10fa 0x7444028ef907e6 0x299a356c60f1d56 0x37bc0e683670216)))) (q (q (q (w 0x3b2a755c6fb03d6 0x18541694ecb893e 0x53c01980310bca 0x22cc0fc8add12be) (w 0x31d475587611d96 0x18bc45c80ab1162 0x1f1417d88bb0d5a 0xbcc176882b05f2)) (q (w 0x257e43e88670c1e 0x3bca56ec39d1bdd 0x2b4c05582d11512 0x7ac755c3f107e6) (w 0x257e4af86ad0c1e 0x37bc2f1839d1b0d 0x53c01980311bf6 0x31d40e581cd01d6))) (q (q (w 0x20ac31788b90156 0xbec17982ed1176 0x183c356895f03a2 0x744356860f1d56) (w 0x48434f460f92be 0x257e2518b048d5b 0x3aae0c7857b1321 0x32da773cb050b49)) (q (w 0x18bc45c4ef3805a 0x1e5c13186829df3 0x3bee4d885a284c7 0x251a339c4e30ce5) (w 0x1dac10c4d699ad2 0x351e2fe8d469dfb 0x3bfe60f854f0b49 0x3ada780c13114e9)))))) (q (q (q (q (q (w 0x79c0558ef11a5a 0x73477681ca9e07 0x3c1627b81b29ddb 0x27d2783c18513e9) (w 0x3c261ef870d0dfe 0x123a785c2fd0f89 0x1f9267cc8f919f2 0xd9c1bb83ef0416)) (q (w 0x2cb659686549e1b 0x8e42f38a6519bd 0x3c3e0f88c0c94cb 0x7a307c60f117d) (w 0x3ae45c7401f8c66 0x18c431988bb1172 0x187424a8b869e23 0x199c28d8699124a))) (q (q (w 0x22ec5018ed50d22 0x345c6b349259172 0x22e445b88bb1406 0x774788801e9e27) (w 0x22fc448884f1166 0x7c4024f15900a 0x2e1c3048b60803f 0x22e450184af108e)) (q (w 0x22dc31886331176 0x3c5400f8b61909e 0x22fc307884f10fa 0x8642c18718803f) (w 0x38452085350a5e 0x654759471997b2 0x1f943e28c891a42 0x1c62759c1e303ca)))) (q (q (q (w 0x22fc45a88a31c32 0xf14459884f0c66 0x25ea38cc87d117e 0x26c247845d1de2) (w 0x1f943e284b3145a 0x1c640e881e303ca 0x18c431988bb1172 0x273c38cc8b3109e)) (q (w 0x183c448801f117a 0x213c7598f109e2b 0x3c5e2f38e889e23 0x21f44598f111e29) (w 0x7c44888bf0c1e 0x146c2ba86ae803f 0x3b840e885a90b4e 0x224445e89cf1c32))) (q (q (w 0x168a357c4af117e 0x1abc5018847189e 0x18cc45d88b9095e 0x1abe42788b70c62) (w 0x1954511847b081d 0xf14357801e939f 0x21f445f860f1122 0x1abe4f8834e803f)) (q (w 0x2be24f8c8670632 0x244c5294f158632 0xedc2d687030bbe 0x219c70c83191da6) (w 0x213c31988b910fa 0x16ba529c8bd0c1e 0x8e45294f198a6a 0x251a4f8c87d13e2))))) (q (q (q (q (w 0x15a44584a538dae 0x386418c8cdf0dea 0x27c415e88bd117e 0x183c427887d10ce) (w 0x22408d86a693e3 0x26341618355010e 0x1c1438187690dd6 0xc6476983b70432)) (q (w 0x219c41488a31c32 0x183c427863310fa 0x8646634087917a 0x327c3c6876b0113) (w 0xd341db8ef70e06 0x21c11f82c10696 0x18cc43e88291146 0x20144f8860f109e))) (q (q (w 0x1a6a043c867117a 0x1ecc18e87a70b06 0x386466383191b42 0xdac3b5877d0432) (w 0x22d44f880870502 0x22cc43e88671052 0x213c3198631117e 0x3c52043c8bd0c1e)) (q (w 0x39fc3e28377010a 0x7440fe82010fca 0xb0a1a5c8bd10ce 0x3c6434146e98dd2) (w 0x331c3d987970d0a 0x1aac3b587750432 0xf243198829116a 0x1bae70c88bf078e)))) (q (q (q (w 0x1f14341830b1e2d 0x1ba44d980850f2e 0xc64375823b069e 0x7c433887d1c32) (w 0x18c445d88b3100a 0x21c45e860f109e 0xb0c1a681bc8dd3 0x331c3c886ed0dae)) (q (w 0x8643e2808503b6 0xdac1f5876b0616 0x20a445a86e906ce 0x18c445d88b310ce) (w 0xf241df88bd0c66 0x201445f80870696 0x21f4307884f003e 0x46c0908b908587))) (q (q (w 0x1b543c581bf198e 0x20a445186f90dea 0x4841ba8a50869b 0xd341aa8cdf0236) (w 0xaf414183b50762 0xf241e382c3057e 0x20a445a88a3010e 0x201445f886710fa)) (q (w 0x22f4307884f0c66 0x26cc13186ea810f 0xae415a8cdf0d5e 0xfca131c3191c32) (w 0xb5413183670696 0x21f443388bd010e 0x213c4598805003e 0xc2c74440878c1e)))))))))) (q (q (w 0x20a453788b084c7 0x76c4338319117e 0x18cc50182630f8a 0xa0e42786311176) (w 0x1e2c3b58667180d 0xd9c36886ab1daa 0x1f94737895b06e6 0xefc1e483c70ebe)) (q (w 0x1f140ed884f010a 0x22e418c88b304c6 0x22d441488bf10ce 0x22ec0438a030506) (w 0x213c43e86310c66 0x22cc402801f0c1e 0x10f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163421989087055435124835434502),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,117660630564950),(16,103375185313602399407587400),(20,569517707961641409315949715604),(28,693282995252667918627511648273),(29,14564114486),(33,65289410570967669760229511),(44,1425454),(67,1008923976490270806),(68,916182626901968753290778206263),(69,98967590600762),(112,1393961290849588103069511313695559298450915360),(114,990895282853142668),(172,1666456665086435410),(174,46528578015425499835378633176038653960),(211,8302007716804031750297),(264,80273610948643),(267,12618009843415447429145),(268,23757373539),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(283,136355079839911),(288,10847144907794660253702),(297,819750800968704134),(298,1035923583082487942),(299,1035927981128999046),(305,132506721984657),(318,70124486732194071539032209),(322,1342097980676988938),(326,95669055742090),(363,122105197422654854925770786),(364,13758750865),(366,1080943079768596527),(367,8855301942176215605295),(369,123616834470152191827386402),(373,2271877479334687806636249575604240),(391,8855301948225745174700),(398,1639371844329504812),(400,101716839293074),(401,12081062034),(402,12215279762),(404,792729752825897095),(407,114859759342597481028821024),(416,66498742218955219348422796),(437,123617129618052973334986786),(450,2028399433919380983149711151349784),(451,614054529363309102598229131288),(467,1121523315305160857),(473,4612231016111217016920),(492,931027628072796158036596424736),(493,11806479192865622130736),(506,8892199941622528737425),(512,14794739153262386675778),(523,1468229558448218118),(527,127008090284233),(544,4888617852183084681010288909795387),(547,136903225057464),(554,181424519471114),(571,1067478470241165512),(577,1020135434764016145685138858072),(581,968388282651123847),(589,127008023118029),(597,136905372827849),(602,1085492869623087313),(603,1026944424327389329),(605,1292586425275514912),(616,8412584596255030968459),(619,14564352151),(623,20771459311632247167015871874968403999),(638,73752592532275843088703636),(688,1117015867454570648),(690,819754099772031030),(692,126035128903311107432079410),(704,123315045737123898500644930),(714,100067235995702),(715,3394610785512998879258),(719,13960323214),(727,1621353595046060072),(728,1884387),(736,16711983320),(756,13872496542763753201752),(760,13282160193960348811304),(768,1117024664621465768),(769,1080992019110232232),(770,1117020816129196200),(771,9150666051479267508390),(775,117659959418966),(783,13651419377491885588578),(785,118211795427475),(788,124258572689581),(790,131957301805228),(794,896312544523829383),(800,1040449725516931219),(802,14057355783472813899863),(812,14020088512499308568635),(825,13724936103172250427444),(827,16645005529),(828,16645005492),(829,16443408564),(836,131957033476281),(841,1121520015226888345),(847,14351864145614343323654),(848,1035945575596540038),(849,14499438098204019736582),(850,14315123789751604543522),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(854,963137299869344482792256454666),(856,36574286124867380446691360),(857,1932097572630560800),(858,3547451),(859,37782916774058281973399612),(861,37783396384898949862441016),(862,3547409),(864,1085463728873529489),(868,3449113),(869,3514649),(870,3547417),(871,3383583),(874,3514655),(875,3547423),(876,68915560944106289157628051),(877,14647165183078376472610),(878,14499591248083033849922),(879,217710819328046),(880,720663361889706131),(882,247603725590029681966163705866),(883,3350827),(885,35559303298994903229552144498188214312),(887,118761685909639),(888,1035947225669828810),(889,37781330205429911982964758),(891,136905573990457),(893,3547447),(894,828762947488833683),(895,3383611),(896,864778549428609088),(900,1711498158918041660),(901,80273610948675),(906,3547457),(907,3187043),(908,554661821551382822333555679288),(909,215511796072494),(910,14647165200672710262850),(911,3187015),(912,14942313105852063088706),(913,15052993570294320398402),(914,3219811),(916,14497276105),(917,3689727158897085054986),(918,114362766680203),(919,132502896615566),(920,2711851),(921,10551929453568162258958),(923,14905428604010761609222),(924,1080982122029203630),(926,29319845736440270485192726),(927,15237947404190225203287),(928,3514711),(930,1085497268139204777),(931,2842911),(933,9530122315),(934,3514715),(937,711649014735487006),(941,1121502422705299616),(942,87971601793163),(945,1035908187906162790),(946,1080944184179867760),(947,1116972981198831736),(950,3383655),(951,1026942225639629000),(955,111612242813070),(956,111063963394187),(957,8892398111550401233038),(959,123708817064096),(960,13959807115),(961,1026919683100868776),(962,1035943925054292115),(963,13758505102),(964,3121523),(965,3416435),(966,3449203),(970,124829892846880321117552727),(973,1121528813870309581),(974,1085489020191482032),(977,12765561280206345822239),(978,2454431560583041301546289728946210),(980,37783396411922746716946464),(981,27808651491856696322809878),(985,3383667),(988,13872496542763148582935),(989,963137300016918435382201303046),(1004,684627416971264024),(1020,27808651527870649867649038),(1021,126455515430942),(1035,13960323270),(1036,132506453704913),(1038,819735405792378934),(1040,80273610948666),(1042,864771402066083904),(1043,4464634531228745654297),(1045,963869287847886934),(1047,80273610948698),(1049,1008886590141939808),(1050,7822338331537795268742),(1052,1950089428668399638),(1054,123617277192009961460531234),(1056,990879889623253131),(1058,98967590600828),(1059,9187564043776204480729),(1060,132505581207753),(1065,1540281106246066198),(1066,126458200195277),(1067,963876435814318166),(1068,1589806406348177440),(1146,126453434687504),(1147,125359158403281),(1148,13557637262),(1149,16108011694),(1150,2629919),(1151,1445673074652561430),(1152,9150621011629736509529),(1153,9150593972441799458873),(1154,9150666047626010296409),(1155,10551947470165694996502),(1156,1085495067505270953),(1157,1117015867454570701),(1158,123709823385745),(1159,1950155949793017888),(1160,1292568830941724704),(1161,3449209),(1162,3088705),(1163,36574286156377732283760672),(1164,1008859099196284955),(1165,9150593986187708997784),(1166,1026940026482163865),(1167,26599578134303431016497166),(1168,108862389870731),(1169,36574286124865180886564896),(1170,34714589156720683731425267107964218641476963762207),(1171,126450682552347),(1172,2892063),(1173,3088695),(1174,8855473062466563088465),(1175,8855148803293056737310),(1176,100617260548153),(1177,74962256293719262832951494),(1178,111063963148427),(1179,1040456872677785742),(1180,1026940026280788110),(1181,125358554357905),(1182,1026937276897755275),(1183,87971601735822),(1184,86441553801713007995387935),(1185,101167351095319),(1186,8412683683694915035271),(1187,10551947470165694996494),(1188,86441775180659589822799886),(1189,1008911880251637793),(1190,123708346867854),(1191,968374535870169230),(1192,11437526296992653131814),(1193,106114684657824),(1194,1085495067303862445),(1195,118211527385238),(1196,1085492868750647495),(1197,10551974489564368805902),(1198,2629947),(1199,1026944424662933657),(1200,88520954478656),(1201,132506990739681),(1202,12876277769596593307714),(1203,247617025508246573941046968386),(1204,1044962122311065775),(1205,19647258394216945615552526),(1206,1085481872359006368),(1207,1013424278857842841),(1208,37782916796576829731733536),(1209,132506252411040),(1210,106115489988767),(1211,968361891486441614),(1212,96218006151322),(1213,963850593868234838),(1214,7017939054247568540749851177074694),(1215,65289669010057027776749704),(1216,55314591967526261657600136),(1217,3514721),(1218,2892097),(1219,1445708812874547232),(1220,1085473625417785504),(1221,1085491219751575712),(1222,3449143),(1223,1896046233139855382),(1224,29319845686869884500394006),(1225,3121473),(1226,3383643),(1227,1589821252104241226),(1228,2842939),(1229,3416379),(1230,2580767),(1231,80273610948732),(1232,87421577379898),(1233,6490985149463174725240367836741664),(1234,127008023118026),(1235,123709823754400),(1236,29319845722916825407553568),(1237,716152614698401882),(1238,8264857497636577525856),(1239,1008893737302753326),(1240,125359426797777),(1241,3383607),(1242,36574286084320138514333728),(1243,1950094376806252576),(1244,2629943),(1245,19647073926779507122053142),(1246,2810167),(1247,3449175),(1248,2810143),(1249,3383639),(1250,3088727),(1251,1292563883072307222),(1252,1292563332980850710),(1253,8301904128513366237320),(1254,869298093920985248),(1255,72846193342493848220860592),(1256,1040432131183337622),(1257,1396148323769171990),(1258,9150593984536427307062),(1259,29319698144468883111936022),(1260,3416445),(1261,1085497268072095913),(1262,69823878667341090608521391),(1263,96768768688287),(1264,14315123807345938333762),(1265,96218408804491),(1266,7121267458605139001480),(1267,8855301946026721869968),(1268,824241204979908742),(1269,788217356300238987),(1270,96217939001494),(1271,1085473625686343855),(1273,18136064257745605194104854),(1274,1414163272303042586),(1275,716155913233113112),(1276,3416411),(1277,27506309415048039130251290),(1278,1085463728604979342),(1279,1121524408642306150),(1280,1558296054712688666),(1282,1085494517078286505),(1283,7674737343057508827270),(1284,1013422627845570719),(1285,1085473625686253728),(1286,1040432130981970062),(1287,68917073707744515891708064),(1288,105558955417664),(1289,2069045967748743301938436611784736),(1290,19647110820264355939139598),(1291,8892375595203209781421),(1292,972895731307430035),(1293,8486322025257252348046),(1294,74962293209726508034556072),(1295,16443138194),(1296,16711983288),(1297,132505715417264),(1298,8855446081007416115342),(1299,131957301846188),(1300,1080987070167130256),(1301,752189109372567687),(1302,127007552839815),(1303,1116994424628682904),(1304,11806208971939372072977),(1305,3039547),(1306,3039553),(1307,118208171557017),(1308,1116998273120780461),(1309,1711436585998450748),(1310,37783396389389903293972512),(1311,1715907196183052320),(1312,37783211921949166198521888),(1313,2842935),(1314,3039543),(1315,13288718417),(1316,3121529),(1317,106115489988641),(1318,19647258443769736931311642),(1319,2028448957264014187361744988487686),(1320,2028404384168011861222355525255174),(1321,15975290227836303171598),(1322,1693419986251063352),(1323,13872496542762679066649),(1324,136350046003230),(1325,455615435328185125307208048783),(1326,977373487780929670),(1327,1860017436120989718),(1328,114359343890567),(1329,1666400589724663858),(1330,70426090750056705800208439),(1331,1396148323836420118),(1332,2804242887868810346502),(1333,1116976274834137143),(1334,19647258443765338347929626),(1336,1414162722278686746),(1337,1418702609883824188),(1338,87971601760391),(1339,132505111232683),(1340,11806461178466844147744),(1341,96216797241383),(1342,18136064262251954405949466),(1343,7084261359569871495198),(1344,1666385743700254775),(1345,94018982895755),(1346,68916704763853643288092819),(1347,1589820702147141702),(1348,103915594293390),(1349,96218677321870),(1350,86441553675596823252877329),(1351,1085473625686335657),(1352,132504641331335),(1353,1085497268072218825),(1354,12987052816778589241376),(1355,1103507267192979656),(1356,132506252443864),(1357,16926990841650492131713038),(1358,1040455769877454919),(1359,1080959577744744497),(1360,9150449786876590481433),(1361,8412728725739308417174),(1362,123709488177302),(1363,8412728725738905755798),(1364,127008023068814),(1365,968365739173101703),(1366,1026942225639637192),(1367,114362766712991),(1368,9530122311),(1369,74962293209726508034818248),(1370,1026944424662982860),(1371,118211594076295),(1372,123709823778975),(1373,1121521666642092236),(1374,1116998273120706712),(1375,8412728725738905714838),(1376,75264487744119319828267208),(1377,13872496542762007986201),(1378,13872514559909296537625),(1379,14832787602),(1380,75264635363109006095352008),(1381,96218408665227),(1382,111063963394207),(1383,132506252296390),(1384,8486326530506415587462),(1385,106115020226720),(1386,74960522106096258303393944),(1387,136904768684244),(1388,720663361889640587),(1389,123709555318944),(1390,136902151151775),(1391,106115221528736),(1392,12987016787981636993041),(1393,87971601760395),(1394,127007150432391),(1395,1292581477406097430),(1396,1292586425544015904),(1397,10551929440923711389721),(1398,15235342503),(1399,828762948898046099),(1400,227808473500905415388657041430),(1401,127007620407462),(1402,1292566082363932698),(1403,1121520016703504534),(1404,16926990841650492131688462),(1405,62871485144761566481203340),(1406,109413823348873),(1407,1121528813870252208),(1408,106115490054297),(1409,819690870403457078),(1410,1026944424662892697),(1411,132505110650929),(1412,7626978365443625745080110658355225),(1413,29319698112917294823981070),(1414,127008023134358),(1415,12765709902292852490266),(1416,7674737343058112921744),(1417,13959913611),(1418,29319845736440270149648410),(1419,190773052850258),(1420,900821639964467334),(1421,127008022642771),(1422,16926990841650492131721238),(1423,29319698112917294823981078),(1424,87971601793169),(1425,1085494518957400233),(1426,127008761110663),(1427,55616491349509745386070151),(1428,309517654212968340240143351840),(1429,309517654397557380915957006361),(1430,106394364519677170971017248),(1431,1589839395724034140),(1432,127558852468871),(1433,14564352146),(1434,127008090284179),(1435,87421510336545),(1436,118761685926023),(1437,13557612625),(1438,13556654151),(1439,1035945575999684808),(1440,1693455172837998696),(1441,111060809007239),(1442,106114684551225),(1443,1049444827861950624),(1444,132506252296327),(1445,123709823778849),(1446,1950088878576943126),(1447,127008022683795),(1448,1585386372356341792),(1449,616567892894588977933727752392),(1450,8486331036855090659496),(1451,74962256293719262833090758),(1452,10551929453568162258970),(1453,824256049930616982),(1454,10588976081698453446681),(1455,950360688727310483),(1456,9187491976283474477142),(1457,1044962122311065769),(1458,127008761045127),(1459,1121530463808970968),(1460,114362498211975),(1461,1040449725516931207),(1462,1855549574715605080),(1463,75264487744119317680521383),(1464,3039575),(1465,12765561280205473407007),(1466,11437373169657520209951),(1467,544755279439118142566552436874),(1468,1697892797673570336),(1469,106114683740217),(1470,123709354016928),(1471,132506990280809),(1472,1693481561117065304),(1473,1585381974309797920),(1474,127008090284242),(1475,1121528814205984976),(1476,8117526762517261607052),(1477,36574286084320138514137113),(1478,1121530462130938039),(1479,5050916748228279694518374927654944),(1480,30831261152755906758393862),(1481,15101173905),(1482,36573843362462369216593952),(1483,596758433233301074223644999712),(1484,127558852821207),(1485,136904701657289),(1486,37783396371375504717447200),(1487,100615380738099),(1488,1121515068766748853),(1489,828762948696940713),(1490,114362498277535),(1491,8412728724089436627079),(1492,8486322025257252274310),(1493,27808651554922487624187926),(1494,36573400654127492019470361),(1495,125359426871496),(1496,3039579),(1497,8412683683694915084441),(1498,1292583676697788442),(1499,132505111232685),(1500,188189554585013794579136241670),(1501,12618482751613226860566),(1502,17833722122367609568706582),(1503,4280086028447740739658),(1504,8486322025255373201542),(1505,792729752087707787),(1506,118761685434451),(1507,720663361621221518),(1508,72846340947973834312122568),(1509,136903694680181),(1510,277331515718236839119298248748),(1511,277331515718236839119298248765),(1512,1666395640714379335),(1513,1540281106246066246),(1514,27808651550416138681237526),(1515,720663361621205127),(1516,37783396371375504784556064),(1517,36574286079816538886766617),(1518,10551929440373620023313),(1519,1013428124329910414),(1520,4021727996733640753158),(1521,72542670448848202592682128),(1522,29319845736440270149992480),(1523,114857140314784724117061689),(1524,106115490046105),(1525,66498742345067554189541516),(1526,1715924790516842528),(1527,972895731106177177),(1528,203424885522482),(1529,75264524597069023152832717),(1530,11806353092076122865689),(1531,11806461196059701379097),(1532,27506309415020548453507086),(1533,80274080784430),(1534,118761685942470),(1535,277331515718200797126260490274),(1536,1085494518957662409),(1537,824246703410593939),(1538,1085473625686147217),(1539,1666526483470663730),(1540,3394610784962370650134),(1541,2213875031462281166870),(1542,869291496448458905),(1543,7969961830323932283026),(1544,1085473625417711761),(1545,132504104665233),(1546,62871706699349633019265160),(1547,4464548965583463874585),(1548,127008761258150),(1549,1040450275608289415),(1550,828762947153215635),(1551,8892357587952868163744),(1552,8892357587952868188320),(1553,203424885801042),(1554,14430118089),(1555,1121502422705299632),(1556,8560329705972183711912),(1557,100616455241874),(1558,1040432129304051847),(1559,127005875232903),(1560,1121521666642092241),(1561,1950160347839463456),(1562,1121523865061171369),(1563,27808651550401292455370778),(1564,9187473962985214902432),(1565,9187564044325960188108),(1566,1121521666105204940),(1567,95669055742107),(1568,16443449524),(1569,1121523865128206516),(1570,1121521666105114777),(1571,240186967199489069562191888409),(1572,1121502421899804825),(1573,824246703410585742),(1574,1121523865866707160),(1575,9187564043226448634072),(1576,136905372664009),(1577,8892375604000980631757),(1578,87971601760401),(1579,111611974123661),(1580,1121523865061171353),(1581,11806479192865622130720),(1582,11806479192865622065184),(1583,1121521666038046921),(1584,1085497817626738888),(1585,16443408573),(1586,1121523315305275561),(1587,65288783422205408773849233),(1588,7084346957107501006992),(1589,116009685147786),(1590,132504708784326),(1591,75264229494205337832972438),(1592,309514329630174497402702397472),(1593,869287647553724561),(1594,12953493657),(1595,118761685434503),(1596,1445708812606111776),(1597,86441553675610017862246425),(1598,106114483224721),(1599,1932097572362125344),(1600,1121530462130856089),(1601,6494033124651959435400),(1602,2535553769544281850010258850988064),(1603,819742553758810166),(1604,10671571089),(1605,1013428126947156118),(1606,8855306450176104865846),(1607,972895731307503763),(1608,9150404751430072582169),(1609,74960116147105199498666038),(1610,11584893080700599877643),(1611,309514329630138468605683433504),(1612,869290946491195534),(1613,1072109273213833035960054702106),(1614,1026938922607952007),(1615,123615100291544634567647238),(1616,11806479223652350337056),(1617,117269494144196338226946082),(1618,37781330205425513064038426),(1619,122407096840658888262115334),(1620,1026944424595816648),(1621,11806208973589042167833),(1622,1026944420837269649),(1623,1666400589724794962),(1624,106115221594272),(1625,96768768655505),(1626,869298644146520118),(1627,1049465169229701254),(1628,819735406262214710),(1629,1040437628540108969),(1630,66498447071047290813808778),(1631,1589820702147141654),(1632,869296444452053046),(1633,7121240444704291709071),(1634,118211459817607),(1635,111833534065806183101849655),(1636,972895730300936330),(1637,9150670557827942441133),(1638,8264825944946160115767),(1639,968389931650171026),(1640,67707778714526292569571424),(1641,98416425255046),(1642,1026938924285812871),(1643,1040432681274695830),(1644,788210208669253766),(1645,8523413684433464967302),(1646,164714113796514690470278985388312387207174),(1647,1396148323836420134),(1648,8523364123945299263635),(1649,1040449722161291411),(1650,118211795402887),(1651,118208238706835),(1652,7932816107608877383704),(1653,127008761372838),(1654,8523413693779313803398),(1655,8486326528305781686406),(1656,968356393055805575),(1657,13651113082135461191735),(1658,15369437304),(1659,129757808771242),(1660,8855446083206707806350),(1661,15369691238),(1662,72845492235592665281167528),(1663,824241204979949703),(1664,8486326528305781686415),(1665,74961665925838660739186834),(1666,96718677547955175890878481),(1667,824246153117778006),(1668,828762947891486858),(1669,37783396497499936803749944),(1670,1121528813870399654),(1671,72846267097936696846835846),(1672,37783396411922744837865497),(1673,125359426871505),(1674,127007552954503),(1675,75264524669134864467296432),(1676,1049465171377447046),(1677,103916198355110),(1678,1035947225669755014),(1679,87971601694859),(1680,87421443252359),(1681,12617969311018801094687),(1682,106114214731921),(1683,26296202859679909463449614),(1684,8412584591307564245127),(1685,58337349292467648046719120),(1686,788217906391621767),(1687,8412526042313250930856),(1688,810742502202261534),(1689,864790096045736000),(1690,7084337941660231131200),(1691,815247750492995727),(1692,8523143442064859005063),(1693,101716571013289),(1694,968374537145409671),(1695,824250002012627091),(1696,96218878623886),(1697,1013397337601654926),(1698,1116976276981891161),(1699,75264524628598618456662192),(1700,824254949143756935),(1701,788217355763310608),(1702,788217356300238983),(1703,1085497817962438868),(1704,37782510941183411468107802),(1705,8412683687543608770707),(1706,7932924197847889485967),(1707,69517699266885901120716844),(1708,79172958330896),(1709,128106460790951),(1710,1121502421899878560),(1711,96768768532615),(1712,806241102067851402),(1713,9187577558973266985127),(1714,65289410570967669760229521),(1715,1121528814205984944),(1716,708154901664426648692720926751),(1717,1121528812326559913),(1718,8892357587952868196564),(1719,8892357580805304320145),(1720,828762948562706598),(1721,1103507268132561105),(1722,1117024664621359272),(1723,711637467111596062),(1724,8855405544759794778142),(1725,1121523315976298665),(1726,9187397382547881271432),(1727,123708615549073),(1728,1121502422369714342),(1729,9150548930945954291766),(1730,118761685573767),(1731,1117024664621293736),(1732,1121523865061171383),(1733,7305734908138730094727),(1734,1031447472318914647),(1735,1008923974476701785),(1736,1117015863091470423),(1737,716156463526002742),(1738,5829855740962542395422),(1739,869295345208991904),(1740,70428415436174596618125454),(1741,1558295504688332826),(1742,1117015867252736089),(1743,1103483076057931942),(1745,68915413320611904489668742),(1746,96768768655499),(1747,16443400338),(1748,12081062039),(1749,101167352152230),(1750,614091105678746976315996758189),(1751,869298643206914078),(1752,8892357587951592669337),(1753,8892199937224012447774),(1754,9187347845151808798750),(1755,3615971714397513334806),(1756,128104850071694),(1757,70428415458692594754764934),(1758,8560298174177856389209),(1759,1121522216330772632),(1760,896308694488260742),(1761,4381532844222440085561630317002896),(1762,8892199938323725557814),(1763,7121262966551994310710),(1764,8412728728488557338784),(1765,8412728725739174199456),(1766,16711868617),(1767,869298094457921712),(1768,68613661539609205741576364),(1769,75264635309063060177035447),(1770,96218006151307),(1771,69520023853918002529812648),(1772,69520208325863988520140968),(1773,16175112368),(1774,851281496925184150),(1775,1040455772763635855),(1776,6973698022810101866631),(1777,100616052662419),(1778,75264635363083714307678375),(1779,515043205641529215043431448602),(1780,824246703410593945),(1781,1040432681274736809),(1782,7504778786271530248286716805054498),(1783,106115221594271),(1784,6789226074074862731402),(1785,6752296548333794738314),(1786,1121523863249158325),(1787,6789226076824111595666),(1788,788216806007496734),(1789,114360954577031),(1790,9187523484988258820246),(1791,7121271967153038540830),(1792,564555066033151200969620537478),(1793,8412584591307564245134),(1794,69521647212432485109850214),(1795,69520060747404500412448832),(1796,9150611980242568675448),(1797,1116991675178483832),(1798,824250001945411719),(1799,828762948495466634),(1800,126458199654539),(1801,12618581870388051640342),(1802,126457394577517),(1803,12013871250),(1804,117655865303126),(1805,594278926709731764407953981584),(1806,6715326496793754263686),(1807,96768768712870),(1808,1085473625417834557),(1809,9187523489936128270516),(1810,968375087236792473),(1811,1026944424931434711),(1812,1116991675178483829),(1813,124806650757288),(1814,74962256293718160435437736),(1815,68915413320611904489603206),(1816,8412526040113757872262),(1817,16443400372),(1818,131949516464240),(1819,616568195126043881590753001672),(1820,114360417632391),(1821,12987016787981905428497),(1822,896317493198766215),(1823,65591568229887283272237190),(1824,5829869268257387700254),(1825,8412710711340798935190),(1826,12618117932005862875158),(1827,101167351849095),(1828,75263934283211826116313222),(1829,7932924197298468274200),(1830,968375087236792467),(1831,1040432681274720431),(1832,1670904189352116284),(1833,75264524470950089563996329),(1834,126454441320478),(1835,136904768422068),(1836,1121523313761747113),(1837,9187577554575019221164),(1838,6752224486891466080280),(1839,810742502202212376),(1840,8412526040113959207050),(1841,828762948898177171),(1842,75264524642109965081100456),(1843,3039519),(1844,157787704016946),(1845,1035908187906162735),(1846,8892141388229699272872),(1848,963853886832238615),(1849,126458199195695),(1850,126454038126616),(1851,15435776047),(1852,1008905284121591904),(1853,66498447197157976790171792),(1854,963857191876902935),(1855,963870386016215063),(1856,1008885483583037465),(1857,564555065922452710034360025104),(1858,569521333484595538356677460070),(1859,1035926881885814886),(1860,132506721845393),(1861,1085495068780527819),(1862,11437373169657520111647),(1863,869298093987979409),(1864,1085497268139065489),(1865,11806208974138932191257),(1866,1558366973212680218),(1867,19647110815760756311769105),(1868,1049465722005749965),(1869,941344690694856838),(1870,1026944424931434649),(1871,1013431426757107798),(1872,8486213926217247629345),(1873,869298093920878737),(1874,6789226074625692450975),(1875,869298093786661009),(1876,1013424278857834649),(1877,309514329630138465305336471574),(1878,86441553675605619815735313),(1879,122408351372412926619615298),(1880,1711436585998581820),(1881,7895922589220525842465),(1882,64683988425928083304095761),(1883,64683435023638862534590550),(1884,963839046244343894),(1885,828762947891437703),(1886,1040432681274515591),(1887,12766061180315008196639),(1888,6936696432327499325579),(1889,87971601784979),(1890,788217906391629969),(1891,96768768458891),(1892,101167352037523),(1893,106390084321065885076029457),(1894,96768768688267),(1895,100617126535303),(1896,87971601719435),(1898,1121530463808970936),(1899,1121530462734844057),(1900,856719192206773630102625804319),(1901,123709554950289),(1902,1026944424595423377),(1903,963817603619627039),(1904,40047557445057532507577701784839716896),(1905,96217938968603),(1906,1418650926796947470),(1907,8412728728487684472985),(1908,1085491219751231641),(1909,64683988425959420795035681),(1910,64684025391514513000480854),(1911,96768768655375),(1912,720663361822548110),(1913,1049465169229701263),(1914,9187442425142298542166),(1915,18136064199188363872485390),(1916,126458199416918),(1917,1026944424864317652),(1918,27381252195),(1919,9187564041576979857568),(1920,87971601784967),(1921,963866538196279382),(1922,8117544790661948244108),(1923,1414215499172503607),(1924,19647258443769187041280026),(1925,8892294511166784978960),(1926,557137702331060462073510567991),(1927,869291496448450713),(1928,5050849882240219859175616639672379),(1929,75263528306233309789995094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2360768,get4 s2360768 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2360768 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0e1ba823b069d 0x1a94161c1870f75 0x193c28d8b808697 0x1a642ba861d1532) (w 0x1bfc48987a71476 0xd3625783b70e06 0x106c7458b110bc1 0x158c220830b0bea)) (q (w 0x169c74f858b139e 0x22dc1028b7d0b52 0x12bc31988b9117e 0x2d8442786311176) (w 0xec608d86ac86e7 0x21a1dac301176d 0x7c307887d06e6 0x295c4958a66810f))) (q (q (w 0x4ac3f2837386ee 0x42c01580a112f6 0x1baa220c1c90396 0x3ae451d83c906d6) (w 0xa0c66382190ed6 0x1bfc4c6878d0f4e 0x22fc41488b50e06 0x120a356c6330632)) (q (w 0x22c41cd89b31b3a 0xc041b3882b19be 0xaf41f883ef060e 0x1ab44fa83bd077e) (w 0x18c445d8441030a 0x38640f583191166 0x213c43388bf117a 0x7c043887d0c1e)))) (q (q (q (w 0x120e1ce83ee8883 0xc1c18088571056 0x1abe2bd869a8d5b 0x22ea356c6ad1de9) (w 0x7ac35686e98c62 0x21c307884f0882 0x2aec2d44441803e 0x16242c589b10d5b)) (q (w 0x16a42c58aba8dd7 0x1c5c10c46ed8b4e 0xa0c66386a50e0b 0x20ac37d87b3064e) (w 0xc1c18087b10f4e 0xa042ba89cf1476 0x25cc1a68b7d0b4e 0x22d431888bb095e))) (q (q (w 0x22fc18c8829116e 0x219c31981f91c32 0x12d445d434d917a 0x16a435585890bde) (w 0x86428d876b0b4a 0x1e5c66386850d06 0x337c37a89b30f16 0xf2441488b7116a)) (q (w 0x3c340fc8633078e 0x17be45f8e19077e 0x1a1434184390b5d 0x386404487b30f2e) (w 0x8ec355876b0eea 0xf1c78686330bde 0x22f41a683bf0792 0x219c45f8829116a))))) (q (q (q (q (w 0x7c043844116c2 0x7e307884f10fa 0x86433086730cc9 0x1a9435587170f26) (w 0x2265798a92810f 0x169a1a6c631109d 0x2012220c1f70982 0x83448645ef9cfe)) (q (w 0x19ce27989ce8c1f 0x195a3afc51b0b45 0x171410c4793895e 0x244c75786830ed2) (w 0x2f6407087110a6a 0x3860ee83dd1482 0x1f946ce81e317b1 0x20123ddc8bd1166))) (q (q (w 0x22cc1e280e11e06 0x1c6445188b510fa 0x386407088050f76 0xf1445988b51146) (w 0x38645e887d117e 0x28f43d882d51935 0xf142bd818f1476 0x22f443e88b103ba)) (q (w 0xad451e47199166 0x7741e2857b09be 0x1c6442788b10c62 0x21f445988b51146) (w 0xad41db4719917a 0x3acc1b08a3d062a 0x1ec435a8f03109e 0x20140998eb91476)))) (q (q (q (w 0xd9c1c087e50e32 0x22cc00f88bd01c2 0x38643e88bf078a 0x1c661c683971055) (w 0x195432b862b1875 0x1eee25c8d6e8c57 0x187459648678c56 0x1c4c4ec89830d3a)) (q (w 0x65c6f8492b8e1e 0x20c06e8a6893e3 0x1a741dc846900b6 0x137c4a3890716e6) (w 0x22c42bd818f192e 0x1b3c37f899513b2 0xf7c3e2870d0e1e 0x22d445182d505fa))) (q (q (w 0x22fc1e288b31052 0x24aa414c63710fa 0x24ae1e288b31d72 0x1ec476c8e150d39) (w 0x137c64d827f0e9e 0x228c458857b031e 0x170c1e288b3116a 0x24ac1ee83671e26)) (q (w 0x21f445f83c51052 0x137e31b884f01c2 0x343a3b9ceaf0ee5 0xc4f1824d08ba) (w 0xbdc38c86d91be2 0x7c07088b705e2 0x22d614389de9053 0x1b6469b8ec71be1)))))) (q (q (q (q (q (w 0x1c6475282431056 0x38445b8829116a 0x213c26f8805003e 0x1f1476588b089bf) (w 0x3be236cc8b305de 0x1b641668829849a 0xf7414387131306 0x22fc1e283670e32)) (q (w 0x7c42780e110fa 0x241a36cc4df1176 0x335c45888b58216 0x7c43e862f1172) (w 0x1fc13f8a0c9257 0x24ae367892a9407 0x22fc1e283df0e1a 0x3ae434e4a3d90fa))) (q (q (w 0x28f449587a70c7a 0x22fc1e288b30db2 0x137c45d884f10fa 0x24ae03b80ce8db3) (w 0x125404c81e905de 0x260c765859b0f8a 0xd9c38c83dd0e26 0x38443e83c5003e)) (q (w 0x28f645f88b30af6 0x1254557845d1c1d 0x7c458887d192e 0x3a92534c8bf1166) (w 0x28f453482d51052 0x7c36c88051162 0x137e26f88bb109e 0x335c1af8da51ac1)))) (q (q (q (w 0x3ab445846d9849a 0x7c38c83030f8a 0x1b3c40284df01c2 0xf1416a83df0e1a) (w 0x20a6448887d117e 0x260c41486331249 0xf7c387871313b2 0x22fc1e288b305aa)) (q (w 0x224426f80e110fa 0x39ca414c8bb100a 0x7c38c86271ace 0x18cc789471981c2) (w 0x38445d88290e32 0x137c318889109be 0x137c1588f111122 0x38445f88b310fa))) (q (q (w 0x27c40e244df9122 0x71609980991de2 0x1c666b1833916dd 0x1f141cc81c51e21) (w 0x78c0f288050fca 0x38426f81d103ba 0x224400f887d117e 0x280c1dd40e19166)) (q (w 0xee20e2c18f128e 0x1b3c37f89071286 0x137e0c783df0e1a 0x2d8a414c12d12f5) (w 0x12fc549492584f2 0x17d425f86569287 0x17e42ad8690897f 0x90c6d5455b8732))))) (q (q (q (q (w 0x7fc582897293e3 0x215477083810fca 0xf1407088b7095e 0xd7a501c89110fa) (w 0x22fa51ec3350676 0x18bc45d4a039406 0x280e45e88b91406 0x20141b289e31a0d)) (q (w 0x21f42b481c5062a 0x1b3c387801f049a 0x1b622b4c70d0dfe 0x31741ee82d506ce) (w 0x15a44584a69878a 0x29a445e88bf1c32 0x21f445f83c51406 0x15a6427801f1122))) (q (q (w 0x169c1c081ff0fc9 0x28ec2ba84af1dc2 0x280e1e2870f13b2 0x195c1048b7d1a9d) (w 0xe0426087e50caa 0x34141ee82d50f8a 0x22ec1e28a0318ba 0x22fc0708e730c62)) (q (w 0x15a445e889110fa 0x2df44e785a88413 0x2aec6288ca88ad3 0x82445b84af10aa) (w 0x313454c49cf81c2 0x273c423c5f3108e 0x82610480e1116e 0x378c61789e312f5)))) (q (q (q (w 0x22c40e2880503da 0x29a438686cf0dfe 0x22ec31788b9049a 0x22fc1e280e10412) (w 0x71600f889110fa 0x71442782090dd1 0x8260998d42838b 0x3c2a4e7cabb0b49)) (q (w 0x314c5824a039d6a 0x1a041c085e70fca 0x1eb438a891307b6 0x22dc70c869b0f62) (w 0x22f428d88bf078a 0x25cc5be857510fa 0x3840e884af0b4e 0x2aea534c891038a))) (q (q (w 0x12bc2d38a6917e6 0x74407088b712e6 0x77c3f24a69838a 0x169460f87c50aa2) (w 0x20140e888b70882 0x280c77644419dbe 0x3b7c40281d11dd6 0x162425a86ec9407)) (q (w 0x1f142608568896b 0x1104501884f05b6 0x29a416a81d1116e 0x38644880e1038a) (w 0x7340e581971a0d 0x3b7c40281d11dd6 0x7c44881c5069a 0x3ab2070c0e11176))))))) (q (q (q (q (q (q (w 0x19420e2c57b15d2 0x3a9c415434d9a2e 0x3841c4838f10ae 0xc1442b4441803e) (w 0x38422083ef07e6 0x17cc17d8b548883 0xdc41ee45698726 0x280e2658a62909f)) (q (w 0x29a6479857b1195 0x198a537c2db14f1 0x2a416946638996 0x2bce2fb8e8894f3) (w 0xb5c39084690d39 0xfec28442d786d2 0xb4402c4b2d87ee 0x1fc11c82b716c3))) (q (q (w 0x17fc32b42b785aa 0x2e06166805896c7 0xdb45dbc2e507c1 0x4944e38b5897e7) (w 0x30de2bd8c36938f 0x297e386812514bd 0x23b2545c0a31515 0x2144b54c3b8c66)) (q (w 0xab41528d66989b 0x313616d8c4c98a7 0x166264dc9ef00b1 0x113c0254cc78a4a) (w 0x343e3188058889f 0x178a68bc6311021 0x149c3f04d4f8bf6 0x13cc225855e9ac3)))) (q (q (q (w 0x1cf26b7c68f0d1a 0xc2432b4da18af6 0xb3a70ac4b30bfe 0x18c43f84e1985de) (w 0x29ac64887dc9cdf 0x29ac55087e09923 0x39fc08c87d49543 0x283402c4e7389fe)) (q (w 0xbd412182d09d17 0x39860058e609d3f 0x2272752c39f0d1d 0x9a46144ea78c62) (w 0x4a435186c49d5f 0x105e39384169d67 0x2f4a393c3671461 0xdc43de4eb58822))) (q (q (w 0x86c1af4eb98fa2 0x1f4c2bd87c69d8f 0x35de6bb88149da7 0x30da76cc5750361) (w 0xaf41de4c37831e 0xf7a770c3551dbf 0x266c38683bb056a 0x33ca775c6d10d9e)) (q (w 0x234a519c9f51466 0xafc1dd4eed8c66 0xaec15f8ca49deb 0xf140c78eeb128e) (w 0x16e42da8680994b 0x2d462bd8b509dd7 0x21a2781c5f30d21 0x1a92785c8b1024a))))) (q (q (q (q (w 0x2f3a132c69f04ca 0x2f3e34b869b08d2 0x1d0a786c627170d 0xc0c4954b4d969a) (w 0x1b4c15c898e9257 0x34e24c7c1bd142a 0xfc09b809704a2 0x1c0068e829a73)) (q (w 0xc00281989d07 0x24ae259892a9e23 0xaba789c57b11e1 0x63c4304f15877e) (w 0x3c6603c81aa9e2f 0x3b1a78dc10502f1 0x32944344ec7843e 0x319a78ec1dd10ee))) (q (q (w 0x1b140944c67872a 0x1b161848af28253 0x1d4a579c06f0199 0x14943434f1f825a) (w 0x19d47524f2186e2 0x15941b88e0a9e47 0x3c9e08381829e4b 0x5f2794c6311191)) (q (w 0x6ca795c553020e 0x18945c34f2d820e 0x1c00687649e5f 0x132c3324f318016) (w 0x3cd62d68f338632 0x1bfc79bc7a71475 0xf4c15581aa9e73 0x3cee25986548557)))) (q (q (q (w 0x29f24dbc9b70f21 0x64c3534a7d8632 0x18cc42541918322 0x18cc44d4f3d9136) (w 0x3d0636b81be9e7f 0x146c75a4f438f22 0x311440c8f2e9d6b 0xe642f986910aa6)) (q (w 0x3cbe15686508aa7 0xfc27a2c29d1cc1 0x251c40a4f47840e 0x8c41884f49911a) (w 0x81c6084f4b845a 0x1d8c31787649823 0x3d3e31887649e9b 0x2c027a8c63111a9))) (q (q (w 0x18cc4074f539b5e 0x3d5e31888de9eab 0x388a0e2c1db0389 0x75c3f04f5984ea) (w 0x78c3ea4f5b83ba 0x1c4174f5d83ba 0x2fe27afc00d0016 0x237c7984f61810a)) (q (w 0x232c0c7888a9e63 0x3d7e4628f5e9ec7 0x222a742c00b1d09 0x7843e24f658a72) (w 0x1f2c7414f678fca 0x3dae3a088529ed3 0x15ec47883b51089 0x16742cc8631092a)))))) (q (q (q (q (q (w 0x1efa1dac6cf0eaa 0x23ca7b6c1bd010a 0x1f7a7b7c7f50a72 0x2bac3da4f659eca) (w 0x3db27b8c18f1d5a 0x3db627f8f711cfa 0x22fa7b8c5270fa9 0x3cc27b9c7f50a4e)) (q (w 0x241a7bac2ff0616 0x8046ae43b5876a 0x8041f94f77860a 0x8b47ac4f79860a) (w 0x1c641b14f59871e 0x76c0f087d49ef7 0x1edc0eb87b49efb 0xe3c4c44f7f9efa))) (q (q (w 0x3e0e29387ee9f03 0x7843f3857b0fe9 0x2ba44834f859da6 0x19d42af4ae98af6) (w 0x33d667a87829f0f 0x3e2610082ff07d5 0x3e2e1e883cf1ebd 0x20642af841b1621)) (q (w 0x362419c867506be 0x3b542f98c131c46 0x1dcc2f8455f8726 0x1a0401c859d086a) (w 0x1b3c48986c90eaa 0x75c04281bd0da6 0x1dce1008c048073 0x232c33480391da6)))) (q (q (q (w 0x18dc31988c70abe 0x4540a984ff0562 0x230c45288c50b1e 0x15ec7c58f290af6) (w 0xe4c510855e8073 0x20ec01c8a128abf 0x3ca647888c91156 0x12442598f6d0f8d)) (q (w 0x141c03f80850822 0x1d5436b89c3037a 0x3d843e94f6d8ec2 0x166401c8c13119a) (w 0x4540eb81531eda 0x75c7944f8d8a4e 0x3ca631886330a4e 0xe444683b51199))) (q (q (w 0x3db47c685990712 0x149c0eb81531e52 0x27044834039822a 0x22a464243b590a6) (w 0x321646388ed106e 0x3ca64788da11191 0x37ac2d84f6d8c62 0x18cc6424f8d845a)) (q (w 0x3e347b68b231f1f 0xe3c08a852703ae 0xf441f640398072 0x3db641583011647) (w 0x180a220c2010881 0xe4c5c6868d0a92 0xfb415381b09f1b 0x3aac6a24f9187a2))))) (q (q (q (q (w 0x23327c9cf651ede 0xf447c44f499e92 0xc0479783ec9f13 0x22340c788cc9f2b) (w 0xfbc1e78da29f2f 0x6c26d1cf890402 0x31f2039c3d100e6 0x7143e28c7d8402)) (q (w 0x22fc43e882b1b3a 0x3e660a9858f1162 0x13457e844d0a2d 0x1f1c0c787be95fb) (w 0x3e6e0de81b9010a 0x8827cec4090acd 0x12227cfc1410292 0x114c2cc8dbd0bb2))) (q (q (w 0x125436787ab0eaa 0x22c475589070af6 0x36f62c788bf10fa 0xc447d0c3cf1b9d) (w 0x30f46c443118462 0x3e427d1c5f30f36 0x28a4005810908ea 0x24403183110986)) (q (w 0x86c22e89a51552 0x36f47268dcd1f46 0xe40eb81530b1e 0xac45aa8d811442) (w 0x42c6c080310726 0x1f140e288b08213 0x36f645f887d0402 0xe4c76a82010621)))) (q (q (q (w 0xc2c3268a069f4b 0x5242868fa51f1a 0xe4c34682b11b7a 0x309c3ad8b8d0a36) (w 0x3b419183350672 0x22c2084c0390212 0x22fc43e8d9d15d2 0x3e4c25d48b18b1e)) (q (w 0x269403f8495037a 0x86c22e84bb9552 0x504158835f16aa 0x42c08488b10292) (w 0x2ba60a981d70072 0x12ee67586130975 0x285c422857b1ebd 0x281c20c84fd0c0a))) (q (q (w 0x166407c84950aea 0x1b243aa81570b3a 0x3e608586d30d9e 0x382424a86271565) (w 0x14e47c9872911c6 0x1b260eb81530a36 0x75c15880f91f35 0x183442440f98216)) (q (w 0x98c6ed8a1d0c0a 0x12ec36480f90616 0x19e408581d702a6 0x3e425d88fa81f3) (w 0x2ba41b3838906b2 0x54c15888b10292 0x424085803903ae 0x13461e884d081f3)))))))) (q (q (q (q (q (q (q (w 0x106427e8c611565 0x16742ba8495140e 0x18cc48044fd8b32 0x1b3c3aa84fd0cf3) (w 0xac41858f9b0976 0x42c0eb81530b1e 0x123c22e821e8977 0x12ec18880c9017a)) (q (w 0x54c15888b10292 0x424085803903ae 0x373c19b8339046a 0xc8c1ad8a3d07de) (w 0x3e607c835701da 0xcd46ec85f31c45 0xd458841098726 0x37f476a8cef0c9a))) (q (q (w 0xc2c3c18339063e 0xac40848c270602 0xe4c1b083631442 0x35bc27c867a86af) (w 0x39c07a8f910a32 0x33d419185d901e2 0x1c6433e83111c46 0xe4c1b183611442)) (q (w 0x14fc26c85188623 0x2e342ec851b1b7a 0xce418f8dfd0eb6 0xe4c1b08363066a) (w 0x12ec7c48cf48977 0xac41ab87190622 0xd8c510867d0b1e 0x388a188c39306c2)))) (q (q (q (w 0x36f21abc3931bfa 0x333a25dc58f1b3a 0x12ec27ccb0d0846 0xd8419a831f07de) (w 0x1b2607a8b0c89fb 0xd8427e83231eda 0x8d4672881889fb 0xfbc1918b110976)) (q (w 0x9546ec8005006a 0xe418882b109fa 0x3e41b1836102a6 0x3d411b85188977) (w 0x1e0c1918f6d1f2a 0xc2c1f68ddb066a 0x54c01c83110976 0x12ee07c836106c6))) (q (q (w 0xc043138b0d1439 0x10fc2b3840d0f06 0xd9407a85190a2a 0xe247cc858f1856) (w 0x54c07c83110976 0x13ac40c440d8072 0x108c67d8b110a2e 0x2aaa27ec5c3161a)) (q (w 0xac427e8255000a 0x32c033861a9163 0xabc32883e50bae 0x2c03882890c4e) (w 0x1462038c30b1bb6 0x12e411b840f09a6 0x3431386550ca2 0x12fc57e80710436))))) (q (q (q (q (w 0xc2c6ed838904a2 0x2874313800680e3 0xc2c6ed807104aa 0xac47cc840d1162) (w 0x54c01c80f90622 0x1f42038c4bb0712 0x222c47988cb038a 0x184c48d89a48513)) (q (w 0x33ec28b8b5709d6 0x170c3748b0d0846 0xe407c83110b1e 0x22ea01cc07102a6) (w 0xe447d40f99df2 0x24d201cc0710562 0x107c499407188ba 0x170c2118cfb16ae))) (q (q (w 0x30ac12889e88623 0x340471c8cee881b 0x8b46f5441f9856 0x18cc75888ec8977) (w 0x1674144875713b2 0x195c3a284950c3a 0x75c6d5826f1c46 0xefc7bc84bb045a)) (q (w 0xe41c7830707da 0xe3c15884bb11f6 0x362433c45d78072 0x12ec1168dab04de) (w 0xe42eb851b071e 0x23ea01cc1530b1e 0x3dec5aa45d78562 0x17a233cc3931442)))) (q (q (q (w 0x1f4449687cf1ab2 0x1ba61c784ba8bd3 0x1d161c7822d1ca5 0x23ba458c4230a2d) (w 0x1c717491b8c62 0x9a41f6492d8016 0x36ba499c35f16aa 0x24d66098c05071e)) (q (w 0x3d542afcfa30abd 0x20340a9858f0562 0x285e01c8d170072 0x2ffc3ba83ff0b5d) (w 0xf241e383830d56 0x1a6c34b86810d0a 0x1d5c3ac89d91226 0x202c3fb8d770b32))) (q (q (w 0x1ffc52c8539102a 0x18dc01c8a171026 0x3df449a87b68707 0xe40a9838303a2) (w 0x3cc201cc0391a2e 0x36021c1cc7507a2 0x1e0c003800d0436 0xffe63a83d10016)) (q (w 0x3a0a2d7c1c50fcd 0x1dd60ed87cb18ea 0x1ed43ef85af0fe9 0x309c3ad830b02ce) (w 0x362471183570686 0x39ba2d7c5f31daa 0x7f45f149358072 0xffc3ad4a178562)))))) (q (q (q (q (q (w 0x24d45108a17040e 0x16be25d80390b5e 0x714574cc130f69 0x2bf63ef87f50fce) (w 0x21141df857b0f51 0x31d458083d11f16 0x16bc25d828916af 0x1dd2144c03915fa)) (q (w 0x304414481d115be 0xa2625d803915fa 0x2bf663a8b571c15 0x81c1f783f3054a) (w 0x285e01c8e6f142e 0xe0e1f786310705 0xa247378a1703a2 0xa2625d80390b5e))) (q (q (w 0x2bba133c2670709 0x17cc6c44385825a 0x1d545e7859a8b5f 0x3ab436886cf13b2) (w 0x2ba450bc57b03b6 0x1f9c334852f0a6a 0x1f8c3ef87f50fe6 0x370a574c6370fd6)) (q (w 0x382c29288570276 0x31d45808dab07a2 0x3044577c51b03fa 0x146c2d7803915d2) (w 0x24d4144c4bb0512 0x12ec0fe8382926b 0x3d2c1a18c268707 0xa241c1893495d3)))) (q (q (q (w 0xe0e01c8e748513 0x59c20fc64d083d 0xe1419c8b8d0d1a 0x309c3ad830119ea) (w 0x19f43a28b550212 0x28845b78daa8213 0x2f8c0b38b8c8e8b 0x1d141168ae90cf2)) (q (w 0xa2415883830212 0x397c1e7875a8213 0x19e67bc8f890402 0x31243ad830507fd) (w 0x28840848679040e 0x2bbc57e41098072 0xfcc1e883070eea 0x4241c181fd1602))) (q (q (w 0xd412a41098512 0xac408488fa8707 0x375c5aa41098512 0x39d460888fa87ff) (w 0xa2401c82b10212 0xe47a987d48213 0x4247aa84bb0212 0x14bc29a8a168213)) (q (w 0x1f8c3f587e7038a 0xe43f986690faa 0x1f7c63e87b50c6e 0x1fd41c783891cbe) (w 0x4241c980390722 0xe408483911cde 0x1f2c0f0873c8073 0x3b1c42b800b1b1a))))) (q (q (q (q (w 0x21142bd810b028e 0xf447c583611cbe 0x378c6f783ef0646 0x3b1a084c58f03d6) (w 0x1ba4084428988ba 0xffa084c039185e 0x7ac6f783f3060e 0x42608480390562)) (q (w 0x19e63f885271175 0x21f249ac1970eb9 0xa3250bc7df0a4e 0x12ec47d4a839506) (w 0xe415881eb17c6 0x391c76341098212 0x3b1c1288d0895df 0x2d5e0a18bd695fb))) (q (q (w 0x378c5ab8ed11d8d 0x42601c810903ea 0x2dbe6aa81470399 0x7240e6806315dd) (w 0x4240f88de30266 0x28449b41098072 0xc0479783f095df 0x18c5a789e89823)) (q (w 0x33c224804c98c3 0x7ac01c4ccf8196 0x282e1e88a0a9a03 0x17941ac8ae30435) (w 0x20ac7af86bb0822 0x378c61783671b3a 0x342671588451c16 0x34240a38ae30819)))) (q (q (q (w 0xe441c48de31416 0x732206c38f0726 0x31860a381c918c2 0x3404084858f0819) (w 0x24d47a74d098072 0x30bc6848d559bc6 0x3a12684cd010072 0x378c505863311b6)) (q (w 0x34041c783890072 0x342447d81091a12 0x39147af40398562 0x340605081ce8213) (w 0x37e2684c0251d35 0xac416f4d8d8156 0x70e0e18e4085bf 0x3972674c13519d1))) (q (q (w 0xd247394dbd8266 0x373e1828f749b87 0x3812220c44101c1 0x79c7784dd791b6) (w 0x37e60f48ed09bd7 0x37826fec38d1bf9 0x8c46954de1805a 0x38161168e589a57)) (q (w 0x15a20d3c3a1034d 0x376c50e45698bfe 0x317e2038c5e943b 0x2f326eec33b1bb9) (w 0x16dc5ff4bcd8b6e 0x32b60fd8cac97ff 0x31326a3c4051a8d 0x76474b4c4d83b2))))))) (q (q (q (q (q (q (w 0x18ae119862a9c13 0x388a433c23310cd 0x10145d34e238726 0x1c665108718974f) (w 0x70a1a6cddb0699 0x7ac69541c381d6 0x36c62038db09a57 0x19ca62fc44518bd)) (q (w 0xc0c43346739bb6 0x50c09e821c90cf 0x17a624f85e89c5f 0x38e61fb8bd31145) (w 0x3cc2720c30711f5 0x7843ef4e538c62 0xe247294e598f7e 0x365e1828d969ca7))) (q (q (w 0x39763a786b50771 0x3d42737c62f11a5 0xa541db4e738072 0x1fa47b087c89d07) (w 0x74446081fd0402 0x3672742c0391166 0x20241ea8e8512c2 0x17924b0c03903d6)) (q (w 0x8144b04e858c26 0x23542a9855e92c3 0x7ac319863111a6 0xe41c98a210562) (w 0x23522afc20512c2 0x1bf457e49618c5e 0x2bf625d8be28dfb 0x3bb274bcdf91065)))) (q (q (q (w 0x37bc73c4e9b8072 0x3e041f783f3054a 0x39cc74d840d0072 0x2df42b1440d8abe) (w 0x29d274dc5a90ac7 0x30bc6aa4ead8286 0x373a6aac55f0bae 0x2e41f94eb18c62)) (q (w 0x4cc1c889cb1a86 0x272c6a180250096 0x350e7c081331b62 0x2b0c3cb84af0f29) (w 0x382c7af882b0a5a 0xe241808e5f1c52 0x3e041f783f106ce 0x157c2068d551a86))) (q (q (w 0x86c2f087628f2b 0x2e9c225843f0016 0x25cc2578e9b080e 0x3e047158de30c66) (w 0x157c1f982a51a86 0x10346aa87951bde 0x158e51185629de3 0x350c1f18973095e)) (q (w 0x1e542af840d1aaa 0x3c142d2440d9de2 0x74c3f347958b12 0x1f3a6a1c8070f8e) (w 0x15d436b860f151a 0x63c7228bad0e86 0x1fc44648889022a 0x18c447788111176))))) (q (q (q (q (w 0x355620680391ea2 0xfbc1f983cf1b9d 0x18c447d84bb17c6 0x157c1588d550722) (w 0x3bc61e78e789aab 0x307a77ccb050b51 0x4222a8c5a50aa2 0x45456187971386)) (q (w 0x20ac7148e0b1cbe 0xd9c1c483011b66 0x3e0420683ef07e2 0x6fa084cd550abe) (w 0x1d0c36b86b51dea 0x4544608e13031e 0x20246ce87e91102 0x158c2d44c1f9166))) (q (q (w 0x281a2b1c4c10616 0x3a6c203843f000e 0x282c1e78973095e 0x4241df8c1f0ac6) (w 0x3e0420680390562 0x3bc2084cd550abe 0x19147af440d9f02 0x146c2d385750d36)) (q (w 0x21147148973095e 0x10341df8c7510ae 0xe441f783f3054a 0xe46aa8f810212) (w 0x346d141098abe 0x374a206cdab000e 0x17641c98a210efe 0xd0c51e8b550d1a)))) (q (q (q (w 0x39cc5f1840d066a 0x1d6c1528a210562 0x157c1c983f31eb2 0x15a4346440d8212) (w 0x158e1c983350686 0x158c71185f307fd 0x1d6c1f98f59081a 0x157c15881090726)) (q (w 0x103659688a28213 0x157e08482f300b1 0x201c4048da11029 0x16742f48f288ad3) (w 0x244c4df87551c26 0x15a22f4c6d30d9e 0x231a2b4c5e9037a 0x1a0433086630b8a))) (q (q (w 0x244c3c68f490cd2 0xedc38387030daa 0x42c73e835d062a 0x36741df80f90ad2) (w 0x23bc31788ea8ad3 0x8040f585690bd3 0xb3403f827f03fa 0x74402c824305a2)) (q (w 0x424102838f07da 0x157e1c784bb0abe 0x32122b4ce6f11a9 0x45479446458c5e) (w 0x7ac32288110fe2 0x3e607c8d9d03a2 0x149444046458ad2 0x2c04322469b90fa)))))) (q (q (q (q (q (w 0x21f41c8864490fb 0x398c05182208c8b 0xbb41f48e2b1c8e 0x181c30a8a0d059a) (w 0x42402c8645049a 0x39e2322c2050abe 0x7f41e783d101f2 0x3e41268d1a81f3)) (q (w 0xf942af810900b2 0x34ba07cc2050c8a 0xe2450e8ddb0c4e 0x2a3c02c89ef05f6) (w 0x19522afc10901f2 0x34bc15186151bbe 0xe2416682d11bb6 0x1644f7824d05f6))) (q (q (w 0x3e40848a8f0abe 0xb3c30886a08547 0xf444f88d2e8abf 0x1641f38ddb079e) (w 0x3e415183e50212 0x381c3178f3081f3 0xbb417983d50712 0x27741c483ee8547)) (q (w 0xbcc71685bb1c56 0x18bc6eb43e585da 0xa8c1f783cf1e62 0xa8e1f282ed05e6) (w 0x38b431788db1a5d 0xf441c78dd11e62 0xa8c56983f107e6 0xa8e07c810900b2)))) (q (q (q (w 0x39b21f3c0a31c21 0x3e0402c82fb15a6 0xfc46d680588c23 0xa8c30882330602) (w 0x22fa07cc10901f2 0x3cc2084c8d90a4a 0xfbc17982ed079e 0xf444e642a387e6)) (q (w 0x36ac13483fe8c23 0xb3c13f83ba8c8b 0x33dc163848e90fb 0x22243178886858f) (w 0x273631788ec917f 0x8b44f849dd91e2 0xf4417683ec93e3 0x2cb62bd83b2951f))) (q (q (w 0x234c4808c1f918e 0x8140fe8c858c5e 0x368e3178e869aab 0xf441e7864505e6) (w 0x36b66aa83ef07e6 0x23ec31786111d0d 0x35546d68389071e 0x640408be09aab)) (q (w 0x2a344a38b730d2e 0x133c36b899513b2 0x2c543b087550eae 0x23242bd818f0b32) (w 0x24143e788110fe2 0x8040f581fd11aa 0x222441d81d1040a 0xa8c1e78644951b))))) (q (q (q (q (w 0xa8e54683ef07e6 0xb3c464807f128d 0x216c3d082870dae 0x241440880390d0a) (w 0x8140f583e911aa 0x3cc41c8836703a2 0x23ea322c38f0712 0xe3c79886450c22)) (q (w 0x38d444482a30712 0xa8e2f489dd1aaa 0x2afa322cc2f18c1 0x33ec2f1877f06b2) (w 0x3d423bfc5c30846 0x216e02c8039040a 0x330c26183591a05 0x30941f8877f0bc6))) (q (q (w 0x2aa424483d11b0e 0x108c18886131c56 0x1ba457e83910712 0x3e4151885b0c8a) (w 0x1dfe1e78eb08c8b 0x31f472983ef07e6 0x16415186e90c8a 0xbcc36c464590b6)) (q (w 0x28c7cf485b871e 0xb341f283e919ae 0x216c7168615141a 0x191415180f9049a) (w 0xf9628d8bc48547 0x191642f803911b1 0x16401c82051dd9 0x217e1c48cb090b7)))) (q (q (q (w 0xffe1f783cf07fd 0xe24546c6331d0d 0x216c7c08a0b07fe 0x21721ffc2a300b2) (w 0x2aa242dc8eb0c66 0x20cc144861b00ca 0x2c440a083590c8e 0x33ac5cc825109fa)) (q (w 0xf3c71542898846 0x18c02e80730362 0x2e1405684f309ee 0x2aa4262881916d6) (w 0x16b4309865f134a 0x251c368878b0512 0x1f2433480851182 0x2204322880911a2))) (q (q (w 0xe4102820103d6 0xffc37480f900b2 0x235a039c1d10546 0x1cc42e8039040a) (w 0x33ec29e8a0e80e7 0x30044b98423095e 0x282c42f8e791c56 0x1cc37485c30072)) (q (w 0x16407c82a307fe 0xa261c789f080e7 0x376c3138fa11a5d 0x1cc17d8289143a) (w 0x185467542898546 0xbec144824d059a 0x1ce07c82a300e6 0x39e207ccba316a9))))))))) (q (q (q (q (q (q (q (q (w 0xa264158e0b0a4a 0x23bc45d852511a9 0xffe34d888a8547 0x2b8227bc2f307e5) (w 0x24a44a344fd83b6 0xa8466746459d96 0x3d7440042a1859e 0x7843e046479eb6)) (q (w 0x226c317889c8d37 0x34d40f28d4a8dd3 0x217e0f187d890bb 0x2afe43c81e30fbd) (w 0x300a57ec62f0fdd 0xaa45134b1183d2 0x28c1678cf7091e 0x27a25b5c28b08ba))) (q (q (w 0x51c05581cf032a 0x18bc64288ec9747 0xf142bd8c169803 0x300447887f11192) (w 0x1cc2c788bf0dd2 0x4cc42e81cc9803 0x4ec4f44c2583a2 0x18bc60f88ec98c3)) (q (w 0x15ec5f686ae983f 0x7746f1881097db 0x1d944648bed03a2 0x23c471a83c516d6) (w 0x23ec45f86e9183e 0x3d46154c1f80e6 0xe2c0064c8586ca 0x3d42078e250c52)))) (q (q (q (w 0x106446d89e90c46 0x145c2d8862f16d6 0x146c28a8c850486 0x14940708c010276) (w 0x27a647d8073183e 0x3cc0c789ed1021 0x2dac4ca87650ade 0x23242bd86af0f4e)) (q (w 0x23c44448e35078a 0x145426289e9113a 0x146c29280e10276 0x300403988fb183e) (w 0x30060488e1093d3 0x20a260fc1fb1d81 0x4cc78f48298276 0x333e04887809987))) (q (q (w 0x2b6434dc69b0fc1 0x5e2681c1d11bd2 0x72269ac0fd03f6 0x352e3ec87531986) (w 0x382240c4570901 0x355628d85250a2a 0x20a607588290fb1 0x330e0758cc30fb1)) (q (w 0x15c42b784e30e55 0x318663087d889c7 0x2e0a6c3c1fb0351 0x10444ca84910eaa) (w 0x1a8422989fb0ae6 0x1c5448983d893f7 0x2e521ecc7610eb2 0xf642ce86430c7e))))) (q (q (q (q (w 0x8a40a983ae87b3 0x18fe6308ec7044a 0x2e0e44d81dd101d 0x5e25cac1e31a95) (w 0x1d4a52ec17d14ba 0x217a630c82503ba 0x27b242fc825184a 0x1ad443e4c25827a)) (q (w 0x6402a8cdc90fb 0x252448385710d0e 0xf0436b89951226 0x1d843aa87590786) (w 0xe040c78599182e 0x15cc32e85d2982f 0x9fc2298411077a 0x1254167848f0922))) (q (q (w 0xf842ce82d5056e 0x1ad44ca876d1306 0x1e843cb879f0e2a 0x57215bc07f0d0e) (w 0x248c3b0866d0d9a 0x20401e84a10b3a 0x1cd435c86c30d52 0x1c7436e84010e46)) (q (w 0x6415b85ed0bd6 0xe040c78949120e 0xf660b85770af2 0x140c2ce84531679) (w 0x27e44df87550ae6 0x251c36886d30d9e 0x2474394840e82bb 0x27c4a742b78c46)))) (q (q (q (w 0x1a842298d9a8943 0x19764f485e88ba7 0x2142354c1e71bd1 0x1b439646b98c66) (w 0x1ae635c88c68dbb 0x384396c5251f1d 0x3294407473580b2 0x16467788ed028e)) (q (w 0x1db6319889b110e 0x2403980590e6a 0x21461bf8bb68e6b 0x186a491c20f0359) (w 0x1174051848f0ef6 0x16c439a877b8516 0xf145f647358cba 0x2cf647689e98cd2))) (q (q (w 0x164319889b110e 0x5043c28d54976f 0x3845db86330ec6 0x1cc02c87350e5a) (w 0x20844f4899e8e5b 0x17243404785904a 0x1d644e1891317a6 0x19a42bd85990eaa)) (q (w 0x17262928887111a 0x63c3d98a590cbd 0x2ede2cc8b150eaa 0x167459dc4531675) (w 0x1b3c4fc87550ae6 0x27ec03f89470da2 0x17345db8d77031e 0x27ea5dbc4cb0822)))))) (q (q (q (q (q (w 0x35dc7a4818f00fe 0x1b5c3aa85990af6 0x2edc5e987431386 0x17242928785184a) (w 0x38426587350e5a 0x2cf444d4cdd80e6 0x3842e4852519ba 0xd9c30f4b3d80e6)) (q (w 0x187e34086850b8a 0x1d543ac87b31226 0x15ec334859919bb 0x36b6443888d1a97) (w 0x241c00c80551d65 0x22bc7a48b73182e 0x19a452c88a11086 0x13fc1a48c2519ba))) (q (q (w 0x1d8436b814101aa 0x244c7758755132a 0x23b266ec5990eb2 0x276466e889b0cb2) (w 0x5046d685990eae 0xadc40c859e8cb3 0xf403f87f50c46 0x239406a86371e92)) (q (w 0xf6457884311ce 0xe041e18d570d0d 0xadc32d87f50772 0x239c22984570ae6) (w 0xdfc3434cdd915e 0x19b63368d570d56 0x19b41e182e107bd 0x2743e9849d0e46)))) (q (q (q (w 0x210c4728cdd091e 0x167430f8495115e 0x1e2c489870d0eaa 0x1b4c367899b13f2) (w 0x35dc0c7803d0da2 0x15ec47688a1184a 0x36b432c85770af2 0x18fc32e814100e6)) (q (w 0x2cf4039872d0e6a 0xbc431386528c3f 0x3d944ac838b0116 0xf145204659910a) (w 0x33762bd86690cdb 0xe2c15b86291a65 0xada314c8990fc2 0x3dbc1c5884512aa))) (q (q (w 0x14e43148cdd11ce 0x19742d8807306ce 0x393412182370cb2 0x145c26980f5190a) (w 0x50430f851b1aaa 0x1cd40398b3d0c7e 0x20ba30fc65d0e5a 0x164314c5b10ef6)) (q (w 0x332a32cc65d1cee 0x90c6b8472d8c4e 0x1cd618f878305ee 0x5f40bf81fb0095) (w 0x90c26a840509d6 0x3f439a835d01ee 0xd9c1c087e7025a 0x224c46683c517b2))))) (q (q (q (q (w 0x384292887f118a 0x39dc02c86590e5a 0x3de30f80730cba 0x197226ac63300b1) (w 0x1cd41b046298c52 0x5044628bd906ce 0x224c43f88cd078a 0x25643128ab28cb3)) (q (w 0x145c3948623056e 0x1cb432c851b1a8a 0x3dc35c86290282 0x187c462865d00e6) (w 0x187e1e287a881ef 0x2d7a314c1fb02f9 0x110c0bf465981ea 0xb6c3e64443887e))) (q (q (w 0x255640c84888e6b 0x35423c2c785105d 0x18c7084b3d8996 0x1db402c4b5f81ee) (w 0x2d7c03980090d72 0x1ae62d8865d0ef6 0x1d0a3b6cb3d1141 0x27ec281807f14a6)) (q (w 0x23b440a84cb176e 0x17240ca876d13d2 0x26d22e4c0e1030a 0x21fc33483c51262) (w 0x17243b6c893119a 0x1ae43c280eb01e2 0x22822e4c0f700e6 0x36b2498c89b1a96)))) (q (q (q (w 0xf0c6ab49e993d2 0x2fdc34286870af2 0x1fd4489870d182e 0xf41c586d30d9e) (w 0x20541b38243001a 0x1cb45d1836106ca 0x22bc446863300b2 0x239447688e71086)) (q (w 0x35432e893113d2 0x1e1407585c901e2 0x1db407b80730d72 0x1cc3c280f101d6) (w 0x18fa01ec6b901ee 0x3844148d5501e6 0x1ae401e85250a72 0x1d8201ec0f700e6))) (q (q (w 0x110c21540f7921e 0x7940f187b48487 0x340c0998ad90887 0x2e5441245c983a2) (w 0x6d460181c90b92 0x18cc5c145c983a2 0x1cc02c85c90c7f 0x330c62a46b9807a)) (q (w 0x20940f281e3001e 0x6540cb81b503a2 0x1ae635c8073007a 0x1cc35c863f00b1) (w 0x12cc667463f807a 0x23c25980ce8d73 0x252c17e81d100de 0x194a3b6c58f00e6))))))) (q (q (q (q (q (q (w 0x124415b855f1a32 0xade04e84b30f0e 0x163c4a582fd1132 0x17243b6864718c2) (w 0x1cc32e803d0c7e 0x77440682b68abf 0x252c17e86470abe 0x18fc3b68c610b1e)) (q (w 0x1cc01e85c90cba 0x65c0ca885e856f 0x194e5e18c608abf 0x25640bb809d01a1) (w 0x393428c85150c46 0x11c215417785fa 0x12cc24880d10edb 0xbf432381d1013a))) (q (q (w 0x3a423c2c58f1296 0x5dc1b282370b7e 0x3cc3c282fd0a32 0xbf432980f101d6) (w 0xadc2af86471296 0xf40e8858f00e6 0x226201ec65d0c7e 0x216a0bbc80d03ba)) (q (w 0x15ec4794237807a 0x42c0998d9d0e7a 0x8dc25089eb117a 0x1cc2e4858f0ece) (w 0x8da15bc03d1196 0x22f215bc2b7184a 0x1dec3b344a18ba6 0xf432e82370b62)))) (q (q (q (w 0x252403f84a0846f 0x12860c786d50e9a 0xa6412f8527070d 0xcbc34e83dd162a) (w 0x7741e2857b18ba 0x1ebc4798813031e 0x132c44584a10e26 0xadc4098349117a)) (q (w 0xf44658073113e 0xf745cf83b8870f 0x1662250c7130e0e 0x260c28cc56f07ca) (w 0xf142bd84a10e9a 0x504445818f11e6 0xadc40981dd070e 0x232c11b8073113e))) (q (q (w 0x7b40e64237807a 0x1426c8ab6856f 0x14678438799ca 0x17260558cd88abf) (w 0x12422e9c62d19ed 0x354c551463f80ce 0x1ecc5314653954a 0xd9409983ae8ef7)) (q (w 0x89410d821f1d8e 0x16fc32747858452 0x2843c048298b7a 0x33241108cea8f03) (w 0x12ea42dc423166a 0x28fc34c485f924a 0x243e51a865e917b 0x2ad2498c71507b5))))) (q (q (q (q (w 0x189455a494988ae 0x150c4a489a51566 0x370c2f749599532 0x27a622e885a8bdf) (w 0x39824f5c6ef134a 0x38dc56449fb8602 0x294e0a28bd6947f 0x345410d82250c0d)) (q (w 0x144a551cd150442 0x77c0074ad98842 0xd9c3338a40966b 0x2882345c6910d16) (w 0xea611a822f0752 0x1d9259ec1f30b49 0x29c0e74b5f8142 0x2e425cfc145172b))) (q (q (w 0x2b4c1d64b9187fa 0x2a8655088629747 0xbe017802b0a2d 0x1d1c28bc18f0add) (w 0x3a044044bb7920e 0x39e25e1cf7f0fd2 0x7744494bd78eea 0xf3c2414bf7900e)) (q (w 0x100c202858c982f 0x1fa40ef87c89987 0xc1c6ae44438886 0x2fde5fb88c09993) (w 0x19542ff86271a61 0xc0c7af4ccb8cae 0x11d43ce4cdd8612 0x32d43b987bc8f3b)))) (q (q (q (w 0x340e5698e7899e3 0x346623a847b1565 0x39e26a5c30b15a5 0x305e6648a0b182e) (w 0xc826a9c5ff1ebd 0xa7c541432181da 0x36b617487cc9aaf 0x1bb2564c5c11591)) (q (w 0x31d44224db3840a 0x1aba692cd251b87 0xe8427b4dd18f4e 0x12fe17e84be89ef) (w 0x374e07e812f02f5 0x22526ebc37b0d49 0x2f0a34dc4430d36 0xf826efc1d11d46))) (q (q (w 0x93c1944de99922 0x381e2a385a88653 0x17926a7c2451a9d 0x16a2214c429049e) (w 0x204a0fbc4bd03ee 0x1ff2711c8d703ba 0x27ea714c86b03ba 0x17fc32749fb860e)) (q (w 0x394e79c83b89c6f 0xd9469e81410439 0xd9c18a8a4c9cc7 0x29361268cd706ca) (w 0x30d2736c2cf00b1 0xe8c6218e6f8bfe 0x1ff2621c22d0bfe 0x38f22f7ce7f0bde)))))) (q (q (q (q (q (w 0xc043154e3d806a 0x39ce0e987c08c57 0x2d524e0c9c10a11 0xb412b4dd99bb2) (w 0xe8c1ce8d2e9cef 0xb3477982ce9cff 0x24a6494895a9d03 0x216a2afc02b0abd)) (q (w 0xcfc7194ea3805e 0x1c8a719cb671e06 0x316a298c5310a6e 0x1a3a759c94711fa) (w 0x1242760c38d1b3e 0x50450c4ef38122 0x31de0a48c769433 0x1a4434785fd152d))) (q (q (w 0x3bd613889f0952f 0x367e1c68d9f1da9 0x3c1600180090299 0x37e27080df149d) (w 0x138627380d7149d 0x9f200ac01504c9 0x99612485f7072a 0x359a13ecc791461)) (q (w 0x35c0dc44e78c4e 0x60a06bc10d02ae 0x6ca527c1ab11ee 0x36240394c798186) (w 0x16940cf817a9b13 0x2bce0488af2833f 0x7de2d281f7175d 0x3c7e03781970355)))) (q (q (q (w 0x722794c6d70379 0x15ec2b641f183e2 0x3ce642988929e5f 0x29e47a9c0a3043d) (w 0x3d860e987e09eb3 0x2b0a7b6c1491049 0x3dd67228669138a 0x3de62bd81ed1129)) (q (w 0x15ca7bdc24d0bc9 0x4fc4124f7d88a6 0x27040df4f7f828a 0x3e3618c89c69f03) (w 0x15ca7c7c9bd0a0d 0x1c70047478e8e 0x1cbe3978e018016 0x20642078b8710a9))) (q (q (w 0xc644444f918956 0x14ac4b285869f27 0x3e56169805892cb 0x3e663f0811910c5) (w 0x3e8614d82950775 0x2092550cc911541 0x1d1c4a34fa381d6 0x18cc4434fa5831e)) (q (w 0x38360028e0c9f4f 0x26ee08981d51375 0xa127d4c2871cc1 0x16c23184550e62) (w 0xee428b85730526 0x1e3c35a874d077a 0x11560c786650f22 0x2baa398c2871c31))))) (q (q (q (q (w 0xfc0684e1983aa 0x37ac75b4fab812a 0x1f140ed880503a2 0x37ae22088b31ece) (w 0x18c75bc6a9003d 0x20147618deb12f6 0x22cc7b387c503b6 0x2fa26f5c1d10882)) (q (w 0x9400f89e5033a 0x37ac09881f1039a 0x3d9c0ed8891100a 0x1f140e888b303ca) (w 0x272c00f48b38882 0x4c40e6802501c2 0x7a4e5c8b303a2 0x2796459855900e6))) (q (q (w 0x37ae2d48d130b49 0x20140ec889113ca 0x1f140e888b71396 0x1ca45bc8b30882) (w 0x224400f89cb8eb6 0x22dc3f281d103be 0x37827b3c4410f8a 0x7347b38857071e)) (q (w 0x2244402801f1a0e 0x22dc3f281df03a6 0x11043e281d10006 0x378c49a897a871f) (w 0x69a1c7c1d1071e 0x20140e987e513ca 0x22cc22087c5071e 0x7c0e889cb10ae)))) (q (q (q (w 0x36c45d78550834f 0x69e0d380e0871f 0x2fa41c88de10399 0x38400f897b1a0e) (w 0x79c75b8197032a 0x10409b89808723 0x15462bd85988883 0x195a3e2c9110375)) (q (w 0xbf479d45f78bee 0x215e19d8df48fcb 0xb32459c24505a1 0xe3a45bc2cf1cee) (w 0x179c48b438f83fe 0x244632a864f05aa 0x124248bc3770d61 0x19fc679497b8136))) (q (q (w 0x1bec0928d2314ce 0x1d243c689bf0e9e 0x148c39149818996 0x1e5c58449cb8a3a) (w 0x9c47a249e58e1a 0x16725f4c3f107de 0x21c265fc527197e 0x169a683c8730c5e)) (q (w 0xec2d246738ce6 0xa5c1988a509bc3 0x35c0ab82610026 0x35e0de815b07c2) (w 0xf7417082e51bad 0x12744f0426187be 0x10fc3b742978932 0x3bda198c48f0922)))))))) (q (q (q (q (q (q (q (w 0x5cc024443f877e 0x124413580b7004a 0x16a434884510bc6 0x962aa85f90836) (w 0xf72024cbc50add 0x23c18940b781ae 0xf7206bcda505a6 0x5243b2417391fe)) (q (w 0x132c5ae44518282 0x23fe1988eda8aab 0x2f4c2838f0b100d 0x222c1b8887894a3) (w 0x2f162ea861a96bb 0x3696464818f1111 0x299a6ebcf5b1129 0x39de2838df5937a))) (q (q (w 0x2ac58980691b31 0x2c4c4a783e69627 0x8b4055838d1c1e 0x2ac30c848e9627) (w 0x3bde30c84929d6f 0x3adc32682d11ab6 0x356c5d24eb78156 0x2c4c75b82d31b32)) (q (w 0x2e9611680ab0be6 0x22043ef8119197d 0x11142614d9990fe 0x180e2258602888b) (w 0x3ade3a2868d045a 0x26427adc6251f21 0x2cee0c787ab1676 0x30527b3c3c10445)))) (q (q (q (w 0x7ec6b24c1588da 0xdbc0898a1483f7 0x5f42268aac9acb 0xe2c7af444d82f2) (w 0x32463c4aad872a 0x151476b814c98f3 0x3eb617887829f23 0x203c46981d70fdd)) (q (w 0x3ec60ea8dd69f5f 0x191c7d9c7e91012 0xf7c4c986ae9f6b 0x2e4c10189ce9327) (w 0x3ce444849cf975e 0x12442d08a249e73 0x3ede33c88d48b43 0x3ee65998da70d1d))) (q (q (w 0x20227c8cf910d1d 0x5dc4684fbb9aee 0x3ef622e8aa882ef 0x36fa215c50d0855) (w 0x376a6dfca210732 0x9345654fbf85f6 0x3f061e789ee9597 0x3f0e265857b176d)) (q (w 0x352e0e88d4b1785 0x141a7e2c2f907e5 0x3ac0e64fc78232 0xf9a7e4c0ab12f2) (w 0x2ac0a38df31596 0x347427a89389be7 0x2ac5898d890d1a 0xe4c70780031442))))) (q (q (q (q (w 0x38fc2d04b1380e6 0x37346dd4e0f82ce 0xbe47078d891582 0x1cc018824d0592) (w 0xd8466b87189c7f 0x3f2e039839306c6 0x346c6f283430e89 0x1cc1c986d907da)) (q (w 0x2c4e0a38b129f9b 0x36ec6c48d1d1271 0x347603983931442 0x2c4c68e8e4d1c7d) (w 0x1d141a186750eb6 0x9346f282c50592 0xe4c510803106b6 0x7e470d42c980e6))) (q (q (w 0x108c10e8e0f0dba 0x59c16985a10066 0x2c4c0158f529627 0xce43468eb70896) (w 0x36ac076875b1d82 0xe4c1648d811a36 0x3f2c7e682f900e6 0x124c23684908593)) (q (w 0x1a342ec85a09627 0x16860398393171a 0x124458982050985 0x31046c485f90bb2) (w 0xa9417f875b0b42 0x288407c82691c62 0xd6c01880730726 0x1cc1c98b229883)))) (q (q (q (w 0xc451082491c62 0x2c8e03983931882 0x2c8c5aa826f1cad 0x9be1ad80730726) (w 0xe4c57485a117c5 0x183a2d0c22d00e6 0x235410684b111fe 0x8b412a85a10c62)) (q (w 0x1cc1c98a2104de 0x9be01880590072 0x2e122d0c3930e89 0x3e4478289a51ae6) (w 0x19c7a886931c92 0x2f8c0e080ad0012 0xc41c98a210492 0x358c1a185a08d27))) (q (q (w 0xe41c986931266 0x1d6a2d0c35b00b2 0x3d4205ecc27017a 0x1d1601c8693841a) (w 0x12243b785a71ea1 0x17643a28ad3017e 0xd0c42b8b8d0896 0xe4c510822d04aa)) (q (w 0x2f401880590072 0x2fe039826f0b42 0x365c1f982a51c61 0x168405e80bf0e8a) (w 0xe4c510803104de 0x1d6a05ec05900e6 0xe434983931a36 0xcc49c40bf80e6)))))) (q (q (q (q (q (w 0x2e347c8854f1c8e 0x3d2c6d5426f943e 0x2fc0398393184e 0x9ba05fc059017a) (w 0x3b403983931442 0xe4c68d80be84df 0x2f8a05ec0bd00e6 0x222205fc3f304d2)) (q (w 0x81405f454f8c62 0x1cc1c980bd06c6 0x12c45be8a0e817f 0x17e42ec80bf041a) (w 0xd8c510871906ae 0x1cc1c980bd06c2 0x2fe0fa8c54817b 0x16401c80bd1ea1))) (q (q (w 0x132c5db40bd8592 0x704215849083eb 0x28f41f741c19c1a 0xc0467a420d8712) (w 0x3bb2106c20d07e6 0x309c32681c104de 0x17f41068da9147a 0x287c76a8b8d0d1a)) (q (w 0xe4c6c0836301da 0x2f403980390cfa 0x37f476a841e8073 0xe4c1ad831f0672) (w 0x5342868a0681db 0x20640b38ec70f02 0x123a0a6c3931442 0x2409e80ad0c1a)))) (q (q (q (w 0x19d440c8b87029a 0x3e401885af1daa 0x288418580ed06c2 0x3b545aa40ed8726) (w 0x3b461383350686 0x314c71840ed8726 0x3e61b08b550062 0x3e467a8c531bb1)) (q (w 0xe4c510867d184e 0x3e4180892c81f3 0xfca07cc3931442 0x3e4076875b0ac6) (w 0x16401c80730726 0xe0c5b44039817a 0x310c03940ed84aa 0xe605e803901f3))) (q (q (w 0x53628b865b0d5d 0x266c4fc89d90772 0x15ec4a3818f0da2 0x1ce1c9807282cf) (w 0x3f020e0c09d0921 0x121467b420d80e6 0xa7c54482ad0caa 0x27bc6ed820d1a5e)) (q (w 0x3e417d80730db2 0x29d201cc0bd0072 0x1f044a581e11b7a 0xd72039c1d10006) (w 0x2f609b8247072a 0x3b207ccef3140d 0x3d043a1420d848e 0x96254802484ab))))) (q (q (q (q (w 0x351a137c1531f61 0xe2c1c242c9880e 0xd0e0ca8b10866b 0x9921abc1971b79) (w 0x7a478f42658612 0xd6e0f38ec28613 0x25621c1c1d51ac9 0x100c68c4385895e)) (q (w 0x85610a86e48713 0x37a07cc00301f1 0x7a40fb40df87f6 0xe4e27f8a5083ef) (w 0xa8220fc5c11581 0x170451f42a18456 0x138e2dc84e28857 0x123a16bc3d705ad))) (q (q (w 0xf22b1c4b10136 0x101c5d3403d8cfa 0xe262058388880f 0x1a150c2ef0541) (w 0xd32205c3a10736 0x4c46a6434d8be6 0x16be4ef80588b43 0x1ff22ecc5250d61)) (q (w 0xb5477745fd94fe 0x23e423b848e8c9b 0x1a4e10285a488ef 0xfc2372c1150fcd) (w 0x32f238cc2ed1512 0x15ec3f34745841e 0x16742cd85271ee6 0x2afc440475b89fe)))) (q (q (q (w 0x24ce0e881ac91ff 0x25663f3811310d1 0x23cc3fa8a5710ed 0x17c0d949df91b2) (w 0xaac0d64a3f8332 0x1f7c1c0888a8557 0x29fe0fe861094a3 0x1ffc40a8c971001)) (q (w 0x35743234a89900e 0x35747d9464783a2 0x22da323c1d10c8e 0x9a45ad48b7850e) (w 0x2b060318198957f 0x204a574ce23113d 0x2d744304b118bfa 0x22741b888ee9647))) (q (q (w 0xdc462d4b5590e6 0x204417487b696b7 0x2a265448b5d9002 0x374a5b4c12f1a69) (w 0x95c1684b8d923a 0x28fe51f81ac974f 0x2f8e3fa89e511e1 0xb4a613c2f71f59)) (q (w 0x7a45ab4c419eb2 0x346663a8bc299eb 0x1dc2594c3c51651 0xa2c62047718e4a) (w 0x393c126812d19a6 0x149c6d04c4199ae 0x1f8444a8fb51a37 0x1c0468f88249a3b))))))) (q (q (q (q (q (w 0x1b726a3cde30e03 0x26641de46dd895e 0x353626583190ae6 0xb4c448827f10f2) (w 0x114c4128031028a 0x3f244498acd1242 0x37cc43181cb030a 0x20926b1c0ab039a)) (q (w 0x3f246b18033032e 0x358e05581cd0396 0x26f61aa89bd0a11 0x351a6b2c57b1141) (w 0x22544a581d100e6 0x351e18a89d080e7 0x16c62d685b10cca 0x3162414c829071d))) (q (q (w 0x23dc5e44c59988a 0xe400f4bc989e6 0x13dc4a540e181c2 0xbdc5b14d7383a2) (w 0x36063128e3696c7 0x1a9206bc28b01ad 0x97c34e832f0532 0x8526c4c3df07ba)) (q (w 0xee41db80570522 0x1f541c088129b2f 0x36f60a38e4a9b53 0x106440c863f1091) (w 0x21266b98bc28c7f 0x203c6b9c62f1021 0x259e23589669bb3 0x12f637684bd139d)))) (q (q (q (w 0x2e4e5c984b11b95 0x313e2f98bc9189d 0x3b5a6f2c4cb104d 0x20345d74e0f8732) (w 0x388e28d8bd29c37 0xfaa6d6c62f1b59 0xcf40bd4e318736 0x2ed40dc4e378302)) (q (w 0x279629689e4976b 0x27d22fbc3070bed 0x1b444cd8a6716f6 0x224a5bdc6d3131a) (w 0x1ef271fc7e706de 0x1f1a724c86303b2 0x136a725c89303b2 0x3c5c4344eb781de))) (q (q (w 0x204c29687d49ddf 0x3c7e30a85e49e2f 0x3d0646b81e50fa1 0x20227a5c4091eb5) (w 0x2a6a7a9c86b138e 0x10dc2704f5980fe 0x4bc09c88249eb7 0x29ce53983ba9f5b)) (q (w 0x20927d8cbaf1571 0x113a7d9c1c9032a 0x764408427b84f6 0x3aea227c89d0f9e) (w 0x39243fe4ebb8732 0x1f041c78f609c93 0x1f2c1c74f619132 0x3d840ea81d90f6a))))) (q (q (q (w 0x132c4c085169ec3 0x3f2e22e87789f83 0x33ca7e6c85b0846 0x1ad41db4fcf8cd2) (w 0x4c40e34fd18ec2 0x32fc4494fd38126 0x42c09b87e11f6a 0x3f5601c8895036a)) (q (w 0x12c47ea8c2d0dd1 0x25c24884950966 0x162616c039104a 0x1ba43198fd593fa) (w 0x3f5e21380351136 0x22444128097185a 0x25c7eb4c2d8072 0x22746c58d0e9faf))) (w 0x3f5c24884b3018a 0x25c61688011d5a 0x62c039104a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163421989087055435124835434502),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,16616688727486171559200523809223426057),(15,14362787926),(16,103375185313602399407587400),(18,136904701649097),(20,569517707961641409315949715604),(23,118761685377159),(28,1581239),(29,14564114486),(30,1035928528602734689),(33,65289410570967669760229511),(36,104580053358461655569883162),(44,1425454),(56,13288743051),(57,8265006136765312401441),(67,61479310120979652655408114430147624994),(68,1085497268072161446),(69,98967590600762),(91,239478555724302879372056982676053456799775627191435274),(94,824256599686324359),(95,106113543618705),(98,7896030702553577635904),(107,72542633514826559015665803),(111,2028471242300489109506482273075206),(112,1753174),(114,990895282853142668),(118,1035942275182821543),(123,1589867979603378208),(124,936857585822449803),(132,1008923972597653593),(148,118477903405421912725274630),(166,63145347823020697107979014712485896223),(172,1666456665086435410),(174,16118735366069781337302544433209884686),(179,309514329630048393312789061646),(185,19647258430245742634549270),(187,1031447472856350753),(200,122407096840672632358789126),(207,68010047067423896402837640),(211,14362001441),(224,114362498277521),(225,85222285762590),(226,309514329630174494103362068497),(248,869282149592932502),(250,27808651550403491478626326),(251,1026944424595415185),(253,7969898747490334834833),(260,1013410532143865998),(262,8486439123245879058567),(264,80273610948643),(266,30225064158939170161885194),(267,12618009843415447429145),(268,23757373539),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(283,9150620989089882620001),(288,10847144907794660253702),(289,569517102945257196904988704902),(297,819750800968704134),(298,1544751716363321358),(299,1035927981128999046),(304,7870367244415686452791706793541649),(305,132506721984657),(306,8892371075658583056529),(307,2129900615736198756450881027457048),(311,1008911871862104089),(317,128102769434758),(318,240186966941167111731060932625),(321,11437526291494759424041),(322,1342097980676988938),(324,74961665921321318558793817),(326,95669055742090),(331,117269494288329120636485649),(336,52896887902249042893193350),(337,9150666047630171045977),(341,8117432182527443026068),(347,123705729663118),(353,117570471193471488694116358),(355,8707899145067970306223),(356,1121528813467541680),(363,284361177655804617240852458975203837999482091549876258),(364,13758750865),(366,1080943079768596527),(367,1080969473349263407),(369,123616834470152191827386402),(373,2271877479334687806636249575604240),(388,990879339129217163),(391,8855301948225745174700),(392,1117024664487215319),(398,1639371844329504812),(400,12416606359),(401,12081062034),(402,12215279762),(404,1040428282691068039),(407,114859759342597481028821024),(408,1026942225639669902),(410,100617461899411),(416,66498742218955219348422796),(417,100615985455249),(421,16616688732437931716369072554770653190),(422,1121528813870055600),(427,824246153386319896),(429,10671562899),(437,123617129618052973334986786),(441,36574286124849236289986582),(449,2398324453952106733582),(450,9150670553429560754391),(451,14429634695),(452,1117025214175879373),(455,132506453811353),(456,117658415734870),(457,12618392688416839622726),(467,1121523315305160857),(468,1121522214183026840),(472,117570471175457090184601610),(473,4612231016111217016920),(474,27506309415035391927640086),(492,36574175444400737622622240),(493,11806479192865622130736),(498,118207567044691),(499,126458199924875),(506,8892199941622528737425),(511,1117015867252219962),(512,14794739153262386675778),(515,123708548309127),(517,8412584594056007590023),(518,188030850195478),(523,1765467133854670854),(527,9187559539076260069576),(532,1040455773166362759),(533,9187559539076595646664),(543,57123921881760154756759566),(544,6752269527285920596103),(545,1008889889078911009),(546,8855446081008154804368),(547,136903225057464),(550,564567458592767445992035500180),(551,8855301933380123099169),(552,8855405529915917942896),(554,29622040257307438311915551),(571,1067478470241108110),(576,1062970472298815628),(577,1121502422705283232),(581,968388282651123847),(589,127008023118029),(592,1059731987518848873676346228762),(597,136905372827849),(602,9187564041576979865760),(603,1026944424327389329),(605,127005942538409),(606,1121521666641625233),(607,1085494517279613073),(616,1026926830597505163),(618,1425511),(619,14564352151),(623,3732416480631746550397719739105311),(624,16617236399593237087901235419493253126),(625,856689871660317657048476237834),(627,1121528813869990061),(635,869290946692645017),(636,127008022642834),(638,12987016787981636984849),(651,12765561280206010277919),(652,7140264899977870736787841149567002),(664,123314123386405014953541657),(679,16106602543),(680,12987070831177367224352),(681,9187564043226448322713),(682,10588976083897812246553),(685,1121523314298642585),(687,14429577351),(688,1117015867454570648),(689,123708615418001),(690,819754099772031030),(692,131956832206944),(704,123315045737123898500644930),(714,100067235995702),(715,3394610785512998879258),(719,13960323214),(720,788217356300263559),(727,96768433053742),(728,13651613032277540520018),(736,16711983320),(740,788217355763269766),(745,8855473095458623422634),(747,16108011567),(748,36574286124867380379582496),(756,136355549855864),(759,963870386419859479),(760,13282160193960348811304),(763,1085494517749522601),(766,7084369466306188484638),(768,1117024664621465768),(769,1080992019110371496),(770,1117020816129196200),(771,9150666051479267508390),(775,123709823656081),(776,106114617548960),(783,309521583406471141105561198624),(785,118211795427475),(788,7969822186296669536401),(789,9187564032779745763501),(790,131957301805228),(794,896312544523829383),(799,8892357582454773063819),(800,1040449725516931219),(802,2535581004225145997741678519263246),(803,75263897205082141758783521),(806,96218407903247),(809,8412728725738905321619),(812,116010826260627),(814,9150666050926625734753),(817,1666395639909113906),(822,37783211921949166131413024),(825,8892344072755133939872),(827,16645005529),(828,8855401009271242760281),(829,16443408564),(836,131957033476281),(837,616564265231213465769741877280),(841,123709823844545),(845,1008911879848984609),(847,14351864145614343323654),(848,1035945575596540038),(849,14499438098204019736582),(850,14315123789751604543522),(851,14942159955973048975366),(852,100615985512601),(853,15089887040847405711394),(854,9187505493131415617696),(855,14020088509750865256508),(856,36574286124867380446691360),(857,1932097572630560800),(858,3547451),(859,37782916774058281973399612),(860,16174424203),(861,37783396384898949862441016),(862,3547409),(864,1085463728873529489),(866,132506654679185),(868,1040449723436286099),(869,3514649),(870,3547417),(871,3383583),(874,3514655),(875,3547423),(876,1040432681274704047),(877,14647165183078376472610),(878,132506252042379),(879,217710819328046),(880,720663361889706131),(882,684596627222290455),(883,3350827),(884,131956831944768),(885,1121521666642124960),(886,1121521666642018464),(887,118761685909639),(888,1035947225669828810),(889,37781330205429911982964758),(891,136905573990457),(893,3547447),(894,8523224525001301680266),(895,3383611),(896,7084270387665820500032),(898,26106183779),(900,1711498158918041660),(901,80273610948675),(906,3547457),(907,3187043),(908,869290946961080462),(909,215511796072494),(910,14647165200672710262850),(911,3187015),(912,14942313105852063088706),(913,15052993570294320398402),(914,3219811),(915,11806749408842458857489),(916,14497276105),(917,3689727158897085054986),(918,1117025214175502509),(919,8892357563210836279438),(920,96218878451854),(921,10551929453568162258958),(922,8486150848332190588975),(923,14905428604010761609222),(924,1080982122029203630),(926,29319845736440270485192726),(927,15237947404190225203287),(928,3514711),(930,37222846517228018106441285650011521162),(931,1292583126337929242),(933,9530122315),(934,3514715),(937,711649014735487006),(941,12987192428367037726752),(942,87971601793163),(943,123709823778905),(945,1035908187906162790),(946,1080944184179867760),(947,1116972981198831736),(950,69521130730605173451858054),(951,1026942225639629000),(952,2957667),(953,132504104698001),(954,477896845173195353846318374943),(955,111612242813070),(956,111063963394187),(957,1860055373701595186),(959,869298643810787375),(960,13959946379),(961,1026919683100868776),(962,74960485190077466081837190),(963,13758505102),(964,3121523),(965,3416435),(966,3449203),(969,132506722246832),(970,1013427026764497036),(973,1121528813870309581),(974,132505983885488),(977,12765561280206345822239),(978,2454431560583041301546289728946210),(980,37783396411922746716946464),(981,27808651491856696322809878),(985,3383667),(988,13872496542763148582935),(989,1085492868750647441),(994,19647110820264355939172366),(1004,684627416971264024),(1010,132506990272657),(1020,27808651527870649867649038),(1021,126455515430942),(1035,13960323270),(1036,132506453704913),(1038,819735405792378934),(1040,80273610948666),(1042,864771402066083904),(1043,4464634531228745654297),(1044,132506252345497),(1045,963869287847886934),(1047,80273610948698),(1049,1008886590141939808),(1050,7822338331537795268742),(1052,1950089428668399638),(1054,123617277192009961460531234),(1056,990879889623253131),(1058,98967590600828),(1059,1121528813870416097),(1060,8264929567876005888033),(1063,11806461178467179749408),(1064,11806461178465904492561),(1065,1540281106246066198),(1066,126458200195277),(1067,136904768463029),(1068,1589806406348177440),(1069,1040450275607920774),(1070,58034896418080613427060769),(1071,127008761110697),(1075,1121528812594897041),(1086,130872714015405558066536474),(1112,127008090284182),(1113,1040428282691264654),(1114,10552217703737335218207),(1115,8486322025807343886504),(1118,37783211994006760236449824),(1119,16108011578),(1146,126453434687504),(1147,125359158403281),(1148,13557637262),(1149,16108011694),(1150,2629919),(1151,1008911879848280097),(1152,9150621011629736509529),(1153,9150593972441799458873),(1154,9150666047626010296409),(1155,10551947470165694996502),(1156,1085495067505270953),(1157,1117015867454570701),(1158,123709823385745),(1159,176479401689170),(1160,596758433233301089616807788576),(1161,3449209),(1162,3088705),(1163,299616551934913580619228512281),(1164,1008859099196284955),(1165,136355548954671),(1166,1026940026482163865),(1167,26599578134303431016497166),(1168,108862389870731),(1169,4543804502870635771212468801667216),(1170,1040455771153162409),(1171,126450682552347),(1172,13023838195441448722446),(1173,1085462628690698382),(1174,1026919682631073959),(1175,8855148803293056737310),(1176,15975443353523980795952),(1177,990895282450497569),(1178,10738720907),(1179,1040456872677785742),(1180,1026940026280788110),(1181,125358554357905),(1182,1026937276897755275),(1183,87971601735822),(1184,86441553801713007995387935),(1185,1085497268072161425),(1186,8412683683694915035271),(1187,10551947470165694996494),(1188,1026944424662982859),(1189,1008911880251637793),(1190,123708346867854),(1191,968374535870169230),(1192,11437526296992653131814),(1193,106114684657824),(1194,1085492868750590150),(1195,118211527385238),(1196,819738701105192983),(1197,10551974489564368805902),(1198,2629947),(1199,1026944424662933657),(1200,131956428562528),(1201,132506990739681),(1202,20605062413339159549062761540888313881),(1203,269901155251897012058617086018),(1204,1044962122311065775),(1205,19647258394216945615552526),(1206,1085481872359006368),(1207,1013424278857842841),(1208,37782916796576829731733536),(1209,132506252411040),(1210,106115489988767),(1211,968361891486441614),(1212,96218006151322),(1213,114362498146449),(1214,7017939054247568540749851177074694),(1215,65289669010057027776749704),(1216,104878779373510317423648799),(1217,3514721),(1218,2892097),(1219,1445708812874547232),(1220,1085473625417785504),(1221,1085491219751575712),(1222,3449143),(1223,160949132097927575430135726094),(1224,29319845686869884500394006),(1225,309520072249192106574746091552),(1226,3383643),(1227,1589821252104241226),(1228,2842939),(1229,3416379),(1230,2580767),(1231,80273610948732),(1232,87421577379898),(1233,6490985149463174725240367836741664),(1234,127008023118026),(1235,123709823754400),(1236,29319845722916825407553568),(1237,716152614698401882),(1238,8264857497636577525856),(1239,1008893737302753326),(1240,125359426797777),(1241,3383607),(1242,36574286084320138514333728),(1243,1670871199909281824),(1244,2629943),(1245,2398324453952576544793),(1246,26297162157928486757777430),(1247,3449175),(1248,1292580927314640918),(1249,3383639),(1250,3088727),(1251,26296202859679909463449626),(1252,1292563332980850710),(1253,123314123386405015691821122),(1254,15436054641),(1255,1121521666641952913),(1256,1040432131183337622),(1257,1396148323769171990),(1258,9150593984536427307062),(1259,29319698144468883111936022),(1260,3416445),(1261,1085497268072095913),(1262,16108011644),(1263,113648177637742084650664052),(1264,14315123807345938333762),(1265,96218408804491),(1266,1020135437826175645975857856537),(1267,8855301946026721869968),(1268,1040450275608453254),(1269,127008090284240),(1270,96217939001494),(1271,1085473625686343855),(1272,101167352111273),(1273,18136064257745605194104854),(1274,1414163272303042586),(1275,716155913233113112),(1276,3416411),(1277,8892357570357997478059),(1278,1085463728604979342),(1279,1121524408642306150),(1280,1558296054712688666),(1281,13651153631025050607666),(1282,1085494517078286505),(1283,7674737343057508827270),(1284,1013422627845570719),(1285,132504104575136),(1286,1040432130981970062),(1287,68917073707744515891708064),(1288,105558955417664),(1289,2069045967748743301938436611784736),(1290,19647110820264355939139598),(1291,963853889651286074),(1292,972895731307700371),(1293,8486322025257252348046),(1294,9150670557827942449320),(1295,16443138194),(1296,16711983288),(1297,132505715417264),(1298,8855446081007416115342),(1299,131957301846188),(1300,1080987070167130256),(1301,752189109372567687),(1302,127007552839815),(1303,1116994424628682904),(1304,11806208971939372072977),(1305,35062206468091818094813210),(1306,3039553),(1307,118208171557017),(1308,1116998273120780461),(1309,1711436585998450748),(1310,103916131229862),(1311,8117414157133682999442),(1312,37783211921949166198521888),(1313,2842935),(1314,3039543),(1315,13288718417),(1316,3121529),(1317,106115489988641),(1318,4685689757393953241241532473016346),(1319,4624906904185493499629875407978632),(1320,1116976274834145337),(1321,968361891486376071),(1322,1693419986251063352),(1323,13872496542762679066649),(1324,136350046003230),(1325,455615435328185125307208048783),(1326,455612715245090992391564951686),(1327,11843201539279130345503),(1328,114359343890567),(1329,1666400589724663858),(1330,70426090750056705800208439),(1331,1396148323836420118),(1332,136347495702621),(1333,1116976274834137143),(1334,19647258443765338347929626),(1335,96718529974000387191210001),(1336,1414162722278686746),(1337,37783211921946417352228890),(1338,87971601760391),(1339,132505111232683),(1340,96218677297287),(1341,96216797241383),(1342,2213875032013177929754),(1343,106114617548953),(1344,1666385743700254775),(1345,783720904639381663),(1346,68916704763853643288092819),(1347,1589820702147141702),(1348,594269253126143733122208104478),(1349,96218677321867),(1350,1035926881885814831),(1351,106115221545133),(1352,132504641331335),(1353,1085497268072218825),(1354,12987052816778589241376),(1355,75264524628593670587252920),(1356,132506252443864),(1357,16926990841650492131713038),(1358,1040455769877454919),(1359,1080959577744744497),(1360,1116998272919207993),(1361,74962256293708263219937418),(1362,123709488177302),(1363,8412728725738905755798),(1364,127008023068814),(1365,968365739173101703),(1366,833266547921461338),(1367,114362766712991),(1368,9530122311),(1369,74962293209726508034818248),(1370,1026944424662982860),(1371,118211594076295),(1372,123709823778975),(1373,1121521666642092236),(1374,1116998273120706712),(1375,100617193595030),(1376,86871821664399),(1377,13872496542762007986201),(1378,13872514559909296537625),(1379,14832787602),(1380,9187577558973267247304),(1381,1040432130981740683),(1382,111063963394207),(1383,132506252296390),(1384,8486326530506415587462),(1385,106115020226720),(1386,74960522106096258303393944),(1387,136904768684244),(1388,7969961829224621981831),(1389,123709555318944),(1390,136902151151775),(1391,106115221528736),(1392,12987016787981636993041),(1393,87971601760395),(1394,127007150432391),(1395,1292581477406097430),(1396,9150593972440189042721),(1397,10551929440923711389721),(1398,15235342503),(1399,8523422700977024843915),(1400,227808473500905415388657041430),(1401,936836693155209352),(1402,1292566082363932698),(1403,1121520016703504534),(1404,16926990841650492131688462),(1405,62871485144761566481203340),(1406,126454038667288),(1407,1121528813870252208),(1408,106115490054297),(1409,819690870403457078),(1410,1026944424662892697),(1411,132505110650929),(1412,7626978365443625745080110658355225),(1413,29319698112917294823981070),(1414,127008023134358),(1415,12765709902292852490266),(1416,9150449851754554531870),(1417,13758939278),(1418,29319845736440270149648410),(1419,190773052850258),(1420,900821639964467334),(1421,127008022642771),(1422,16926990841650492131721238),(1423,29319698112917294823981078),(1424,87971601793169),(1425,1116998272918437945),(1426,127008761110663),(1427,55616491349509745386070151),(1428,37782916774043986778521632),(1429,309517654397557380915957006361),(1430,4612231016111217008728),(1431,1589839395724034140),(1432,127558852468871),(1433,14564352146),(1434,44131105699797613446176793),(1435,87421510336545),(1436,118761685926023),(1437,490253575402747013183928786966),(1438,1013430876934234265),(1439,1035945575999684808),(1440,1693455172837998696),(1441,111060809007239),(1442,106114684551225),(1443,1049444827861950624),(1444,132506252296327),(1445,123709823778849),(1446,1544764912113598486),(1447,127008022683795),(1448,12987485177736650776608),(1449,616567892894588977933727752392),(1450,9150666030035837517881),(1451,824246703410520199),(1452,10551929453568162258970),(1453,96718677800160054364004384),(1454,8855301933380122583070),(1455,8855153307995283177584),(1456,96768164479022),(1457,1121528812326477993),(1458,127008761045127),(1459,1121530463808970968),(1460,7932928698149049081992),(1461,131956831805579),(1462,1855549574715605080),(1463,7932924198398517723281),(1464,3039575),(1465,12765561280205473407007),(1466,11437373169657520209951),(1467,544755279439118142566552436874),(1468,1697892797673570336),(1469,86747548793228068873519126),(1470,123709354016928),(1471,132506990280809),(1472,96768433111086),(1473,8486367051903113371681),(1474,127008090284242),(1475,1121528814205984976),(1476,8117526762517261607052),(1477,36574286084320138514137113),(1478,68916704736807853248110728),(1479,5050916748228279694518374927654944),(1480,3763581666092763922438),(1481,1026944424528314513),(1482,87421510402183),(1483,596758433233301074223644999712),(1484,127558852821207),(1485,136904701657289),(1486,37783396371375504717447200),(1487,118208171556999),(1488,1121515068766748853),(1489,614076596982460081380659560600),(1490,9187564044322805768351),(1491,69519950035413760782483590),(1492,8486322025257252274310),(1493,27808651554922487624187926),(1494,36573400654127492019470361),(1495,125359426871496),(1496,3039579),(1497,8412683683694915084441),(1498,27808651527870649867649046),(1499,27808651527885493341773846),(1500,188189554585013794579136241670),(1501,12618482751613226860566),(1502,17833722122367609568706582),(1503,4280086028447740739658),(1504,8486322025255373201542),(1505,1008893188151312417),(1506,8707912668511236317354),(1507,720663361621221518),(1508,8892375604000712237256),(1509,136903694680181),(1510,33853944717761840547381292),(1511,63140865388219903148654454255768895554),(1512,1666395640714379335),(1513,1540281106246066246),(1514,27808651550416138681237526),(1515,4543737650481146651058823999266847),(1516,37783396371375504784556064),(1517,36574286079816538886766617),(1518,10551929440373620023313),(1519,1013428124329910414),(1520,4021727996733640753158),(1521,8356867785704587415743947642249248),(1522,29319845736440270149992480),(1523,114857140314784724117061689),(1524,8412584595705812050080),(1525,66498742345067554189541516),(1526,37783211944481459865616416),(1527,972895731106177177),(1528,203424885522482),(1529,11806208971389213605905),(1530,11806353092076122865689),(1531,1008911880251195425),(1532,27506309415020548453507086),(1533,80274080784430),(1534,118761685942470),(1535,33853944681719847509622818),(1536,126458199679115),(1537,824246703410593939),(1538,1085473625686147217),(1539,1666526483470663730),(1540,3394610784962370650134),(1541,2213875031462281166870),(1542,869291496448458905),(1543,7969961830323932283026),(1544,1085495066498539680),(1545,132504104665233),(1546,7564079388915934544008),(1547,9187564039375808626784),(1548,127008761258150),(1549,1040450275608289415),(1550,828762947153215635),(1551,6936669410179979288715),(1552,8892357587952868188320),(1553,203424885801042),(1554,824254949747802259),(1555,8892357563211104788655),(1556,8560329705972183711912),(1557,100616455241874),(1559,127005875232903),(1560,1121521666642092241),(1561,1950160347839463456),(1562,1121523865061171369),(1563,309514329630169990504271577119),(1564,9187473962985214902432),(1565,15436054575),(1566,1121521666105204940),(1567,95669055742107),(1568,8523224525002308264070),(1569,136905372475561),(1570,1121521666105114777),(1571,240186967199489069562191888409),(1572,1121502421899804825),(1573,824246703410585742),(1574,2398346971400487747601),(1575,9187564043226448634056),(1576,136905372664009),(1577,1121528813870096557),(1578,87971601760401),(1579,111611974123661),(1580,9187523509178924015769),(1581,11806479192865622130720),(1582,11806479192865622065184),(1583,16711819465),(1584,58034269170230913495998497),(1585,16443408573),(1586,1121523315305275561),(1587,65288746528717261354746001),(1588,7084346957107501006992),(1589,116009685147786),(1590,132504708784326),(1591,75264229494205337832972438),(1592,309514329630174497402702397472),(1593,869287647553724561),(1594,12953493657),(1595,118761685704839),(1596,8117508748120295637137),(1597,86441553675610017862246425),(1598,12953428113),(1599,1932097572362125344),(1600,1121530462130856089),(1601,6494033124651959435400),(1602,116010759012502),(1603,819742553758810166),(1604,10671571089),(1605,1013428126947156118),(1606,8855306450176104865846),(1607,972895731307503763),(1608,1116992773347090489),(1609,74960116147105199498666038),(1610,11584893080700599877643),(1611,309514329630138468605683433504),(1612,869290946491195534),(1613,1085473625686343726),(1614,1026938922607952007),(1615,123615100291544634567647238),(1616,11806479223652350337056),(1617,117269494144196338226946082),(1618,37782289463144991374442527),(1619,122407096840658888262115334),(1620,1026944424595816648),(1621,11806208973589042167833),(1622,125359426314385),(1623,1666400589724794962),(1624,106115221594272),(1625,96768768655505),(1626,869298644146520118),(1627,1049465169229701254),(1628,819735406262214710),(1629,1040437628540108969),(1630,66498447071047290813808778),(1631,29319808824933322819051542),(1632,869296444452053046),(1633,15034196169),(1634,118211459817607),(1635,12987052816778924843040),(1636,1121528811319795872),(1637,75264524538501884481355806),(1638,8264825944946160115767),(1639,13959831691),(1640,67707778714526292569571424),(1641,98416425255046),(1642,1026938924285812871),(1643,1040432681274695830),(1644,788210208669253766),(1645,8523413684433464967302),(1646,1085466478122246234),(1647,1396148323836420134),(1648,8523364123945299263635),(1649,1040449722161291411),(1650,118211795402887),(1651,118208238706835),(1652,968361341193633816),(1653,127008761372838),(1654,8523413693779313803398),(1655,8486326528305781686406),(1656,8892199938322919243792),(1657,13651113082135461191735),(1658,100615985438855),(1659,129757808771242),(1660,8855446083206707806350),(1661,15369691238),(1662,72845492235592665281167528),(1663,824241204979949703),(1664,87421510402187),(1665,67706967134359789363265632),(1666,96718677547955175890878481),(1667,131956831862838),(1668,114910240563337),(1669,37783396497499936803749944),(1670,1121528813870399654),(1671,1425521),(1672,37783396411922744837865497),(1673,125359426871505),(1674,127007552954503),(1675,131951998918686),(1676,8265010639266368323617),(1677,37782510941182858356793366),(1678,4543735167951238008965992695726102),(1679,87971601694859),(1680,87421443252359),(1681,12617969311018801094687),(1682,869289296351338620),(1683,26296202859679909463449614),(1684,8412584591307564245127),(1685,869294244556333200),(1686,788217906391621767),(1687,8412526042313250930856),(1688,810742502202261534),(1689,864790096045736000),(1690,6789090952341340954760),(1691,815247750492995727),(1692,1040432129505370247),(1693,101716571013289),(1694,968374537145409671),(1695,824250002012627091),(1696,96218878623886),(1697,711652313672663073),(1698,1116976276981891161),(1699,1040432130981806131),(1700,824254949143756935),(1701,72846045642420674144436257),(1702,27506272463000450896314394),(1703,1121523314097250473),(1704,37782510941183411468107802),(1705,9187564044322738634842),(1706,7748497284557959864409),(1707,851275998561566879),(1708,79172958330896),(1709,128106460790951),(1710,1121502421899878560),(1711,96768768532615),(1712,7084234324780115484736),(1713,864787346461286464),(1714,864744461010952256),(1715,1121528814205984944),(1716,708154901664426648692720926751),(1717,1121528812326559913),(1718,8892357587952868196564),(1719,75264635291046463315312792),(1720,828762948562706598),(1721,131951999377438),(1722,1117024664621359272),(1723,86867928915998),(1724,8855405544759794778142),(1725,1121523315976298665),(1726,9187397382547881271432),(1727,123708615549073),(1728,1121528812326723753),(1729,9150548930945954291766),(1730,118761685573767),(1731,6936669410179979288716),(1732,64475265903537215234865257122017591328),(1734,96217066496030),(1735,1008923974476701785),(1736,1117015863091470423),(1737,716156463526002742),(1738,5829855740962542395422),(1739,6368924221690545833409223779008552),(1740,67705454100474793426346016),(1741,1558295504688332826),(1742,1117015867252736089),(1743,9187564043223428407462),(1744,37782510941183411803652118),(1745,1035926881885814897),(1746,131948911779867),(1747,16443400338),(1748,9150296712868308394014),(1749,101167352152230),(1750,1035907086716248113),(1751,869298643206914078),(1752,1085491218744606873),(1753,1121521666642018497),(1754,9187347845151808798750),(1755,3615971714397513334806),(1756,128104850071694),(1757,70428415458692594754764934),(1758,968374535332282392),(1759,1121522216330772663),(1760,896308694488260742),(1761,869289297358037116),(1762,8892199938323725557814),(1763,7121262966551994310710),(1764,8412728728488557338784),(1765,8412728725739174199456),(1766,16711868617),(1767,869293696008462448),(1768,15200680130468276559932),(1769,7969961801733610037384),(1770,96218006151307),(1771,8265006119717513207839),(1772,131956831666206),(1773,16175112368),(1774,103916131229846),(1775,67706967188404633487999009),(1776,1013430874652540982),(1777,100616052662419),(1778,4464634533428104454169),(1779,515043205641529215043431448602),(1780,96723215973969593341706272),(1781,125359426830496),(1782,7504778786271530248286716805054498),(1783,106115221594271),(1784,6789226074074862731402),(1785,100617059295383),(1786,1544767111539646486),(1787,6789226076824111595666),(1788,10671497355),(1789,114360954577031),(1790,1121523862846480534),(1791,7121271967153038540830),(1792,8412526041763293757582),(1793,8412584591307564245134),(1794,136904701386921),(1795,1013428127618302105),(1796,2398328957001978265617),(1797,1116991675178483832),(1798,100616455315591),(1799,1121530462734835865),(1800,126458199654539),(1801,12618581870388051640342),(1802,136905372278929),(1803,12013871250),(1804,10551929459065653248025),(1805,1013431425616298014),(1806,6715326496793754263686),(1807,96768768712870),(1808,1085473625417834557),(1809,1540350375679942726),(1810,968375087236792473),(1811,1026944424931434711),(1812,8264961087019841667105),(1813,124806650757288),(1814,74962256293718160435437736),(1815,824252750724522122),(1816,7121289988699447361689),(1817,1121528813870317779),(1818,131949516464240),(1819,7969808679346279465096),(1820,1540348726412509251),(1821,12987016787981905428497),(1822,109413756493959),(1823,864774697379110967),(1824,1035934029046988969),(1825,8412710711340798935190),(1826,12618117932005862875158),(1827,101167351849095),(1828,7084369466307731963937),(1829,864770299332403231),(1830,968375087236792467),(1831,1040432681274720431),(1832,1670904189352116284),(1833,37783396389387154447810586),(1834,126454441320478),(1835,136904768422068),(1836,684626314707550241),(1837,9187577554575019221164),(1838,1562782060006227994),(1839,810742502202212376),(1840,1026919682631098536),(1841,64986515114354248252702858),(1842,75264524642109965081100456),(1843,3039519),(1844,157787704016946),(1845,1035908187906162735),(1846,96768432914478),(1847,1121528812863496361),(1848,963853886832238615),(1849,7084198277837396107289),(1850,126454038126616),(1851,26599578080275080573018134),(1852,1008905284121591904),(1853,66498447197157976790171792),(1854,963857191876902935),(1855,75264044855604722401665196),(1856,8597218666330316988586),(1857,11585046203638290464813),(1858,127007217729702),(1859,1035926881885814886),(1860,132506721845393),(1861,1040432130646196270),(1862,11437373169657520111647),(1863,869298093987979409),(1864,1085497268139065489),(1865,11806208974138932191257),(1866,1558366973212680218),(1867,8264857497636711743584),(1868,1049465722005749965),(1869,74961702814824861019668632),(1870,1026944424931434649),(1871,824254950418817166),(1872,8486213926217247629345),(1873,1040450275607961738),(1874,1121530462130839705),(1875,131954280759343),(1876,1013424278857834649),(1877,309514329630138465305336471574),(1878,100616052662407),(1879,70126220951324129169359015),(1880,869293696008462383),(1881,309512515282083774287235506190),(1882,1540350382927732823),(1883,14363025559),(1884,9150404794861318774800),(1885,1121496923670519943),(1886,1040432681274515591),(1887,12766061180315008196639),(1888,1121515066753458342),(1889,87971601784979),(1890,788217906391629969),(1891,828762946549137542),(1892,101167352037523),(1893,106390084321065885076029457),(1894,96768768688267),(1895,100617126535303),(1896,87971601719435),(1897,79171347521552),(1898,1121530463808970936),(1899,1121530462734844057),(1900,846761402274250845),(1901,123709554950289),(1902,1026944424595423377),(1903,11584821018158558404634),(1904,777520038599202472565867233302),(1905,96217938968603),(1906,1418650926796947470),(1907,8412728728487684472985),(1908,1085491219751231641),(1909,206716307021912),(1910,126458870366255),(1911,100059182260251),(1912,8265010643665354555488),(1913,114362498031755),(1914,100617193644201),(1915,13288956046),(1916,8412728721890614706329),(1917,1026944424864317652),(1918,27381252195),(1919,9187564041576979857568),(1920,87971601784967),(1921,1121528813870317752),(1922,963857191877664907),(1923,1414215499172503607),(1924,19647258443769187041280026),(1925,963870381855465495),(1926,1121528813870252205),(1927,869291496448450713),(1928,10604470407),(1929,1080925489730396251),(1930,8707655931444491026493),(1931,9150296712869919252510),(1932,8117490718327079862417),(1933,6789217058628868161672),(1934,55009703753582342098509855),(1935,127006881964198),(1936,113643491624268673533354039),(1937,1121515068766724249),(1938,74960116241692341310070841),(1939,7969952807728964640904),(1940,1950076232918024206),(1941,9187437916593795047574),(1942,8117526762517664309388),(1943,12765709902292852555850),(1944,1080962878159519856),(1945,13651032017342168522807),(1946,13651612981694099316791),(1947,1855551774074306620),(1948,12618536822296612962326),(1949,132506990280849),(1950,126456723521600),(1951,126456722620463),(1952,9150593946049359388705),(1953,1670852505929695246),(1954,1026919682966642856),(1955,869298093987930257),(1956,1288116363168317454),(1957,1121528813668974797),(1958,1080990364205138054),(1959,1080944184179867695),(1960,131956428505135),(1961,4543710409148386094868209466605594),(1962,126454440779806),(1963,16108003375),(1964,43221164334284717909336089),(1965,136128400686889749762659555718424179056646),(1966,711652310518341665),(1967,98967590600794),(1968,8892344059006942453791),(1969,136347495161883),(1970,1116976276981882938),(1971,1000285777286429109445917474850),(1972,810742502202146832),(1973,1932094273827299350),(1974,64986847178252377344000064),(1975,1116976278793887833),(1976,5829855727767865974814),(1977,963853891463290969),(1978,37783396384898398025883670),(1979,136902151053457),(1980,58034379909235001332031552),(1981,1040455772025577647),(1982,1558357077607989274),(1983,7932964730244871307328),(1984,26297162157915291007500302),(1985,8486186877131357364311),(1986,684626314707836961),(1987,616568194535689516738900566168),(1988,106115221528721),(1989,106115557032026),(1990,26296313544650700127199258),(1991,1400667868462891030),(1992,616567892340979451651708567686),(1993,131948911976499),(1994,93469629595694),(1995,8321753115),(1996,7084369463005371957271),(1997,10552186154348875866134),(1998,9150593986187239162008),(1999,1022435325195247754),(2000,1414190210337841178),(2001,7084247865269100265536),(2002,27506087995559712257204238),(2003,15435513903),(2004,1026919682832425128),(2005,62870636662092568835793031),(2006,7932964726946336424000),(2007,8486511167094544711713),(2008,1026944424058880159),(2009,58034343015760600828526656),(2010,1008911880251703329),(2011,8855446079355061403737),(2012,136903359135890),(2013,123155906273310),(2014,127008022577291),(2015,132506520658095),(2016,36573400654127493898756127),(2017,309514329630169990502728065046),(2018,869295894897623185),(2019,12617969311017995788313),(2020,96218006151315),(2021,13288988811),(2022,1040450275608223878),(2023,111830250545357214578073655),(2024,1589803657770450986),(2025,5903674260600472608903),(2026,1085458779393343534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2360768 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe40e88ead1f69 0x362e0c78572985b 0x50c5ca4fd78996 0xe40c2818f1002) (w 0x1d542a888a0972b 0x22542938d9b132a 0x7440f381ed0fc2 0x224c5ca84531d5a)) (q (w 0x3f6601c882510f2 0x2f41ae838b1e89 0xef43f08315026e 0x226436b86b517ba) (w 0x366a05ec27f0072 0x3f6440080bd0e9e 0x1f042298893172a 0x29e405482d110f2))) (q (q (w 0xd7601c88250496 0x385c7a2838b06c5 0x1b545ee87e1026e 0x226418a83bd0e0e) (w 0x2a416888790f82 0x20941258a7904fe 0x35943d14e178072 0xe41898b49112a)) (q (w 0xbdc72786e88f47 0x21e470b87a304e2 0x29e414380a905a2 0xd7401c88250496) (w 0x149c6b285968f47 0x79c0f687e1112a 0x20947568acd0822 0x1e8a2cbc0391126)))) (q (q (q (w 0x165c40080bd0e9e 0x29e443c87c11126 0x2094054824b05a2 0x224a05ec35d0072) (w 0x209405e8039172a 0x3cf205ec03910f2 0x3a14249435d8072 0xd761ae8251084e)) (q (w 0x2f41ae802b19fd 0x22440628039104a 0x13ac0bd40bd8072 0x22e470c87ee818b) (w 0x112c4b9435d901e 0x162225c6010c0a 0x280c3e945979d9e 0x1fba300c7c70fa2))) (q (q (w 0x252a3d1c4af1052 0x280e01c81d11d5a 0x16925cace4b100d 0x1bb467fc6eb1862) (w 0x1fcc0ea88129c2f 0x35046df80069c97 0xb4477a80a90496 0x1a32742c0a90496)) (q (w 0x3a141c6835f0672 0x30c0d44f3d8496 0x2c9430140c98192 0x32424686171d82) (w 0xb4453c80390626 0x38f451e822d0152 0x92c1c6835f066e 0x27f46b789228193))))) (q (q (q (q (w 0x28f46a080390192 0x3c441af83370672 0xe346f880a90496 0x3cf400180051d0a) (w 0x103a064c24b1d76 0x5fc223868f09f6 0x3b45898dbf188a 0xb40648399026e)) (q (w 0x9c01a824704a2 0x38643f843379d76 0x2cc219cc8111b4a 0x222444384478be6) (w 0x3aca246c6310c66 0x311c3f844fb86ce 0xe1a301c81111aa 0x248e59280031f3e))) (q (q (w 0x20447db8da50c05 0x204465289fe8c07 0x16431888891192 0xa1c7608e00964b) (w 0x17ec12880a914f2 0x113a623cb310b7a 0x311c02c8b250c62 0x170c01c8c310962)) (q (w 0x1405e8b310b7a 0x248c1288e0d0006 0x180c0704b25888e 0xcdc7da80590c62) (w 0xe424a8b250192 0x111c49182511c1a 0x248c0648d0e8c07 0x132c08a8ae6964b)))) (q (q (q (w 0x232440887f10672 0x2f419b8b251f6e 0x9447068003000a 0x946223892301c2) (w 0x94440b8abb1951 0x2cc42fc85bd0c06 0x4dc1b04251884e 0xe6476b8a1f0732)) (q (w 0x23f44834447800a 0x146c1da460398b6 0x170446281d5022a 0x23f644287ed101a) (w 0x2d2424980a911f5 0x366c28484530822 0x1b444fc80e10996 0x248e12886d3137e))) (q (q (w 0x366c3f884531691 0x248c08a87ef0c5e 0x94407086d113f2 0x287e0028d489247) (w 0xd740dc810b09aa 0x1405e818f1246 0x2d0a1aec2510006 0x92c53c8a1f0c32)) (q (w 0x3e5c57549238152 0x231a573c7f5102a 0x111c128880f06ba 0x3e9c49180590c66) (w 0xd76491805904a2 0x23f41ae81d11c2d 0x1400180bd01c2 0x151463b435d888e)))))) (q (q (q (q (q (w 0xd740f68eac888f 0x2143e9435d888e 0x23f60158a60888f 0x9441cb80ed1855) (w 0x23f41ae80c9000a 0x3b4106836281db 0xd74064825111fa 0x203c65288c681db)) (q (w 0x2ccc55b420d9876 0x140768c770292 0x16741b380f681db 0x23445108ddb185a) (w 0x146c61e854d1132 0x12541ae803918ee 0x39d207bc0ed094a 0xd8e77680e10a4e))) (q (q (w 0x18cc3e68d0511d9 0x1d8438a84b3091a 0x30b41b18eed0b3a 0x2f419b80c900b2) (w 0xd7407b8003000a 0x3b6076849504a2 0x3c5207bc7151a09 0xcde1f083dd05aa)) (q (w 0x289401b80c70921 0x32463b8149084a 0xd74054824b05a2 0x94407688fb01da) (w 0x24ec60a848a818f 0xfc04b8425128a 0x74401c8b5702ee 0x3c6a064c13719ca)))) (q (q (q (w 0x13cc63c40ed8716 0x33449d810702f6 0x9466418077054a 0xdc083841d0ab9) (w 0x1c123844118ce 0x3ab40bb80ed04a2 0x280c04b803f0192 0x4dc063803903a2)) (q (w 0xabc23d81ae812f 0x13c406240c980f6 0x25e04b8c2c818b 0xd5a076cd8f1715) (w 0x8b44f3417783c6 0x177c13c8606848f 0x9b401e825684a3 0x14043bd42af804e))) (q (q (w 0x287a1abc6f30e1a 0x108c2f1435d826e 0x366c0418bb886c7 0x257c2d2441d837e) (w 0x190c4b844418b4e 0x4fc3b3447b8c7a 0x2340e3448b828a 0x26c49b448d832e)) (q (w 0x65c0ca876689e7 0x178e4c28c5a8abb 0x3a303c13503e1 0x4fc0a28ce903c2) (w 0x24b47158d0c8ef7 0x257e589840e9247 0x1a424b8c5450b51 0x34022ffc5ff1212))))) (q (q (q (q (w 0x7a42464909832e 0x108c67d895e891b 0x26160f58d1e92bf 0x279e1e783d10019) (w 0x3d12501cf8311a5 0x37c41b28abf0666 0x29860f68de286cb 0xd9255bc1ed0395)) (q (w 0x7ac0e642c5858a 0x7ac6734365828a 0x6e404182c2957f 0x80c5c94b25837a) (w 0x178630585e09663 0x2fa21a5ccab0695 0x29c1b244838906 0x2c6058815a86cb))) (q (q (w 0x78c1c0853904f9 0x19ce339897284fb 0x52599c1a50305 0xcbc1e680db031a) (w 0xf7c0de81bb0166 0x1b5c35e89d91462 0x166c3b087570e2a 0x5604282db0af6)) (q (w 0xd4a059c53907b1 0x1b9c3be40db86ee 0x3f1a142c285063a 0x82c220431d8a5a) (w 0x1b9e19885a88d7b 0x27423bec39906c1 0x7f427b4b438666 0x92c126803c9693)))) (q (q (q (w 0xb446ad849096af 0xaa43258a269717 0x2b345578aed0c36 0x289e5c586568c97) (w 0x1672576c41b18d9 0x26fc3aa85071562 0x205a558c6d30d9e 0x11941424b8b8946)) (q (w 0x2ca42b8829500b6 0xa1662e870d132a 0x3a022b8c20b1df1 0x18c7d14b938c92) (w 0x283405188249773 0xa9c76c4c158072 0x27e40068517054a 0x6fc44f86d1071a))) (q (q (w 0x2284449818f1eea 0xd9c01c88991422 0x3ce40c782549423 0x28443f042559126) (w 0x4b407188011122 0x2ee460a813d0282 0x28341668d3b00fe 0x393c01c8879049a)) (q (w 0x34725dcc9d10216 0x3064243851b1952 0x3c7c12a88a11126 0x21e444c807f0c2a) (w 0x93473188910216 0x20940968e2f1002 0xe44e88bb90516 0x15d44998906982b))))))) (q (q (q (q (q (q (w 0x63c3a18bad0dae 0x14b440088931e72 0x28f444f88910fc2 0xb441388e61071a) (w 0x3ac09680e3182a 0xa2c73188251c5e 0x93444c8bb9050e 0x2744085803910f2)) (q (w 0x34f405e49339c9e 0x24ce4998003000a 0xebc49286151a75 0x93401c831f1b56) (w 0x2f2492c1531266 0x6d44928c2b1e0a 0x249633e8153049a 0x334c3c280f113d9))) (q (q (w 0x24944008c2f13c6 0xe4499824d0cfa 0x200408a8254924b 0x34cc6a0807f0156) (w 0x93418f8dab072e 0x227c448893310f2 0x2f212ac039124a 0x8b41188d9f01ae)) (q (w 0x249444f82550646 0x95601c8933049a 0x2ac40081151421 0xa1c6a082cd00fe) (w 0xc8c69980f101ce 0x227c7608c651b56 0x93412a851b0a5a 0xe4448893310f2)))) (q (q (q (w 0x956265845481cf 0x16b405588011126 0x3d141cc8251141a 0x226418f8dab184e) (w 0x24cc18a8879049a 0x94601c884b1dea 0x944191838b1881 0x1f841ae88911266)) (q (w 0x94601c884b01ce 0xb3419983951f51 0x39c3f082510db2 0x212c499824d1132) (w 0x3d428a40e78072 0x36ac19183210d12 0x186a07ac23105e2 0x8a406b80670c92))) (q (q (w 0x10a407a8783063e 0x93401c889912d2 0x3d65068ef51266 0x22840de86691cd1) (w 0x367c3e081d3113e 0x4ec06b808f0fc2 0x391c400810b19a6 0xc7c1998d371856)) (q (w 0xc5412688990f06 0x23e03f80391266 0x36ac19183210d91 0x3d42d6808f0462) (w 0x3bd4499824d141a 0xc7c7b68c2a811f 0x3bd4047828b1e8a 0x24cc12680391132))))) (q (q (q (q (w 0x3d66428b0c811f 0x39c04786d90642 0xe4425824d1266 0x5240a08824811f) (w 0x314c1e940e78072 0x18c404786e884a3 0x269457e43218c6e 0xc8e3f68ab508ae)) (q (w 0x1fc2199c3890709 0x115c4d283330646 0x1fb455a85451362 0x2a8433643238a7a) (w 0x15d40e882050fc2 0x1fd41918a9912e6 0x1fcc3fa86690fbe 0xe56202863e8667))) (q (q (w 0x1ca430282d50f25 0x16438a89f107be 0x290431987b106ce 0x25cc0e886691476) (w 0xf143f987ef0646 0x1fd419980390fc2 0xc8c54c85750fbe 0x2a646288bae8667)) (q (w 0xcce19187ed0666 0x393a31fc4af13d5 0x18fc1994649862a 0x3f3402c43338646) (w 0x18bc31887ef0cdb 0x1fc419180030d13 0x33a415b46c98666 0xccc3f889f70d92)))) (q (q (q (w 0x1f9c18c84548d93 0x10a426287dd0b5a 0x1fbc02c8b391836 0xc8c31786310d12) (w 0x1b243ea83330fe2 0x2f9c62d43338fbe 0x18bc3f84429878a 0x1b2617e8e888d13)) (q (w 0x28b43ec81951911 0x1fc43f784b30d72 0x1ca63ed86310c66 0xcc3c1cef705a5) (w 0x73407587d90062 0x1ca46ea8ec50132 0x65c0ca821c8e53 0x15dc2bc89e08fb7))) (q (q (w 0x1fa43948f5c9097 0x1f62394c1d10886 0x22466fc8a5319ce 0x129c589807915f5) (w 0x337c15983b6924b 0x46443942b38632 0x18cc43849338fe2 0x384a4fbc05913a3)) (q (w 0x25ca508c7e90232 0x44c1994a3d8a36 0x2bf6257867295f7 0x6e25dcc4af091d) (w 0x3abc2ef4be796f6 0x63c7a18f32982b 0xfd45e14c19824a 0xc2c79d43f583a2)))))) (q (q (q (q (q (w 0x2bee57d8e709837 0x1621a3c677068d 0x18446eb467796c6 0x1ca43f04c2783a2) (w 0x311e6da8dfe985b 0x31223bac7751a61 0x76444d4c6585f2 0xf6c3ff4c678f9a)) (q (w 0x2272669c801102a 0xa645ff43398672 0x6cc23c8e7a8533 0x1ed2672c33d0676) (w 0x1f523dac7b703aa 0x1ed63da81df03b2 0x34060c783c50771 0x97c18c83691b2d))) (q (q (w 0x34361788e1e84bf 0x1f0268ecd951025 0xa441ef4d1f9d72 0x7440ca81c89a6f) (w 0x34f605589369a77 0x34f21a6c2fb0699 0x2bba6a4cf7f1132 0x146c7e648999132)) (q (w 0x7b444a88930aa2 0x260c6ea80031142 0x226408583550df2 0x278c11c88790632) (w 0x27c5e048999a92 0x21f43b04d498006 0x21f64d4859905aa 0x35be46085251195)))) (q (q (q (w 0x38826c7c1010361 0x6640d74d9586ce 0x27240df4db581ca 0x36fe0f187289393) (w 0x2baa6ebca531d2d 0x100c7ce45558aaa 0x7e40f98aa095d7 0x28ec4b3869883e7)) (q (w 0x32d474749678cd2 0x78c3fe88631eee 0x2641684df183ae 0x330217ac24505ea) (w 0x37e46c94dff98fa 0x3340378d929c1b 0x34846434e13838e 0x21ac01d8b3c9c2f))) (q (q (w 0x21cc31885ae967b 0x2ccc2d54e1f8caa 0x31d46e34b33960a 0x5e46c98e2910c6) (w 0x38a44314e2183a2 0x4140cd8dc71c26 0x1e40378b331c42 0x74443780cd01a2)) (q (w 0x218c7e98e289667 0x66c07e83eb103a 0x68e03781d10346 0x364c71483f310c5) (w 0x1bc0e881a302f2 0x3c9c25b40c38186 0x21bc23c80c3160a 0xf3c6e340c383a2))))) (q (q (q (q (w 0x38a41848d928347 0x23dc63c81a310c6 0x744437818302f2 0x38a470b8b368347) (w 0x68c0828dc710c6 0x2ccc06180cb195a 0x2072061c1d110de 0x2072046c08d0126)) (q (w 0x24e03180eb0056 0x60e0e8803b0305 0x30c0c180fd1971 0x3343dd830e8187) (w 0xcec2b241838196 0x3f4c40e41a384e2 0x364c0bd80fd0336 0x1be037803b03a2))) (q (q (w 0x218c0378cad1c51 0x30c43780771982 0x6cc19d83d280df 0x21bc25e85891472) (w 0xa941e9419b83a2 0x66c7068e288613 0x30c0b0806f07aa 0x32c04981a88337)) (q (w 0xe6c1d08dc7196a 0x34a049c16103a2 0x12dc6c38a390346 0x207471480eb097a) (w 0x5840e8886f1b26 0x1bc04988630336 0x3ae01580910186 0x37546c382a50305)))) (q (q (q (w 0x38a46c98131190e 0x3ac06580cd096e 0x58404988630336 0x1bc06181d110de) (w 0x12dc0e68e288127 0x41c037886f019a 0xec0e8809302f6 0xeac13880d281d7)) (q (w 0x23471484bd096e 0x30c43783d501d6 0x3f40838e3700de 0xec0e8809302f6) (w 0x218c6ff80c280df 0x194064406f80de 0x41c07e840f103a 0x1960e8886f0352))) (q (q (w 0x32d44318e1f1c51 0x19603282ad053e 0xf3c431809b1c51 0x1942b281051b0e) (w 0x32d46ff83ea80cb 0x1946438e2910c6 0x11401f804703a2 0x1bc05a80b90176)) (q (w 0x32b2032c86f195a 0x321c0e5408d90de 0x74465a88631c52 0x1940378045007e) (w 0x307c6c94045811a 0x74464381c702be 0x114032806f007e 0x218c0b483ee80cb)))))))) (q (q (q (q (q (q (q (w 0x74404680651c52 0x5f2049c06f008a 0x38a4431803b1bfe 0x744049808d00ca) (w 0x5bc6e383ea8127 0x218c04981d1020a 0x23402280651c52 0x364c0bc404580de)) (q (w 0x196787884104e6 0x1ff40ed8de110d5 0x7441f78cb500ca 0x21aa032c0450f7a) (w 0x25d43fe81db1dce 0xf440d982a700f6 0x74443780651982 0x2cf2032c0450f7a))) (q (q (w 0x1944318e4903ca 0x3aa2032c0450f7a 0x7944358baf0952 0x1ef443788631c92) (w 0x3c3a037c065008a 0x31d450585651b8a 0x25cc43581db0ffa 0x330c261408d83a2)) (q (w 0x21bc47b808d08ea 0x1144378d130f7a 0x15c2046c06f00ca 0x1d7440e40938b16) (w 0x74405ccf01190e 0x21ac0ed87fd06b6 0x21bc032808d0126 0x19603780450f7a)))) (q (q (q (w 0x41c43789b11695 0x25bc5d7406f80ca 0x74443789b100de 0x1ff2037c065020e) (w 0x1bc43581db0172 0x1143de806501fa 0x21bc6f5404583a2 0x1be01d81d100cb)) (q (w 0x18bc43882f50b29 0x371c6f88ad5196a 0x75c3fe81e10f7a 0x21ac0f1886303a2) (w 0x23602287dd00de 0x9e4046826310e5 0x37c456a83f3196a 0x78443187bd1b8e))) (q (q (w 0x744037886b03c6 0x25d2046c0450fba 0x75c43187fd079e 0x23402287dd03c6) (w 0x1ff40fb87bc8127 0x2b4c43181d503be 0x21bc049886b0076 0x23402287dd03a2)) (q (w 0x21ac01d81f68127 0x77c0f187fd0f7a 0x1143ee886f03aa 0x1ef46788c8c8173) (w 0x218c037886b03c2 0x1143ee80930172 0x3b72022c08d045a 0x21bc01d806f8406))))) (q (q (q (q (w 0x24e02289a2811b 0x2e61028dc90d25 0x2ebc2c584a91b95 0x23e205cc2050172) (w 0x1c3403f89951d7e 0x1ff443080931d66 0x12a443485a903da 0x21bc2ba8baf10ee)) (q (w 0x2a84431803b008a 0x42c45885ee8127 0x2ec77781b88177 0x21c438686cf0177) (w 0x1ff4174862f1bd2 0x2a6443181ed10e6 0x1ef402286930b4a 0x16a2061c03b011a))) (q (q (w 0x2ebc04984a9040a 0x24e437803b0186 0x19601d81ed00c9 0x218416a861d1651) (w 0x2ebc04982c90956 0x218c43b8a990aea 0x114437820503fe 0x341c4b98d070076)) (q (w 0x9404940c38076 0x21bc2d48ca903fe 0x32625780c30076 0x21bc6f581ff0175) (w 0xec03287fd008a 0x1a62032c6cf0186 0x2c0c43040bb8c7a 0x81443182e907be)))) (q (q (q (w 0x1c340468deb0f7a 0xec064887300ca 0x36ca032c04510de 0x37aa046c20519fe) (w 0x24c0ff84411d3a 0x3d0444f409390de 0x359c1788e648187 0x2de434140d38456)) (q (w 0x34644a540eb86e2 0xe6c1d0800a82bf 0x20cc0ed800e82d3 0x66e09c88328307) (w 0x22020d1c4f71a61 0x12fc02c41f79cb2 0xa9609f8cd0853f 0x2eaa156c5471db5))) (q (q (w 0x36e470042c98996 0x29442e8832861f 0x19a441343ab813e 0x12a61cf808a87a7) (w 0x12de66f8a451e65 0x209225fce511f9d 0x1596007883303ca 0x5e22cac6b30f1d)) (q (w 0xc645a640418082 0x18f628d803b10a6 0x1ace052824f05a5 0x3c0c5b3833f1245) (w 0x284219fc2f705e2 0x1d763a089830b32 0x1cf23ddc4cb042d 0x29a446b481d8aea)))))) (q (q (q (q (q (w 0x65c1ad85c89083 0x172242ec0591a5a 0x10a247cc197032a 0x34240cf496f8f4e) (w 0x239e1e288e6833f 0x16f4317896311bd 0x8bc74389638b7e 0xc324bac233046a)) (q (w 0x8bc3278ddb0982 0x3d5c2df85bd0466 0x16ec4ba896900b2 0x63c605430d8b7a) (w 0x494462888511ce 0x8bc11a82331056 0x8d41178d331732 0x8e4186886f0466))) (q (q (w 0x25d62dd85bd0bbe 0x8d41b38a211e49 0x17024d1c233045e 0x1be21d4c3a90ab2) (w 0x25d446d45599ed6 0x177c46d45c192c6 0x25d62de85bb12c6 0x29f2508c54717dd)) (q (w 0x25e4442818511ce 0x8d469989a303a2 0x1704406886f0466 0x236c61489750472) (w 0xc342dd85bd12c6 0x26e442745c1845e 0x21bc44288e719be 0x8cc11a8d331346)))) (q (q (q (w 0x25d411c83a911c6 0xc362e0822f061a 0x23121d4c9b319bd 0xbf43e581e5192e) (w 0x193c6ed849505aa 0x234469985bf0b7a 0x8cc1178845061a 0x376a186c885046a)) (q (w 0x8cc117864f19fa 0xc3618685bf0b7a 0x16fe1b8852507b1 0xe1a2e0c149143d) (w 0xc347ab47cb8292 0x368c46f48d180b2 0x8cc11a822f061a 0x203447c89ec861b))) (q (q (w 0x132c4de810b024a 0xc644628cfb1056 0x1044468896910de 0x177c2ee8239006a) (w 0x8bc44285bd0b76 0xc342e182350466 0x1646148a8c861b 0x8cc11785bb046a)) (q (w 0x234618680390b7a 0x27b2471cfbf0619 0x20343f681eb10ba 0x26f408581250232) (w 0x20ac11c84110996 0x236c5cc85df0bba 0x238c46f862f118a 0x16f42dd88d10562))))) (q (q (q (q (w 0xc6411782350466 0x2214186803910de 0x8ce6308832845f 0x3ee211ac94b0122) (w 0x36343fd430d86ce 0x38cc40845bb81de 0x9f440980590c62 0x269424a87b71b7a)) (q (w 0x164400875300ce 0x16ec0158eb70a16 0x16ee01c80ef1b1a 0x16f628289c50d0d) (w 0x35b22efcd8d1595 0x35cc11783951c36 0x1d4c4d889eb101e 0x3bc75b850b18ee))) (q (q (w 0x177c02c47ed845e 0x2a644088dd90c62 0x31dc3a987ed09da 0x177e0778eb70a16) (w 0x2443f6cfbd1591 0x204c6d480b28ff7 0x1fec2dd87ec8167 0x36f440088110166)) (q (w 0x4ec01c8fb51012 0x1d4c2ef840509de 0x3adc28580ef18ee 0x1fb64cb859a8167) (w 0x124c030806b0355 0x1d4c28785bb041e 0x2024077850b18ee 0x13c409d80390bbe)))) (q (q (q (w 0x3bca030ceb709da 0x1d4c28780610966 0x3bc75b850b18ee 0x24f44aa40618166) (w 0x1362059c22f072a 0x39aa030c0ef00c2 0x124c0488bfb10b6 0xe562858c7701de)) (q (w 0x6aa2ddc50b17f9 0x1fee01c85df841e 0xd9c1c08f9111dd 0xccc567889d142a) (w 0xe408586310ff6 0x31dc07780590276 0x1fc03083950a16 0x16ec27684ef09e2))) (q (q (w 0x1fee02e80630ef2 0x177a406c1d10355 0x20343fd82df159e 0x1de4031805d00b2) (w 0x13c41ca813b0072 0x28522ddc5bb09da 0x3b1c166836705aa 0x209405687b50bbf)) (q (w 0x1fc2dd8c6b043a 0x31dc01c80ef0216 0x1841ca813b0a16 0x63c3a343958926) (w 0x1f1c3df8f9b0b77 0x18cc22e87628e8f 0x1ed473983328ef3 0x27a43bc47fb9296))))))) (q (q (q (q (q (q (w 0x3bc2858c77072a 0x16ee2dd8906901b 0x203402c845d19b1 0x3bc2858c77072a) (w 0x20942ef80ac901b 0x1fc0338c6b043a 0x3bc08587fb101a 0x142c63b80610072)) (q (w 0x2fea030c3950276 0x18c422840678ef2 0x124466c84b300b2 0x19c077850b18ee) (w 0x142c63b80ef10b6 0x3ed2033c061072a 0x8dc7a8413b8b52 0x3ef402c84ef1592))) (q (q (w 0x12c449d84b3095a 0x142c63b849105a6 0x1ac030809106b2 0x1b4117839500ce) (w 0xe52030c39500ce 0x31dc0308ec708ba 0x18675b80ef0a16 0x19e46085bb1101)) (q (w 0x3ada036c1dd1139 0x18603080918a1e 0x231a084c10911e5 0x166a1acc8c90c5e) (w 0x1fb21cac7c91da6 0x23f4249849508a6 0x15ec256c02b0066 0x1d1417d87768bbf)))) (q (q (q (w 0x52c01580030332 0x35dc256474581de 0x2232256c809100e 0x1fee7d287ed8bbe) (w 0x21fc6a2830d14cd 0x1d542ce87fb10d2 0x1b4c3678085131a 0x42c7cd80670e8e)) (q (w 0x114c28586ef092a 0x12b4287802b0926 0x3bc030814b1786 0x1d1402c84c51d6e) (w 0xac37784931452 0x102407780610296 0x143c5fe84ed09e2 0x29a2186ceb70a16))) (q (q (w 0x240c2cd8d6514de 0x1d161178367152e 0x1d1e44a8d650b35 0x2194435801510ed) (w 0x28543a2886d1036 0x1c343aa874705b6 0x281c0de84950d9e 0x6aa00ac2b1010a)) (q (w 0x2edc440474583fa 0x15ac4fa47478b36 0x1fee43580671102 0x21dc7cb89f51119) (w 0xefc3a387fb0af6 0xe5400a81fd147e 0x1b3c24a899b0eaa 0xac47cd8a070da2))))) (q (q (q (q (w 0x15ec59d4015898a 0x3f2c419899f1042 0x13c4204801500b2 0x232a00acbfd09da) (w 0x231c5b38cdb02b2 0x6f436886330f16 0x3f2c249805900fe 0x5441788cd08ba)) (q (w 0x3d3200acda7098a 0x28a44f5848908ba 0x308a00acbfd002a 0x1ecc5b38cdb14b2) (w 0x166c3198755101e 0x122402c84951452 0x35dc3a9845d1f96 0x2ff426280151012))) (q (q (w 0x1743a240159b4e 0x17622e849300c6 0x1740acc1830ea5 0xc3409c80151296) (w 0x13c407780610216 0x142c2878bfd09da 0x2edc41040159d6e 0x20cc417899f0af6)) (q (w 0x131408581390ea6 0x232202eceb701de 0x42c45f862f0b76 0x23b42ef88d28307) (w 0x33142598183118e 0xac2498453002a 0x1740a584ad0a1e 0x131475b80ef00c2)))) (q (q (q (w 0x42c2dd87ec8307 0x3e52186c10b00ce 0x185c18688c90c62 0x1314256818319d6) (w 0x5466284b318d6 0x52c015849308a6 0x143c077806100ba 0xefc72e405d9d6e)) (q (w 0x28fc0c783190a2e 0x20bc4cf857b1042 0x131409c87531066 0x17402281d109e2) (w 0x142c2878bfd09da 0x17607780611d6e 0x186453c8ceb11f5 0x75c3ef41838c26))) (q (q (w 0x75c3f3430d8ffe 0x60c2494395900e 0x52c66284b30056 0x184077801500ba) (w 0x1c475b850f18d6 0x5675b850f002a 0x17646685bb1119 0x1c643485bb10c1)) (q (w 0x3adc2858ac70b45 0x174a0c1c0ef002a 0x60c25784a3090a 0xac751821d044e) (w 0x5475b850b01de 0x60e704889c8057 0x1e0c47d861319d5 0xac2488493095e)))))) (q (q (q (q (q (w 0x5475b850f18d6 0x16a427689b08057 0x876117820b0d7a 0x18c43e78b550305) (w 0x16425884af1a2e 0x874287810b01f2 0x18401580030296 0x3adc285801501de)) (q (w 0xac28780f88307 0x5942d2421d9d6e 0x8744d884ed1f72 0x5475b850b0306) (w 0x18401580030296 0xac7e5822f01de 0xc4a00aceb70a1e 0x1d6c460402b9dea))) (q (q (w 0x5961b3835e80c3 0x1620c1cdf300b1 0x13543b1421d8ef2 0x216c1afc5c9044f) (w 0x117426b8eb7028a 0x3752256c01501de 0x3a8c735450b83ce 0x136c0a284930142)) (q (w 0x135c0488acd00b2 0x5600a80ef095a 0x2f02048c0a11309 0x540018039170a) (w 0x150449c40ef8146 0x3bc256c22f0a1a 0x18c67c40ef8146 0xbfc0d481b30602)))) (q (q (q (w 0xfc40b08169054e 0xbfe11781fd1602 0x5a40058e4107e5 0x7f463a82ff07a2) (w 0x2e140a580ef0172 0xe40018151002a 0x3bc10e42ff845e 0x545c282ff0296)) (q (w 0x87601c800302a2 0x11640fe8a4f0e71 0x12b217fc22f00ea 0x150405982ff00c6) (w 0x58c0b6816b123a 0x544077821d0a1a 0x8bc01c80030296 0x3be13983f28167))) (q (q (w 0x13420a5c22f1951 0x7f456f4151845e 0x5ae1178b3082c7 0x34ba0b6c3a11311) (w 0x42210ec22f14fe 0xbfe34186870cd2 0xfa423c847f0ca9 0x28721f4c1ad0362)) (q (w 0xe7461c44598c4a 0x1e741c48cf713f6 0xe26117862508de 0x11fe11783cf0905) (w 0x1ec1f583a517d5 0x11fc4fd8e6107a2 0x36d223fc22f0812 0x16454683cf15ba))))) (q (q (q (q (w 0x11b432a862b05f6 0x11fc67b847308b6 0xe2431284091cde 0x6bc17d8c3e88b7) (w 0x8b411883cf08b2 0x2acc2368cf708f2 0x8b611786250806 0x27ec50e8b470ca1)) (q (w 0x2acc2368cf7045a 0x1894201838908b6 0x115c30d422d845e 0x18944ed8e611c56) (w 0xe261168a0b045e 0x19541f584b919c9 0x11661e782310f3a 0x8c423a8ce507dd))) (q (q (w 0x186a22dc30b079e 0x17c62b828d1d32 0x32c419e83e90366 0x116c327830b079e) (w 0xe2422c823105f6 0x186a1f4c625045a 0x6a440b85d5187e 0xfbc1e78231067a)) (q (w 0x193c1f4847d08de 0xf3c22c82fb08b6 0x8b6312822d0712 0x247219ec22f081d) (w 0x8bc5074389845e 0x103e1178aa687d3 0x26c222cc22f1509 0x8bc4a2445b845e)))) (q (q (q (w 0x11f61178ab488db 0x2d4a23fc22f1271 0x8bc55d4483845e 0x13461178b048973) (w 0x2a006c22f0019 0x8bc003400b845e 0x135e1178c3c800f 0x23da26dc22f1841)) (q (w 0x8bc622450d845e 0x168e1178c308a1f 0x33522e9c22f1765 0x8bc64e45d5845e) (w 0x18ae11789368bbf 0x2062328c22f1a51 0x8bc3b74739845e 0x1d1e1178d2e8e8b))) (q (q (w 0x390a3b7c22f1c05 0x8bc3754783845e 0x1bb611786ec8dd7 0x39823cec22f1959) (w 0x8bc2a947ed845e 0x1fee1178aee8aa7 0x194a406c22f12a9 0x8bc1c24653845e)) (q (w 0x20661178948870b 0x2eba415c22f1c4d 0x8bc397485b845e 0x21be1178e008e5f) (w 0xe3a442c22f1cfd 0x8bc198438f845e 0x23161178dca8663 0x3d12468c22f17d1))))))))) (q (q (q (q (q (q (q (q (w 0x8bc22648db845e 0x237e117893a889b 0x24b2471c22f139d 0x8bc23b48e7845e) (w 0x102e117840a88ef 0x2f2247bc22f18b1 0x8bc42348f9845e 0x12f611784bc908f)) (q (w 0x1b9a48ec22f1e95 0x8bc62746e7845e 0x248e1178922925b 0x279a49bc22f1df5) (w 0x8bc7d84939845e 0x13ce11784f29277 0x1102162c22f0589 0x8bc35e4441845e))) (q (q (w 0x24f61178efe8d7b 0x12d2356c22f0d59 0x8bc2b844b5845e 0x25161178d3c8ae3) (w 0x2e2037c22f00dd 0x8bc6f540b9845e 0x236117808c9293 0x5a24aac22f1719)) (q (w 0x8bc1874169845e 0x8be117833e861f 0x56a06dc11901b5 0xcfe23381571eb6) (w 0x258e3ea8f751029 0x200466983c50175 0x2ee3ff87ad0e22 0xe435e85ef12c5)))) (q (q (q (w 0x204433484ff0176 0x201405c80ba92c7 0x15d43348fbb12c6 0xf7a05dc8071022) (w 0x32fa4b1c80116ba 0x20163ea88050bde 0x7f453f8c750345 0x228c092840c8347)) (q (w 0xfec1fe8cae92d3 0x1954238838892eb 0x22c2238c9eb134a 0x135c4c2cb85002a) (w 0x8723cdc79b1313 0x87617d8b4918ea 0x21ea4cbc2fd0ce5 0x139c44249a398b6))) (q (q (w 0x2a021a6c2fb069a 0x362a4d8c3fb07fa 0x22944dcc3fb07f2 0x27164d8878f0e9a) (w 0x21ea4e7c57b17c9 0x146c71c49c5938a 0x229c0f684db0b4a 0x22942b685750af6)) (q (w 0x1e3c3a0874d115e 0x200c1fd83f91362 0x3cba4e2c87b138a 0x200a4edc3fb07f2) (w 0xfe44dc85731dc6 0x18cc45449e787f6 0x22ac318884c93d3 0x15144c249eb938a))))) (q (q (q (q (w 0x22ac31788a893f7 0x25a44014a07938a 0x21ec3c789b0941f 0x2aa43258a0e9363) (w 0x28c22e8ecd05a6 0x1d044f58a070516 0x5142064a0f9362 0x11544f388030216)) (q (w 0xac41fd83fd114a 0x279c507870a93cf 0x1d044f5887b0632 0x22924f3c9b10e9a) (w 0x42c4f681850ae6 0xfe44b4840d1006 0x1d343a089eb07f6 0x75c63d49699362))) (q (q (w 0x2294453887b1006 0x12b440c813f0fc6 0x26c436a8aa90c56 0x283e5038969130a) (w 0x229c50ecb8b08f9 0x27440187c309fa 0x27144558a0f0156 0x108c4d8898313d6)) (q (w 0x281c4b489850a36 0x61455b496993ce 0xfe44dc85731006 0xbdc16849b187f6) (w 0x10a65a88428938b 0x200c7d281d90f85 0x30ac555870a93cf 0x21940a38197032a)))) (q (q (q (w 0x146c4e749eb92d2 0x22a44c288a5115e 0xfe4055884d0c66 0x253c0e481d107f6) (w 0x25a4432814713d6 0x1f0c6fc870a939f 0x7440f280971bc6 0x21944538039111e)) (q (w 0x3ab438549eb92d2 0x25a44328de3126a 0xe4584888e940f 0x2132507c96910ca) (w 0x4f44f683610e4e 0x219401c888f032a 0x281c0f487c312d2 0x1c9c3c0870a8e4f))) (q (q (w 0x22ac50788ad018e 0x16745708315092a 0x1e2c3aa87970cca 0x1d0c39d89c30e2a) (w 0x1f0c3f185270a06 0x27ac50381e903ce 0x21941fd83fd07ee 0x229c4e788a312d2)) (q (w 0x22b437b89a28e4f 0x146c33386690e2a 0x276c5f28bbf0e9e 0xff41fc88af0af6) (w 0x1c9c40181dd07f6 0x21944538039111e 0x269237bc8a512d2 0x335a286c9850a1a)))))) (q (q (q (q (q (w 0x179c7cf868706ce 0x26141b1851b1f96 0x1c9e1268ceb0846 0x1b5c1f0864d0379) (w 0x14f423f464d8e2a 0x22ba3e1c423130a 0x26e43a4878d12ea 0x2efc2ba8ab8914f)) (q (w 0x229c40188af0cd2 0xfec1fe83f9114a 0x21ec42388ad095e 0x20644d248a78dee) (w 0x18c445388aa9033 0x213642689e9109a 0x22bc4528669177d 0xff41fc83850aea))) (q (q (w 0x229e37b88ad07f6 0x140c296838f0fc5 0x22bc4ba878f0e82 0x18bc45588a71146) (w 0x22b437b83fb07ee 0x7b469f43f79152 0x200c04f80a50e16 0x25a443289b91362)) (q (w 0x1e3c3a6884d0dee 0x213412688a512ea 0x21ec457896910ca 0x200a04fc8ad07ee) (w 0x1bdc4dc89b10156 0x42c6a340a5909a 0x26fc3c6840d0cca 0x3dec21180a50e92)))) (q (q (q (w 0x25a443283fb07fa 0x2ac4f343f7909a 0x223c1fd83f91afe 0x1bdc4b488650072) (w 0x184c506807f109a 0x25a443283f70c2a 0xfde43d88a5109a 0x27440187b51f49)) (q (w 0xfec1fc807f0156 0x25a44328039111e 0x39346dd43f9909a 0x18641c6870b0c9e) (w 0x123c397845d0c1a 0x383c2578b6307f2 0x18bc33383151156 0x1d243c6865f0cca))) (q (q (w 0xfec1fe80c7014a 0x219404f884d0dee 0xfdc454887b12d2 0x81c624409f914a) (w 0xfde12289c4814b 0xd0c67a8df91049 0x17ec1cb8e5687f3 0xff633a833c87f7)) (q (w 0x10360a2813f133d 0x2b22fdc0a70bbd 0x2aa44d2855f0966 0x1c2e2598cc48def) (w 0x1f8e0f48ce716dd 0x13b62c684ed0f05 0xb3c3f383671eb1 0x200e1438a7f151e))))) (q (q (q (q (w 0x22141f68e051f15 0x63c31788c71006 0x200e18c8be71b4a 0x6e2115c22b116d) (w 0x74c400484d95ea 0x21963da87e10f82 0x213243dc92f1511 0x2cbc2a8484d831e)) (q (w 0x216471d488f8af6 0x31f469248a383ca 0x23640b587d2914b 0x229e40a81d703a6) (w 0x2222454c1df1461 0x227443988ef16b6 0x354444948ab91e2 0x42c31548ad912a))) (q (q (w 0x26cc7468353003e 0xb0415d83e10e1a 0xb7c42c48af80fe 0x235424a88df0b3a) (w 0x151c1c48541102e 0x7c45884230a36 0x42c08981250fe2 0x22bc4c7887307aa)) (q (w 0x175c1ea8b5510e6 0x22be0f48bc690b3 0x22e245bc39713e1 0x149c2ce48b99406) (w 0x81e1038c6492d3 0x7fc6e9827702f9 0x1bca13bc0fd0a8e 0x25d61b7811303aa)))) (q (q (q (w 0x7f458084f71271 0xe841cd8f30931f 0x155c42d498f931e 0x7bc04d81c68aaf) (w 0x78464487ce838f 0x7a476249a38fe2 0x1b3405883e09363 0x22743a1836f0e2a)) (q (w 0x21cc0f58853197e 0x27b461289790216 0x6541ad87f11192 0x18cc7898a128163) (w 0x20ec3e780b100b2 0x6544d188bb0cf2 0x322404f88c906b6 0xdbc45440b1832a))) (q (q (w 0x23bc71a88269347 0x1c544d1889d011a 0x252428d88530e86 0x21cc46484cb0fe2) (w 0xd6c0ca8c031266 0x1f3c0f68fc900b2 0x322445d80b111aa 0x126c47d40b1832a)) (q (w 0x194c251859f0156 0x1544478449b827e 0xd9c45487131306 0x2c3445886590a36) (w 0x2ac3e7805911f6 0xd6c3f888c90136 0x126c69d88d5113a 0x126e01c80b1027e))))))) (q (q (q (q (q (q (w 0x4fc24d8195039d 0x261c62d449b8162 0x27b454f48278af6 0x4fc1f0819503d2) (w 0x21cc1b781d10162 0x22a61ad87f10936 0x2c3467684c517e1 0x6544f648b191f6)) (q (w 0x22a438687b31162 0x2c409f8005113a 0x2afc24d88730632 0x338447d449b8162) (w 0x4fc444849b1f92 0x155c22040b18162 0x128c2cf44419292 0x1fc00484510ca6))) (q (q (w 0x22240588811128e 0x114425086d51192 0x369401c889d0012 0x114644480b11022) (w 0x104c477852917a5 0x1a7c07889e10efa 0x15f42bf80550556 0x3f40ff83350aea)) (q (w 0x251c5008d9b0246 0x1d043a689070672 0x20ec06a84a10daa 0x16452688e911ba) (w 0x2c44088da5194a 0x227444483c51192 0x1102155c09f0072 0xaac45d441383fe)))) (q (q (q (w 0x227444483c508a2 0x34dc10a42ab8072 0x16c1be83790e1a 0x5cc2dd87f10d9e) (w 0x42c09681b9109a 0x114445d84cb0556 0x36941e28ca511ba 0x227444480b11022)) (q (w 0x25920b9c8c90072 0x26fc23185050a42 0x4543698bb70b76 0x232446e84cb0672) (w 0x27c3f888891022 0x5ce0b988f08557 0x1fc419cc79d089d 0x20440b981d50883))) (q (q (w 0x5ce01c889d0162 0x1072228c78b19e5 0x494464883b1b4a 0x1d0c39d86d713f2) (w 0x22ec22f84cb1a46 0x35428d854709a2 0x21cc05888111192 0x25243ce87cf02e6)) (q (w 0x1bac477441d83fe 0x11f441589a68937 0xf4c24d44a19292 0x1fc40b9887311e2) (w 0x128445d84cb083a 0x40c65e449b9192 0x2f74251845b030a 0x214c3a186d70b4e))))) (q (q (q (q (w 0x22ec24d85a50a36 0x232400487cf0942 0x204420e8afb0fe2 0x116e0b988730162) (w 0x126e0588da51021 0x126c16485751219 0x2c44088afb0a36 0x10740b9887308b6)) (q (w 0x126e22d8edb1192 0x116c24d816b1175 0x22246d28bbc88b7 0x81444e836f0937) (w 0x2bec22d81d10fe2 0x20440b98873083a 0x1b3405b41738162 0x1d0c04087150dae))) (q (q (w 0x2de04f885317f2 0x1a9a20ec1dd1949 0x27c38e445b813e 0x100604f84008943) (w 0x2782251c09f0e41 0x27c3914505813e 0x167e04f869e8aaf 0x329a329c09f0d45)) (q (w 0x27c509469f813e 0x1a9e04f8c9e8d47 0x2f3238ec09f0f49 0x27c2c04721813e) (w 0xec604f83b08b03 0xb5a161c09f0585 0x27c5e742d7813e 0x64604f81908e47)))) (q (q (q (w 0x1382298c09f0a61 0x27c4e544e1813e 0xa5e04f82968efb 0xd2a000c09f0001) (w 0x27c592434b813e 0x212e04f884a8f4b 0xcfa454c09f12cd 0x28c3b2409f813e)) (q (w 0xc8601c8320867f 0x36fa059c0090165 0xe41fc48b18b1e 0x22ee1188ce487f3) (w 0x355225ac4b51279 0xe43c249338072 0x1d7627f875c8f0b 0x252a05bc1d3016d))) (q (q (w 0xc8444e493d9ec2 0xae01c802a92cb 0x259e09289c116b1 0x13c40628b1902f9) (w 0x38ec3de40c589d6 0x1412278c87310d6 0xd4452a831b0b3e 0x77445288a08637)) (q (w 0x76c3e981d70fea 0x2b6a282c81511b2 0x141445387f50a8e 0x1bc46c450583a2) (w 0x205445288a103ba 0x141445387f50712 0x10f46e98c0e80df 0x15c442d85890892)))))) (q (q (q (q (q (w 0x76c45088d90d26 0xe2403787d303b2 0x74428288a70fea 0x2a42ef406f902a) (w 0x14161268d9e887b 0xe7445081e307c1 0x35ac3a188450e2a 0x233476a8bd306ce)) (q (w 0x146c28784f50fea 0xb5442388d91e1a 0x106c19e841115fe 0x17fc33a88448b13) (w 0x106c19e858916ce 0x182c24445899e1a 0x27fc5c385890bba 0x1f9a2c4c5c311e2))) (q (q (w 0x27f22efc7f51a02 0x9c44374095812a 0x2b122ffc2d11bee 0x2944445864d0f42) (w 0x1ffc3ef888d018e 0x2b9a326c0e10496 0x241c46587e7158a 0x2052349c0e10216)) (q (w 0x1a4c3ea8813158a 0x1b3c48980c701c2 0x19341f0870d0e22 0x52409b82d105aa) (w 0x2a450f810b0286 0xe043f346938496 0x9fc1e2884d1196 0xe0447948a58216)))) (q (q (q (w 0x31c6d488a50fea 0x4dc169864d0d26 0x287c08581430292 0xc05e824b0152) (w 0x52650f8149000a 0xe40a4894d10c9 0x287c09b80330286 0x34b43b241498152)) (q (w 0x1fc451b81e7032e 0x35408f810f01c2 0x1a941d8859f1022 0x20ec46e88890782) (w 0xedc02b83b881ab 0x23543ce87f080af 0x204422781dd03aa 0x1fc169410f913a))) (q (q (w 0xdbc089849a889f 0x42c31580e08c9b 0xc6424d89c70d27 0x85224dcda51112) (w 0xf1447848a580a6 0x1d924a6c889114f 0x145419e804f09a6 0x373421e800105b2)) (q (w 0x384085811b0a9a 0x6ec5ac81b90032 0x25344fa87070daa 0x1fc46d288891076) (w 0x2d5405782b10c9a 0xb843e783d50692 0x16437f870d07ba 0x1c1c36a81bb0576))))) (q (q (q (q (w 0x36944448f0913ea 0x2be04083b0809f 0xda402786a505d6 0x6e41ee82bb06da) (w 0x1bfc36a870d0376 0x23744fa8f090e0e 0x229c6d288891076 0x3e8434e404f9112)) (q (w 0x15e4270411b8792 0x16642ce84370026 0x1b2c4c1815b02ae 0xd4458e80510df2) (w 0xaee08981d71536 0x1674009818d013d 0x56c0dc895b0b32 0x75c36586d51306))) (q (q (w 0x196c58a40138226 0x167c200818d0af2 0x13a407d86bf0d86 0x55c21d801701b2) (w 0x5e19581d702b6 0x6c2bc84350635 0x256c2cc859d031a 0x1b3436787610372)) (q (w 0x1a1c1a980170d8e 0x4c3cf86f914ae 0x14e40eb81130576 0x1f340f087ee8027) (w 0x27e5698746802f 0x2b4c32b82790759 0x167c35240d987e6 0x36617d80d881f7)))) (q (q (q (w 0x55e61681d115a5 0x3f2449a8a2b0b91 0x2b320adc1d10156 0x73415dc0330c32) (w 0xb4c7e489350b92 0x56e0ad81d10156 0x27a18dc2f91965 0x54c12782450542)) (q (w 0x362150c2f9013a 0x20442598ad31996 0xc6c1508faf0c5e 0x3ed45e1803905f2) (w 0x54c2c781d102b6 0x352c698415b83ae 0xc2c79d86c50c4e 0x3ed45e188111f5e))) (q (q (w 0x164319863102a6 0x54c36283ac8543 0xe8c491431b8072 0x282c6098ad30636) (w 0x3c4c164431b8616 0x614464801f0cf2 0x32243b2810b028a 0xc6c0588935017e)) (q (w 0xe402c863102a6 0x12cc0d080ce8637 0xc2c3b9809b1912 0x74418d88fb0343) (w 0x163c0eb815b0542 0x345449f88248637 0x226c04d84b30d72 0x78c0e8831b113a)))))))) (q (q (q (q (q (q (w 0xa8402c86330c62 0xc6e2c781d702b6 0x7c2938f850591 0x1f1c085877b030a) (w 0xe40f081cd0396 0x54c2c7869b126a 0x35646f2432b83a2 0xc1c6ae87d10f8e)) (q (w 0x2afc695801f1ed2 0x282c19580a7001e 0x1f3c01c8045126a 0x18c4150831b0d36) (w 0x7840eb815b00b2 0x54e2c781d102a6 0x1f9c1df84bf03ed 0xfc43f98f850fea))) (q (q (w 0x7c00683071aba 0x1fc455f8d2b1416 0x1140a9858f0fb2 0x18c40e889350072) (w 0xefc25f876682b7 0x214a0f0c3f11892 0x382c1448fcf16e2 0x15ec0f083071246)) (q (w 0x42c410882f133e 0x31d4505858f03e2 0x33b41c886310eca 0xd6c3b180390442) (w 0x7c602c8633126a 0x1e344918fcf1c15 0x15bc0f08749060e 0x20bc4cf84cb0af6)))) (q (q (q (w 0xe440f881851342 0x8845058ced18ea 0x56c1ad87630eca 0x74449a8039008a) (w 0x56e02c86330c62 0xd9c28d8f031b21 0x3e140fb8af10592 0x1f9c085801f030a)) (q (w 0x5143f887ef0396 0x56c78080a714ea 0x74402c86310c66 0xe402281530b1e) (w 0xc415d8a7882b7 0x2ac7e481cd0b92 0x56e0e8893502b6 0x1dd20f0cad31cbd))) (q (q (w 0x7445058c7502da 0x20420f8c58f1786 0x3da20fbc7cf03b6 0x76c63a861109ee) (w 0x1642c78bc303a2 0x56c0f881f70c62 0x7dc31880590346 0x163c0ad8bc303e2)) (q (w 0x7de6b1805882b7 0x24d47808fc90b91 0x3c0958d3a8543 0x252c0e889351e02) (w 0x163c0ad8153185a 0xc6e69d88248577 0xc6a195cd2d1f65 0x252c0e88ae31e02))))) (q (q (q (q (w 0x4c409587008637 0x252c15d81e50636 0x163c0e8815b185a 0x74476842bb82a6) (w 0xd9c5218cde8637 0x232422981791b36 0x6140838239034e 0x237c01b85d30926)) (q (w 0x109c098803f1fa6 0x2c418d8765145a 0xa8402c86311112 0x26c62580450f0e) (w 0x163c0a98c2d03a2 0x4ac45740378576 0x3c9435d899e8263 0x8944918e0b0512))) (q (q (w 0x4c44128229105e 0x104421181a71256 0x1ae42598d1512f6 0x74404d8c4b006e) (w 0x163c0a98c2d0576 0x1b60368810806f 0xa2643c81dd0ffd 0xc6e40a81dd1141)) (q (w 0x28021a8cee50779 0xd521c8c3bb1332 0x3e4c43943ad8216 0x100666b80588763) (w 0x2c72213c5c70cc1 0x10de1bb84358226 0xef221dcb4319ad 0x10da270c95114f6)))) (q (q (q (w 0x257442744e98632 0x8e41a745c793ea 0x9fc1f682cd06ce 0x1c1c4fa83bd077e) (w 0x1f7a166c3190df2 0xd3e4458f65122e 0xe5e1c683971ebd 0xfb6449818f10f1)) (q (w 0x252a094c6530251 0x66a2e9c2ef05da 0xfc71b419b825e 0xf443a3464d8272) (w 0x1b0e7e280588d7f 0x397c1ce83cf07e9 0x191c0f043f59886 0x343c5e181d105f2))) (q (q (w 0x2f0c63e83f50fe2 0xfd60a9858f03c3 0x191e01c8a2f1f11 0x63c18c857b1ca5) (w 0x1b1e1df87df0fea 0x1f9c3ea87f31496 0x397c1828039008a 0x2f0c0a983f50c8e)) (q (w 0xbe40ab43058b1e 0xc145e1863100b2 0x1fc20abc1530b1e 0x1b1c5e181570ee6) (w 0x1fcc01c80450faa 0x54c2c787e707ea 0x744448815a82af 0x1fa20abc15702a6)))))) (q (q (q (q (q (w 0x339c6eb43058666 0xa9453a883287eb 0x55c0e88ce70122 0x14f441583408123) (w 0xc1c4d2844a854b 0x150c2a288f90e8a 0x12bc4b984db0ce6 0x24605c80908683)) (q (w 0x18bc469809d1165 0x10e43b885f08897 0x1a1422585c50432 0x1e2c3cb86610d06) (w 0xc6453386f51366 0x235c1bb88d90cd2 0x220418282591eee 0x2e8c609444b85f2))) (q (q (w 0xb3a29ec039182e 0x262455483110c2e 0x18bc469809d124a 0x44c225853d11aa) (w 0x2e45e1880905f2 0xc1401c804503a2 0x340a225c09102ae 0x14f60ab81d118fa)) (q (w 0x17c61f58f891de1 0x55c3188c1311a9 0x234a323c44b00b2 0x9ac365c63306c6) (w 0x55c29e864704f2 0x9e60b5844b00b2 0x9e4185816b1ea1 0x55e225805902ae)))) (q (q (q (w 0x2440ab80b91785 0x55e0e88c730123 0x9e643f857b1119 0x102c03c89571069) (w 0x320c06580d102d2 0x28fc083816f02c2 0x1dc42240cb87d6 0x5861f581af0736)) (q (w 0x5a61e783d11089 0x1be560812f00dd 0x1bc03b80e50195 0xfac0b0839b108a) (w 0x744048815702d2 0x39403180ca80df 0x32e03b81af1b6a 0x3e2c1f5839b1ebe))) (q (q (w 0x39e41e880ca81cb 0x3942bd85f10736 0x74404880b900de 0x299a037c57502ae) (w 0x1ec40db86fb168a 0x2947058a3b1ca6 0x36bc0b4808b0632 0x2441df83cf07a2)) (q (w 0x55c0e88039008a 0x1be0488f4700de 0xd1a052c139164d 0x3042a681a901e2) (w 0x4140978b6902fa 0x153419283468183 0x30411480b302fa 0xe41cd8105014a))))) (q (w 0x1640e880911d62 0x1643bf806f05f2 0x1cc2037c06f05f2 0x1982052c059013a) (w 0x204c52c8a3b0f12 0x32e1418dec8183 0x72cc750121 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13903901385238838151036934),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,2454419179369517882660587839938585),(10,1728663),(11,8486186900221437157409),(15,14362787926),(16,103375185313602399407587400),(18,136904701649097),(20,569517707961641409315949715604),(21,8855261411430918094992),(23,118761685377159),(27,1040437077709955105),(28,1581239),(29,14564114486),(30,1035928528602734689),(32,55616823422429918951276679),(33,65289410570967669760229511),(34,12214255649),(36,104580053358461655569883162),(39,8854941594276669423647),(43,1414163272303001611),(44,1425454),(46,4575161866133491146774),(48,106393736952029016475959328),(50,15100985398),(51,67703388042617239539802134),(54,8855301933377975492641),(55,968380033361125409),(56,55009150391789777202700310),(57,8265006136765312401441),(67,61479310120979652655408114430147624994),(68,1085497268072161446),(69,98967590600762),(70,16711950529),(71,127005874454574),(72,118210453241889),(73,136354542829622),(74,1085463728604979335),(75,123157584338977),(79,7121235942205115662496),(82,11611021358),(87,117570065252510226595323919),(88,131952066846832),(89,106113476518027),(91,136128068521894905138697534466619531771921),(92,15101255873),(93,1039942174378630452438081404958),(94,963870935370252352),(95,106113543618705),(96,614066016667550815974798540830),(97,9150593972439249518625),(98,527426234951974958342899630214),(99,16711606407),(100,132506252132406),(101,4126059831970073693209671825476426527486083106),(105,75264524664630714949877933),(106,326700151378299546211801669983348491108358),(107,72542633514826559015665803),(108,614091104940895227216301129880),(109,11437526309087280939033),(111,2028471242300489109506482273075206),(112,1753174),(114,118210453479457),(115,968374535333167168),(117,36574286156377732552253472),(118,4543789635498434097596882393235481),(119,869295894494969993),(122,1040449723704852630),(123,130870831952068450076327953),(124,936857585822449803),(125,247603725516224686323537100806),(132,1117015867252506713),(135,1080969474289303585),(141,114859537981668596111482906),(148,212942008510136900825406062598),(152,716156463257624718),(157,65289668969503738597408801),(164,123707340480647),(165,123709555343560),(166,63145347823020697107979014712485896223),(168,106115557032075),(169,6509830169),(172,67705675727151245697269793),(173,106112536551457),(174,16118735366069781337302544433209884686),(175,1008905832937685025),(177,106115221528729),(178,100617260679225),(179,309514329630048393312789061646),(181,15101255825),(182,1085473624411078809),(185,131956496031856),(187,55314223010125686260637729),(193,100615985487918),(200,14942272559708702466054),(205,8265109703064537874528),(207,4564077014091170031201191548076175),(208,1085473623807090833),(209,869290945954390046),(211,14362001441),(224,114362498277521),(225,85222285762590),(226,309514329630174494103362068497),(227,716157013416132753),(240,75263897281637287706501144),(248,8892199925127169450017),(249,9150598470542459920441),(250,27808651550403491478626326),(251,864779100056191022),(253,7969898747490334834833),(259,1121502421832638609),(260,1013410532143865998),(262,69519064258371369843417120),(264,80273610948643),(266,30225064158939170161885194),(267,12618009843415447429145),(268,23757373539),(269,91819019944070),(270,132504104591513),(271,98416089710726),(272,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,1035923581605855366),(277,1035927981665935533),(278,1085486271210987680),(279,9187564043225642967215),(281,67706930159792552986853409),(282,67706930159792553322397729),(283,9150620989089882620001),(288,10847144907794660253702),(289,569517102945257196904988704902),(291,1080969475833340048),(296,9187564043224032452788),(297,819750800968704134),(298,29622040279825436448768031),(299,1035927981128999046),(303,6368924223201740032944703751462958),(304,7870367244415686452791706793541649),(305,132506721984657),(306,8892371075658583056529),(307,2129900615736198756450881027457048),(311,1008911871862104089),(315,8302003200008184316051),(316,6510321722),(317,128102769434758),(318,36573585072016539659739153),(322,170159794518617228824233075964402372706330),(324,864777996383764513),(326,95669055742090),(331,14315123814493300858897),(332,33853944681719847845167138),(335,1085494517279367214),(336,96218006151321),(337,9150666047630171045977),(338,557138609836955832394330603660),(341,4868253721609664731257094565191712),(342,1013428124397019281),(343,1035919732711039073),(345,777520038636113978410867761199),(347,123705729663118),(349,9664471073),(353,14351832620417824284678),(354,453139555803097756709925568650),(355,8707899145067970306223),(356,3394610785512998518806),(358,129362183934707519224995866),(363,34712057819312087065533747433459632737751801389090),(364,13758750865),(366,1080943079768596527),(367,1080969473349263407),(369,123616834470152191827386402),(373,2271877479334687806636249575604240),(378,1040427732532715665),(383,113648177637759674756169784),(386,118207701319704),(388,105565801316529),(390,711652310518284321),(391,1049437680969285774),(392,1117024664487215319),(397,864777998196023329),(398,12618117929805699014681),(400,12281847872),(401,1013429227599626264),(404,1040428282691068039),(405,475421871493868425638172508224),(407,114859759342597481028821024),(408,121510599196814),(409,123709487775768),(410,100617461899411),(411,792352958149339777467081490464),(412,72543851076488919922901025),(414,14228750536),(415,8855225365589321105520),(416,1085491219684401312),(417,100615985455249),(421,3568255355512842314900971159197495528282857478),(422,1121528813870129327),(423,614064202946775497104503005216),(424,17833500702891379806879758),(427,436943330768311068062866956005191537016864),(428,16108011610),(429,10671562899),(430,100617059246215),(431,1035915335268647046),(433,127558852731046),(434,118210453299335),(437,123617129618052973334986786),(441,36574286124849236289986582),(449,2398324453952106733582),(450,1117025213840326871),(451,14429634695),(452,119311441690777),(455,16175079577),(456,27808651550404043046469658),(457,12618392688416839622726),(458,711652310518546465),(459,1121498024323154010),(467,1121523315305160857),(468,1860019085455581222),(469,67706930236360894014677025),(470,1396198901304148006),(472,131953610063923),(473,4612231016111217016920),(474,27506309415035391927640086),(489,4612231001816558919705),(492,36574175444400737622622240),(493,11806479192865622130736),(498,118207567044691),(499,126458199924875),(500,8301989710652933456032),(502,105557411487771),(506,8265109706913365500000),(507,1085494515534733454),(508,100615985438784),(509,1121523313090658473),(510,1121531011081502901),(511,1117015867252219962),(512,1040432681274490926),(515,123708548309127),(517,869296444452053127),(518,968361341193633916),(519,1013428127350218902),(521,1843353),(523,1765467133854670854),(526,37782510941170765541007391),(527,9187559539076260069576),(531,13651113089833116254247),(532,517287690242628605853346771535619414253600),(533,9187559539076595646664),(538,16926990841650492131721241),(539,36572035410388216220696601),(541,1040432131384664214),(542,118209245266055),(543,57123921881760154756759566),(544,72543851076488917170790424),(545,1008889889078911009),(546,8855446081008154804368),(547,648586519216644111),(550,66800678634040638034854036),(551,96218677297167),(552,15385107025064159043639),(554,29622040257307438311915551),(556,7933045819780329840787),(557,1823976541990764550),(566,968386083359498375),(568,8892371093253386535065),(571,130306356625550),(573,37783101264017565484982304),(574,123709622509772),(575,119311240315022),(576,1062970472298815628),(577,75264635363109005894017224),(581,9150553421901131235448),(582,87421241925771),(589,594281039562445027668213891103),(592,1787984033285242952),(593,1824012830304206920),(596,9187311809207695777850),(597,136905372827849),(598,977399326908276878),(602,136905372737696),(603,29622040279825436851494950),(604,136904298930380),(605,127005942538409),(606,136904298463377),(607,309521583221999196218746953783),(616,123709622419609),(618,1425511),(619,136903762043084),(621,1085491220020125856),(623,3732416480631746550397719739105311),(624,52178486814857015110190098567072727066),(625,856689871660317657048476237834),(627,1121528813869990061),(628,36572183006858804033962009),(630,1008927826995937430),(632,871582331471045670604538036256),(633,1040449722094108817),(635,869290946692645017),(636,127008022642834),(637,458075596825053846703043764238),(638,12987016787981636984849),(642,9187564043223428407471),(645,96217938993291),(646,127008425828554),(647,136903761952921),(651,12765561280206010277919),(652,7140264899977870736787841149567002),(664,15052993577442018426905),(679,16106602543),(680,12987070831177367224352),(681,1121528813870047385),(682,36573363742594709521121305),(683,1837523629186318408),(684,1400669517797580822),(685,1121523314298642585),(686,1116980129165262968),(687,14429577351),(688,1117015867454570648),(689,123708615418001),(690,67706930105748257946779681),(692,131956832206944),(696,1013424279059439769),(704,15053106169082507141192),(708,75264155603633600939819095),(714,1670888794243072032),(715,100617126207534),(719,1751918947952836614),(720,788217356300263559),(721,136904298930385),(727,96768433053742),(728,13651613032277540520018),(733,27506087995559712257204246),(734,36573843362474465589395478),(735,36574175444400187866800160),(736,118209782341767),(739,36572404390320531703070746),(740,788217355763269766),(745,8264938578374802260001),(746,118209245339783),(747,16108011567),(748,36574286124867380379582496),(751,94906284942713212645924888),(752,8744801653059095150758),(753,13023964301730452537376),(756,136355549855864),(759,963870386419859479),(763,1085494517749522601),(765,118208171524231),(766,7084369466306188484638),(767,453140462497466975129724665998),(768,13651707586423332159504),(769,309512515282083774287235506198),(770,1117020816129196200),(771,968380033428308121),(775,123709823656081),(776,106114617548960),(783,309521583406471141105561198624),(785,118211795427475),(788,7969822186296669536401),(789,127008022642830),(790,131957301805228),(794,896312544523829383),(798,65590940738811861810855958),(799,1085494518890561751),(800,1040449725516931219),(802,2535581004225145997741678519263246),(804,1040432681274695731),(805,7453281839131380736159),(806,65289927174381174294454407),(808,869293696008708231),(809,1769933346462318598),(812,116010826260627),(814,9150666050926625734753),(817,1666395639909113906),(822,1040450275607887918),(825,1085491219214500000),(827,1121528812326428718),(828,8855401009271242760281),(829,16443408564),(836,131951596724248),(837,616564265231213465769741877280),(841,127003123171351),(845,1008911879848984609),(847,14942272545964605792262),(848,1035945575596540038),(849,252569087859954016349906550816),(850,14315123789751604543522),(851,15089702383366206349318),(852,100615985512601),(853,15089887040847405711394),(854,1121520016233693344),(855,14020088509750865256508),(856,36574286124867380446691360),(857,1040427732599824519),(858,3547451),(859,37782916774058281973399612),(860,16174424203),(861,37783396384898949862441016),(862,123709823656089),(863,7121294491749319041192),(864,1085463728873529489),(865,869295893890867246),(866,132506654679185),(867,467987278495568064853544525848),(868,132506721837201),(869,8560298174726403784751),(871,3383583),(874,3514655),(875,3547423),(876,1040432681274704047),(877,14647165183078376472610),(878,132506252042379),(879,217710819328046),(880,720663361889706131),(882,684596627222290455),(883,1013431426153185422),(884,131956831944768),(885,136904298963104),(886,136904298856608),(887,118761685909639),(888,1035947225669828810),(889,37781330205429911982964758),(891,72846303995928443826192522),(893,3547447),(894,8523224525001301680266),(895,3383611),(898,26106183779),(900,1711498158918041660),(901,132505580740743),(906,3547457),(907,3187043),(908,869290946961080462),(909,215511796072494),(910,299613227610234533879222730786),(911,3187015),(912,4132561611054912176172),(913,7707625169460437396075983185518664),(914,3219811),(915,13872991993153287741561),(916,1008889883777048600),(917,3689727158897085054986),(918,1117025214175502509),(919,1085466477988216974),(920,96218878451854),(921,10551929453568162258958),(922,8486150848332190588975),(923,14905428604010761609222),(924,16174973137),(926,29319845736440270485192726),(927,15237947404190225203287),(928,3514711),(930,121510599155912),(931,810744701695393960),(933,9530122315),(934,3514715),(937,711649014735487006),(941,12987192428367037726752),(942,1062220259160979273055004450848),(943,123709823778905),(945,1035908187906162790),(946,1080944184179867760),(947,1116972981198831736),(950,69521130730605173451858054),(951,869293696008708238),(955,111612242813070),(956,1035939524524425263),(958,15052993577442018517068),(960,13959946379),(961,995413729243398294),(962,9150409306712719835270),(965,3416435),(966,3449203),(969,132506722246832),(970,1013427026764497036),(973,136905372786903),(974,15100747921),(977,1085493969133813784),(978,963203790936997240536834424849),(980,37783396411922746716946464),(981,27808651491856696322809878),(985,3383667),(986,711652313672458273),(988,13872496542763148582935),(989,12618009845614806229017),(993,127008694263950),(994,19647110820264355939172366),(997,14429905031),(1005,94018915754118),(1009,118209782210705),(1010,132506990272657),(1014,98967590625448),(1020,27808651527870649867649038),(1021,1040449722094108811),(1025,41377089625008437301878740301358817302),(1026,4340886313113935471020232163983390),(1030,132505379881158),(1035,13960323270),(1036,1040455223545094352),(1038,66796730611934511996600342),(1040,80273610948666),(1042,864771402066083904),(1043,309514329630138468605683499040),(1044,132506252345497),(1045,123709890961623),(1047,80273610948698),(1049,1008886590141939808),(1052,1950089428668399638),(1054,123617277192009961460531234),(1056,136354475212893),(1058,98967590600828),(1059,136905372786913),(1060,8264929567876005888033),(1061,14315123814493904920648),(1062,27505276271257128777539606),(1063,11806461178467179749408),(1064,11806461178465904492561),(1065,1540281106246066198),(1066,126458200195277),(1067,136904768463029),(1068,614090801749844775826272550943),(1069,15101305032),(1070,720663361956814894),(1071,127008761110697),(1074,864778000075456545),(1075,1121528812594897041),(1079,810744151738220686),(1085,72542633438249967421751326),(1086,29079742750146929419105613692732178458),(1090,9187347845152077373612),(1095,37783211994024354503131168),(1100,571993284996987914976263331872),(1105,34155733486830477442940945),(1106,30225064158939170161885199),(1108,7707625170971151930721002603479100),(1109,96723216235200369814011936),(1110,554655170651274245634062024730),(1111,716154813990183054),(1112,83569393803297),(1114,10552217703737335218207),(1115,136901480013993),(1116,8486511197880870289497),(1117,8117508746471296729232),(1118,37783211994006760236449824),(1119,16108011578),(1122,1013428127618662560),(1128,869298094256513184),(1133,98967926169768),(1135,14228791441),(1137,136904298791057),(1139,98967590600871),(1146,126453434687504),(1147,1121523864255864985),(1148,1085495068377948360),(1149,16108011694),(1150,13959880839),(1151,1008911879848280097),(1152,9150621011629736509529),(1153,9150593972441799458873),(1154,9150666047626010296409),(1155,10551947470165694996502),(1156,10671538315),(1157,1117015867454570701),(1158,123709823385745),(1159,176479401689170),(1160,596758433233301089616807788576),(1161,3449209),(1162,3088705),(1164,1008859099196284955),(1165,136355548954671),(1166,136905372647629),(1167,26599578134303431016497166),(1168,108862389870731),(1169,9187564043223227007144),(1171,126450682552347),(1172,13023838195441448722446),(1173,1085462628690698382),(1174,1121528813870358728),(1175,8855148803293056737310),(1176,15975443353523980795952),(1177,7748456752161313529945),(1178,10738720907),(1179,123709823844564),(1180,106115557032083),(1181,123709018407071),(1182,8892195421527541555231),(1184,86441553801713007995387935),(1185,1085497268072161425),(1186,1040449723167924374),(1187,10551947470165694996494),(1188,15101264032),(1189,1008911880251637793),(1191,968374535870169230),(1192,11437526296992653131814),(1193,106114684657824),(1194,7933018773990289858696),(1196,819738701105192983),(1197,10551974489564368805902),(1199,8523364152535352983654),(1200,131956428562528),(1201,792354167776081625900378226718),(1202,131954281734208),(1203,26297162157928485549760538),(1204,12986944724889504055321),(1205,19647258394216945615552526),(1206,1085481872359006368),(1207,8357145113593232685493246939848736),(1208,1121520016703488160),(1209,132506252411040),(1210,4611978784842451247129),(1211,968361891486441614),(1212,96218006151322),(1213,114362498146449),(1214,7017939054247568540749851177074694),(1215,65289669010057027776749704),(1216,104878779373510317423648799),(1217,3514721),(1218,15503917271),(1220,136904701567180),(1221,1085491219751575712),(1222,3449143),(1223,72542670408314705427980400),(1224,29319845686869884500394006),(1225,309520072249192106574746091552),(1226,3383643),(1227,8892344067805116891281),(1229,3416379),(1230,2580767),(1231,80273610948732),(1232,87421577379898),(1234,127008023118026),(1236,29319845722916825407553568),(1237,716152614698401882),(1238,8264857497636577525856),(1239,1008893737302753326),(1240,96217939001489),(1241,3383607),(1242,36574286084320138514333728),(1243,1670871199909281824),(1245,2398324453952576544793),(1246,26297162157928486757777430),(1247,3449175),(1249,3383639),(1251,26296202859679909463449626),(1252,16624574865262352122691598),(1254,15436054641),(1256,126456051449903),(1257,1396148323769171990),(1258,9150593984536427307062),(1259,29319698144468883111936022),(1260,3416445),(1262,16108011644),(1263,113648177637742084650664052),(1265,96218408804491),(1266,1020135437826175645975857856537),(1270,96217939001494),(1271,1085473625686343855),(1272,101167352111273),(1273,18136064257745605194104854),(1274,1414163272303042586),(1275,126456052432950),(1276,3416411),(1277,136904701649111),(1278,1085463728604979342),(1280,1558296054712688666),(1282,1085494517078286505),(1284,1013422627845570719),(1285,132504104575136),(1286,1040432130981970062),(1288,1013428127752511641),(1290,19647110820264355939139598),(1291,963853889651286074),(1292,972895731307700371),(1293,8486322025257252348046),(1294,123709622509766),(1295,100617059221639),(1297,132505715417264),(1298,8855446081007416115342),(1299,8892267492317867663502),(1300,1080987070167130256),(1302,127007552839815),(1305,35062206468091818094813210),(1306,3039553),(1307,118208171557017),(1309,1711436585998450748),(1310,132506251952217),(1312,37783211921949166198521888),(1314,3039543),(1315,13288718417),(1316,3121529),(1318,4685689757393953241241532473016346),(1320,1116976274834145337),(1321,968361891486376071),(1324,136350046003230),(1325,455615435328185125307208048783),(1326,455612715245090992391564951686),(1327,11843201539279130345503),(1328,123707340349587),(1329,1666400589724663858),(1330,70426090750056705800208439),(1331,1396148323836420118),(1332,136347495702621),(1333,1116976274834137143),(1334,19647258443765338347929626),(1335,96718529974000387191210001),(1336,1414162722278686746),(1337,37783211921946417352228890),(1338,87971601760391),(1339,132505111232683),(1340,96218677297287),(1343,106114617548953),(1345,783720904639381663),(1347,1589820702147141702),(1349,96218677321867),(1352,132504641331335),(1353,1085497268072218825),(1354,12987052816778589241376),(1356,132506252443864),(1358,1040455769877454919),(1360,1116998272919207993),(1361,74962256293708263219937418),(1362,123709488177302),(1364,127008023068814),(1366,833266547921461338),(1367,114362766712991),(1368,86745666869564125003120662),(1371,123705729695886),(1374,1116998273120706712),(1375,118210453299347),(1377,13872496542762007986201),(1378,13872514559909296537625),(1382,111063963394207),(1384,8486326530506415587462),(1385,106115020226720),(1387,136904768684244),(1388,7969961829224621981831),(1390,136902151151775),(1393,87971601760395),(1394,127007150432391),(1395,10552249262474193985568),(1396,9150593972440189042721),(1397,1117015867454496920),(1398,132506654949577),(1400,227808473500905415388657041430),(1401,936836693155209352),(1403,1121520016703504534),(1404,16926990841650492131688462),(1405,1013393482733314071),(1406,132506252083360),(1407,1121528813870252208),(1408,106115490054297),(1411,132505110650929),(1413,29319698112917294823981070),(1414,127008023134358),(1415,12765709902292852490266),(1416,9150449851754554531870),(1417,13758939278),(1418,29319845736440270149648410),(1419,190773052850258),(1421,127008022642771),(1422,16926990841650492131721238),(1423,29319698112917294823981078),(1424,87971601793169),(1425,1116998272918437945),(1428,37782916774043986778521632),(1429,309517654397557380915957006361),(1430,4612231016111217008728),(1434,44131105699797613446176793),(1436,118761685926023),(1439,1035945575999684808),(1440,1693455172837998696),(1447,127008022683795),(1450,9150666030035837517881),(1451,824254950284402785),(1452,10551929453568162258970),(1453,96718677800160054364004384),(1454,8855301933380122583070),(1455,8855153307995283177584),(1456,96768164479022),(1458,127008761045127),(1459,1121530463808970968),(1461,131956831805579),(1462,1855549574715605080),(1465,12765561280205473407007),(1466,11437373169657520209951),(1467,544755279439118142566552436874),(1469,86747548793228068873519126),(1470,123709354016928),(1471,132506990280809),(1472,96768433111086),(1473,8486367051903113371681),(1475,1121528814205984976),(1476,8117526762517261607052),(1479,5050916748228279694518374927654944),(1480,3763581666092763922438),(1481,72846525437937515333279914),(1482,864777999538143265),(1483,596758433233301074223644999712),(1484,127558852821207),(1485,136904701657289),(1486,37783396371375504717447200),(1487,118208171556999),(1488,1121515068766748853),(1490,9187564044322805768351),(1491,69519950035413760782483590),(1492,8486322025257252274310),(1494,36573400654127492019470361),(1496,3039579),(1498,27808651527870649867649046),(1499,27808651527885493341773846),(1500,132506252296334),(1501,12618482751613226860566),(1502,17833722122367609568706582),(1505,1008893188151312417),(1506,8707912668511236317354),(1509,136903694680181),(1512,1666395640714379335),(1513,1540281106246066246),(1514,27808651550416138681237526),(1515,4543737650481146651058823999266847),(1516,37783396371375504784556064),(1517,36574286079816538886766617),(1519,1013428124329910414),(1520,4021727996733640753158),(1521,8356867785704587415743947642249248),(1522,29319845736440270149992480),(1523,477898050077183346066248122390),(1526,37783211944481459865616416),(1529,11806208971389213605905),(1530,11806353092076122865689),(1531,1008911880251195425),(1532,27506309415020548453507086),(1535,33853944681719847509622818),(1536,126458199679115),(1538,1085473625686147217),(1539,1666526483470663730),(1540,3394610784962370650134),(1542,869291496448458905),(1544,1085495066498539680),(1546,8560329705972183736494),(1548,29622040279825436784189454),(1549,132506990420113),(1550,828762947153215635),(1555,67706303038051334840655903),(1556,8560329705972183711912),(1558,1008911879848075288),(1559,127005875232903),(1561,1950160347839463456),(1562,1121523865061171369),(1563,309514329630169990504271577119),(1565,15436054575),(1568,8523224525002308264070),(1569,136905372475561),(1571,75262753488934623635554334),(1573,824246703410585742),(1574,2398346971400487747601),(1576,136905372664009),(1577,1121528813870096557),(1578,87971601760401),(1581,11806479192865622130720),(1582,11806479192865622065184),(1583,16711819465),(1585,16443408573),(1587,8486367044206531452959),(1588,7084346957107501006992),(1590,132504708784326),(1591,75264229494205337832972438),(1592,309514329630174497402702397472),(1594,12953493657),(1597,86441553675610017862246425),(1599,1932097572362125344),(1600,1121530462130856089),(1602,116010759012502),(1604,10671571089),(1605,1013428126947156118),(1607,972895731307503763),(1608,1116992773347090489),(1609,74960116147105199498666038),(1610,11584893080700599877643),(1611,309514329630138468605683433504),(1612,869290946491195534),(1613,1085473625686343726),(1616,11806479223652350337056),(1617,117269494144196338226946082),(1618,37782289463144991374442527),(1621,11806208973589042167833),(1627,1049465169229701254),(1629,1040437628540108969),(1630,66498447071047290813808778),(1631,29319808824933322819051542),(1633,15034196169),(1635,12987052816778924843040),(1636,1121528811319795872),(1638,8264825944946160115767),(1639,13959831691),(1643,1040432681274695830),(1644,788210208669253766),(1645,8523413684433464967302),(1646,1085466478122246234),(1647,1396148323836420134),(1649,1040449722161291411),(1651,118208238706835),(1652,968361341193633816),(1653,127008761372838),(1654,8523413693779313803398),(1655,8486326528305781686406),(1657,13651113082135461191735),(1658,100615985438855),(1659,129757808771242),(1664,94905288935630121780789279),(1666,96718677547955175890878481),(1667,131956831862838),(1668,114910240563337),(1669,37783396497499936803749944),(1670,132502896615590),(1671,1425521),(1672,37783396411922744837865497),(1674,127007552954503),(1675,131951998918686),(1677,37782510941182858356793366),(1678,9150296712870456139806),(1679,9150449851753615007760),(1680,87421443252359),(1681,12617969311018801094687),(1683,26296202859679909463449614),(1685,869294244556333200),(1686,788217906391621767),(1688,810742502202261534),(1690,6789090952341340954760),(1691,11806208974138261200928),(1692,1040432129505370247),(1693,87421241942049),(1696,96218878623886),(1697,711652313672663073),(1698,1116976276981891161),(1700,1035927981598695563),(1702,27506272463000450896314394),(1703,1121523314097250473),(1705,9187564044322738634842),(1707,851275998561566879),(1709,128106460790951),(1711,96768768532615),(1712,7084234324780115484736),(1715,1121528814205984944),(1716,708154901664426648692720926751),(1719,1117015858930720855),(1720,828762948562706598),(1722,1117024664621359272),(1723,86867928915998),(1724,8855405544759794778142),(1725,1121523315976298665),(1726,9187397382547881271432),(1727,123708615549073),(1728,1121528812326723753),(1729,9150548930945954291766),(1730,118761685573767),(1732,64475265903537215234865257122017591328),(1734,96217066496030),(1735,8117414168678286647436),(1736,1117015863091470423),(1738,1085473624812920889),(1739,6368924221690545833409223779008552),(1740,67705454100474793426346016),(1741,1558295504688332826),(1742,1117015867252736089),(1744,37782510941183411803652118),(1746,131948911779867),(1748,9150296712868308394014),(1749,101167352152230),(1750,1035907086716248113),(1751,869298643206914078),(1752,1085491218744606873),(1755,3615971714397513334806),(1756,128104850071694),(1757,70428415458692594754764934),(1760,896308694488260742),(1761,869289297358037116),(1766,16711868617),(1767,869293696008462448),(1768,15200680130468276559932),(1769,7969961801733610037384),(1770,96218006151307),(1772,131956831666206),(1774,103916131229846),(1775,67706967188404633487999009),(1777,100616052662419),(1778,4464634533428104454169),(1779,515043205641529215043431448602),(1783,106115221594271),(1786,1544767111539646486),(1788,10671497355),(1789,114360954577031),(1790,1121523862846480534),(1794,136904701386921),(1795,1013428127618302105),(1800,126458199654539),(1802,136905372278929),(1804,10551929459065653248025),(1805,1013431425616298014),(1806,6715326496793754263686),(1809,1540350375679942726),(1810,968375087236792473),(1814,74962256293718160435437736),(1816,7121289988699447361689),(1818,131949516464240),(1823,864774697379110967),(1826,12618117932005862875158),(1829,9150296712871999447073),(1830,968375087236792467),(1831,1040432681274720431),(1833,37783396389387154447810586),(1834,126454441320478),(1835,136904768422068),(1837,9187577554575019221164),(1842,75264524642109965081100456),(1843,3039519),(1846,96768432914478),(1851,26599578080275080573018134),(1852,1008905284121591904),(1854,963857191876902935),(1856,8597218666330316988586),(1857,11585046203638290464813),(1859,1035926881885814886),(1860,132506721845393),(1861,1040432130646196270),(1862,11437373169657520111647),(1864,1085497268139065489),(1865,11806208974138932191257),(1866,1558366973212680218),(1869,74961702814824861019668632),(1871,824254950418817166),(1872,8486213926217247629345),(1874,1121530462130839705),(1875,131954280759343),(1877,309514329630138465305336471574),(1878,100616052662407),(1881,309512515282083774287235506190),(1882,1540350382927732823),(1886,1040432681274515591),(1889,87971601784979),(1890,788217906391629969),(1891,828762946549137542),(1892,101167352037523),(1893,106390084321065885076029457),(1894,96768768688267),(1895,100617126535303),(1897,79171347521552),(1898,1121530463808970936),(1903,11584821018158558404634),(1904,777520038599202472565867233302),(1908,1085491219751231641),(1909,206716307021912),(1910,126458870366255),(1911,100059182260251),(1915,13288956046),(1918,27381252195),(1920,87971601784967),(1921,1121528813870317752),(1923,1414215499172503607),(1924,19647258443769187041280026),(1925,963870381855465495),(1926,1121528813870252205),(1928,10604470407),(1929,1080925489730396251),(1931,9150296712869919252510),(1932,8117490718327079862417),(1934,55009703753582342098509855),(1936,113643491624268673533354039),(1937,1121515068766724249),(1940,1950076232918024206),(1941,9187437916593795047574),(1942,8117526762517664309388),(1945,13651032017342168522807),(1946,13651612981694099316791),(1947,1855551774074306620),(1949,132506990280849),(1951,126456722620463),(1956,1288116363168317454),(1958,1080990364205138054),(1959,1080944184179867695),(1960,131956428505135),(1961,4543710409148386094868209466605594),(1962,126454440779806),(1967,98967590600794),(1969,136347495161883),(1971,1000285777286429109445917474850),(1975,1116976278793887833),(1976,5829855727767865974814),(1977,963853891463290969),(1978,37783396384898398025883670),(1980,58034379909235001332031552),(1981,1040455772025577647),(1982,1558357077607989274),(1984,26297162157915291007500302),(1987,616568194535689516738900566168),(1989,106115557032026),(1990,26296313544650700127199258),(1991,1400667868462891030),(1994,93469629595694),(1995,8321753115),(1996,7084369463005371957271),(1997,10552186154348875866134),(1999,1022435325195247754),(2000,1414190210337841178),(2002,27506087995559712257204238),(2003,15435513903),(2005,62870636662092568835793031),(2006,7932964726946336424000),(2010,1008911880251703329),(2011,8855446079355061403737),(2013,123155906273310),(2016,36573400654127493898756127),(2017,309514329630169990502728065046),(2020,96218006151315),(2021,13288988811),(2023,111830250545357214578073655),(2024,1589803657770450986),(2026,1085458779393343534),(2027,12765556774406822780959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2360768 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55e31584ad1309 0x4e42058041000d 0x7444248a5c8083 0x4bc059815882c3) (w 0x5a605c806f0122 0xf441d08bd71b5d 0x1bc0b0809082df 0x320b0c1690172)) (q (w 0x6cc02f815914fe 0x5841d0816f035a 0x2e4037809103a2 0x29fc020416181ca) (w 0x39404881d102c2 0x5e413983ea82c3 0x370422c41af8742 0x6bc006807b12aa))) (q (q (w 0x3c440b4815901e6 0x7440d681b300be 0x39405c806f0122 0x1ee15d86ca80bf) (w 0x24e4077c3a101dd 0x6b60e8809100be 0x5640a8826d00f5 0x58402c827b035a)) (q (w 0x1bc02f83d10082 0x74404880e50172 0x5440b7817882a3 0x17c1e8804102d2) (w 0x2e4037809103a2 0x4e4021405f81ca 0x3bc02540438a96 0x1bc04881d11986)))) (q (q (q (w 0xfc2025c05f0172 0x5a4025817902de 0x24405c806f01ca 0x7c473c405f83a2) (w 0x174c68740ef8602 0x17c0778e7911aa 0x5a402581790742 0x1bc072809103a2)) (q (w 0x12e037815b0172 0xf441538f110351 0x12c0e880e50082 0x1041e883f10122) (w 0x2440e880e50096 0x12e18380ee8083 0x2e003800b02b1 0x3f40e8804b181a))) (q (q (w 0x2e403780910082 0x12c0e8895301ca 0x17e05c806f01ca 0x10407e81630015) (w 0x24405c806f01ca 0x9d4134807a81df 0x74427b805907e6 0x3bc04880b900de)) (q (w 0x1be037815a80f7 0x2354317898511a5 0x24403d817100de 0x10602f80410172) (w 0x17e580819d14b9 0x25dc031835b0449 0x67452d406f8c0e 0xfcc4bb806f00be))))) (q (q (q (q (w 0x17e303813507de 0x1be048835b0081 0x1ee2b78bb114c5 0x146c1d98dcf02b5) (w 0x15ec03d84c50a2a 0x208418c80b91066 0x267c0c283f1105e 0x39402f83a50ece)) (q (w 0x18c0378039008a 0x4d430381d112ee 0x1a12072c0910082 0x20cc28d86af1492) (w 0x3be09a8a110a2a 0x1364202809b0189 0x18c09a882f01de 0x1d9c07283bf0cd2))) (q (q (w 0xd9c1d2806f133e 0x7444bb806300be 0x17e04880410c0e 0x29d2031cd5711a1) (w 0x244020805f026a 0x74453a404183a2 0x10844bf405f828a 0x1e403b833d000e)) (q (w 0xfc01780cc800f 0x16a44a5402f83a2 0x17c02081d1005e 0x17c02081d10276) (w 0x1040e8813a805f 0x694021406f80be 0x1a021c5ab10b6 0x19340c0817b020e)))) (q (q (q (w 0x4e4021894b007e 0x1040e8802f00de 0x2e0c469400780be 0x10e1448880805f) (w 0x74401f855f0199 0x1044a5838900f2 0x1e02f80070a8e 0x2192037c633005d)) (q (w 0x2467da807782d6 0x1e02f8041000e 0x252c2a3885b0b49 0x17c02081d110ca) (w 0x3ed2062c0070892 0x31401f80e582d6 0x1da062c05f0082 0x236a03bc05f0082))) (q (q (w 0x3be16882d304e2 0x169442d84d915b1 0x4e40bd8005020e 0x3140e880770a8e) (w 0x2ce400284d880ef 0x31409c817b020e 0x1dc0e880411f6a 0x150446f40c580be)) (q (w 0x1dc7da894b018a 0x1e020805f000e 0x123a02fc31b11b1 0x146c4c2407791be) (w 0x4ee0e883f4818b 0x10409a81531859 0x22bc1af413b8276 0x26c09d848d09e6)))))) (q (q (q (q (q (w 0x9cc026413b800e 0x339a026c0cd019e 0x104003856503a2 0x1a6c09a81d115c6) (w 0x2312066c13b0082 0x1d415240cf83a2 0x209203ac547032e 0x151c1918075166a)) (q (w 0x7442c58ce70b56 0x1d606780070082 0x151c51b819f17bd 0x8940ef833319d2) (w 0x1c0208825001e 0x74449a81d119ce 0xab203ac0cd00ea 0x7442d440cf83a2))) (q (q (w 0x4ee3608058826b 0x150c23e84730099 0x158c2d4800703a2 0x12c406781d10136) (w 0x2352026c075019a 0xb2c02c407580da 0xbc317806c819b 0xbc4b08041130a)) (q (w 0x129c2598389130a 0x1340208fb51296 0x33e209886480db 0x134020806d0962) (w 0x106400a851080db 0x381c4a54015954a 0x54602081d110ca 0x240a09ac06d0269)))) (q (q (q (w 0x1620acc3671c4a 0x36e43024161813a 0x16417e809d0cae 0x5443178633021e) (w 0x13409a802f00da 0x255411941638082 0x58c201804715e6 0x1c02081d1026a)) (q (w 0x4d6026806d02a2 0x151c02084d5005d 0xcf416c804d026a 0x1b40a8854b0a82) (w 0x544072804d026a 0x396036804d0082 0x3209ace4b113d 0x188c0be8867073e))) (q (q (w 0x5462a6812f01fa 0x5440b1cccf0465 0x1c6e6842b1c2a 0x25c47da854d1296) (w 0x3c620a8c04103a2 0x188c28a833d01e6 0x37340b1812f01fa 0x3ed42a6894b000e)) (q (w 0x1040e8897102a2 0x1b6026806d01ca 0x188c19e846f0a19 0x152c0fd40e580da) (w 0x1e45a781aa82a3 0x7440a8833d01ca 0x3f40368623025e 0x322c6e08dd281cb))))) (q (q (q (q (w 0x3944a5854704ee 0x134003804103a2 0x261403640e5825e 0x58e17e805882a3) (w 0x151c00380e50469 0x257c020804d02a2 0x170c0a885410a96 0x104026809100da)) (q (w 0x347c0ec8b10800f 0x172467682268083 0x339c6fc8a530442 0x3c0a026c7e303d2) (w 0x3f2402c406d874a 0x12442088e768123 0x37a072c4950b22 0x348c2ce842f003a))) (q (q (w 0x349c02881251cee 0x1be44c18741138e 0x1672028c31916ea 0x16043be8507085e) (w 0x6c1aa40df8b06 0x49436789b30e66 0x32dc61a825682a3 0x1620b4c0391b0a)) (q (w 0x316c2c3416b85e2 0x32ac355875106fa 0x118c38685570942 0x16ec4838bb70d9e) (w 0x34dc426416f822a 0x5bc36783c30e1a 0x20c444a8fb5120e 0x5be4048115119e)))) (q (q (q (w 0x5c64a08e671f9d 0x11520bdcd4f00b1 0x1da20cec9670b9a 0x207c009419f8946) (w 0x15ac0c785b500e2 0x132c39e85550b7a 0x25a4233805080e3 0x299c37c89830eba)) (q (w 0x20b4461886910fe 0x178c2a8405180e2 0x214c56288cc80e3 0x21fa0d2c7430f42) (w 0x2f4a0d6cae71eea 0x132c33486a317a2 0x1d543d989c30af6 0x125463f41af8aa2))) (q (q (w 0x368444641b78e26 0x3e1c78141f190fe 0xbc411541fb9daa 0x89e0f88880844b) (w 0x8a601c82ed0455 0x8d6120845b0dc5 0x97a120c9191181 0x9a6533825f87ae)) (q (w 0x3c2438681510d4d 0xf1418c82e318ba 0x9c642f8e2c84db 0x63c470884b1769) (w 0x149429181250996 0x9ce07089d51ade 0x1bec35a826918b9 0x17cc36442698e2a))))))) (q (q (q (q (q (q (w 0x9de09289d284eb 0x6bc5f683c51045 0x204a141c5250cd2 0x27542928109186e) (w 0x2c441ec88108513 0xed2152c8011026 0x194c20b42ad824a 0xb4e42d85aa8597)) (q (w 0xb8e1e285c700c9 0x13c218dc6691465 0x2a103c2070eaa 0x14940d7400b801a) (w 0x89611288be8647 0x1952192c0ef19ad 0x3bac47042f185e2 0x93421d83248667))) (q (q (w 0x23cc1e289f4864b 0x29321a3c89f10ea 0xe3c3f3435f8216 0x24ca1cdc89303aa) (w 0x19221d0c10b190a 0x266c3018d0106ce 0x171a1e8c9070da2 0xd7c1e843d7878a)) (q (w 0x2f621afc18f078a 0x232c3f38d450702 0xa2c227896a87a3 0x3b2410f82d50216) (w 0xd7472786d919ae 0x22a21aec24d155a 0x1c3c29d853313b2 0xf441c08c5b136a)))) (q (q (q (w 0x19a41e2835d0fce 0x230c1268d0d119a 0x2fda1aec8cb10fe 0x18fa1cdc1b50736) (w 0x3821fac4af1032 0x63c0ae4403818a 0xdc47a9415d8996 0x10164ea85250632)) (q (w 0x3d9a205cde70921 0x116c13088510786 0x1d8404087150b3e 0x12542598a950f7a) (w 0x48c0ae807f0816 0x21ac436881b023a 0x6d420282ad076a 0xab2130c4cb031e))) (q (q (w 0x117c5ff44178a4a 0xf2c528837f0712 0x15ec5f6829b0d62 0xfd428d8881111e) (w 0x222c40f8637130a 0x10662bd86a28537 0x38440f888107fe 0x294473e8f748843)) (q (w 0x38421084130fbe 0x19a42e181b50536 0xa6e43c888d1116 0x1086652835f00b1) (w 0x2c2a215c89f11e6 0x111e24a84b3088e 0x34347cf843b1089 0x3dec5028fcb06be))))) (q (q (q (q (w 0x19021afc423049a 0x157c7d2899f098a 0x124407c845300fe 0x1646528447134a) (w 0x108c0c781b506be 0x236207cc9850a36 0x2c3207cc0f90842 0x1f0426286b901ce)) (q (w 0x225445081c5115a 0x146c0c780f9011e 0x162073c3f5130a 0x42c2058325088e) (w 0x57414183b500fe 0x3e6265818f0a4a 0x23640e2c38f0fe9 0xe3c3f0435f8842))) (q (q (w 0x3e41af88950877 0x63c07380e10aaa 0x1a4a073c29b0856 0x241c4a080f980fe) (w 0xd1c38386d5128e 0x205a1afc18f10ea 0x11262a083890e72 0x11243f0444b8fea)) (q (w 0xec274844b07ae 0x271a227c9850846 0xb8c43b831906e2 0x2282130c18f04c2) (w 0x384130886302e2 0x63c1af844f02e3 0x33aa073c0e70536 0x4543f042618436)))) (q (q (q (w 0x230422483d08537 0xb8e4c2842307ea 0x179c62e89150d01 0x19a432a864f05aa) (w 0x179c48986808893 0x182c34c85dd0f5a 0x1a02227c6690c3a 0x1c544898c5d160e)) (q (w 0x187434c87b10f5a 0x112633483c50892 0x232c17180e11ade 0x1d8222cc87f078a) (w 0x12cc54a87c701ee 0x232c4608459092a 0xf1417180e100b2 0x7fc3f340f790fe))) (q (q (w 0x112428d852d0b52 0xb8c07080f7095e 0xd7443f83c51196 0x3de0738893119a) (w 0x33ac5cc851b14c9 0x31478541ff930a 0x23341e286f317b2 0x3dc434837110fe)) (q (w 0x31607388931196 0x10c073c38f0fbd 0x26542bf8a0081ef 0xbfc68587970e42) (w 0x189c1818e910bce 0xd9c1c5800d051e 0x146c294851f02fa 0xa3e09686690c6e)))))) (q (q (q (q (q (w 0x242c2268c1d0355 0x4b40bc817d016a 0x26547be40b581fa 0x1a1420887970912) (w 0x102c05a83670d76 0x1ae411980fd051e 0x132c2598a2d03a2 0x3ed41328007034e)) (q (w 0xf14574805f0cd2 0x113c63640b580be 0x146c1e2841b1286 0x25cc09a87f51d36) (w 0x3dc0c780b5071e 0xe6c00381d103aa 0x3140da893d0966 0x1a0408d8266816b))) (q (q (w 0x1e9c18b86b50d0a 0x1cfc03d874f0f2e 0x22542bd85251402 0x1c0d384cb04de) (w 0x3de33488971046 0x169c3f085751759 0x227c45080f7071e 0x74405a83ed10f2)) (q (w 0x12cc1cd8007034e 0x3141a481b5127a 0x9041e2831a816b 0x6d40218ae900be) (w 0x17e0ee8007034e 0x1f7c07bc5751f81 0x17c3ce85a7026a 0x1c0d381d103aa)))) (q (q (q (w 0x6d449e84b30736 0x17e06280b5008a 0x122403f84111f01 0x26046cd8453091e) (w 0x17c1f68879113e 0x24f4259839b0996 0x2d40228125036a 0x17e0628007034e)) (q (w 0x2d628d898507fd 0xd9c5288ebd1881 0x18c402c80b507b2 0x31644588891102) (w 0x4d636c82471b55 0x9c404e86171419 0x310452841799afe 0x132c070417d86ce))) (q (q (w 0x1ecc489865f0e4e 0x5f41f0870d0e22 0x1efc44682e90cd2 0x52413881790b5a) (w 0x2224062863100b2 0x31602f887f1116 0xc920bec07f1615 0x1c3403f86cf116a)) (q (w 0x6ae0c783e10f8a 0x382132c42111e1 0x99e28d8525130a 0xba43e4826f87b2) (w 0xd9c09a428f8356 0x283209ac24d051e 0x4d4147c09d0c2a 0x994318805904e2))))) (q (q (q (q (w 0x4d6062805f0856 0xd9c50a83a107b1 0x2a4051882f1d92 0xa1c01542e380fe) (w 0xba41718a0d05a2 0xa3c12688c90f8e 0x2304318805904e2 0x17c09a88cb1192)) (q (w 0x4d6101890c8057 0xd9c1c08c410fe9 0x10ac3e982e90356 0x18c402c81790292) (w 0xac06282650842 0x2d04727426580be 0x198434c83150c72 0x1c443d989d91226))) (q (q (w 0x19a462e870d0e1e 0x1f1c46682e9078a 0x16413881790b5a 0x99446588c90c62) (w 0xae02f80c50056 0x1f1436f82e50db5 0xf0404e807f0f9e 0x171c02c849b0786)) (q (w 0x369442c88ef16aa 0x21cc444883b11ba 0x316015805f0b86 0x222c59183d91101) (w 0x2bc4834265816a 0x21c3c886d7128e 0x1f12043c3190d4a 0xdb44e38b1d01f2)))) (q (q (q (w 0x3c241e183c1010e 0xc640c785c305d2 0x11543828272810f 0x235c07084cb055a) (w 0x992057c8750632 0x3e601580c506be 0x4742bc899512f9 0x1a8c3aa80830102)) (q (w 0x275454a815d076a 0xec24f898501c2 0xdc44818d1f1036 0x9ce132818f0b86) (w 0x16fc147c40307b1 0x21aa171c7bd0f92 0x384202812509fa 0x260c483810b0c56))) (q (q (w 0x1c34389807f0d9e 0xb8c17483e10f8a 0x9940c781b504e6 0x237c083862884e7) (w 0x132c1da840b0216 0xec0ab80e113aa 0x63c1b383711922 0xec0858bbc85c7)) (q (w 0x21aa17fc9850c56 0x38420282ad07b2 0x9cc04e82e305fe 0x164132818f01f2) (w 0xac0da80c50c62 0x16fc1b8828e81f3 0x232c46488c110d2 0x3e6015805f01f2)))))))) (q (q (q (q (q (q (q (w 0x222a139cafb1639 0x108c50e428f86be 0x14a416542e3930a 0x6340c485090046) (w 0x2d640928e8d1a46 0x270c17180e10996 0xf8438686cf1366 0xbfe40f85c305d2)) (q (w 0x4945ea85750269 0x114c20880e10996 0x2746bf84910f86 0x16417f87bf0962) (w 0xa3c4308b230c62 0x31601580f9018a 0x4d6147837100c9 0xec2a3831904e5))) (q (q (w 0x3e340324273930a 0x63c09a827301c2 0x31607c802b018a 0xb8c4d98f0b14cd) (w 0x232417483e10e1a 0x1bcc466413590d2 0x1f1c04e87c31e16 0xdc43188059026a)) (q (w 0x21fc46588c910d2 0x17c01580f9018a 0x2e543ce87e68057 0x31041c580ee818b) (w 0x3be02c824d013a 0x252c7da8d390c62 0x3e60ee88d5036a 0x114c3a0809d1775)))) (q (q (q (w 0x18c42b986f900b2 0x240c092898114ce 0x235426580f9008a 0x2ba45fb894b0482) (w 0x69c02f81b50086 0x3e6015800703ba 0x18c402c8179019d 0x75402f81b50882)) (q (w 0x1f7a067c02b01f2 0x180209ac7bf0f3a 0x69c0208a67148a 0x1060228319000e) (w 0x124428d841b05a5 0x104258809d0816 0x4d40c7863100b2 0x33c02281250882))) (q (q (w 0x74402f81b50996 0x1c0ea81d9034e 0x3e406280f90056 0xae0da802b03aa) (w 0x26140ab851b02f9 0xe2424a88168083 0x261421180418082 0x13a43f0841701c2)) (q (w 0x224c44a832110c6 0x1142062c87907da 0x25044e386d10cfe 0xc6417180e1055a) (w 0x224c062832110c6 0x2592062c87907da 0x1daa067c02b00be 0x1bec10c8b7506d6))))) (q (q (q (q (w 0x28cc3c883c908aa 0x18c445086691f9e 0x132c06780450632 0x22740628007034e) (w 0x224c1f68879113e 0x170c0158823112e 0x2a419f402b80be 0x316138805880bf)) (q (w 0x7fa067c49502f9 0x3e64c2803b06e2 0x3b1a09ac2651111 0x9da0abc24d1d92) (w 0x26cc0a8845b0e6e 0xf7c784870d0316 0x2434432417d8632 0x22920ffc1d10826))) (q (q (w 0x1bfc4a883bd047a 0x41c0d842659366 0x9ce2e0803c84e3 0x63c16188c30d49) (w 0x26cc37f84e0851f 0xb4e2e0865c8587 0x1a6217fc2e91145 0x393407042998532)) (q (w 0x1a40cc80f10722 0x3b3c167823704fe 0x316c62e836705aa 0x5346804069878a) (w 0x1c3c37f899513b2 0x138a0a6c3c50e1a 0x1abc02a843308c2 0x1e9c5b985510b36)))) (q (q (q (w 0x1c1c37f874d1306 0x1fc0a68069068e 0x232c534818f02ce 0x23cc1e2802b036a) (w 0x23ac31980591116 0xffc0d740698056 0x1a0a0ccc81f01c2 0x166c3ac891316fe)) (q (w 0x18dc34b87230c3a 0x15ec35885350a5e 0x1c7424c82ea846f 0x244c2cd86830bda) (w 0x8dc3d787ad1306 0x14bc319863705aa 0x166a11bc57b0d62 0x1c4c4ec89830e46))) (q (q (w 0x14d411b83e10e1e 0x1ac41e583cd0a5e 0x6641398b231482 0x207c44186370af6) (w 0x221c31980590cd2 0xac446823790fe 0xefc5bb430380d2 0x29b40828575094a)) (q (w 0x21bc58a840b0fea 0xbdc265855504fe 0x29e404a8d0d05aa 0x3b3c05480e10212) (w 0x9cc5ab80031e22 0x3e5c46681b5007a 0x29c412d88a4812b 0x1bec35a894712a2)))))) (q (q (q (q (q (w 0xf0c1e083190dae 0x1d8428c41058b8e 0x1c3212dc1050e9e 0xdc43e283e104ca) (w 0x2743858ba684cb 0x88c12c82e50fa6 0x1c7434385350946 0x96c3d085790aee)) (q (w 0x42c13282d5020a 0x171c58e83c10786 0x5c443b831906e2 0x210c3198059012a) (w 0x23344768f9711ca 0x25618180690056 0x18cc09b8a1f00b1 0x38414188c707a2))) (q (q (w 0x4161e2803d0f96 0xa44650837f0429 0x534520886d00a6 0x59c4c983d714e6) (w 0xf14334818f0af6 0x1c342e583a882e3 0x21a41b88b5b01d6 0x3ae1e28669118e)) (q (w 0x3ac0b8cca502e1 0x1a40158095020a 0xb546b440698606 0x1ec413f82850dae) (w 0xf143348a3b14e6 0x1e9c14c409580b2 0xc5426f8d010dfe 0xd9c1e2883102b2)))) (q (q (q (w 0xe043f4837f06f6 0xf1426f40eb91ae 0x27c419a88e6820b 0x3b3c4198d710e5a) (w 0x3ac1f3810505aa 0x19a41b383810fd2 0xf5c43580950afe 0x18cc460824100b2)) (q (w 0x235c46c802b11a6 0x3ae31b80691102 0x1a0c7d085eb0e41 0x1bfc4ec89130d32) (w 0x316c386870f0e22 0x2542bf857d01d6 0x19a431b88c10482 0x220446c83c511ae))) (q (q (w 0xac03488d30c66 0x3ae5f6835880d3 0x56601582d311f5 0x3840ac817106b1) (w 0x19a41e280eb0a4a 0x22fc4ee802b0bd2 0x1a42b480690056 0x2040dd40698056)) (q (w 0x444086834b08b6 0x88c35282eb0f4a 0x43657d8a6681d7 0x42c5dc8457081d) (w 0x241c088c07f01c2 0x1b3c4668f4915ce 0x5661c7888d036a 0x38428d80150295))))) (q (q (q (q (w 0x1fd40ac89e517c6 0x23cc2578637071e 0x56601589dd00d2 0x85432d805b0ae5) (w 0x27646cb83bb0d32 0x3aa0b8c99b13f2 0xb840b8870f0da2 0x1954101861d0fa2)) (q (w 0x63c08282d515fa 0xd9c1bc837d1196 0xf1441f88e10c6e 0x1fcc4ba8875095e) (w 0x180c70c811081d7 0x1b3c465818f1d66 0x1fcc0758c5b0e1a 0x18cc034888b02b2))) (q (q (w 0x1a41c7802b11d6 0x15d41c280e081d7 0x276448986971586 0x6b2088c70f0e22) (w 0x15d41c280e11cfa 0x1e6436b89d90d2e 0x1e4c2f386830f42 0x187408883e105aa)) (q (w 0x19a452887df1222 0x187445e4111895e 0x6d41c7811082e3 0x4460ac80eb00d2) (w 0x2a640c785750129 0x12bc224851b0fce 0x18dc1c087ef0c66 0x3e840c788a8812b)))) (q (q (q (w 0x244c34184390e42 0x16dc23586ff13b2 0x1c34387871109ca 0x2e7462d8a41117a) (w 0x19a431b858f012a 0x1d7c2244095878a 0x4441c78094835b 0x564034802b01d6)) (q (w 0x3ae2a380e0812b 0x1fbc082879d1b59 0x3d340b9862f06b2 0xe04683814916d6) (w 0x23ec2f4836706e2 0x1d440c785848223 0x10e439084a11f42 0x1bfc48986830c72))) (q (q (w 0x1c3438885b708d6 0x316c52088bd09ca 0x22fc1e28111173a 0x56404a85e90cd2) (w 0x1a601580690b1e 0x1a41f640959142 0x4840298be08223 0x6ec1de8b0f0d2e)) (q (w 0x1ad43a687a70372 0x1e443c787b30dae 0xdd410a40538af6 0x2c3c341812180b6) (w 0x266c4fc8913077a 0x2ea20acc6d10da6 0x1ad421283bd04fe 0x1a5c28d87b10a26))))))) (q (q (q (q (q (q (w 0x1c8a101c57b111e 0x9662cd85990866 0x337c1de8121161d 0x1d5437d86b5132a) (w 0x394c1e483c70ec2 0x1c82090c57b0632 0x1664234825b8866 0x1fc10181210b36)) (q (w 0x5640dc81bb0216 0x14c33085cf0b8a 0xf2426284cf0992 0xc64729807b078e) (w 0xa0c070827310c6 0x21e444b88230af6 0x18cc02c862f0cd2 0x25408888931136))) (q (q (w 0x14e0158069113e 0xe1442d882b0029 0x1e2c32f84cb01c2 0xe1200ac89f0cd2) (w 0x131426580e10f06 0x44458b85728223 0x1fc5dc845308ae 0x1b440dc81bb0216)) (q (w 0x227c04a8669002a 0x1ba4029889507da 0x1c8200ac0690056 0x1a5c5b9811b08ca) (w 0x1f842ba842d0a66 0x146c1c78a990296 0x27e44ec89130d02 0x19a436886d31336)))) (q (q (q (w 0x1ee43f04121895e 0x15cc3a4838f1226 0x2ee422984570222 0x6e40dd810b00fe) (w 0x21e400a85c50242 0x18bc44f80950cd2 0x14c44a83ed1136 0x224c034802b0dd2)) (q (w 0x1e8c469401580d2 0x1a621e805880a7 0x2562dc85b70d31 0x1d542b783e50aa1) (w 0x15ec36886cf13f2 0x48635580de8223 0x15ec755874b0f55 0x3eac3b681c082b3))) (q (q (w 0xbf4259809d01a2 0x252c319856900b2 0xac0da802f1f6a 0x540ee800703a2) (w 0x319c3ce8ea083bb 0x12c44cb4203836a 0x9960e888650fe2 0xce40da879d1279)) (q (w 0x18bc319805904ca 0xac0da81dd0406 0x22520eac01503aa 0x27f433980d1055e) (w 0x12cc02c809d05fa 0x226c3748633127a 0x540e881d5113e 0xf8200ac1b50056))))) (q (q (q (q (w 0x155a068c36d05ce 0x3a7c43741d58d4e 0x314419e41dd8e62 0x9962a48c508407) (w 0xd9c33381711acd 0x3c0c5b3822f078a 0x8d20b8c03b10ee 0xa3a117c25d0426)) (q (w 0x8bc1aa42358792 0x8be18c8a67030e 0x1f7a110c22104c1 0x153403f8959128e) (w 0x44c07089850c56 0x257a130c10b024a 0xa162e189850a7e 0x8c23384a30e6d))) (q (q (w 0x16742cc84c7085e 0x8e48f83330a0e 0x24e01c809310d5 0x10bc23381d50779) (w 0x167466382bd047e 0x26fc3aa82770a0e 0x1b3c263899b131a 0x1ccc48f86d10da6)) (q (w 0x7562928319024a 0x1d5413b825d0045 0x1b3c489898d137e 0x4943998af90da6) (w 0x260c27e40238632 0x8bc00086f9051f 0xd52000c1870316 0x7600d801d1f1e)))) (q (q (q (w 0x27641e48e830d31 0x2be4368836b1336 0x1e2c6034187837a 0x6f40c386d10ed6) (w 0x6bc43b41878632 0x21d44ea829190d2 0xa662c780391036 0xabe464841711dd)) (q (w 0x20b4558800116b1 0x8c156807f003a 0x2ba000c319024a 0x18c40008d6f0a4a) (w 0xe40708299055e 0x1043f840018b1e 0x26146d288ef09d2 0xa3c3c7401d8846))) (q (q (w 0x131422a86650f8e 0x146c3158b0d013a 0x8e3188059130a 0x10609781390441) (w 0x2aa44d2809d0889 0x19a446540af930a 0x241c09cc661119a 0x1be437a86d50f16)) (q (w 0x35d41b1823906aa 0x2bac05786171976 0x3f2c011810b0082 0xc6400e863100b2) (w 0x108c188803b0b5a 0x170c01c8001130a 0x66444640018b1e 0x8e596888c803b)))))) (q (q (q (q (q (w 0x222c43f80b51112 0x21da000c58f0002 0x3bbc2658b150af6 0x163c01c89d510d2) (w 0xddc02840af81c2 0x63c292821d0fce 0xe417d8be71ec6 0xe4a028c1250b1e)) (q (w 0x12cc3a084910822 0x2141aa87c70df2 0x232c0ea807f0582 0x6d4156882d1186) (w 0x35ba0ccc319024a 0x14402c81990512 0x2bc2c781b50072 0x7c2028c0e10002))) (q (q (w 0x2bc0928051016a 0x306a028c58f01c2 0x33b4056880d0c16 0x13e41c384eb0012) (w 0x261401c862b161a 0x19a41b940098846 0x232c3f388cd015b 0x15ec1bb844a815f)) (q (w 0x63c3d58b1d14d2 0x1bdc0208453015e 0x6d4004810b0166 0x261401d83190846) (w 0x66602880010072 0x13ac39c84710acd 0x7564c28a23161a 0x2f9c10e818f015d)))) (q (q (q (w 0x66417d81d50216 0x261401d80010b1e 0x1020ccc03900a2 0x19a42bd834f0166) (w 0x40da8009111a 0xe402889850076 0xa260cc887f1116 0x8743ef83770025)) (q (w 0x207c445887f0512 0x261401d81991106 0x6000803900a2 0x1af2009c2bf0779) (w 0xb8c3f880e101ee 0x232444488ef09d2 0xe446a88731b4a 0x14602c86310002))) (q (q (w 0x15d41058bad0fb9 0x261454c897301c2 0x21d443588691dde 0x243207bc0390076) (w 0x21410287c70dce 0x19a4257818700fe 0x230c46588cd1182 0x1a5446c4085905a)) (q (w 0x1e2c54c89f519e6 0x146c36885751336 0x132c1568941176e 0x170c0928085031e) (w 0x402880f700b2 0x1fa4059819a810b 0xb8c12088d709d2 0x6d404280e10012))))) (q (q (q (q (w 0x216000805101ee 0x132c44683d301cd 0x220417180e110fe 0x14407b80851116) (w 0x1bec0d240518002 0x1f9c296837714ce 0x2304042c1250826 0x13940cf40e79196)) (q (w 0x10c42d9821908c6 0x259c22a85bb176e 0x39c0c784cb055a 0x2c3207bc319024a) (w 0x13a426287e90336 0x230412088d708aa 0xc447e585ad05c6 0xc6407b80e10846))) (q (q (w 0x24c02882b10b86 0xf4c44641878002 0x38426584130fbe 0x222c43f888105c6) (w 0x61e0008093030e 0x3d8c120818f0109 0x23020ccc12517ce 0x322c182419b85c6)) (q (w 0x2f9c085811303aa 0x384211819b031e 0xbec00080930332 0x2bf2049c051030e) (w 0xbec0498881040a 0x60288001030e 0x1460928fc311e1 0xa1428d80cf102d)))) (q (q (q (w 0x261421189891b9a 0x2324444805101c2 0x18c446a88731b4a 0x81c2f7405180b2) (w 0x3845008fc3132a 0x3bbc43b89850af6 0x6d401d886b10d2 0x24e01c800100a2)) (q (w 0x1bec0a8818b045d 0x149c3b08755163e 0x127c63a87e70eb6 0xc6446487c71ebe) (w 0x370c7b940cf824a 0x49406782ad1f86 0x10c40cf8218819f 0x115423184e502a3))) (q (q (w 0xab40338bb712ce 0x230412088cf0996 0x200c17c82ed019e 0xc6415880e1024a) (w 0x1d844ac8f2880cf 0x33e585859d031e 0xbb449c8d8f0019 0x1fa44a3811316f6)) (q (w 0x2d3c06788c10482 0x1fc05484950442 0x3f2c40b847908ea 0x3734142851b0a9a) (w 0x19c4c284231312 0x14470285c30126 0x22a033c0010072 0x89c50b8a7f18ea))))))))) (q (q (q (q (q (q (q (q (w 0xe443080e1024a 0x24a43ef40939102 0x146c2a6807f0aa2 0x24c4c28dcd050a) (w 0x21fc4308881111a 0xe40288e0500ce 0x23400040518002 0x3f0c43b405180a2)) (q (w 0xeda033c86b10d2 0x233433883bd046a 0x84c15e823f0476 0xc6413b8f330cc2) (w 0x266c3c5898d00ce 0x17bc7cd86d10da6 0xe4070891d11ee 0x7c2049c263036a))) (q (q (w 0x23dc4408a170bde 0x1e6c070891d0126 0x211c02c8c290b5a 0x17cc0da8039069a) (w 0x600080511886 0x1fc2028cf1311a9 0x183c35e87cf03a6 0x23247e0857500a2)) (q (w 0x114318888911de 0x400381a70072 0x11fc0c0409380b2 0xc4013802d1e56) (w 0x26f2013c5e519b6 0xb60928f810582 0xb04054c6fb04ed 0x16b47998c190f22)))) (q (q (q (w 0xe940168411004e 0x235426581d703c2 0x22241d88da51192 0x69c0e881b50c62) (w 0xe40008045000e 0x24c046809300b2 0xbb40af800a804f 0x7441f982f305f2)) (q (w 0x239c7c58e30805b 0x27439882d1048a 0x23040ad839505f2 0xbe43a3409383a2) (w 0x184463a84f70016 0x15645ba400b83a2 0xb400583671b3a 0x69c09281b50126))) (q (q (w 0xe40228319000e 0x222401188808127 0x24c445887f016a 0x1d1a011c0270002) (w 0xe746ef8c2707c6 0x8c01683a50746 0x9c00081b507aa 0x183c25886e68047)) (q (w 0x104c6a14093813a 0x8520c0c1b502bf 0x15412e832d0526 0x299c4fa83bd1fae) (w 0x1bec35a89f9037e 0x1d0c39d85b30dae 0x146c31e88531b6e 0xc6400381a7024a))))) (q (q (q (q (w 0x252202ac18f008a 0xe402ac05503a2 0x104c3ef41878562 0x6663df81d30317) (w 0x24c0cc81870301 0x401181d1004e 0x2bc42c988528047 0xb416683670e82)) (q (w 0xe40228007034e 0x266c00981be804f 0x4e37c86f50daa 0xaf4160843f07d5) (w 0x4c533827706ce 0x3e2c7188394830f 0x6d40c782411ebe 0x7440c3419b83a2))) (q (q (w 0xc6400381a7024a 0x66c0c3c039008a 0x1b141858f3b0c4e 0x66e000802300b2) (w 0x9040c38c750095 0x8c0da8bc30576 0x12e0cd80590002 0xedc13f8cbb0d7d)) (q (w 0xefc53386f51336 0xb41f88ad306ce 0x6d418c804b05f6 0xe4022812503a2) (w 0x8c0008007034e 0x146c03683fe805b 0x1cfc3348b6c8097 0x179c43f888b111a)))) (q (q (q (w 0x12cc1318aff04f2 0x76c3df830b0096 0x6d40168881061a 0x8c0008007034e) (w 0x57c0c782c8805b 0x169c28d830b0aea 0x6d4257897315fa 0x1c0d3812503a2)) (q (w 0xd42025c039008a 0x4c13b82bd0582 0x2036c319024a 0x57e01680230096) (w 0x6640c3c30b15f9 0xb40af819983a2 0x2ea2000c0010046 0x3a1a011c4930c6a))) (q (q (w 0x31d453f81fd09ee 0x40c78358805b 0x264424f88f482bf 0x15ec3f7811302b2) (w 0xb631788ed005a 0x10f43f8898f1e99 0xe4683810b0226 0xf1c35585308337)) (q (w 0x46c2cc87f104ba 0x1d5409781671392 0x17c230899b13b2 0x1b44367811100fe) (w 0x56458e89910f56 0x23c42bd819b0372 0x2dac016883b11ba 0x341c18c85690452)))))) (q (q (q (q (q (w 0x1caa016c3590072 0x266c2d98463192a 0x148c22a85bb176e 0xab426586d10a3a) (w 0xb4070812516b2 0xe468382b10632 0x40af856906b2 0x46e00088fa805b)) (q (w 0xb6000802d11f5 0xd640c782f9004d 0x40da815b11f6 0x11400381a7024a) (w 0x42b48039005a 0x4be10e8958805b 0x57e259809d144d 0x27ba097c039025d))) (q (q (w 0xbec62188851f16 0x4bc114821d015e 0x4be016818f0002 0x29a410e86c712b1) (w 0x146c0b481130072 0x289c24a859d0b36 0x263466f836713de 0x9fc11c83bd0e06)) (q (w 0x6ec03f82cf05a2 0x49436a898301c2 0xe418c8be7059a 0x4bc000802d05f6) (w 0x4bc01c8eee825f 0x27bc2778c628337 0xbec442868f0a2a 0x4a20cfc0390076)))) (q (q (q (w 0x6404080dd0a72 0x13140dd807b162a 0x42c27f85150222 0x365435840198af6) (w 0x6443b407b8f52 0x67c43a803b1036 0xef200cc0390216 0x276402d87230cb6)) (q (w 0x1b44264872b1336 0x2edc3d5849d0932 0x642bd8eab0372 0x21a40af87bd10ee) (w 0x8a401682fb0c6e 0xe40cd812f10da 0x8742f740198002 0x38403381b50072))) (q (q (w 0xe4097802d0032 0x16431989268033 0x5b45058e8680b7 0x18cc3f781fd18ea) (w 0x6401680590226 0x266c76f40dd8002 0x6e400986d106aa 0x16418c805b01ba)) (q (w 0x644fb80010032 0x904009c0010072 0x44c10e87e88033 0xe443582fb17ce) (w 0x135400c802d0026 0x4e000801311a6 0xe417d815f02b5 0xe5200cc00100b6))))) (q (q (q (q (w 0x6d417d8027043a 0x11400381a7024a 0xb400980190072 0x9c0368058804f) (w 0x1c0d3802d0032 0x660098039008a 0x2b4c3a3815f1091 0x7440da82fb0452)) (q (w 0x6446984d50072 0x4e01680010026 0x1f7a00cc001117e 0x1644308113043a) (w 0x6400088870c66 0x222a013c0130072 0xefc33489ef110a 0x195430e869d0d2e))) (q (q (w 0x22342bd859b092a 0x1b3c4ec875510fe 0x6417d88810da2 0x221c3198059044a) (w 0xb601c80010026 0xddc44584d702d1 0x166c3b086fb06a6 0x1f7c6cc857b01c2)) (q (w 0x8e443f821d111a 0x289c1688495094a 0x9c01681bd00fe 0x221c319805905f6) (w 0x220401c88610002 0x135200cc0190026 0x6d400c830d0016 0x4c4408001110e)))) (q (q (q (w 0x4e00088be8017 0x17a200cc4130015 0x2e40054027886e 0x63c0138688805b) (w 0x2c2c780f701ce 0x38404683190002 0x4c0058019005a 0x401c8d070562)) (q (w 0xc72009c00111f6 0x18bc3f880db0ba2 0x1e4c53b8e808033 0x9e257803905f6) (w 0x4c005888709aa 0x2e42f7405b8002 0x12bc2b88039036a 0x38206dc00b0026))) (q (q (w 0x23401688cb010a 0x2c01c818f1dde 0xd9c15e8c9a805b 0x4341de8355077e) (w 0x2a62042c31913ea 0x2e401d80e11d2a 0x27e44c6808510d2 0x6e436886d31336)) (q (w 0x2c257857101b6 0x4c02d802d0072 0xc0436e828c805b 0x115c013865519ee) (w 0x12bc000802d0c4a 0x1352009c0130016 0xe4102808d01b2 0x24c0c04027895e))))))) (q (q (q (q (q (q (w 0x22fc0e8818f0236 0xb6000800b0026 0xb4036805506b1 0x69c0058001117e) (w 0xe40098045000e 0x2c02581988003 0x3aa000c0010026 0x3cca005cafb024a)) (q (w 0x21ba009c1271722 0x1cc43618ad304d6 0xac404e82f905a2 0x24d41ad8832805b) (w 0x3b2c444404b9e02 0x15643f87bf111a 0x16e7e48d490b91 0xecc4098e05188d))) (q (q (w 0x184440289850a36 0x164016892f0346 0x20443178631101e 0x1b640a88070072) (w 0x204c27b8d110fa9 0xd9c4428d31077e 0xbec1f98ad307e2 0x203c31980590452)) (q (w 0xefc10c80c0810b 0xbec38d83f10e4a 0x18dc40a82b1069a 0x1043ea40938b86) (w 0x2408580b3015a 0x2419180e08013 0x440387ff0fee 0x1a8c47b8f708013)))) (q (q (q (w 0x1e6c2f980e1123a 0x170c04980091026 0x201c3fb8319010a 0x43ff806d102a) (w 0x2600088091f76 0x1dbc2c688bb1bdd 0xcc6af8a291626 0xb402d81cd1bf6)) (q (w 0x10601c88fb0156 0x1b618886131551 0x53c359861516c9 0xac401c806d10ba) (w 0x2ac0e68fc912f2 0x381456e886e80db 0x1b6055871900da 0x108c1b289210ec9))) (q (q (w 0x3c0449a8764810b 0x21407086a30cf2 0x23c441d88c90af6 0x16431880b111aa) (w 0x10602085c300da 0x16c17d8d5f0399 0x1d8a042c0390156 0x24e1b28935157e)) (q (w 0x276780835b0ec5 0x24c07086a31172 0x234c2bd8837126a 0x16431988ed118e) (w 0x27a049c041010a 0x2ac17d871907ee 0x24846718220813f 0x8b465e40ad8846))))) (q (q (q (q (w 0x2c840e4856101c6 0x24d44cf819506b6 0x210c08486a30aea 0x19d439c40b3919a) (w 0x304472d8589108a 0x38142f98e65123a 0x170c31b80390166 0x84419140b3815a)) (q (w 0x2ba060c767105e 0x8b40f88cbd103a 0x15846ce810b01c6 0x6541ad8b210392) (w 0x2be07089350182 0x182404483fd1245 0x24741298c111cb6 0xe470285f31cca))) (q (q (w 0x38405780b28113 0x1fa2057c009015a 0x235c26583d30096 0x2bc025c8c111b2) (w 0x27c05680e10112 0x22600480410126 0x2b637d86b51dc1 0x1d3c3b08d9b00c1)) (q (w 0x114c6cc8319015a 0x72c2498495030a 0xcc47e80e10216 0xd947808a75014e) (w 0x24c04f80590112 0x3532004c0090082 0x275a030c45304fe 0x1043fe40898216)))) (q (q (q (w 0x27da020c0390002 0x43fe80850072 0x24e00480390082 0x17cc48e88f70fb9) (w 0x15ec35189d50a4e 0x21a4435881b10ee 0x261407085c30082 0x24c01c80090076)) (q (w 0x18c1188a828013 0x18e04c8c988083 0x4e2024c1850091 0xfba049c3191e66) (w 0x3044491839d10ae 0x3472056ccc90be6 0x2be40983b303fa 0x6c407180e91af1))) (q (q (w 0x11e46c6850d169e 0x26245128457102e 0x24bc40289850846 0xe40fe82011b5e) (w 0x203c31880591012 0x2bc70288110c5e 0x18bc40788151aee 0x44048811100e)) (q (w 0x261448040af8012 0x373414240b38a36 0x240f580ae8183 0x3665578058815f) (w 0x296468e8fbb00f5 0x36ba03dc8151026 0x1ec44289ef1886 0x2bc17d800903fa)))))) (q (q (q (q (q (w 0x203c31980590452 0x3eec358407b8002 0x204c52c8d1d06ee 0x149c35140db8faa) (w 0x1e6c4038d7701c2 0x240fe87d501b6 0x1ec2e187f7015e 0x172c66f407b8002)) (q (w 0x23b447983770d0e 0x244c3b086fb0fea 0xa5439040af8eb2 0x1fd43dd88cc81b7) (w 0x240f5807a81bb 0x38e0f5800880f7 0x1a0a059c0b31b39 0xc643348cdf084e))) (q (q (w 0x1ec0f5880881cf 0x1e52004c0010012 0x194403e833d079e 0x28242038a751abe) (w 0xb402d82291a92 0x1ee47d81f90072 0x9a074c2f900b1 0xd044b9885509a2)) (q (w 0x34ac3b14027895e 0xc1c01380a71d0e 0x25b43c085a70662 0x61c257897315fa) (w 0x7e4042402783f2 0x262c42d40eb89aa 0x12d207bc4db1056 0x2474356410d840a)))) (q (q (q (w 0x37940704111895e 0x201c20980b90faa 0x2e6000881314b2 0x23246f284130fe1) (w 0x16431888ef1c6a 0x7e417180e100da 0x4a615882528237 0x162097c28b00b1)) (q (w 0x92c02c4139850e 0x56e1278058829f 0x1620b4c24d00b1 0x28c02c40998132) (w 0x2ae05580588147 0x1620b6c2ef00b1 0x2b3402c41819436 0x6664f18058830f))) (q (q (w 0x33ba0cdc2d900b1 0x175402c419f8562 0x6d666c8058834b 0x1620ddcd2d00b1) (w 0x1d1c02c41bf9a82 0x74e6bf80588397 0x1620eacd8d00b1 0x357c02c41d793da)) (q (w 0x7866dd805883b7 0x1620f5ca8b00b1 0xb1c02c41fd94f2 0x8161588ad08403) (w 0x162103cb6b00b1 0xf9c02c420b8eee 0x84e6bd80588423 0x31a210ac32900b1))))) (q (q (q (q (w 0x1cbc02c421d8562 0x8b674080588453 0x162117cec500b1 0x2e9402c423190de) (w 0x8ee7668058846b 0x162122c71900b1 0x310402c424b8b42 0x93e2d88058849b)) (q (w 0x16206bc0d700b1 0x375402c4253858a 0x98e5c9805884bb 0x162135c2b11829) (w 0x142c02c42778c96 0xa16187805884f3 0x162143c87d00b1 0x2d9402c4289928a))) (q (q (w 0xa3617a80588517 0x162147cfcb00b1 0x352402c42939132 0xa663598058852b) (w 0x162157c5c900b1 0x68c02c42bd8756 0xafe1a680588347 0x162115c22b00b1)) (q (w 0x141402c42c19362 0x9d613a8058858b 0x162163c32b00b1 0xbc402c42cd8bfe) (w 0x35606a8058859f 0x162168c5d300b1 0x52402c42d39412 0x89611280588293)))) (q (q (q (w 0x162150c2a100b1 0xac4020409f813e 0x57e0af80588083 0x16202fc05f00b1) (w 0x22dc02c41dd83ba 0x18e03180588563 0x16216cc32500b1 0x55c02c41c18382)) (q (w 0x16e02d805882af 0x162173cae500b1 0x5e402c40238046 0x9ce139805882f3) (w 0x1620b8c17100b1 0x21402c402d805a 0x1b60368058810b 0x162175c7e500b1))) (q (q (w 0x6ac02c42c38586 0x69e00381a680b3 0x744319802d0575 0x2964679402d901e) (w 0x202401680088357 0x3bdc7ca402d8002 0x16c0e680310066 0x240e880390156)) (q (w 0x3842176c5d7005a 0x18cc04242ef8142 0xb400481d105da 0x234c04e8016810b) (w 0x74417781a1010a 0xbb40168009000e 0x54c0d187d4802f 0xb600480011012)))))))) (q (q (q (q (q (w 0x18c569824511cd 0x18e14680e90132 0x23046f282a10fd1 0xaec46b88d90cd2) (w 0x74400b8063034e 0x1b2031c009005a 0x7440168063057e 0x36ba016c0170012)) (q (w 0x204415d8c050d8a 0xb400481d10c62 0x18e00080171012 0x61408580510591) (w 0xa8c15d8b21017e 0x1c0e888c911aa 0x18c40318009034e 0x68415d4051805a))) (q (q (w 0x7440d3804b03a2 0x12e03180510012 0x1fc40cb8d210ec9 0x2c415d81531642) (w 0x12c056863111aa 0xb400b800903a2 0x114071400980c6 0x2401c80010ffa)) (q (w 0x149c4c2801e8013 0x2e400440178a36 0x12e004808d005b 0x27ca028c07b0011) (w 0x46c00440638472 0x22025c04b00a2 0x22025c04b011a 0x9e016804b004e)))) (q (q (q (w 0x1d141f486251789 0x25cc6d884d111f2 0x1462578b7d0b4e 0x2bb4549841b0bc1) (w 0x4a40288e9b0bea 0x27c68a85f70082 0x7e401c82e3095e 0x12c01380418012)) (q (w 0x24025810d005a 0xb601c8d07004f 0x2400080eb0ff9 0xb401c802710e2) (w 0x21cc318806c805b 0x1ff401681f90097 0x2401c8001004e 0xb400087fd0082))) (q (q (w 0x12a020c0270072 0xb402081f9015a 0xe400480010ffa 0x546ec4001804e) (w 0x88a013c0010013 0x12fc0d3402d8322 0xf144038fbb1482 0x1ffc01cca59102a)) (q (w 0x204c1a48b111002 0x1ba2020c001002a 0x6400f404b8002 0x2e7c12589b31386) (w 0x171c1ee81850e1a 0x167200cc3710692 0xd40f38a47120a 0xb540ed8b61039a))))) (q (q (q (q (w 0x146386875507c2 0x299c0c9823d01a9 0x1444d982c312a2 0x3d3400880190786) (w 0xc641b8862f0162 0x462eb80ab0ad2 0x7c48081e712ed 0x4447485bf07b2)) (q (w 0x15a41ac82950156 0x1041a488bf0bae 0x3c04458401186e2 0x7442eb856900b6) (w 0x1460f382a08033 0x16a036c18503ad 0xaf40da407b8376 0x78c39481bb1d86))) (q (q (w 0x44025408583a2 0x4400c804a8023 0x462f483490082 0x1f8455085390d61) (w 0x15ec1a4866903ce 0x10431981f71126 0x445088951136 0x1a1c24c871c811b)) (q (w 0x3dbc3e9866b0b3a 0x1e5c028804d13be 0xb0c1e183c10eaa 0x10340eb81850b8e) (w 0x210c05583710692 0x331a04ec88d0632 0x2bc08c896901ca 0x7c08480510fea)))) (q (q (w 0x2ac1b88349013a 0xa5404688ed111a 0x8da04ec3490082 0x27404680110002) (w 0x39c35788c6813f 0x1ecc4ec89130cd2 0x1c3438787111366 0x27c056cb5b078a)) (w 0x2760468371013a 0x27461d80ad1f4d 0x4ec08d06e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,193),(3,1761313),(4,1117024664419827870),(5,1013429216861216791),(6,98967590600851),(7,657604719695413264),(8,1117024664420089911),(9,61478863836163315055663664744261369866),(10,16644571167),(11,1040431575991001113),(12,72544035688058039636074529),(14,614085967227198488018770411552),(15,14362787926),(16,103375185313602399407587400),(17,8486412101098090381358),(18,136904701649097),(19,136355549855902),(20,569517707961641409315949715604),(21,136354945564703),(22,2028466283285891480484579008274438),(23,8486511185786645037089),(27,1040437077709955105),(28,5030592226600248395112178369617950),(29,14564114486),(30,1035928528602734689),(32,136354475524151),(33,1008911880250933281),(34,12214255649),(36,104580053358464408241274971),(37,16108011584),(38,14429708433),(39,8854941594276669423647),(40,10671562798),(41,1085493960879374360),(42,12987588770973440491552),(43,1414163272303001611),(44,38385170284571648457260987636536049695),(45,8486322017010176802862),(46,4575161866133491146774),(47,1080944184515231790),(48,61359294541791038089388058),(49,50474866843942231130456086),(50,15100985398),(51,554652146934642039674695311382),(52,118207567421486),(54,87421241114651),(55,8486511185786644586529),(56,309514329630174497402702463008),(57,8265006136765312401441),(58,8855446067260836151329),(59,116561789722766),(61,8486322017010176958510),(66,554655171905878030874084491297),(67,21101812698521533276157684485537331996523034304529),(68,45640528755167152331866144),(69,98967590600762),(70,74961887327253756505415712),(71,127005874454574),(72,87971601735726),(73,13651707561134564794423),(74,208915598712892),(75,123157584338977),(76,87420906364974),(78,74961887327253758720008224),(81,9597706286),(82,11611021358),(84,15975272213439337250847),(85,10671480878),(88,131952066846832),(89,1117015863091576921),(90,1117019716214005818),(91,136128068521894905138697534466619531771921),(93,1039942174378630452438081404958),(94,963870935370252352),(96,136904701567118),(97,9150593972439249518625),(98,9150666051479267631150),(99,16711606407),(100,132506252132406),(101,4126059831970073693209671825476426527486083106),(102,792727004046802990),(103,3691774910956244885694107365924878),(104,11806425149669825126432),(105,75264524664630714949877933),(107,72542633501313560975859758),(108,114362766581806),(109,4132561611054912176171),(110,12618257561736924815415),(111,67797768039999964398932169738355474454),(112,1753174),(114,2880342352196893968306803055190038),(115,7627102180298462511951963983642679),(118,4543789635498434097596882393235481),(119,8523220004907993055278),(122,1040449723704852630),(123,132506252402848),(124,69823804979440135120101435),(125,247603725516224686323537100806),(130,3732416490908575270331898757644319),(132,1117015867252506713),(135,1080969474289303585),(136,1121528813467648160),(144,32156849618866613715078826805255798642626722529302),(151,11476754478),(152,716156463257624718),(154,5030631862748202336551914992779296),(156,11611234350),(157,1085460979356147758),(164,123707340152878),(165,123709555343560),(166,794795287732159825144460042271),(167,100616522227758),(168,30831298194893082880213063),(169,6509830169),(171,8523224524999825080366),(172,351612753667989165536545333270),(173,127004801294382),(174,240187873930778808722357739534),(175,1085467577566765102),(176,9731956782),(177,132503030603822),(178,100617260679225),(179,309514329630048393312789061646),(180,127005875298350),(181,132503030833198),(182,97318390079534),(183,2497944825348561153315777677290815382715064345),(184,5050916748230382479209447060520992),(185,131956496031856),(187,55314223010125686260637729),(188,74962256293717610679377966),(189,1121523314097201198),(190,9318043108884027991865889510412403775380962664466),(192,8486322022507198136366),(193,100615985487918),(195,111063963263022),(197,15099969560),(204,91270136553518),(205,13758505006),(206,140211456904651375882787954684854171590682),(207,8486326515111373619247),(210,118208171401262),(211,704545),(213,916150588301578513125208416286),(214,4888617853996325480650738185494560),(215,309521583406466637507410018336),(218,657603620183785518),(219,1445770385861312544),(221,720663361822449710),(223,95118897037358),(224,114362498031662),(225,85222285762590),(226,132506251657240),(227,716157013416132753),(229,810744701494034478),(233,123708615303214),(234,80273945772062),(235,87421510402094),(238,824257697587249198),(240,70428415458689844096581678),(245,93469830897710),(248,3579064714899510001686),(249,9150598470542459920441),(250,27808651550403491478626326),(251,864779100056191022),(253,5050916748231932676825507436077208),(254,93469629538350),(255,1013430875323613217),(256,8707899145067970306094),(257,1121528812863652044),(258,8486326530504804843567),(259,131956831510574),(260,1013410532143865998),(261,111612242542638),(262,69519064258371369843417120),(264,126458199629870),(265,1121523315976249390),(266,1040428280677720110),(267,12618009843415447429145),(268,23757373539),(269,91819019944070),(270,7084346955458032042031),(271,98416089710726),(272,1040449721221595270),(273,14905419600110310195234),(274,1035927981463650350),(275,8264537709621736112150),(276,1085466477518241838),(277,1035927981665919022),(278,8597218666330316947502),(279,720663361889640494),(280,810742502202130478),(281,67706930159792552986853409),(282,9187564044322805637166),(285,96768432889902),(288,123151745015835),(289,569517102945257196904988704902),(291,1080969475833340048),(294,8523224525000831713326),(295,13651613032275862241326),(296,9187564043224032452788),(297,453139555655469755976649883694),(298,29622040279825436448768031),(299,1035927981128999046),(300,63145469517484062153555043572781842464),(301,33853944740284237334806572),(302,87971601670190),(303,777456570215051651666047017006),(304,708176966626723975333136293911),(305,72846525437937515333238830),(306,136905372655817),(307,127001713975385),(308,8782592873616538471475813869158422),(309,8560329705972183736367),(310,4560672553060346798519302003057408087020535839),(311,69819930703770761120120864),(312,8117526762517261656204),(313,8486470648439713308718),(314,1121528813869735982),(315,7453281836382400274478),(316,87421443203118),(317,128102769434758),(318,36573585072016539659739153),(321,475406758481997947758157717536),(322,1049437680767713326),(323,23595764546721376950962168625197482010),(324,1040449722094108718),(325,127008760717358),(327,13288693806),(328,450646747884986477495057661984),(329,571993284996915805154819031072),(330,1035927980524789806),(331,14315123814493300858897),(332,1040424983082360878),(333,7084234319280879165463),(335,1085494517279367214),(337,9150666047630171045977),(338,5030631850959625915637973905571870),(341,4868253721609664731257094565191712),(342,27506309415035393471152159),(343,716152614362857518),(344,136901479964718),(345,777520038636113978410867761199),(347,123705729663118),(349,9664471073),(350,67706930164296152949047329),(352,87421510361134),(354,9187564043223428407342),(355,475417337985124359383510679598),(357,30830265051093924579459078),(358,453140462386759480293341642798),(359,1085497266528428078),(360,8264938577274283081761),(361,1013422626838929454),(363,34712057819312087065533747433459632737751801389090),(364,1040432129304018990),(366,1080943079768596527),(367,1080969473349263407),(369,15503990999),(371,127007150104622),(373,132506990026798),(375,126458199793803),(383,4169401060404111015953),(388,105565801316529),(407,114859759342597481028821024),(410,100617461899411),(411,792352958149339777467081490464),(414,14228750536),(417,100615985455249),(419,94909827289600142218846234),(423,614064202946775497104503005216),(427,436943330768311068062866956005191537016864),(428,16108011610),(433,127558852731046),(449,2398324453952106733582),(455,16175079577),(459,1121498024323154010),(467,1121523315305160857),(470,1396198901304148006),(488,614064203278816889332233109536),(489,4612231001816558919705),(491,37783396267789414484410394),(493,11806479192865622130736),(502,105557411487771),(506,132506655138007),(508,100615985438784),(509,1121523313090658473),(510,1121531011081502901),(512,1040432681274490926),(518,968361341193633916),(521,1843353),(524,309515841008823468018830164000),(526,37782510941170765541007391),(527,9187559539076260069576),(528,571983611118188938019704406047),(532,517287690242628605853346771535619414253600),(538,16926990841650492131721241),(541,1085491218139840536),(545,1008889889078911009),(547,4888578210896753333872607342354458),(548,596749967690404255583636512800),(549,8892308042857931833368),(554,29622040257307438311915551),(566,968386083359498375),(571,130306356625550),(573,37783101264017565484982304),(576,1062970472298815628),(577,75264635363109005894017224),(581,9150553421901131235448),(593,1824012830304206920),(596,9187311809207695777850),(597,136905372827849),(603,29622040279825436851494950),(604,136904298930380),(605,127005942538409),(606,136904298463377),(607,309521583221999196218746953783),(616,123709622419609),(619,136903762043084),(627,1121528813869990061),(630,1008927826995937430),(633,1040449722094108817),(636,127008022642834),(637,458075596825053846703043764238),(647,136903761952921),(651,12765561280206010277919),(679,16106602543),(680,12987070831177367224352),(681,1121528813870047385),(683,1837523629186318408),(685,1121523314298642585),(686,1116980129165262968),(690,67706930105748257946779681),(692,131956832206944),(708,75264155603633600939819095),(714,1670888794243072032),(715,100617126207534),(719,1751918947952836614),(721,136904298930385),(727,96768433053742),(747,16108011567),(748,36574286124867380379582496),(751,94906284942713212645924888),(756,136355549855864),(759,963870386419859479),(765,118208171524231),(766,7084369466306188484638),(783,309521583406471141105561198624),(785,118211795427475),(790,131957301805228),(802,2535581004225145997741678519263246),(812,116010826260627),(817,1666395639909113906),(822,1040450275607887918),(825,1085491219214500000),(827,1121528812326428718),(829,16443408564),(837,616564265231213465769741877280),(845,1008911879848984609),(847,14942272545964605792262),(848,1035945575596540038),(849,252569087859954016349906550816),(852,100615985512601),(853,15089887040847405711394),(856,36574286124867380446691360),(858,3547451),(859,37782916774058281973399612),(860,16174424203),(871,3383583),(875,3547423),(880,720663361889706131),(882,684596627222290455),(883,1013431426153185422),(884,131956831944768),(885,136904298963104),(886,136904298856608),(887,118761685909639),(888,1035947225669828810),(889,37781330205429911982964758),(893,3547447),(894,8523224525001301680266),(895,3383611),(900,1711498158918041660),(906,3547457),(907,3187043),(909,215511796072494),(911,3187015),(912,4132561611054912176172),(914,3219811),(916,1008889883777048600),(917,3689727158897085054986),(921,10551929453568162258958),(922,8486150848332190588975),(924,16174973137),(926,29319845736440270485192726),(927,15237947404190225203287),(928,3514711),(937,711649014735487006),(945,1035908187906162790),(946,1080944184179867760),(947,1116972981198831736),(956,1035939524524425263),(960,13959946379),(962,9150409306712719835270),(966,3449203),(973,136905372786903),(980,37783396411922746716946464),(985,3383667),(986,711652313672458273),(1005,94018915754118),(1014,98967590625448),(1020,27808651527870649867649038),(1021,1040449722094108811),(1035,13960323270),(1040,80273610948666),(1042,864771402066083904),(1043,309514329630138468605683499040),(1044,132506252345497),(1047,80273610948698),(1049,1008886590141939808),(1052,1950089428668399638),(1054,123617277192009961460531234),(1056,136354475212893),(1059,136905372786913),(1061,14315123814493904920648),(1063,11806461178467179749408),(1066,126458200195277),(1067,136904768463029),(1085,72542633438249967421751326),(1109,96723216235200369814011936),(1116,8486511197880870289497),(1118,37783211994006760236449824),(1119,16108011578),(1133,98967926169768),(1135,14228791441),(1137,136904298791057),(1148,1085495068377948360),(1151,1008911879848280097),(1156,10671538315),(1159,176479401689170),(1160,596758433233301089616807788576),(1161,3449209),(1165,136355548954671),(1166,136905372647629),(1169,9187564043223227007144),(1171,126450682552347),(1173,1085462628690698382),(1174,1121528813870358728),(1176,15975443353523980795952),(1178,10738720907),(1179,123709823844564),(1181,123709018407071),(1184,86441553801713007995387935),(1187,10551947470165694996494),(1188,15101264032),(1189,1008911880251637793),(1191,968374535870169230),(1192,11437526296992653131814),(1197,10551974489564368805902),(1201,792354167776081625900378226718),(1202,131954281734208),(1203,26297162157928485549760538),(1205,19647258394216945615552526),(1207,8357145113593232685493246939848736),(1209,132506252411040),(1210,4611978784842451247129),(1213,114362498146449),(1217,3514721),(1218,15503917271),(1220,136904701567180),(1224,29319845686869884500394006),(1225,309520072249192106574746091552),(1226,3383643),(1229,3416379),(1230,2580767),(1231,80273610948732),(1232,87421577379898),(1234,127008023118026),(1236,29319845722916825407553568),(1237,716152614698401882),(1238,8264857497636577525856),(1239,1008893737302753326),(1241,3383607),(1243,1670871199909281824),(1245,2398324453952576544793),(1247,3449175),(1249,3383639),(1254,15436054641),(1256,126456051449903),(1260,3416445),(1262,16108011644),(1274,1414163272303042586),(1277,136904701649111),(1290,19647110820264355939139598),(1291,963853889651286074),(1292,972895731307700371),(1298,8855446081007416115342),(1306,3039553),(1307,118208171557017),(1309,1711436585998450748),(1310,132506251952217),(1312,37783211921949166198521888),(1324,136350046003230),(1326,455612715245090992391564951686),(1327,11843201539279130345503),(1328,123707340349587),(1329,1666400589724663858),(1332,136347495702621),(1333,1116976274834137143),(1335,96718529974000387191210001),(1347,1589820702147141702),(1352,132504641331335),(1354,12987052816778589241376),(1356,132506252443864),(1358,1040455769877454919),(1360,1116998272919207993),(1361,74962256293708263219937418),(1364,127008023068814),(1371,123705729695886),(1374,1116998273120706712),(1387,136904768684244),(1403,1121520016703504534),(1406,132506252083360),(1414,127008023134358),(1416,9150449851754554531870),(1418,29319845736440270149648410),(1421,127008022642771),(1422,16926990841650492131721238),(1425,1116998272918437945),(1428,37782916774043986778521632),(1429,309517654397557380915957006361),(1439,1035945575999684808),(1453,96718677800160054364004384),(1454,8855301933380122583070),(1455,8855153307995283177584),(1456,96768164479022),(1472,96768433111086),(1475,1121528814205984976),(1476,8117526762517261607052),(1479,5050916748228279694518374927654944),(1483,596758433233301074223644999712),(1485,136904701657289),(1486,37783396371375504717447200),(1488,1121515068766748853),(1498,27808651527870649867649046),(1509,136903694680181),(1517,36574286079816538886766617),(1522,29319845736440270149992480),(1526,37783211944481459865616416),(1529,11806208971389213605905),(1530,11806353092076122865689),(1532,27506309415020548453507086),(1536,126458199679115),(1540,3394610784962370650134),(1559,127005875232903),(1561,1950160347839463456),(1565,15436054575),(1573,824246703410585742),(1574,2398346971400487747601),(1576,136905372664009),(1577,1121528813870096557),(1578,87971601760401),(1581,11806479192865622130720),(1582,11806479192865622065184),(1583,16711819465),(1591,75264229494205337832972438),(1592,309514329630174497402702397472),(1597,86441553675610017862246425),(1600,1121530462130856089),(1602,116010759012502),(1604,10671571089),(1607,972895731307503763),(1609,74960116147105199498666038),(1611,309514329630138468605683433504),(1617,117269494144196338226946082),(1618,37782289463144991374442527),(1621,11806208973589042167833),(1631,29319808824933322819051542),(1638,8264825944946160115767),(1646,1085466478122246234),(1653,127008761372838),(1658,100615985438855),(1659,129757808771242),(1664,94905288935630121780789279),(1666,96718677547955175890878481),(1667,131956831862838),(1668,114910240563337),(1675,131951998918686),(1677,37782510941182858356793366),(1688,810742502202261534),(1690,6789090952341340954760),(1693,87421241942049),(1705,9187564044322738634842),(1709,128106460790951),(1712,7084234324780115484736),(1723,86867928915998),(1726,9187397382547881271432),(1728,1121528812326723753),(1729,9150548930945954291766),(1732,64475265903537215234865257122017591328),(1735,8117414168678286647436),(1736,1117015863091470423),(1748,9150296712868308394014),(1750,1035907086716248113),(1766,16711868617),(1768,15200680130468276559932),(1772,131956831666206),(1774,103916131229846),(1777,100616052662419),(1778,4464634533428104454169),(1786,1544767111539646486),(1790,1121523862846480534),(1802,136905372278929),(1805,1013431425616298014),(1806,6715326496793754263686),(1809,1540350375679942726),(1818,131949516464240),(1823,864774697379110967),(1826,12618117932005862875158),(1834,126454441320478),(1835,136904768422068),(1846,96768432914478),(1852,1008905284121591904),(1854,963857191876902935),(1857,11585046203638290464813),(1859,1035926881885814886),(1860,132506721845393),(1861,1040432130646196270),(1865,11806208974138932191257),(1869,74961702814824861019668632),(1874,1121530462130839705),(1875,131954280759343),(1878,100616052662407),(1881,309512515282083774287235506190),(1882,1540350382927732823),(1889,87971601784979),(1897,79171347521552),(1898,1121530463808970936),(1908,1085491219751231641),(1910,126458870366255),(1911,100059182260251),(1918,27381252195),(1921,1121528813870317752),(1923,1414215499172503607),(1924,19647258443769187041280026),(1925,963870381855465495),(1926,1121528813870252205),(1931,9150296712869919252510),(1934,55009703753582342098509855),(1936,113643491624268673533354039),(1937,1121515068766724249),(1941,9187437916593795047574),(1942,8117526762517664309388),(1945,13651032017342168522807),(1946,13651612981694099316791),(1947,1855551774074306620),(1951,126456722620463),(1958,1080990364205138054),(1959,1080944184179867695),(1960,131956428505135),(1962,126454440779806),(1967,98967590600794),(1977,963853891463290969),(1978,37783396384898398025883670),(1980,58034379909235001332031552),(1994,93469629595694),(1995,8321753115),(1996,7084369463005371957271),(2003,15435513903),(2006,7932964726946336424000),(2010,1008911880251703329),(2011,8855446079355061403737),(2013,123155906273310),(2017,309514329630169990502728065046),(2023,111830250545357214578073655),(2024,1589803657770450986),(2026,1085458779393343534),(2027,12765556774406822780959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2360768 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26cc3d9891301cd 0x27e5ad870d0e22 0x27444088d311b2 0x7da046c08d06e2) (w 0x444d863303a2 0x21204ec08d0082 0x15ec25f40ad852a 0x3e9c1e28633118e)) (q (w 0x27405681a71876 0x41a48041011a 0x6ec7618832813b 0xd44bd40af83a2) (w 0x8bc5b087db0966 0x110c09d81630132 0x7441a48295015e 0x2744698633112a))) (q (q (w 0x440208001011a 0x75c0c283468023 0xf141ee870d0dfe 0xa54245889f11e6) (w 0x2360288a6a806b 0x235c056801f006a 0x227c1a480411116 0x364201ac0010022)) (q (w 0x260c465855100a2 0xf1446b83dd0e26 0x2b401a808d11e6 0x222c46b80410692) (w 0x18cc0008011113e 0x2052008c01111d6 0x200440787ff013e 0xd2400080151622)))) (q (q (q (w 0xe3c0b187b4806b 0x200472a881115fa 0x54008803503a2 0x5440786330002) (w 0x4ac41240358002 0x7a020c1bb058e 0x7b407b838f1f32 0x3e540308492811b)) (q (w 0x5140188033003e 0xadc02d8359030a 0xd2445f81ed156e 0x169a018c5d70156) (w 0x2ac0f680338dce 0x2ac019405b895e 0x16c0184061895e 0x2e5a04ec011006a))) (q (q (w 0x169c28d85750e12 0x276425781ed1292 0xdc41e28b5b0e1e 0x18cc443889b11da) (w 0x440008031013a 0xc4008409f806a 0x74403040ad806a 0x2e60008f3e80c3)) (q (w 0x18cc04e40bf813a 0x14c0ef87cc813b 0x27425780330136 0x74401a858f017e) (w 0xce00880ad013e 0x16c00840358bd2 0xcc00080151026 0xcc4758633006a))))) (q (q (q (q (w 0xbc317810e8023 0x15ec23d8f08805f 0xf143178359124e 0x13c4e680010dd2) (w 0x42b486e91bb2 0x18ec64b4033917e 0x15ec23d8b29006b 0x14e31788ed078a)) (q (w 0x42c37f8f0703ad 0xf1462d86f30e1a 0xdbc02887f080b7 0xd6402988f100b6) (w 0x22fc01985690dd2 0xba019c5d70002 0xb02017c0330002 0x7940dd87bf1342))) (q (q (w 0x4440887911fe 0xd2400c405383a2 0x66019802f0096 0x266c3178d0111d9) (w 0xc640dc86d1009e 0x107a017c359031e 0x373457b848309de 0x42c092800b003e)) (q (w 0x641a48dd9005e 0x2e45f804b0022 0x2e00580310031 0x1ffc0ec84bd0f7d) (w 0x1bac0ff402f83a2 0xc2019c1d10063 0x74400880190002 0x12e44a440318016)))) (q (q (q (w 0x2c0e8803105a6 0x1bb2005c0190022 0x660f689490b46 0xbe000802f10f1) (w 0x123a005c5d70015 0x109423640318c16 0x13e31188210097 0xcbc1e6808301f5)) (q (w 0x27647498bf312b6 0x6340c487150dae 0x166c4c887610eae 0x8a04ec1130af6) (w 0x8e22e80a3025e 0x1254259809d0f7d 0x443c8883103e 0x27e0b08fd4813b))) (q (q (w 0x27c03e820f0351 0x1a3c28a833b1c3a 0x2084080867509a6 0x19dc37782570116) (w 0xcf402787df013a 0x4440834909ae 0x13e43f87ff111a 0x129422b82010ca9)) (q (w 0x8c027409d8c4a 0x2741a48265044a 0x4400588870c66 0x10442298492809f) (w 0x6f4284856d00fe 0x1d5436b89c3132a 0xa5c3df409f8ec2 0xa420a81c10b3e)))))) (q (q (q (q (q (w 0x41c59f84531812 0x221c441881f067a 0x189c1674029892a 0xa433b839f0116) (w 0x6340c4859b092a 0x14745da809f18a2 0x15ec265851b142e 0x7c092887f044e)) (q (w 0x1ffc319809d009e 0xd244408887111a 0x267a014c0110016 0x10d2027c6230096) (w 0x3e5c3fa80ad86de 0x44508815009e 0x20947d68068809f 0x15ec386896e80d3))) (q (q (w 0x1fa42ef87e70dfe 0x1bfc74140bf92ea 0x1fc0b340d58e42 0x1d4c4178833078a) (w 0x188c0258069036a 0xd9c5e582588097 0x1b3c58e89d90eaa 0x15ec63d81130da2)) (q (w 0x225444983ed0fc2 0xc6405f8001112e 0x14dc23480d480d3 0x209c0388b2b0e1a) (w 0x1f541e2836f17ea 0x20044048d77100e 0x1374027804b00d2 0x413284d7067a)))) (q (q (q (w 0x27401483190c6e 0xd2401180110016 0x3e5c265819c809f 0xc6440a88ed119a) (w 0x22547e1889280d3 0x25044ce8d00817f 0x200409280be81c7 0x1a4433a8d5281cf)) (q (w 0x3a63f3850f0d1e 0x80a075c16b0455 0x1f9c074c50f01d2 0x25d4379836701c6) (w 0x10a207dc319024a 0x1bfc4c1870d0f4e 0x126406d41018e0e 0x1edc64b8b29093a))) (q (q (w 0x98c11682eb05aa 0x1cf206dc27f0c6e 0x7c28d850f0bde 0xcf426e80da821b) (w 0xedc0868c510d16 0x20247dd88070202 0x39c1e280eb01f6 0x274027801f00d2)) (q (w 0x4400583490002 0x226a027c0290632 0x13c034c633041a 0x89a014c0010052) (w 0x7c3ef8a170232 0x144027c8810692 0xdbc08c883881b7 0x37606e87f50e86))))) (q (q (q (q (w 0x228446c810d80a2 0x1cf2087c3190002 0x1443f08f990a4e 0x16c0288ccc8227) (w 0x323c19e411b912a 0x69413284d7055e 0x43e087888c8253 0x38fa06dc12901b5)) (q (w 0x16c1b3836f01d2 0x6040eb40e99126 0x27d41db818504fe 0x15ec0898101078a) (w 0x46c18c80ab0692 0x7c08780db01d2 0xa5404e80eb0252 0x4400583490002))) (q (q (w 0x19bc12d40298052 0x264c4d48b2908d2 0xedc15a8281192e 0xc641e2857b0202) (w 0x226c46988ed118e 0x40148633110e 0xa6008800b0c6e 0x7444a5807b0d35)) (q (w 0x36e0b1815e80f7 0x4037407b80f6 0x1d8c01f8d7c80df 0x215449581311d0e) (w 0x385404d889b0e52 0xaec31981530966 0x1ec03782ef03a2 0x41a4800b0022)))) (q (q (q (w 0x1ec7768029000e 0x41a4800b0052 0x224c09281f48053 0x31440a5403f9002) (w 0x12bc04e806f8972 0x1ee008800b0052 0x1a600080691f4d 0x1c088407b80f6)) (q (w 0x6403d410183a2 0x4400580290202 0xdbc08c86f28017 0xa652f83dc8023) (w 0x21e203dc10b0391 0xa92088c001026a 0x46e40988090a4a 0x6d2094c2a51011))) (q (q (w 0x2ac0d28289027e 0x108c28d828f0252 0x39465f4129930a 0x14455087e11f32) (w 0x225444985250d46 0x2ac1a48823113e 0x2a8402d810e81cb 0x7c08d80e500a2)) (q (w 0x2c01581110b86 0xd2409480010692 0x396000800b0056 0x10613c81e70081) (w 0x44607282e30015 0x20540d58a3516b5 0x204c1a4801f100e 0x2c01587ff1002))))))) (q (q (q (q (q (q (w 0x7f2088c1110002 0xabc173815b0c32 0x37d4722411b8122 0x46e12e811a8253) (w 0x394005811103da 0xe601c881281cb 0x4461a488130bfa 0xf1425f878d0175)) (q (w 0x201c40988150356 0xd2440985fd034e 0x2c01587ff1002 0x8ea05dc0e50002) (w 0x1ac097819904ee 0x2c08d80ba80d7 0x205205dc0e503a2 0x204c2fe8267173a))) (q (q (w 0xac40087ff0692 0x2002072c0010016 0x11ac06a41118222 0x290438684e50a76) (w 0x2d6c1e28b9d117a 0xe3c3ea881514b2 0x35618c88130c6e 0x1ed4260829f1d35)) (q (w 0x46e1c7800703a2 0x1ffc400811101aa 0xac1a488130bfa 0x35605d80010016) (w 0x79c51b81bb1341 0x4c62bd887e8223 0x4464408111069e 0x44400f81310bb1)))) (q (q (q (w 0xd24591888b1102 0x222c44686690002 0x17642bd88928223 0xa4c450801f0cd2) (w 0x10455041358692 0x225444f8349026a 0x10606a80010016 0xa24211828f0819)) (q (w 0x43209ac37100b6 0xdc418c8525173a 0x4fe1ab8b9c821b 0x7c08688d916b6) (w 0xdc418c8349026a 0x10406a81110016 0x4d602d88f2821b 0x6ec2ae86e10ecd))) (q (q (w 0x4d453581e704f2 0x3540888041021a 0x43601b88948083 0x4ec11782150fb5) (w 0x214057869b02c6 0x1040e8825d021a 0x35405d800b0002 0x19a46f2887e8083)) (q (w 0x3dc44687df003e 0x2ec1a481ed071e 0x216445804101aa 0x22843f08f751125) (w 0x236550889f011a 0x71446681190251 0x1bcc0c2807a815f 0x1ee0f680af07ae))))) (q (q (q (q (w 0x1ec47980110fe5 0x3dc550801f011a 0x2141a481ed071e 0x10406a80bb0002) (w 0x2ec06a804100c2 0x102030c54f0083 0x2a8a03dc0011d4e 0x167451284950142)) (q (w 0x99c4c284231306 0x416f83e10e26 0x345c02688d50162 0xdc4000800b0056) (w 0x136020807b0c62 0x3cd479082391539 0x1ecc48989510a06 0x1c3438889b31386))) (q (q (w 0x86415c84b6810b 0xf841e08ca30e2e 0x170c2658085109e 0x23c2042c3710632) (w 0x18c402682a3173a 0x1ec030804106e2 0x22aa026c0411236 0xb8c00f88f1027e)) (q (w 0x1041a483710c62 0x18418c80010016 0x10448d807b009a 0x23601b8f50809b) (w 0x1bec35a82b307b5 0x232205dc3c50e2a 0x38d405d87910cc6 0x18418c863111e2)))) (q (q (q (w 0x1340d3804106e2 0x136020891b00f6 0x1d5437d87b30195 0x15441e383c90ec2) (w 0x2284449866917da 0xc6444b88230b86 0x21e4020889504ce 0x186000800b113e)) (q (w 0x19a44498de50875 0xb8c00f807b9142 0x2c1a4889f00c2 0x1ac2030c04d0002) (w 0x2d444686690262 0x44458b231102 0xac0728808816b 0x2c6a065c0010016))) (q (q (w 0x1ecc3c08665081a 0x29bc13e870d092a 0x1f4c259897a81ab 0x2e7446c844b01aa) (w 0x108c07c851b0b5a 0xdc418c8349130a 0x42404288cc81ab 0x7c46c884311ca)) (q (w 0x1e4453140858692 0x2e7437980bb0a02 0xdc406a801f010a 0x32c18c800b0692) (w 0xad47e840858082 0x146c4658c710aa2 0x4a065c3c5130a 0x47c3c886ff00ae)))))) (q (q (q (q (q (w 0x316c37980bb0e1a 0x2ca2009c3c50632 0x128c3558ca30c42 0x15e3b4876b0e2e) (w 0x317406ac2d70b35 0x1ecc38a89830f4e 0x86404987910f1e 0x4c1b6836900ae)) (q (w 0x2104351851d0a46 0x23cc065801f1196 0x21441f88e111ae 0x170c1a480b50632) (w 0x104030804d0016 0x18942688ee880af 0x19a41e989110fbe 0x7c43f84cb111a))) (q (q (w 0xd243ff82e3095e 0x15c000800b0056 0x2160308371009a 0x2902049c371015d) (w 0x19a41e281ad0aea 0xb8c257801f0126 0x2c1a48371010a 0x21602b8061009a)) (q (w 0x23cc008838f0fe5 0x21444582e3003e 0x2c1a4806100ae 0xdc4404057809a) (w 0xd52030c0010086 0x2002042c127047e 0x3f3c4604093821a 0xdc46c80bb0f22)))) (q (q (q (w 0x24c0d383710072 0xac02b804100c2 0x235a01cc0010016 0xac01c8813006e) (w 0xae02b80010016 0x19a4342873f0f2d 0x21fc446851b0aea 0x2c8c25789730b4e)) (q (w 0x74400083491116 0x1340158057034e 0xdc405781a68073 0x1e8451e868480c3) (w 0xdc403086690176 0x1860e881a700f6 0x1c341c78aa107b5 0xb5428d85750e7e))) (q (q (w 0x2bf44b985a71196 0x18444f88f3095e 0x7440d3802b0072 0x41a4804d00ae) (w 0x3541ef402b8082 0xe638687550f4e 0xedc1dc82810059 0x1064d986ff010a)) (q (w 0x1360bd8eb5074d 0xac005854d1309 0x225412080ad0fd2 0x15e44083190002) (w 0x443c8f351125 0x1ee2fc83fc80c3 0xf7a042c091055d 0x125c3218557107a))))) (q (q (q (q (w 0x1a8c2cd85230a3a 0x10a049c57b01a2 0x1c543aa8093006e 0x132c2b6874f132a) (w 0x2204446887f0af6 0x207c44188791112 0x2b600585c30002 0x2332057c0e71141)) (q (w 0x5f205ac81504aa 0x199406f84cd08f6 0x1d0c3b0879104da 0xa4134836906da) (w 0x230c403882d1e16 0xc641a4801f1192 0x11ec4db40bb878a 0x38c2bd8f351022))) (q (q (w 0xd2400f85c30176 0x32e1e285ad0632 0x32c40480e31181 0xd2400f80af016a) (w 0x124a065c5ad0632 0x1ccc284807f0822 0x1d843aa86d71386 0x63439584970b36)) (q (w 0x10a068c125176a 0x1ec347404380a6 0x134045839f0d22 0x132c10b87df0a1e) (w 0x220443f8989003e 0x136005802b0692 0xa3c06b85db0c35 0x14e09781eb08ba)))) (q (q (q (w 0x1c543aa80430125 0x21fc02687431386 0x21e44448881111a 0x170c000881f1106) (w 0x2c0158989003e 0x132c02e404d8692 0x17640a88cd024a 0x3d7c03dc50f1e45)) (q (w 0x11ec01a40938fce 0x20244088fbb0d6e 0x4404984cb01c6 0x4057805d078a) (w 0xc4a01ac3190056 0xabc2d7809103d2 0x3ed403d800c81ab 0xcf406a80350466))) (q (q (w 0x1864109828b1736 0x262400f84530c26 0x18b402983490056 0xd602680010016) (w 0x24e46680110125 0x236206ac50f1d49 0x38c3ea40d781ba 0x24c06a80d70022)) (q (w 0x186c19e87ed0cea 0x32c05782131736 0xd244c4801f0c5a 0x7a404840938632) (w 0x364157841b0986 0x14c0158093030e 0xb9c02680010c5a 0x8c2026c00b006a)))))))) (q (q (q (q (q (q (q (w 0x1dc28783a700f6 0x2144a58fb502c2 0xd4173804d03a2 0xac005800100a6) (w 0x20c34f40358c5a 0x1ffc1308991037a 0xf7c1e680510446 0xdb438a86d70fbe)) (q (w 0xba43b0836906de 0x15ec02a849f05fe 0x2204446887f0f7e 0x207c44188791112) (w 0xac00583490002 0x443d8808809b 0x1fc24a80ce80ab 0x269402b851b0a9a))) (q (q (w 0x2c1a489850182 0x9b477e40578056 0x2334460882d0176 0xd2400f88c91186) (w 0x23c404387d280ef 0x1dc071884311ca 0x84c18981cb064e 0x15c00f80cb015e)) (q (w 0x170c1a4800100aa 0x115c015867d0016 0xd40cd804d0632 0x3c24095806c80f7) (w 0x16c1e282e91c7e 0x44a036c8930f8e 0x388a041c8951ef2 0x356c3838ad70e82)))) (q (q (q (w 0xc4c13f8b61076e 0x21620882130c36 0x21430a85db1f29 0x2c40368083078a) (w 0x14c08782af0122 0x61c0608477003e 0x13418c807b0156 0x102401583490002)) (q (w 0xd422b82e70336 0x14434d40538016 0x66c029806d9296 0x204201ac0350002) (w 0x227447888c9194a 0x42a780538c62 0xdb4020803880f7 0x1474009852306d2))) (q (q (w 0x15ec1e283190d46 0x3040538b5e8027 0x23c44648013003e 0x20ec46e889d0162) (w 0x3d4403d854f0c62 0x2c2e183490002 0x18c403a40398056 0x401c808d0002)) (q (w 0xd601a80398016 0x143c78183a70951 0xd43cd891d009e 0x2e3a020c00b0056) (w 0x3ec40480759f76 0x1c6c3928219016a 0x18dc2e18001015e 0xac3cd801f123a))))) (q (q (q (q (w 0xc641a4800b006a 0x20c0fb40858082 0x317404a825e8107 0x1e9c041805b078a) (w 0x1e443d987150d6a 0x1c6c39282191e66 0x104042810f01d2 0x247431b85c30002)) (q (w 0xd4015879b003e 0x9d403683490016 0xac01a800b0002 0x1b62bd8b8e80b7) (w 0x3c0c1d3839f1245 0x35c45040838a1e 0x1f847cc8d1a810b 0x4a046c8951126))) (q (q (w 0x1f9c3f487eb0fae 0x20c042808d0022 0x2474020801f0632 0x170c1a480010f36) (w 0x16c005802b006a 0x9ac0188b868027 0x1a6c74484b30136 0x17cc48e80831f6a)) (q (w 0xd402d8013000e 0xac00583490002 0xc602b80548027 0x2624149819b08ae) (w 0x443c802b0016 0x7c08980ae806b 0x2284449857b006a 0xd240008879112a)))) (q (q (q (w 0x147422980d0806b 0x132c35180ad0a46 0x16bc4c487ff003e 0x1342bd816d0336) (w 0x2224440888d10fe 0x170c1a4881f1106 0x4c09c802b0016 0x58424280308083)) (q (w 0x3044c488170156 0x104015800b0846 0x2ed4291884a8063 0x63c15681250e2e) (w 0x2d440a84cb0432 0x13618c88e5119a 0x38c014836900ed 0xf141a4801f0632))) (q (q (w 0xa4052887a8053 0x7c00985c3009a 0xc402080350692 0x2022026c0010016) (w 0x170c02688d90052 0xc402080350016 0x26cc1d681d68053 0x3174784870d030a)) (q (w 0x3e541e282d50472 0xa4055810f0b5e 0x10418c8031003e 0x4c1a48139006a) (w 0x1c5419b40298072 0x166c781876106ce 0x21fc027857b0a1e 0x443c8881111a)))))) (q (q (q (q (q (w 0x12543cd891d0c4e 0x139c14e82a71e1a 0x4c005802b0052 0x1842bd85948063) (w 0x444a88a11126 0x1e446198f02806b 0x233406b8f350a1e 0x9c43f340418632)) (q (w 0x3ccc460404d80da 0x1c340c287b3009a 0xf140088c5d1e12 0x16b401880350082) (w 0xb54153801f125a 0x125462f873901a6 0x139c629879b123a 0xd240148f0d0c4e))) (q (q (w 0xa6009800b0056 0x3343a782390151 0xb4440081610a2e 0x7dc2bd84cb1296) (w 0x21e444a88a11126 0xa40d381d10002 0x10a018c0130272 0x58473640358002)) (q (w 0xdc09c894b05a2 0x90403180cc806f 0xb444048161024a 0x4e40d380011296) (w 0x9740da4041806a 0x1044d782990122 0xc6401b88d9078a 0x409c8031006a)))) (q (q (q (w 0xa40e880130016 0x24b4796869a8063 0x317c39c84b3054e 0xe478684e718a6) (w 0x2c01580010062 0x4e01481d10026 0x443c836f0315 0x14240c482ca8053)) (q (w 0x1c3436789c30372 0xe0c1f0801b0102 0xba405b89bb0a56 0x238c20987bf0fbe) (w 0x942e181250052 0x443c8883103e 0x27ec00f887f0996 0xd24005802b0026))) (q (q (w 0x6c00c87fe8037 0x6e01580131112 0x15f42bf815112cd 0x132c15683ed08aa) (w 0x22844498801007e 0x7c2e18001112e 0x2c015801313f6 0x1f4a014c3190692)) (q (w 0x174043845303a6 0x239447888cd102a 0x27ec00f867d1086 0xd24005802b0026) (w 0x1f9a018c01b0052 0x1f5201bc0e30826 0xc400880370826 0x4c4fd801f0052))))) (q (q (q (q (w 0xc641a4800b0056 0xac00980190036 0x4400080528023 0xac00980190036) (w 0x6e00080328023 0xac00980110032 0x4c015800b108e 0x400a8a588017)) (q (w 0x20541e289628023 0xaf4761869a8027 0x52014c09903a2 0x401a87ff005e) (w 0xbe05580c08057 0xc626081630ce5 0xb3201ac00b1a0d 0x53c2cb81bf048e))) (q (q (w 0x40f48195055e 0x60c0eb80ab039a 0x376401bc207006a 0x7f201cc001002a) (w 0x140a7859704a6 0x4dc126403f8006 0x1061b38da90802 0x204c400880904de)) (q (w 0x5400587fd1022 0x21a2021c0390002 0x261400f88770506 0x218443588750076) (w 0xb62026c00b0002 0x2ac026804f8306 0x1fb201cc0390086 0x39b41b08139063e)))) (q (q (q (w 0x56416a83670216 0x53403f8c5d18b6 0x3d341e2857b02ce 0x22fc37489dd06b2) (w 0xac406380011bb2 0x15a401a8039040e 0x19140074043806e 0x17c417899f1066)) (q (w 0x3e051816100fe 0x15ec23d814d18b9 0x1ff44348877078a 0x218c430887310d6) (w 0x55a029c00b0002 0x2d8409788db071a 0x15e0b482b11d16 0x285408580f51cf9))) (q (q (w 0x22243ff87bf05d2 0xd8c0a08c6e80b7 0x31c3368ceb0442 0x164372405d82d2) (w 0x4e45c082d5142a 0x23c0b4800f001a 0x174070805500fe 0xd9c1cc838d00b6)) (q (w 0x1fc0b080a302ae 0xac404780c700ae 0xe4021805302d2 0x5c02887dc801b) (w 0x21a443b857b0d46 0x2c435881b0b86 0xe4006802f01c2 0x31c02b400f8086))))))) (q (q (q (q (q (q (w 0x10c00680ab001e 0xcd40ee400d8072 0x252c7da823302c2 0x60c0e6400f812e) (w 0x3c014c029002f 0x744000800f8422 0x2c0068045000e 0x252c0778fb4805f)) (q (w 0xa60e88029012e 0x40068045005e 0x286420f400d8016 0x3f5a017c5451b9a) (w 0x37641ac870d132a 0x1a441b386e907c2 0x186425c82d503c2 0x1a8422984570416))) (q (q (w 0x6d445f802f01c2 0x3410381490002 0x412013c035004e 0xd644ee8dad09f6) (w 0x5cc0b080010dd2 0x9c03f88bf1e9a 0x3401a8149040e 0x22013c0371bb2)) (q (w 0x3401380010066 0x5e05580168013 0x9c0e880450012 0x59475940098016) (w 0x2c032800c804f 0x4c265890e805f 0x1ffc0bc85ad100e 0x400a80c50022)))) (q (q (q (w 0x3417180e1011e 0x1b92009c009005e 0xaaa01ac1bd128e 0x316c1f087d305d2) (w 0x70c12740378002 0x121c08185e50362 0x7540b4814b126e 0x12e42d184808073)) (q (w 0xc2415382a90072 0x34c426581391702 0x1ecc01a8e1b100e 0x16c01b870d0d9e) (w 0x55c1b38399071a 0xac403f81610146 0x4009802500ae 0x3840a4808f0b1e))) (q (q (w 0xbc0b4800d05c6 0x2ac02740138012 0xbc0048013004b 0xd9c49887908027) (w 0x2d742d6824d0cbe 0x31400884cb0f6a 0x54403881502f2 0x52400b802b0066)) (q (w 0x69c0e8800d0002 0x2c0098045011e 0x55462d40098012 0x12c0a682870fba) (w 0x3bbc19e81590af6 0x21dc1e2826510d2 0x218400487fd002a 0x2c435800110c6))))) (q (q (q (q (w 0x26543d38d88801b 0x20428b814d0b3e 0x132c2bd811d0246 0x384434806702ce) (w 0x1ef4436881b001a 0x27443b83c501b6 0x218c43080090ffa 0x8c005886b0002)) (q (w 0x1fc0b38868801b 0x1ff443b83c5001a 0x21ac000886310c2 0x3600580650016) (w 0x324c4ca804903ad 0x28ec3d4801f0f4e 0xf1401d88750506 0x2c000886310c2))) (q (q (w 0x8d414240138af6 0x242bd80130d16 0x21841e2803b0156 0x4e005800110c6) (w 0x3ac009806510d5 0x2c006887710d2 0x5c4004400d8012 0x2c430800110c6)) (q (w 0x360c2244013801a 0x1344c284af1dd2 0x21d43fe88770076 0x240068013002a) (w 0x2c430800110c6 0x20540d78806801b 0x3413980e10a4a 0x400a87f71026)))) (q (q (q (w 0x29041c78da88027 0x441e281ad0aea 0x4c40484af102a 0x5440988010ffe) (w 0xcf2009c0090002 0x7e13284d71742 0x114c19a8a1717c9 0x84435084cb1042)) (q (w 0x8a41c6801f01c2 0x15ec158809d018e 0x34446800910fe 0x135c50c833c8047) (w 0x143c0bf402b84ca 0x27c0858e7d0732 0x1ce4684859b0206 0xbe07087ff092a))) (q (q (w 0xb3c50b83350115 0x15ec229860d17ca 0x2cfa019c88d10fe 0xbc01986f118a2) (w 0x208401580e10996 0x22342bd80230146 0x274063888110fe 0x3400480130562)) (q (w 0x1a4427a833c8047 0x18340f084ab0d1a 0xe3400f86a10c32 0x7e04e80c70452) (w 0x86c4cf8027105d 0xac0ea8825043e 0x4051807f018e 0x5fa013c00d0012)))))) (q (q (q (q (q (w 0x395c33d827b01fe 0x143c6408335025a 0xb84090402f8732 0x25ac655859905ca) (w 0x149c4df870d0eaa 0x1f9c36986cf022a 0x23341e2802f006a 0x230c449882f0f8e)) (q (w 0xbc3fa4033905a 0x1fe4293857b133e 0xcc0c784cb02ba 0xde40164033818e) (w 0x2c5417282e1022e 0x149c638873d00e2 0x754265802f0faa 0x20544038fbb0f6e))) (q (q (w 0xcc40087f71016 0x31c000802701c2 0x28c0b0807f013a 0x3400982b1003e) (w 0x5ba016c0230012 0x132c5fc852b0a42 0x9c01780e10fd2 0xb440488331182)) (q (w 0x27406380010046 0x7c051816100fe 0x2400680130562 0x7c257806e803f) (w 0x4e0048013013a 0x21fa00fc195055d 0x764458881003a 0x60c0eb806b003d)))) (q (q (q (w 0x60c01f800d0026 0x3eea009c00d0026 0x290428d85751532 0x10440a83c5173a) (w 0x23c40987ff0022 0x4c0048001002a 0x4c0068025001a 0x248c0b584e6803f)) (q (w 0x7c16282b10047 0x3600680130012 0x4e04b803d1011 0x25cc42a84d10f69) (w 0x200400984af0062 0x1c0e880171026 0x2c00680450012 0x46a009c001002a))) (q (q (w 0x23c0e88029002e 0x11400480010026 0x3a009c00b001a 0x400381d10202) (w 0x3402280130012 0xb14011400f8016 0x2400982b1001e 0x26005800d008a)) (q (w 0x3c40cf400d8bae 0x3e0a3894f040a 0x400a8f550011 0x2400589d08027) (w 0x7e05c8008802f 0x3ba452083810fdd 0x11240d6851b0aea 0x12bc47683c50cd2))))) (q (q (q (q (w 0x221c475803d11a6 0x5c00680090c66 0x17ea00fc01f0026 0x3e9c00440238286) (w 0x2a44257893a804b 0x33d439a8c70804f 0x234c29288c711da 0x24012863311d6)) (q (w 0xc01180bd01c2 0x7c00b8027000a 0x1d9a001c00d0026 0x163c01e80c30686) (w 0x20cc09e8d3a800b 0x1de200bc1d11d5a 0x12bc4b986f11bc6 0xbbc7568005002e))) (q (q (w 0x3400480010026 0xc022800703a2 0x35dc30f40038016 0x20044048267102a) (w 0x5400188130ffe 0x20a478b40058002 0xfd407088150892 0x20043188811095e)) (q (w 0x2400188130ffe 0x160028001002a 0x3742009c6310011 0x35dc00883c50e7e) (w 0x12cc1338807102a 0x1ffc409894b1012 0xc00281a71002 0x400a80131022)))) (q (q (q (w 0xf1439f8f368023 0x205428d88070aea 0x4425789730b4e 0x1ffc40980131022) (w 0x74400080151002 0x21ca002c005034e 0x22008c00b0026 0x44b240158a9e)) (q (w 0x10445438a94803f 0x124c24a88c901c2 0x11743c080a11552 0x99c31880b10eca) (w 0x3d4400280030012 0x140018009185e 0x8e004891b0022 0xec4c2829101c1))) (q (q (w 0x21d400182671036 0x96005886b0016 0x2c341b3865909f1 0x15ec07086b1028e) (w 0x22843348893035e 0x99c00280011046 0x37746c740278006 0x13b455e83af00fa)) (q (w 0x9240e4881702ea 0x321432c80f30e72 0x13ac3fd84f309f2 0x108c4c28147161a) (w 0xa600280030002 0x79c08384bb14b9 0xf843fa83670266 0x1d8416d827d0e2a))))))))) (q (q (q (q (q (q (w 0x12cc39c8a951da6 0xc6178009092a 0x270c010402d800a 0x127414b870d0e3e) (w 0xb6c1c0827d07c2 0xd0c3548ed30fea 0xb43c08785032a 0x233435184cb0aee)) (q (w 0x170c004884311ca 0xa40708005185e 0x94013800304ce 0x24d437e40218046) (w 0xa0c1e8836703ce 0x401083c5173a 0x14014801d01c2 0x94013800304ce))) (q (q (w 0x378c4d640218046 0x1fa2013c1e71896 0xf14334802701da 0x4010889511b2) (w 0x14014801d185e 0x7601280230006 0x1a8c059855d0d51 0x232c41f88d714d2)) (q (w 0x30bc01480e1003a 0x9401180050b86 0x360c5ce401d8006 0x25cc77481f310ee) (w 0x2401d863110e6 0x21840008863000a 0x2c001801d05c6 0x1fc405082088043)))) (q (q (q (w 0x2f6a011c1730eca 0x23c471a8023078a 0x3842a7801f0c62 0x30bc00e800905c6) (w 0x8e01080050006 0x12bc3c08a610f09 0x740028c2f0046 0x1d9a010c0030042)) (q (w 0x12bc617878114c2 0x74004863111de 0x2c01088750006 0xfe40394003800a) (w 0x378c49a8784803b 0x11400281d11d5a 0x22001c00b0006 0x218400088631e3a))) (q (q (w 0x32443540058016 0x1ff4008800b000a 0x8600f80058016 0x2354478841d1191) (w 0x5401080090026 0x22009c0091a2e 0x205c19e402180f6 0x3cac023824311be)) (q (w 0x8cc0968d3501fa 0x1c0e880c71802 0x1e7da83991296 0xc010801b0025) (w 0x8603480088027 0x220473e8a1703e1 0xa6c05f402381c2 0x111c2c440259142))))) (q (q (q (q (w 0x2446c8f971ee6 0xc3cd80e10c6e 0x1fc20d8490804f 0x33741cb896b03f6) (w 0x12cc7448f0d05aa 0x1f9c08a8c4d0f8e 0x940138421078a 0x17cc2a9891d0046)) (q (w 0x24010879b01c2 0x400180050026 0x960048f550047 0x202440080751029) (w 0x401187ff004a 0x82011c0130006 0x4c0118003108e 0x1e442b81b28043))) (q (q (w 0x23e40418923068a 0x3c342ad8f031daa 0x12cc70a80070be6 0x47da894b0732) (w 0x7440018013000a 0xc010801b0042 0x3edc0f78c4a800b 0x15ec64b86a305ba)) (q (w 0x18c441d88c911e2 0x284554849501c2 0x547a7845d0f02 0x3d4406385c3003e) (w 0xc00280110012 0x18c40584007801a 0x1e0028009000e 0x274443b806d10d1)))) (q (q (q (w 0x443180030012 0x2c435800b10c2 0x1e6c79f400d800e 0xc00380090002) (w 0x1a8c2a98d608023 0x4407086331136 0x208c45088930af6 0x1c00680090002)) (q (w 0x87467b40118006 0x18942528d810caa 0x67c04d802b08ae 0x43cd8147001e) (w 0xc00280c70012 0x3c40e3802e801f 0x15ec35182051172 0x1d8c463891d027a))) (q (q (w 0xbbc61d8633106e 0x3c07080c70012 0xc003800d000a 0x21fc50b84188027) (w 0x56070881f111a 0x37f41f083671cad 0x1d8408582db0e2a 0x12cc2ce8cbf0fa6)) (q (w 0x1fd47b98589092a 0x6e2f98637119a 0x12540e784110111 0x11743c081970926) (w 0x3c3200fc9ab105e 0xfec7af8d05036e 0x4f41a18dfd0f8e 0x1b43f38527003e)))))) (q (q (q (w 0x154c48e80150036 0x4400985c30be6 0x3c07080c70012 0xc003800d000a) (w 0x142408589088023 0x1044682870d1386 0x117435c84930f92 0x4e26589ad1066)) (q (w 0xa9c49681951711 0x3c342738c5f0e72 0x37f412883fb1cf2 0x3bb42f98013027a) (w 0x220444a88d91182 0x400780e10022 0x31c00280070012 0xc00c8003001a))) (q (w 0x5dc6444007800a 0x24d42b2801718aa 0x744756801d1bc6 0x1c00580450032) (w 0x8003000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h95 h97 h103 h117 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2360768 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3966,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u78 Z817 78),(R u34 (R Z1729 u2 2) 34),Z2695⟩,⟨⟨Z302,(R Z4056 u93 93),Z302,Z302⟩,Z1025,Z1955,(R (R Z3092 u59 59) u64 64)⟩,⟨(R u78 Z491 78),Z1223,Z2174,Z3591⟩,⟨Z616,Z1413,Z2341,Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3986 u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z866 65) 82),Z1781,Z2773⟩,⟨⟨(R u103 Z341 103),(R Z4078 u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u82 Z1108 82),(R Z2034 u39 39),Z3318⟩,⟨Z529,(R Z1282 u93 93),Z2227,Z3639⟩,⟨(R u78 Z705 78),Z1437,Z2479,Z3864⟩⟩,⟨⟨⟨Z175,Z4014,Z175,Z175⟩,Z940,(R u98 Z1828 98),(R u55 Z2866 55)⟩,⟨⟨Z391,(R Z4124 u109 109),Z391,Z391⟩,(R u55 Z1148 55),Z2057,Z3415⟩,⟨Z554,(R u82 Z1331 82),Z2253,Z3722⟩,⟨Z755,Z1501,(R u98 (R u82 Z2587 82) 98),Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4034 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z982 18),(R u34 Z1906 34),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4149,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1196,(R u34 Z2122 34),Z3496⟩,⟨Z594,(R (R Z1390 u95 95) u123 123),Z2272,Z3764⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),(R Z2643 u119 119),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3972,(R u65 Z28 65),(R u65 Z28 65)⟩,Z821,(R u98 Z1739 98),(R u125 (R u117 Z2731 117) 125)⟩,⟨⟨Z317,(R Z4061 u93 93),Z317,Z317⟩,(R u117 Z1059 117),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3117⟩,⟨(R Z509 u66 66),Z1227,(R (R Z2196 u47 47) u59 59),Z3596⟩,⟨Z631,Z1421,(R u78 Z2368 78),Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z903 82),Z1792,(R u117 Z2789 117)⟩,⟨⟨(R u103 Z345 103),Z4091,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u82 Z1115 82),(R u103 Z2042 103),Z3327⟩,⟨Z536,(R u18 Z1293 18),Z2231,Z3651⟩,⟨(R u78 Z718 78),Z1441,(R (R Z2486 u111 111) u128 128),Z3874⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4018 u93 93),(R Z188 u66 66),(R Z188 u66 66)⟩,Z952,(R u98 Z1838 98),Z2898⟩,⟨⟨Z399,(R Z4129 u109 109),Z399,Z399⟩,Z1161,(R u57 Z2070 57),Z3434⟩,⟨Z558,Z1341,Z2257,Z3737⟩,⟨(R (R Z773 u95 95) u111 111),Z1509,(R u55 Z2600 55),Z3909⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4040 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z997 82),(R u34 Z1917 34),(R u57 Z2966 57)⟩,⟨⟨(R u65 Z441 65),Z4154,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1202,(R u34 Z2137 34),Z3539⟩,⟨Z599,Z1395,Z2283,Z3773⟩,⟨(R u78 Z805 78),Z1649,Z2652,Z3931⟩⟩⟩,⟨⟨⟨⟨Z88,Z3977,Z88,Z88⟩,Z830,Z1746,(R u117 Z2736 117)⟩,⟨⟨(R u103 Z330 103),Z4068,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u18 Z1077 18),(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨Z517,Z1231,(R (R Z2217 u111 111) u123 123),Z3616⟩,⟨Z637,Z1426,Z2446,Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3999,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z910 82),(R u34 Z1801 34),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z372,(R Z4114 u109 109),Z372,Z372⟩,Z1129,(R u103 Z2046 103),Z3335⟩,⟨Z543,(R u18 Z1305 18),Z2236,Z3670⟩,⟨(R u78 Z722 78),Z1452,(R (R Z2538 u97 97) u121 121),Z3879⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4024 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,Z963,Z1850,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,(R (R Z1180 u95 95) u119 119),Z2086,Z3462⟩,⟨Z564,(R (R Z1364 u31 31) u59 59),Z2262,Z3745⟩,⟨Z777,(R u78 Z1540 78),(R u55 Z2613 55),Z3916⟩⟩,⟨⟨⟨Z276,Z4044,Z276,Z276⟩,(R u82 Z1007 82),(R u98 Z1937 98),(R u57 Z2972 57)⟩,⟨⟨(R u65 Z449 65),(R Z4164 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1212,(R u98 Z2152 98),Z3560⟩,⟨Z607,Z1401,(R (R Z2300 u47 47) u61 61),Z3794⟩,⟨Z809,(R (R Z1656 u95 95) u128 128),Z2670,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3982,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z840 1) 18),(R u103 Z1777 103),(R u125 (R u117 Z2746 117) 125)⟩,⟨⟨Z334,Z4072,Z334,Z334⟩,(R u18 Z1089 18),Z2026,(R (R Z3199 u61 61) u64 64)⟩,⟨Z522,(R u57 Z1248 57),(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨(R (R Z670 u93 93) u109 109),Z1430,(R (R Z2458 u47 47) u64 64),Z3859⟩⟩,⟨⟨⟨Z158,Z4006,Z158,Z158⟩,Z917,(R u34 Z1813 34),(R u55 Z2860 55)⟩,⟨⟨Z385,Z4118,Z385,Z385⟩,(R u55 Z1136 55),Z2053,Z3352⟩,⟨Z547,(R u82 Z1323 82),Z2242,Z3716⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4028,(R u1 Z212 1),(R u1 Z212 1)⟩,Z970,(R u103 Z1882 103),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z414 1),(R Z4140 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1187,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3488⟩,⟨Z589,Z1375,Z2268,Z3760⟩,⟨Z785,Z1620,Z2630,Z3921⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4050 u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,(R u82 Z1011 82),(R u98 Z1944 98),(R (R Z3013 u121 121) u126 126)⟩,⟨Z459,Z1216,(R u98 Z2160 98),Z3578⟩,⟨Z612,Z1406,Z2331,Z3813⟩,⟨Z813,(R u34 (R u1 Z1666 1) 34),Z2681,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3967,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u78 Z818 78),(R u98 Z1735 98),Z2696⟩,⟨⟨Z305,(R Z4057 u93 93),Z305,Z305⟩,Z1037,(R u103 Z1985 103),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u78 Z492 78),Z1224,(R (R Z2191 u47 47) u59 59),Z3593⟩,⟨Z617,Z1414,Z2343,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3987,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 (R Z900 u2 2) 18),(R u103 Z1789 103),(R Z2776 u53 53)⟩,⟨⟨(R u103 Z342 103),Z4081,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u82 Z1109 82),(R u103 Z2039 103),Z3319⟩,⟨Z530,(R (R Z1286 u93 93) u121 121),Z2228,Z3641⟩,⟨(R u78 Z714 78),Z1438,(R (R Z2482 u111 111) u128 128),Z3866⟩⟩,⟨⟨⟨Z176,(R Z4015 u126 126),Z176,Z176⟩,Z948,(R u98 Z1829 98),(R u55 Z2869 55)⟩,⟨⟨Z395,(R Z4125 u109 109),Z395,Z395⟩,(R Z1150 u31 31),Z2063,Z3417⟩,⟨Z555,(R u82 Z1332 82),Z2254,Z3724⟩,⟨Z761,Z1502,Z2594,Z3904⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4035,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z983 18),(R u34 Z1910 34),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1197,(R u34 Z2125 34),Z3505⟩,⟨Z595,(R (R Z1392 u95 95) u123 123),Z2273,Z3765⟩,⟨Z796,Z1643,(R (R Z2645 u119 119) u123 123),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3973,(R u65 Z29 65),(R u65 Z29 65)⟩,Z822,(R u98 Z1740 98),(R u117 Z2732 117)⟩,⟨⟨(R Z323 u39 39),(R Z4063 u93 93),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u117 Z1065 117),(R (R u103 Z2006 103) u111 111),(R (R Z3118 u123 123) u128 128)⟩,⟨Z512,Z1228,Z2200,Z3613⟩,⟨Z632,Z1423,(R u78 Z2370 78),Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3996,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z906 82),(R Z1796 u97 97),Z2795⟩,⟨⟨(R u103 Z346 103),Z4095,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u82 Z1119 82),(R u103 Z2043 103),Z3328⟩,⟨Z539,(R u18 Z1297 18),Z2232,Z3661⟩,⟨(R u78 Z719 78),Z1442,(R Z2487 u128 128),Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4019,(R Z190 u66 66),(R Z190 u66 66)⟩,Z960,(R u98 Z1839 98),Z2901⟩,⟨⟨Z400,(R Z4131 u109 109),Z400,Z400⟩,(R Z1176 u95 95),(R u57 Z2076 57),Z3437⟩,⟨Z559,Z1343,Z2258,Z3738⟩,⟨(R (R Z774 u95 95) u111 111),Z1513,(R u55 Z2601 55),Z3911⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4041,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z998 82),(R u34 Z1922 34),(R u57 Z2968 57)⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1205,(R u98 Z2145 98),Z3540⟩,⟨Z600,Z1398,Z2285,Z3774⟩,⟨(R u78 Z806 78),(R Z1653 u95 95),Z2655,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3979,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z833 1) 18),Z1754,(R u125 (R u117 Z2743 117) 125)⟩,⟨⟨Z331,(R Z4069 u109 109),Z331,Z331⟩,(R u18 Z1081 18),(R (R (R u103 Z2010 103) u111 111) u119 119),(R Z3123 u128 128)⟩,⟨Z518,Z1234,(R Z2218 u111 111),Z3618⟩,⟨Z638,Z1427,Z2448,Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z912 82),(R u34 Z1810 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z378,Z4115,Z378,Z378⟩,Z1130,(R u103 Z2047 103),Z3337⟩,⟨Z544,(R u82 Z1316 82),Z2239,Z3690⟩,⟨(R u78 Z723 78),Z1453,(R u34 (R u18 Z2551 18) 34),Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4025,(R u1 Z206 1),(R u1 Z206 1)⟩,Z964,Z1852,(R Z2908 u119 119)⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,(R (R Z1181 u95 95) u119 119),Z2094,Z3463⟩,⟨Z565,(R (R Z1366 u31 31) u59 59),Z2265,Z3756⟩,⟨Z782,(R (R Z1548 u93 93) u126 126),(R Z2618 u59 59),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u78 Z281 78),Z4046,(R u78 Z281 78),(R u78 Z281 78)⟩,(R u82 Z1008 82),(R u98 Z1938 98),Z2991⟩,⟨⟨(R u65 Z450 65),(R Z4167 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,(R u98 Z2154 98),Z3572⟩,⟨Z608,Z1402,(R (R Z2302 u47 47) u61 61),Z3799⟩,⟨Z810,(R (R Z1657 u95 95) u128 128),Z2678,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3983,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z859 65) 82),(R u103 Z1778 103),(R (R u117 Z2749 117) u119 119)⟩,⟨⟨(R u103 Z335 103),Z4073,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u18 Z1094 18),Z2028,(R (R Z3200 u61 61) u64 64)⟩,⟨Z524,(R u57 Z1251 57),Z2223,Z3633⟩,⟨(R u78 Z702 78),Z1432,(R (R Z2459 u47 47) u64 64),Z3860⟩⟩,⟨⟨⟨Z161,Z4009,Z161,Z161⟩,Z922,(R u34 Z1815 34),(R u55 Z2862 55)⟩,⟨⟨Z386,Z4120,Z386,Z386⟩,(R u55 Z1139 55),Z2054,Z3385⟩,⟨Z548,(R u82 Z1325 82),Z2243,Z3718⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3900⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4030,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z971 18),(R u117 Z1888 117),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1190,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3489⟩,⟨Z590,Z1381,Z2269,Z3761⟩,⟨Z786,(R (R Z1628 u31 31) u64 64),Z2636,Z3922⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z4051 u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u82 Z1012 82),(R u98 Z1948 98),(R (R Z3016 u121 121) u126 126)⟩,⟨(R (R Z484 u2 2) u14 14),Z1217,(R u98 Z2163 98),Z3579⟩,⟨Z613,Z1407,Z2332,Z3816⟩,⟨(R u78 Z814 78),(R u34 (R u1 Z1668 1) 34),Z2682,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u78 Z819 78),(R u98 Z1736 98),Z2697⟩,⟨⟨Z308,(R Z4058 u93 93),Z308,Z308⟩,(R Z1046 u53 53),(R u103 Z1988 103),(R (R Z3094 u59 59) u64 64)⟩,⟨(R u78 Z497 78),Z1225,(R (R Z2193 u47 47) u59 59),Z3594⟩,⟨Z618,Z1415,(R Z2351 u14 14),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3988,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z901 82),(R u103 Z1790 103),(R u117 Z2782 117)⟩,⟨⟨Z343,(R Z4083 u109 109),Z343,Z343⟩,(R u82 Z1113 82),(R u103 Z2040 103),Z3321⟩,⟨Z531,(R (R Z1287 u93 93) u121 121),Z2229,Z3642⟩,⟨(R u78 Z715 78),Z1439,(R (R Z2484 u111 111) u128 128),Z3868⟩⟩,⟨⟨⟨Z184,(R Z4016 u126 126),Z184,Z184⟩,Z950,(R u98 Z1836 98),(R Z2885 u64 64)⟩,⟨⟨Z397,(R Z4126 u109 109),Z397,Z397⟩,Z1156,Z2064,Z3424⟩,⟨Z556,(R u82 Z1334 82),Z2255,Z3733⟩,⟨(R Z771 u95 95),Z1504,(R u55 Z2595 55),Z3907⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4036,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z984 18),(R u34 Z1911 34),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),(R Z4151 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1199,(R u34 Z2128 34),Z3521⟩,⟨Z597,(R (R Z1393 u95 95) u123 123),Z2274,Z3767⟩,⟨Z797,Z1644,(R (R Z2646 u119 119) u123 123),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,Z823,(R u98 Z1742 98),(R u125 (R u117 Z2734 117) 125)⟩,⟨⟨Z328,(R (R Z4064 u93 93) u126 126),Z328,Z328⟩,(R Z1070 u93 93),(R (R u103 Z2007 103) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨Z513,Z1229,Z2205,Z3614⟩,⟨Z633,Z1424,(R (R Z2376 u109 109) u126 126),Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3997 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z907 82),Z1799,(R Z2805 u126 126)⟩,⟨⟨Z347,Z4099,Z347,Z347⟩,(R u82 Z1120 82),(R u103 Z2044 103),Z3331⟩,⟨Z541,(R u18 Z1299 18),Z2233,Z3663⟩,⟨(R u78 Z720 78),Z1444,Z2488,Z3876⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4020,(R Z191 u66 66),(R Z191 u66 66)⟩,Z961,(R u98 Z1840 98),Z2904⟩,⟨⟨Z401,(R (R Z4132 u109 109) u126 126),Z401,Z401⟩,(R (R Z1177 u95 95) u119 119),(R u57 Z2080 57),Z3439⟩,⟨Z560,Z1349,Z2259,Z3739⟩,⟨(R (R Z775 u95 95) u111 111),Z1515,(R u55 Z2606 55),Z3912⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z999 82),(R u98 Z1932 98),(R u57 Z2969 57)⟩,⟨⟨(R u65 Z446 65),(R Z4157 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1210,(R u98 Z2148 98),Z3543⟩,⟨Z601,Z1399,(R (R Z2297 u47 47) u61 61),Z3784⟩,⟨(R u78 Z807 78),(R (R Z1654 u95 95) u128 128),Z2656,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3980 u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 (R u1 Z836 1) 18),Z1766,(R u125 (R u117 Z2744 117) 125)⟩,⟨⟨Z332,Z4070,Z332,Z332⟩,(R u18 Z1083 18),Z2011,Z3196⟩,⟨Z519,Z1235,(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨(R u78 Z645 78),Z1428,Z2453,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z914 82),(R u34 Z1811 34),(R u55 (R (R Z2829 u39 39) u53 53) 55)⟩,⟨⟨Z380,Z4116,Z380,Z380⟩,(R u55 Z1133 55),Z2051,Z3339⟩,⟨Z545,(R u82 Z1319 82),Z2240,Z3691⟩,⟨Z724,Z1455,(R u34 (R u18 Z2557 18) 34),Z3895⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4026,(R u1 Z207 1),(R u1 Z207 1)⟩,Z966,(R (R Z1875 u39 39) u53 53),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z406,Z4137,Z406,Z406⟩,Z1182,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3465⟩,⟨Z575,(R (R Z1367 u31 31) u59 59),Z2266,Z3758⟩,⟨Z783,Z1606,Z2623,Z3919⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4048,(R u78 Z282 78),(R u78 Z282 78)⟩,(R u82 Z1009 82),(R u98 Z1942 98),Z3007⟩,⟨(R u65 Z452 65),Z1214,(R u98 Z2157 98),Z3574⟩,⟨Z610,Z1403,Z2329,Z3800⟩,⟨Z811,(R Z1658 u128 128),Z2679,(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3984,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z862 65) 82),(R u103 Z1779 103),Z2753⟩,⟨⟨(R u103 Z336 103),Z4075,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u82 Z1103 82),Z2029,(R (R Z3201 u61 61) u64 64)⟩,⟨Z525,Z1256,Z2224,Z3635⟩,⟨(R u78 Z703 78),Z1433,(R (R Z2460 u47 47) u64 64),Z3861⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4010,(R Z164 u2 2),(R Z164 u2 2)⟩,Z926,(R u98 Z1826 98),(R u55 Z2863 55)⟩,⟨⟨Z387,Z4122,Z387,Z387⟩,(R u55 Z1142 55),Z2055,Z3399⟩,⟨Z550,(R u82 Z1328 82),Z2250,Z3719⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3901⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z972 18),(R u117 (R u103 Z1894 103) 117),(R u57 Z2932 57)⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1191,Z2117,Z3491⟩,⟨Z591,(R Z1388 u95 95),Z2270,Z3762⟩,⟨Z787,(R (R Z1629 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3923⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4054 u93 93),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1021,(R u98 Z1949 98),Z3071⟩,⟨(R u78 Z486 78),Z1218,Z2166,Z3582⟩,⟨Z614,Z1411,Z2335,Z3817⟩,⟨(R u78 Z815 78),(R u34 (R u1 Z1669 1) 34),Z2690,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3971 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z820,(R u98 Z1737 98),Z2699⟩,⟨⟨Z314,(R Z4059 u93 93),Z314,Z314⟩,(R u117 Z1053 117),(R u103 Z1991 103),(R (R Z3096 u59 59) u64 64)⟩,⟨(R u78 Z498 78),Z1226,(R (R Z2195 u47 47) u59 59),Z3595⟩,⟨Z630,Z1418,(R Z2355 u14 14),Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3991,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z902 82),(R u103 Z1791 103),(R u117 Z2783 117)⟩,⟨⟨(R u103 Z344 103),Z4085,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u82 Z1114 82),(R u103 Z2041 103),Z3325⟩,⟨Z532,Z1288,Z2230,Z3644⟩,⟨(R u78 Z716 78),Z1440,(R (R Z2485 u111 111) u128 128),Z3873⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,Z951,(R u98 Z1837 98),Z2897⟩,⟨⟨Z398,(R Z4127 u109 109),Z398,Z398⟩,Z1158,(R u57 Z2067 57),Z3432⟩,⟨Z557,Z1337,Z2256,Z3735⟩,⟨(R Z772 u111 111),Z1507,Z2598,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4039,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z985 18),(R u34 Z1916 34),Z2965⟩,⟨⟨(R u65 Z440 65),(R Z4152 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1200,(R u34 Z2135 34),Z3525⟩,⟨Z598,Z1394,Z2275,Z3769⟩,⟨(R u78 Z804 78),Z1646,Z2647,(R Z3930 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3975,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z828,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨Z329,Z4065,Z329,Z329⟩,Z1076,(R (R (R u103 Z2008 103) u111 111) u119 119),(R (R Z3120 u123 123) u128 128)⟩,⟨Z515,Z1230,Z2211,Z3615⟩,⟨Z634,Z1425,Z2435,Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3998 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z909 82),(R u34 Z1800 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z353,(R Z4101 u126 126),Z353,Z353⟩,Z1126,(R u103 Z2045 103),Z3333⟩,⟨Z542,(R u18 Z1303 18),Z2235,Z3665⟩,⟨(R u78 Z721 78),Z1446,(R Z2511 u53 53),Z3878⟩⟩,⟨⟨⟨Z194,Z4023,Z194,Z194⟩,Z962,(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z403,Z4133,Z403,Z403⟩,(R (R Z1179 u95 95) u119 119),(R u57 Z2083 57),Z3460⟩,⟨Z562,(R (R Z1363 u31 31) u59 59),Z2261,Z3741⟩,⟨(R (R Z776 u95 95) u111 111),(R u78 Z1538 78),(R u55 Z2607 55),Z3914⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4043,(R u78 Z275 78),(R u78 Z275 78)⟩,(R u82 Z1000 82),(R u98 Z1936 98),(R u57 Z2971 57)⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1211,(R u98 Z2151 98),Z3546⟩,⟨Z605,Z1400,(R (R Z2299 u47 47) u61 61),Z3793⟩,⟨Z808,(R (R Z1655 u95 95) u128 128),Z2665,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3981,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z838 1) 18),(R Z1769 u39 39),(R u117 Z2745 117)⟩,⟨⟨(R u103 Z333 103),Z4071,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u18 Z1087 18),Z2025,(R (R Z3198 u61 61) u64 64)⟩,⟨Z521,(R u57 Z1242 57),(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨(R u78 Z646 78),Z1429,(R (R Z2456 u47 47) u64 64),Z3858⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1812 34),Z2859⟩,⟨⟨Z384,Z4117,Z384,Z384⟩,Z1135,Z2052,Z3341⟩,⟨Z546,(R u82 Z1322 82),Z2241,Z3697⟩,⟨Z725,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3897⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4027,(R u1 Z211 1),(R u1 Z211 1)⟩,Z967,(R u117 (R u103 Z1881 103) 117),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4139,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1184,(R (R Z2112 u97 97) u109 109),Z3467⟩,⟨Z588,Z1370,Z2267,Z3759⟩,⟨Z784,Z1617,Z2624,Z3920⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4049 u126 126),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u82 Z1010 82),(R u98 Z1943 98),(R (R Z3012 u121 121) u126 126)⟩,⟨Z455,Z1215,(R u98 Z2158 98),Z3575⟩,⟨Z611,Z1404,Z2330,Z3810⟩,⟨Z812,(R u34 (R u1 Z1663 1) 34),Z2680,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3985 u93 93),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z864 65) 82),Z1780,Z2767⟩,⟨⟨Z340,Z4077,Z340,Z340⟩,(R u82 Z1107 82),Z2031,Z3317⟩,⟨Z528,Z1264,Z2226,Z3637⟩,⟨(R u78 Z704 78),Z1436,Z2474,Z3863⟩⟩,⟨⟨⟨Z172,Z4013,Z172,Z172⟩,Z934,(R u98 Z1827 98),(R u55 Z2865 55)⟩,⟨⟨Z389,(R Z4123 u126 126),Z389,Z389⟩,(R u55 Z1145 55),Z2056,Z3412⟩,⟨Z551,(R u82 Z1329 82),Z2252,Z3721⟩,⟨(R (R Z750 u31 31) u47 47),Z1500,(R u98 (R u82 Z2586 82) 98),(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4033 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z981 18),Z1905,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4146,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1192,(R u34 Z2119 34),Z3495⟩,⟨Z593,(R (R Z1389 u95 95) u123 123),Z2271,Z3763⟩,⟨Z794,(R (R Z1630 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),(R Z3924 u93 93)⟩⟩,⟨⟨⟨Z300,(R (R Z4055 u93 93) u109 109),Z300,Z300⟩,Z1023,(R u98 Z1950 98),Z3087⟩,⟨Z489,Z1222,Z2170,Z3589⟩,⟨Z615,Z1412,Z2337,Z3818⟩,⟨(R u78 Z816 78),(R u34 Z1719 34),Z2691,(R Z3965 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
