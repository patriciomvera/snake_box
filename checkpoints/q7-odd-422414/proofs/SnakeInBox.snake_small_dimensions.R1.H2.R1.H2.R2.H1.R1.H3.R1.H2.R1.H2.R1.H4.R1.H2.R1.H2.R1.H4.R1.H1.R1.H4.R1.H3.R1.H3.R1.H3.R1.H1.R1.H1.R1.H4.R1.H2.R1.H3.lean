import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2067173 : Store4 := (node (node (node (node (node (lf 90119) (lf 6862972516324592599178) (lf 1810525) (lf 95667712540696)) (node (lf 43433863667727) (lf 819754100241744018) (lf 16175177933) (lf 11677491246)) (node (lf 101715631349909) (lf 1581121) (lf 3547567) (lf 1876064)) (node (lf 1368227) (lf 43435743043599) (lf 3539279) (lf 1368227))) (node (node (lf 9597689991) (lf 11142049619144025096206) (lf 1585320401054597152) (lf 100066027552796)) (node (lf 114910844690577) (lf 1396146674501730326) (lf 132507057856721) (lf 12214640694)) (node (lf 10537361547) (lf 1745097) (lf 3277083) (lf 10537361547)) (node (lf 30239724216359) (lf 132505178546321) (lf 3359079) (lf 30239724216359))) (node (node (lf 1812045835) (lf 62126769446959) (lf 127558852591782) (lf 548894)) (node (lf 10182981059645553156114) (lf 66524279119897) (lf 139104664330421) (lf 2064570)) (node (lf 990879889489035404) (lf 7047028745) (lf 3457327) (lf 990879889489035404)) (node (lf 8486322021408760414342) (lf 16443482325) (lf 3252619) (lf 8486322021408760414342))) (node (node (lf 9887797121271134789642) (lf 132503030833297) (lf 136904835670185) (lf 12885426211)) (node (lf 47832447049751) (lf 106115288604825) (lf 139104664527069) (lf 2064451)) (node (lf 53328528777241) (lf 6241755211) (lf 3473729) (lf 53328528777241)) (node (lf 12416589993) (lf 53332287234073) (lf 100065222246416) (lf 12416589993)))) (node (node (node (lf 1335431) (lf 7315234859) (lf 16980353237) (lf 10201096216)) (node (lf 95667109314694) (lf 4094107701) (lf 15906480301) (lf 11677769774)) (node (lf 6789122479188201341064) (lf 1441187618644951072) (lf 3260681) (lf 2064480)) (node (lf 10773348927599370633250) (lf 1504245711217672206) (lf 3490135) (lf 10773348927599370633250))) (node (node (lf 11208351879) (lf 1360112928808026126) (lf 1876195) (lf 10469621788)) (node (lf 7674638256168252850312) (lf 100617327796375) (lf 132506990543024) (lf 136351656640566)) (node (lf 1286173) (lf 1876181) (lf 3490079) (lf 1286173)) (node (lf 100617059377319) (lf 5839167571) (lf 3211625) (lf 100617059377319))) (node (node (lf 2885902347) (lf 91882494582086001678942224) (lf 66527500755017) (lf 827422)) (node (lf 954848893111279762) (lf 106115288719541) (lf 2039929) (lf 12885688384)) (node (lf 1288047087694561294) (lf 13490512009) (lf 3359031) (lf 1288047087694561294)) (node (lf 2751782921) (lf 1540279456911474758) (lf 3506553) (lf 2751782921))) (node (node (lf 95118293082253) (lf 132504104607889) (lf 15906660555) (lf 704547)) (node (lf 100065759912082) (lf 9150449853405433594024) (lf 16980476124) (lf 1876046)) (node (lf 53330676293657) (lf 7315628109) (lf 3178821) (lf 53330676293657)) (node (lf 15637749897) (lf 136903761928345) (lf 9664315408) (lf 15637749897)))) (node (node (node (lf 89070240874630) (lf 11879686315) (lf 16980353181) (lf 15369175064)) (node (lf 82208726765350394861289480) (lf 12148170901) (lf 139104127393965) (lf 136351119769646)) (node (lf 7969822190145161560200) (lf 12953452704) (lf 3490065) (lf 2064485)) (node (lf 1417385) (lf 53331750412361) (lf 3318163) (lf 1417385))) (node (node (lf 13356032135) (lf 96768768688294) (lf 1892455) (lf 136349911810076)) (node (lf 5570453523) (lf 100617260679318) (lf 7852417075) (lf 1523790)) (node (lf 51131384569883) (lf 56630687948871) (lf 3260709) (lf 51131384569883)) (node (lf 127004935774343) (lf 5704933397) (lf 3285391) (lf 127004935774343))) (node (node (lf 10403029131) (lf 106114751783081) (lf 108807751488355205353373736) (lf 16643981342)) (node (lf 17044108140563) (lf 106115288719513) (lf 1693419988130136120) (lf 131954281152576)) (node (lf 35736342749213) (lf 14564270217) (lf 3522871) (lf 35736342749213)) (node (lf 7046832169) (lf 1777753) (lf 3416479) (lf 7046832169))) (node (node (lf 1171471) (lf 8855301943827497320592) (lf 15839543466) (lf 15436374118)) (node (lf 84628054252200188107210772) (lf 102816283967642) (lf 3227907) (lf 2064462)) (node (lf 106113677893777) (lf 15906480331) (lf 3342661) (lf 106113677893777)) (node (lf 102816082665643) (lf 1810643) (lf 15369109520) (lf 102816082665643)))) (node (node (node (lf 1543626759) (lf 15906250925) (lf 53332555800609) (lf 16912678936)) (node (lf 97316511015053) (lf 1499191) (lf 1657386792527921232) (lf 12214362166)) (node (lf 1270030489893355530) (lf 680003) (lf 3490073) (lf 16913317990)) (node (lf 1876141) (lf 53331750395921) (lf 3473761) (lf 1876141))) (node (node (lf 84122371432583) (lf 1450033) (lf 128108608643239) (lf 11677319198)) (node (lf 10403111059) (lf 35737953558553) (lf 2007157) (lf 1876154)) (node (lf 8117288054694580748428) (lf 13423403142) (lf 3326247) (lf 8117288054694580748428)) (node (lf 127005875298439) (lf 16443416787) (lf 3482023) (lf 127005875298439))) (node (node (lf 13624270987) (lf 132504104607919) (lf 136904835915977) (lf 12214255651)) (node (lf 30238650327059) (lf 136901614297241) (lf 136905574121656) (lf 704579)) (node (lf 53328528793625) (lf 1486229663507824650) (lf 3277117) (lf 53328528793625)) (node (lf 11879653543) (lf 53332287348761) (lf 9663922192) (lf 11879653543))) (node (node (lf 25840603750411) (lf 102816619602099) (lf 1941613) (lf 2064547)) (node (lf 119307280507029) (lf 102816283967642) (lf 3350935) (lf 15435874390)) (node (lf 105563922071696) (lf 14832738445) (lf 3391821) (lf 105563922071696)) (node (lf 102816082649227) (lf 1728715) (lf 16912613392) (lf 102816082649227))))) (node (node (node (node (lf 9518817198302440800262) (lf 1417261) (lf 53332555767837) (lf 100065759117336)) (node (lf 96216999387275) (lf 837768498751226002) (lf 16175177901) (lf 11677581358)) (node (lf 119307817394325) (lf 35738222010417) (lf 3383707) (lf 15435874400)) (node (lf 1400995) (lf 1504246261309063238) (lf 3359063) (lf 1400995))) (node (node (lf 10134560903) (lf 1360113478899417126) (lf 1859683) (lf 12483526684)) (node (lf 6493974569610265067656) (lf 1396146124410372118) (lf 132507057856689) (lf 15369420854)) (node (lf 12550643867) (lf 1876169) (lf 3359007) (lf 12550643867)) (node (lf 56628540203047) (lf 131955422757064) (lf 3424615) (lf 56628540203047))) (node (node (lf 1812062219) (lf 62125695688721) (lf 127008761233574) (lf 639006)) (node (lf 86321931657363) (lf 66524816023593) (lf 1135043461982748852) (lf 12885450816)) (node (lf 17044242358287) (lf 14027399367) (lf 3506479) (lf 17044242358287)) (node (lf 1384489) (lf 14832803989) (lf 3375481) (lf 1384489))) (node (node (lf 86321394720907) (lf 106114751733905) (lf 8855486620552901755048) (lf 12886237248)) (node (lf 100615582834835) (lf 136902151184553) (lf 139104597410012) (lf 704590)) (node (lf 53328528777233) (lf 7315497035) (lf 3506497) (lf 53328528777233)) (node (lf 11879653513) (lf 66526963769369) (lf 12483428368) (lf 11879653513)))) (node (node (node (lf 1204363) (lf 4094042157) (lf 14832803997) (lf 10201186328)) (node (lf 1187857) (lf 4094074901) (lf 139104396091597) (lf 15369355310)) (node (lf 7969714099905612644488) (lf 106115288670369) (lf 3326217) (lf 15436914790)) (node (lf 1384611) (lf 1712209) (lf 3539287) (lf 1384611))) (node (node (lf 13355835527) (lf 97318524510375) (lf 1908965) (lf 10469687324)) (node (lf 7674638256168252833928) (lf 101167352135846) (lf 132506722107568) (lf 16912924726)) (node (lf 33537051025429) (lf 125358554317000) (lf 3522847) (lf 33537051025429)) (node (lf 127005338443943) (lf 5839151123) (lf 3309929) (lf 127005338443943))) (node (node (lf 5033385995) (lf 106114751783085) (lf 66528037642281) (lf 1875998)) (node (lf 954862087250813074) (lf 101717107974297) (lf 66527500640313) (lf 12885729344)) (node (lf 1318945) (lf 14564335817) (lf 3424567) (lf 1318945)) (node (lf 7046766631) (lf 1540279456911474710) (lf 3539321) (lf 7046766631))) (node (node (lf 112710479126669) (lf 7084346957107568115856) (lf 15906660523) (lf 1335382)) (node (lf 100065759912070) (lf 9150418326558640242840) (lf 3162371) (lf 15435874382)) (node (lf 53330676293649) (lf 6241755149) (lf 3195205) (lf 53330676293649)) (node (lf 8560118009301034123400) (lf 119311240331416) (lf 9664380944) (lf 8560118009301034123400)))) (node (node (node (lf 1006706695) (lf 11611234445) (lf 139103053652125) (lf 126454038577176)) (node (lf 82209907429036952849072140) (lf 16443154611) (lf 9298240007367613317292) (lf 16912859182)) (node (lf 1269787) (lf 106115221553312) (lf 3522833) (lf 2064613)) (node (lf 1482921) (lf 62128917192783) (lf 3375457) (lf 1482921))) (node (node (lf 7305658333200028598407) (lf 96768768688270) (lf 1612345848116297798) (lf 16912711708)) (node (lf 10134659219) (lf 1515577) (lf 811091) (lf 1523798)) (node (lf 51131384569869) (lf 47834057990151) (lf 3309861) (lf 51131384569869)) (node (lf 100617059360903) (lf 7852499029) (lf 3375473) (lf 100617059360903))) (node (node (lf 11476770955) (lf 97318524493969) (lf 136905372803303) (lf 2064414)) (node (lf 30238650343447) (lf 136902151184567) (lf 1693419987324829752) (lf 136352327729216)) (node (lf 53328528793629) (lf 15638012041) (lf 3178809) (lf 53328528793629)) (node (lf 3825541129) (lf 53332287348821) (lf 3383707) (lf 3825541129))) (node (node (lf 25840603766799) (lf 8855301943827497287824) (lf 15839346858) (lf 16107462768)) (node (lf 84628054252200188107210760) (lf 12550815914) (lf 3260675) (lf 786518)) (node (lf 106113677861009) (lf 14832771277) (lf 3162439) (lf 106113677861009)) (node (lf 11745468587) (lf 1810635) (lf 126453501706256) (lf 11745468587)))) (node (node (node (lf 2617368583) (lf 15906218125) (lf 1585320401323098192) (lf 10469228572)) (node (lf 97317584773263) (lf 31339772698647) (lf 1657386792527921200) (lf 12214452278)) (node (lf 102814874558611) (lf 811075) (lf 3522841) (lf 136355548954736)) (node (lf 1876149) (lf 53331750363153) (lf 3490145) (lf 1876149))) (node (node (lf 92919001391241) (lf 35737416622125) (lf 127558852821190) (lf 12214255646)) (node (lf 12013723795) (lf 66524816023607) (lf 139104933028053) (lf 15436562534)) (node (lf 990879889489084564) (lf 5973286983) (lf 3162411) (lf 990879889489084564)) (node (lf 6715398561535624495238) (lf 14832836821) (lf 3506545) (lf 6715398561535624495238))) (node (node (lf 11476885643) (lf 132503030849681) (lf 136904835915945) (lf 12215148598)) (node (lf 47830836371475) (lf 106115288703129) (lf 136905573990584) (lf 786499)) (node (lf 35736342749201) (lf 1679563) (lf 3350935) (lf 35736342749201)) (node (lf 12416524455) (lf 66526426882073) (lf 9663963152) (lf 12416524455))) (node (node (lf 43432789794827) (lf 100617462112403) (lf 62129722466349) (lf 100067235512366)) (node (lf 101715631349911) (lf 35738221977629) (lf 3449251) (lf 16107044950)) (node (lf 1335331) (lf 15906480269) (lf 3359055) (lf 1335331)) (node (lf 12550791339) (lf 1728667) (lf 85772107743256) (lf 12550791339))))) (node (node (node (node (lf 1138823) (lf 4094009387) (lf 53332555702301) (lf 12483493912)) (node (lf 96216999387271) (lf 1482805) (lf 16980484301) (lf 11677646894)) (node (lf 119307280490633) (lf 1441187618913452064) (lf 3178761) (lf 16107044960)) (node (lf 1466531) (lf 1504246261309063182) (lf 3424599) (lf 1466531))) (node (node (lf 11208302727) (lf 1360113478899417102) (lf 126459139874978) (lf 105563585773596)) (node (lf 7674566190327676371080) (lf 101717107957927) (lf 132506990739664) (lf 126456051843126)) (node (lf 12550627475) (lf 1745101) (lf 3440927) (lf 12550627475)) (node (lf 88859811084653856798556166) (lf 114912656949392) (lf 3457383) (lf 88859811084653856798556166))) (node (node (lf 2885804043) (lf 62125695639569) (lf 1908841) (lf 704542)) (node (lf 99516339658901) (lf 66524816023577) (lf 1117027413064843444) (lf 12885540928)) (node (lf 1288047087694594070) (lf 14564270279) (lf 3522863) (lf 1288047087694594070)) (node (lf 3288670247) (lf 16443416725) (lf 3424633) (lf 3288670247))) (node (node (lf 112709673787531) (lf 132504104607913) (lf 9150634525732254580904) (lf 639011)) (node (lf 100615582834823) (lf 136902151184537) (lf 16980541676) (lf 786510)) (node (lf 53330676293661) (lf 5167996941) (lf 3522881) (lf 53330676293661)) (node (lf 15637815465) (lf 103972048106303450790821912) (lf 105562780467216) (lf 15637815465)))) (node (node (node (lf 1335435) (lf 7315267629) (lf 16980353229) (lf 10201251864)) (node (lf 44531361898505) (lf 7852236853) (lf 139104396091565) (lf 126455514972206)) (node (lf 7969822186296669536392) (lf 12953518256) (lf 3293453) (lf 16108003440)) (node (lf 1417379) (lf 53331750412365) (lf 3211609) (lf 1417379))) (node (node (lf 11208417415) (lf 97318524510351) (lf 1941733) (lf 10469769244)) (node (lf 1812111379) (lf 101167352135830) (lf 958547) (lf 12886425664)) (node (lf 33537051025421) (lf 1630279) (lf 3178789) (lf 33537051025421)) (node (lf 100616656707719) (lf 14228807826) (lf 3342697) (lf 100616656707719))) (node (node (lf 5033517067) (lf 97318524526737) (lf 108807456308923179341512744) (lf 15435874334)) (node (lf 954862087519248530) (lf 136901614297269) (lf 1693419988130267224) (lf 15369502784)) (node (lf 18144022470681) (lf 15638077641) (lf 3473719) (lf 18144022470681)) (node (lf 3825606697) (lf 1540279456911376406) (lf 3187075) (lf 3825606697))) (node (node (lf 918828891648401546) (lf 8855301943827497320616) (lf 15906463915) (lf 1335392)) (node (lf 100065692762246) (lf 9150449853405299277976) (lf 3187075) (lf 16107044942)) (node (lf 88521223381137) (lf 100344827939109294114947084) (lf 3227973) (lf 88521223381137)) (node (lf 1400875) (lf 136354006204568) (lf 9664462864) (lf 1400875)))) (node (node (node (lf 1543577607) (lf 15906218155) (lf 1135028616360984732) (lf 131951596797976)) (node (lf 82209907429036952849072136) (lf 16443187381) (lf 1974385) (lf 12483739702)) (node (lf 17044376608787) (lf 581699) (lf 3178773) (lf 131956831289446)) (node (lf 1876137) (lf 53331750412305) (lf 3408225) (lf 1876137))) (node (node (lf 40133852274697) (lf 96768768655502) (lf 1612345848116068390) (lf 286750)) (node (lf 10403094675) (lf 35737953558581) (lf 679987) (lf 1523808)) (node (lf 121506840682651) (lf 98531217785703672605851654) (lf 3326245) (lf 121506840682651)) (node (lf 127005875364007) (lf 6241820693) (lf 3441009) (lf 127005875364007))) (node (node (lf 10403045515) (lf 132503030849705) (lf 132506789404873) (lf 11677319203)) (node (lf 47830836387863) (lf 101717107875993) (lf 136905641238713) (lf 16913006656)) (node (lf 18144022437905) (lf 8560262142083443769480) (lf 3211577) (lf 18144022437905)) (node (lf 7046897705) (lf 53332287348809) (lf 83572547584016) (lf 7046897705))) (node (node (lf 43432789811215) (lf 8855301943827363070096) (lf 129757540335786) (lf 16644333688)) (node (lf 88520954929301) (lf 12550815898) (lf 3293443) (lf 827478)) (node (lf 88521156264080) (lf 15906513101) (lf 3162443) (lf 88521156264080)) (node (lf 102815948431499) (lf 1810587) (lf 131951059927056) (lf 102815948431499)))) (node (node (node (lf 4764852231) (lf 1433647) (lf 1585320401323098144) (lf 10940022812)) (node (lf 97317584773261) (lf 1396146674501828646) (lf 1657386792527724592) (lf 12214517814)) (node (lf 10537361555) (lf 11953940565911115726914) (lf 3162395) (lf 16913399920)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 3514795) (lf 1026919682631073954))) (node (node (lf 110511187435657) (lf 35737416622121) (lf 127558852821158) (lf 1523742)) (node (lf 12013756563) (lf 66524279136281) (lf 139104933028021) (lf 16107651184)) (node (lf 990879889489084556) (lf 5436416009) (lf 3359023) (lf 990879889489084556)) (node (lf 8486322024707362447522) (lf 16443449557) (lf 3539313) (lf 8486322024707362447522))) (node (node (lf 13624500363) (lf 106114751766673) (lf 136905372803273) (lf 1523747)) (node (lf 30238650327047) (lf 136902151184565) (lf 136904768684216) (lf 15435874371)) (node (lf 53328528793617) (lf 13758980235) (lf 3375425) (lf 53328528793617)) (node (lf 11342766217) (lf 66526963769429) (lf 10939924496) (lf 11342766217))) (node (node (lf 25840603750407) (lf 102816485367955) (lf 1639370194458083372) (lf 12483674158)) (node (lf 119307817394327) (lf 35738221912093) (lf 3482023) (lf 16643981398)) (node (lf 319523) (lf 44535523139655) (lf 3457359) (lf 319523)) (node (lf 11745452171) (lf 1663131) (lf 10200793112) (lf 11745452171))))) (node (node (node (node (lf 1204359) (lf 3020251149) (lf 1567303803253391388) (lf 105563317338136)) (node (lf 79174434898054) (lf 3557187605) (lf 16980484269) (lf 11677728814)) (node (lf 119309428072601) (lf 1441187618913386528) (lf 3211529) (lf 16643981408)) (node (lf 1859747) (lf 1504246261309030414) (lf 3473751) (lf 1859747))) (node (node (lf 10134610055) (lf 1360113478899384334) (lf 860261) (lf 10469531676)) (node (lf 7674638247921714299016) (lf 101717107957911) (lf 132506990739632) (lf 131953610063926)) (node (lf 12550627467) (lf 1876173) (lf 3473695) (lf 12550627467)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 3506535) (lf 88859811120682653817520134))) (node (node (lf 5033287691) (lf 62126769446929) (lf 66528037642343) (lf 786462)) (node (lf 117108525703317) (lf 94300641405253634983526424) (lf 1135041811574325428) (lf 12885606464)) (node (lf 1288047087694594062) (lf 15638012103) (lf 3211569) (lf 1288047087694594062)) (node (lf 3825541159) (lf 48934106488855) (lf 3449251) (lf 3825541159))) (node (node (lf 112710479093899) (lf 132503030800529) (lf 9150666052578913616040) (lf 1335374)) (node (lf 83573018345606) (lf 136901614182553) (lf 16980541660) (lf 827470)) (node (lf 53328528744465) (lf 6241787981) (lf 3547567) (lf 53328528744465)) (node (lf 15637881001) (lf 136903762026649) (lf 9664225296) (lf 15637881001)))) (node (node (node (lf 1335443) (lf 4094009357) (lf 14832738461) (lf 10201333784)) (node (lf 44533509398537) (lf 12416622771) (lf 132507057627309) (lf 131953073193006)) (node (lf 7969822190145161576584) (lf 12953518240) (lf 3457297) (lf 16644874360)) (node (lf 1482915) (lf 62127843434573) (lf 3244381) (lf 1482915))) (node (node (lf 13355901063) (lf 97318524477583) (lf 2007269) (lf 131951865233436)) (node (lf 1812127763) (lf 101167352037526) (lf 958515) (lf 1523779)) (node (lf 51129237069837) (lf 47834058006599) (lf 3195173) (lf 51129237069837)) (node (lf 127005875314855) (lf 6241820755) (lf 3244397) (lf 127005875314855))) (node (node (lf 9597722763) (lf 132503030849709) (lf 108807751456828358694338600) (lf 16107044894)) (node (lf 1237015) (lf 106115288719529) (lf 1693419988130267192) (lf 126456722931776)) (node (lf 18144022470673) (lf 15638143177) (lf 3506487) (lf 18144022470673)) (node (lf 3288670217) (lf 1540278906820018198) (lf 3219847) (lf 3288670217))) (node (node (lf 918828892453707914) (lf 8855234388183685070992) (lf 15839543498) (lf 1335397)) (node (lf 1253401) (lf 102816351084699) (lf 3195139) (lf 16643981390)) (node (lf 106113677893785) (lf 14027432139) (lf 3293509) (lf 106113677893785)) (node (lf 1342096881098178570) (lf 136354006106264) (lf 9664503824) (lf 1342096881098178570)))) (node (node (node (lf 4764803079) (lf 11879686285) (lf 53332555800657) (lf 136349643374616)) (node (lf 79724190736521) (lf 1098979476296319124) (lf 62129454063665) (lf 105565330604086)) (node (lf 17044376608779) (lf 614467) (lf 3424537) (lf 136354877866086)) (node (lf 1482925) (lf 62127843434513) (lf 3440993) (lf 1482925))) (node (node (lf 9740205152083657170950) (lf 96218677297294) (lf 1612345298024710182) (lf 1335326)) (node (lf 12013707411) (lf 35737953558569) (lf 1666395640378834994) (lf 1523813)) (node (lf 720662262378037388) (lf 98531217821732469624815622) (lf 3162407) (lf 720662262378037388)) (node (lf 127005338427527) (lf 14564368595) (lf 3457393) (lf 127005338427527))) (node (node (lf 11476787339) (lf 106114751783057) (lf 132506789404841) (lf 11678277678)) (node (lf 47832447000599) (lf 136901614297257) (lf 136905574121688) (lf 639043)) (node (lf 35736342749209) (lf 1663051) (lf 3277113) (lf 35736342749209)) (node (lf 7046766601) (lf 66526963769431) (lf 85771570872336) (lf 7046766601))) (node (node (lf 43433863553039) (lf 1466419) (lf 15168258218) (lf 2064419)) (node (lf 84122774184073) (lf 12550750362) (lf 3326211) (lf 1876054)) (node (lf 105563922071704) (lf 15906611405) (lf 3342667) (lf 105563922071704)) (node (lf 12550774955) (lf 14832722075) (lf 136349106503696) (lf 12550774955)))) (node (node (node (lf 2617434119) (lf 26941189316623) (lf 1585320401323032608) (lf 95667980976156)) (node (lf 97317584773257) (lf 1396146674501828630) (lf 1657386792259289136) (lf 12214599734)) (node (lf 102814874558603) (lf 1679561) (lf 3244315) (lf 16913465464)) (node (lf 1368103) (lf 132505178579089) (lf 3539297) (lf 1368103))) (node (node (lf 1138699) (lf 35737416622097) (lf 1044962122311188646) (lf 12885426206)) (node (lf 14161436819) (lf 66524816023605) (lf 136905641074869) (lf 16644522104)) (node (lf 990878240020267148) (lf 5973286921) (lf 3440943) (lf 990878240020267148)) (node (lf 8486285992611741450374) (lf 14564368533) (lf 3359091) (lf 8486285992611741450374))) (node (node (lf 42334217805837) (lf 132504104607917) (lf 136905372803241) (lf 1523875)) (node (lf 47830836371463) (lf 136901614280857) (lf 1121530463204868280) (lf 16107044931)) (node (lf 53330676293663) (lf 1663115) (lf 3440961) (lf 53330676293663)) (node (lf 15637749927) (lf 66526963769417) (lf 95667175669776) (lf 15637749927))) (node (node (lf 43432789794823) (lf 102816619585683) (lf 16980517101) (lf 105564793733166)) (node (lf 119307280507017) (lf 1423171020843745308) (lf 3514795) (lf 2064470)) (node (lf 352291) (lf 44535523106831) (lf 3490127) (lf 352291)) (node (lf 12550758539) (lf 120960373571738) (lf 10939990040) (lf 12550758539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8612182470cfd 0x1c842ef82410bc9 0x1c8e1c983828e43 0x892392c34b0655) (w 0x174c2d0472780e6 0x1ca62e985228b43 0x174c2ae472b8aba 0x1c141f186148e5b)) (q (w 0x14042b2472f8e36 0x158a398c3090acb 0x1cce294830909fe 0x171239ac11305e9) (w 0x1ce62af87378b8e 0x16d239dc309099e 0x172a2dac5c50b8e 0x1cf629584d10a02))) (q (q (w 0x165a39fc5d30a79 0x10842e2c5c50b8e 0x10823a1c4d10e83 0x111c266474582be) (w 0x1d2639485928e8f 0x174c2e1474b8292 0x1d3e2e985928e9b 0x1d46327839d0bb1)) (q (w 0x14f22d2c4fd0b49 0x1d342a4472d8e5a 0x1d4e2e985b28e9b 0x16ba295c5010a55) (w 0xc7423e856d0b82 0x14462ce851088fb 0xbda2d7c1fb046d 0x894089875583da)))) (q (q (q (w 0x140c291853d028e 0x3940d982ae8a07 0x14f608982f68a47 0x149a3abc2410611) (w 0x18f23acc5410b72 0x127a3adc63903f6 0x16cc18484210996 0x126a265c55d0b26)) (q (w 0x51a2dac4d30b6a 0x34c0a4475d8eb2 0x11fc252475f82b2 0x1d8e23f846e8ec3) (w 0x1cae183872b0291 0x423b2c2db0339 0x16742cd47678cd6 0x15f23b5c5630ed3))) (q (q (w 0x16742bf457d8b72 0x13ee27d854a8aff 0x422a5c749083d 0x198c008476d8cf2) (w 0x19b633680108cc7 0x15c232fc65f0021 0x1dbe29a831d09f2 0x1dc627482190621)) (q (w 0x8c23b2c2e10ec9 0x13f42a04773836a 0x1dd62b082270a83 0x13423bbc5d30a91) (w 0x1ddc2ae47798e72 0x153a3bec2a10ef7 0x1dfe29482a109fe 0x1e06216842f09c5))))) (q (q (q (q (w 0x14942c2c5c70b09 0x160a3c2c3cd0f07 0x1e1e2e185838ba6 0x16f23c4c4fb0a49) (w 0x3b23c5c49f0a02 0x196c008478d8172 0x140628085448cb7 0x1bf23c7c24b0621)) (q (w 0x1e46363869d0576 0xcaa3c9c1b50561 0xf5c3544795881a 0x164a3cbc69f0d3a) (w 0x13fc29447998b06 0x1b2415d870689ff 0x173c29745298d3e 0x6722aac1890aaa))) (q (q (w 0x1c4c33c86930496 0x1e6c12886928f37 0x1bdc335819c8f37 0x1e762b4831c8cd7) (w 0x1e7e0c1818505e5 0x10b43d0c42f09c9 0x1e7e3cf87650f47 0x19e638986790339)) (q (w 0x1e9616d82e10f3e 0x13e60c484f90a69 0x4429ac055046d 0xbdc17980bd054a) (w 0x49c17b47a783e2 0xc3410882f28f53 0xbd402d82f28f57 0x1ebe39f85928f5b)))) (q (q (q (w 0x11ca3d8c76b060d 0x96418647b383f6 0x1ede24f86148f6b 0x15ea3dcc775060d) (w 0x1ef62c987bb8ba6 0x114c38e47bf870e 0x15f429347c18e32 0xc423e2c3870f87)) (q (w 0x1e140a447c784be 0x1f2e0da84408f93 0x5223e6c1b5046d 0x155416347cf8e66) (w 0x7e429a82f68aab 0x1f4632b80108a6b 0x332333c6670021 0x7e411947d38522))) (q (q (w 0x89c3ac81488fab 0x6fe0c081be8faf 0x11923ecc1df0955 0x119625484a7069a) (w 0x1f6e0d482510469 0x1f76215842f09b1 0x1f7e071827f0559 0x1f861a5834f0955)) (q (w 0x1a423f1c4fd0b6d 0xc223f2c68507ae 0x15c05147e7847e 0x174c2df47e980a6) (w 0x174e13b82f28b7f 0xa3c17a47eb83da 0x1fbe0f882328fdb 0x14b43f8c5cd09d5)))))) (q (q (q (q (q (w 0x13423f9c1890006 0x8e425447f587c6 0x89439683068fef 0x13b427580028e5b) (w 0xa843a684d289d7 0xae415d861689db 0x6f60c081bc8e9b 0x10923fac2bd0fe9)) (q (w 0xe92212c1870852 0x1fe625384a9069a 0x1fee02b805908ed 0x15ea3fec47f08e1) (w 0x1d4e24f857b8ea6 0x13f62db84fd0ac1 0x18fa2dbc4b909cd 0x10243ca47ff8576))) (q (q (w 0xc143bd829e8f2b 0x200e14984e69003 0x1312402c4010b6d 0x11e427148078526) (w 0x202e1dc83ac9013 0x1292406c47909d1 0xf04274480f88aa 0x15d62e685749023)) (q (w 0x1b42409c4bb09cd 0x8fc2fa48158956 0x87412088178d1e 0x205e39088169033) (w 0x168a40dc2bd0da5 0xf6c26845a38b8e 0x9cc0c88270903b 0x9ce13b82f884e3)))) (q (q (q (w 0x135c26d81e708c5 0x20860f284dc903f 0x892411c1fd046d 0x1e2c2a248258a82) (w 0x17fe2ff80108a8b 0xc7400187f10ad1 0x62e0c580108ad3 0xc4418781e105d5)) (q (w 0x1dbe3b7818885d7 0xce23c5c3bd09c5 0x1ec420e47f1868a 0x209e1ce84208f63) (w 0x1072414c59d0b75 0x79c26d482b87b2 0x1e0c1e5482d89ae 0x3540a2482f828a))) (q (q (w 0x20ce13d82ac9063 0x20d61a683430881 0x20de14f87890291 0x12aa3bcc7790609) (w 0x1e64210483988a6 0x5bc187483b879a 0x20fe22284aa907b 0xb1418484d30472)) (q (w 0x210e14982f29083 0x51c422c7490841 0x212603a8395108f 0x111c1f1874109a5) (w 0x3541ec87848e83 0x1214237484b9062 0x166e414859a909b 0x20a621087bd0705))))) (q (q (q (q (w 0x522427c789053d 0x512428c3cb0f06 0xe4c24c4853908a 0x215e3c2814490ab) (w 0x107242cc3910841 0x54c30f485b87c6 0x6b416a82ae90bb 0x15c62b8831c90bf)) (q (w 0x21740a24861871a 0x11da42ec1130246 0x1d3c2a448638846 0x1d3e14f841d0a93) (w 0x20ea432c0d302b2 0x1622433c0d702d2 0x1d9418945898b3a 0x15462b385508ecb))) (q (q (w 0xa8a434c2650619 0xe4c24e486b8aa2 0x21be1e8841c90db 0xaac156802d037d) (w 0x21ce070814490e3 0x1d9243ac1e1055d 0x19fc2ef860104d2 0x52c0af815d02b2)) (q (w 0x137232bc68b0cae 0x1d9622d843d03b6 0xce22b6c56d0639 0x21de21d843d0062) (w 0x11ca43cc45309ad 0x118a43dc1ed06ae 0x1e6420d487d83be 0x15bc18e487f879a)))) (q (q (q (w 0x11f6106847c8adf 0x1142440c5c50999 0x72e21984370396 0x177a219c7bf0841) (w 0x57c0ae867f04d2 0x177e070829e88a3 0x195c228819108c9 0x111425344518d16)) (q (w 0x100420d46578472 0x221622984a49107 0x51a3bcc2c50ef1 0xcb41c3488780ea) (w 0x222e15c83089113 0x2236156802d0555 0x1f1603a87c5028d 0x1f4a447c2d309b5))) (q (q (w 0x61414147d3816e 0x6ee0c081ba8507 0x131a262c42f0989 0x61414044c7885e) (w 0x8060c182008503 0x130a0e0c1810381 0x10ac23144c3885e 0x119e215846688c7)) (q (w 0x205a249c42d0925 0x10bc40348178602 0x1136213844c900f 0xd6219bc315066d) (w 0x5fc0f74359862e 0x7be213844e82ff 0x6920d3c17d034d 0xc5419a417d82fa))))))) (q (q (q (q (q (q (w 0xcd6072885e834b 0x219a0c6c18d0f4d 0x13d4001444f87b2 0x13de27b800289eb) (w 0xa277c4ef0005 0x13cc00144f189e2 0x13ce29681888007 0x622296c52f0311)) (q (w 0x14cc0c4452f8a62 0xc762b5831c8313 0xdb62e8857906d9 0x143a28bc5c70a2d) (w 0x167428c450f8b72 0x144e2b385128a33 0x15ca28dc5670a35 0x173428e45318b9a))) (q (q (w 0x14ce2e685368a3b 0x13ba29bc5cd0a75 0x173c29644ef8b9e 0xc762e7831c8a5b) (w 0x15b2278c5c109e1 0x16c4284453b8b82 0xe2d880028a13 0x1432297c5b10a5d)) (q (w 0x164427a450d8b22 0x159e2c8856e89eb 0x14e2285c55b0a15 0x156c27b45398ab6) (w 0x6060c0801089ef 0x420c7c18f0021 0x5ec0084187830e 0x60e0c1801082f7)))) (q (q (q (w 0x420c2c1850021 0x18dc008455b8cde 0x15b633880108ad7 0x422b7c6730021) (w 0x19d400845738c3a 0x462ee80108af3 0x672004c0090339 0x3c0ce400d801a)) (q (w 0x6761dc8806801f 0x212a1dcc15d1091 0x240c2459182b2 0x1e1c1e5459d801a) (w 0x1cdc26945b189a2 0x1f0c0a345b98a4a 0x13da2e3c3890b83 0x17360a480df01b6))) (q (q (w 0x134a2e7c7e30939 0x1f422e8c3090e72 0x1776006800f0012 0xe5c2e0c5c10709) (w 0x6e43e8461d80ea 0x19be07087ce8c6f 0x17722d8c0d70b61 0x19c634582dd05c6)) (q (w 0x602339c47908dd 0xaf42d846758052 0x3540aa88508b63 0x16dc268473987b6) (w 0x1e9e2c185c30f0f 0x201e14f84b109a1 0x2102424c47f09d1 0x149439487370aba))))) (q (q (q (q (w 0x217e25d84e29097 0x127a433c483094d 0xbd227ec30909fa 0x1a2c2ee489184ee) (w 0x7600e83368bbb 0x1e2a0eac1d50899 0x734267478b8776 0xbd20e6c44b093e)) (q (w 0x133e262844b8526 0x1292449c2690621 0x129a44ac3470686 0xe0a44bc4a9069a) (w 0x12aa00ec385003a 0xd841c1489984d2 0x6427b436186ce 0x661c38383008e))) (q (q (w 0x75626681d509a1 0x101e29d858f080d 0x14ee240835b08dd 0xe1c1c1804706b1) (w 0x127c1b4847c808f 0x16b21b4c4470932 0x1dac20e447d89f2 0x16b601f84ea8b1f)) (q (w 0x110431bc7df0c6d 0x134426682b3088a 0xf2425687469137 0x164c2cb85830e6e) (w 0x227e3ca84e8913b 0x139417a82930bb9 0x11cc22081d903ee 0xfd422a8897112a)))) (q (q (q (w 0x11fc274879507e6 0x225633e86930d16 0x187c3b8879f1079 0x1d140a581530cfe) (w 0x16dc34948a18842 0x49c1af83fe9147 0x19f4451889a914b 0xffc23682f6914f)) (q (w 0x19ec070885d09d2 0x19f44528693114e 0x11c00c8576914f 0xf241e683610756) (w 0x160c39b88a7065a 0x164c2cb852b0f76 0x1a0420088a10b3e 0xe4c33e86930caa))) (q (q (w 0xacc31b82ae8033 0x384256867b09a2 0xcb443f83c9019e 0x14ac33e88a5114e) (w 0x1cdc2c985830b3e 0x10ea31bc41b0b2e 0x126417b844508d6 0x133c27248a788f2)) (q (w 0x133e33e8693114e 0xacc15687d30219 0x384256867b09a2 0xd2443f83c9019e) (w 0xfd4267832d068a 0x18dc20487950822 0x165c2c187e30e6e 0x6420d85930b32)))))) (q (q (q (q (q (w 0x1f9434286910d16 0x1a3c1c986390d26 0x11ec1b64019912a 0x464279840500be) (w 0x13443ce85210582 0xea42758003039a 0xe0402184ad0756 0x1f8c39b81490796)) (q (w 0x16542cb852b0b06 0xccc2cf85930b32 0x20ec4298421065e 0xe1c980d502b2) (w 0xbe42118277096d 0x228c44d81ff08ee 0xf24070832d0cf6 0x160c2df87370796))) (q (q (w 0xfec45085930b2e 0x641d383f107f2 0x1a3c1c980030c02 0x19543408689112a) (w 0x1a4c3f286850d22 0x13a200cc6390cfa 0x11fc02fc46f07e6 0x10941c9868f039b)) (q (w 0x11bc1ab88288583 0x22821a4c47f08a2 0x2274300841b0802 0xb041a4868f0006) (w 0x6434684250662 0x195434086890c72 0x1a4c3f286850d22 0x12b41e540038cfa)))) (q (q (q (w 0xb061fb82f48033 0xd1e22183470879 0x1d821a4c54b0289 0xbda1b6c34b069e) (w 0xfc60ff8381823e 0x13a21fcc1f705ed 0xc34343fb890a 0x44405980cc8007)) (q (w 0x102c1954423821e 0x15d43ce440f881e 0x11743b04451808e 0x11ee1c583930d1e) (w 0x6ea25bc2d30619 0xc621e843b0062 0xac4157828f0505 0x14860ff82f6899f))) (q (q (w 0xeae1d580db079d 0x21da2cac45d0655 0xcaa2dfc43b068a 0x1a261f4863787ce) (w 0x44c0ac80d510a5 0xedc1f383ff0c02 0xb9418943b787a2 0xeec1b987248d23)) (q (w 0x1c9624384e886e7 0x13623f2c2e509b9 0x72a43fc4bd059a 0x21320e5c5670b56) (w 0x12f427345ab86b6 0xcb42278684909b 0x180433d84410cfe 0xb9c16b81db0ce2))))) (q (q (q (q (w 0x21342ee845b09ba 0x212434783930e4a 0x19ec1ec8864912b 0x177417382d70c02) (w 0x11cc17a81f704ee 0x100415983f307ea 0xa5427086850006 0x1e5422c84dd09ae)) (q (w 0x2196001868b112a 0x19fc300844f0cf5 0x19c633882e705ae 0x137423085ab0655) (w 0xe4c338868b1026 0x212434786850662 0x1774432868d084a 0xc3438725109a))) (q (q (w 0xa0244ac6930cfa 0xbcc44dc2f7017a 0x117424c868e913b 0x19c42ee48a1888a) (w 0x12f4270847503ee 0xd8c45084d709ba 0x1fc27b8577008e 0xe1c1d5835700f6)) (q (w 0x195434083310706 0x160c3dd88650d1a 0x107c2cc87e30b26 0x11ec208861f02a6) (w 0x1004001868b0f2a 0x219421288950d0a 0x1a4c33e86390d0e 0x35429e8852808f)))) (q (q (q (w 0xcac1f4860102b2 0x1214234846b076e 0xe4c27483d10d16 0x212422d868f0b7e) (w 0xc42687250bba 0x35441d43638d0a 0xfec31b438382b2 0xe4c1c1860107d2)) (q (w 0x1a3419888490d1e 0xc345868506c6 0x7dc239436387a2 0x229c2ee83f30757) (w 0xa8c33d887f035e 0x12d43468441033e 0x1f8c1e5833110ba 0xe0c29585510b06))) (q (q (w 0x167c2c9859901aa 0x106c34786010d0a 0xdb41a283e9069e 0xd8c200879508f6) (w 0x1a4c33e804707a2 0xc34586870c72 0x11e1c588388007 0x13721a2c27905e9)) (q (w 0xede22d836385ae 0x129c20dc1e109b9 0x1d82234c47f08be 0xbc3f8447b888a) (w 0x18063b584208b7f 0xcaa30fc48d09c9 0x12ec40f46378902 0x12ec19546558642)))))))) (q (q (q (q (q (q (q (w 0x120c13084a88ce3 0x1e5442f832a8cfb 0x51c08b85cc8d17 0x1a362cd849c8b9b) (w 0x204c195468f883e 0x33c0a448138f2a 0x21762e2841c903f 0xa7a42fc113028d)) (q (w 0x3840a444b18962 0x225620884e690cb 0x11fc1b6878b0655 0x12642cd842086db) (w 0x1e2e1eb84208933 0x13a2440c8810841 0xb9c26e48a18916 0x166c24f48a388b6))) (q (q (w 0x522453c39d104e 0xc34148a981aa 0x22ae25e84da8007 0x22b6271837309ad) (w 0x1372457c0d3106d 0x8e418648b185c6 0x13641de84c69167 0xe743468826916b)) (q (w 0x22de0fc82f68d1b 0x1aa245cc1ed0449 0x167c20f48bb858a 0x22fe0fd82f8917b) (w 0x622460c769104d 0x196a461c23b047a 0x196e351800f001a 0x196a462c12305ed)))) (q (q (q (w 0x21411a465b8012 0x23260fd82f6918f 0x1f22465c42508ed 0x96c11a47c981aa) (w 0x1ef63de8384919b 0xfb61f6832107dd 0xc4a1f7c6a30cb5 0xc3a32dc26305c2)) (q (w 0x97418846a385b6 0x234608d813a919f 0x174612084470ba1 0xbca469c1ab0461) (w 0x107246ac2f7017a 0xb841f748d78b26 0x58c30d48d985b6 0x236e0cf822682c7))) (q (q (w 0xa4c14048dd8a02 0x238623c849c91bf 0x110c222819f09d9 0x93c232443b8876) (w 0x140411248e38322 0x151411348e583da 0xdbe1b783a48a8b 0x6123bec77d0611)) (q (w 0x8143f948e78176 0x23ae0da82ae91d3 0x23b60c18181046d 0xab23bec2b90ef9) (w 0x7b413948ef8506 0x1ddc11182738546 0x1f7438748f18e7e 0x222e120888a91e7))))) (q (q (q (q (w 0x23d6014802b0885 0x1c0a472c8e50b3d 0x114c21e48f78346 0x23ee1c5883e91f3) (w 0xbca47ec49109d1 0x1f8431b48ff8502 0x240622e84a48c6f 0x240e238837108ed)) (q (w 0x178c31e83970f89 0x2042ec47c58d62 0x1cc2f4490580ee 0x127a482c9050c86) (w 0xe4c24c4907872e 0x23de47b869e8933 0x1ef61c987bd0841 0xf2a484c2410f9d))) (q (q (w 0x126435a490b81c2 0x20da24cc6b10d7a 0xe4c1c2490d81c2 0x1c541988388921f) (w 0x20431f49118dda 0x100427449138d8a 0x2248bc479122b 0x167248cc2510496)) (q (w 0x197a48dc2510496 0x197e35c800d0012 0x240c181810461 0x15433a491d801a) (w 0x197a33ac2330462 0xa04178465f801e 0x247e46a867485e3 0xbda48ec00f1239)))) (q (q (q (w 0x24860f8891f923e 0x192c004800d0ad5 0x1312491c64b001e 0x13a4492c4e50782) (w 0x340078662924f 0x1342494c6cd0012 0xa94174485d90ba 0xce2495c1db051e)) (q (w 0xcc4363492d868e 0x76c118492f8d9e 0x2494392493183c2 0x20442624925890e) (w 0x24ce0f982369023 0x7cc49ac48708e1 0x24e60f882f6926f 0x130a49dc28f05e5))) (q (q (w 0xe7437644c39022 0x1eec1c24811872a 0x24fe23f84a6927b 0x24ea4a0c3950841) (w 0xde4036494383f6 0x11da4a2c1370276 0x10ac43b494783f6 0x24c243bc4290646)) (q (w 0xb8c189494983f6 0x25360fd82309297 0x1a324a1c943061d 0xe8a4a7c3e302ce) (w 0xdd61ba834d0942 0x239c013802d0469 0x254615782ab0943 0x136426d834f10f9)))))) (q (q (q (q (q (w 0xc8443e84dc92a7 0x25564a984c7077a 0xa4c421805b05e9 0x85410c823080b7) (w 0x25661c9841e92af 0x16643f1880d0939 0x5c01b495b8842 0x2542108387067e)) (q (w 0x114c253495d872a 0x258625e84e492bf 0xdcc3b0496388fe 0x259622f864b08d2) (w 0x21224b3c2e30619 0x258e4b1892312ca 0xcaa4b2c47f09c9 0x8e439849698742))) (q (q (w 0x25ae1a784668e63 0x19422d8c3db0b61 0x25b61e883d709ba 0x25be35483db0c05) (w 0x183a4b8c2d309b9 0x1c1a4b9c3d707b6 0x25d64b9861707b2 0x25de37983e30c19)) (q (w 0x1b8a4bac9750dfa 0xaaa4bcc60b07b2 0x92c186497b8526 0x25fe02b823092fb) (w 0xabc15580bb0505 0x25fe4bf82348507 0x1444c0c37b00d9 0x14609d814109d2)))) (q (q (q (w 0xe54112887b0709 0x18e42ec8643120a 0x99412f89228283 0xb8c16e89228c73) (w 0x13641de863690f7 0x77c11a43bd89ba 0x9f417a463783ca 0xf4426e897484fb)) (q (w 0x10ac1f584d69307 0xc8e191842f0652 0xbd417b81f911cd 0x12fe25f832a930b) (w 0x10824c3c0c50221 0xb7c4c349898726 0xc941f5498b8d12 0x10ac43e498d863e))) (q (q (w 0x236616888d890fb 0x196a4c7c16f0d45 0x25cc4bb499182e6 0x1676007859c92e7) (w 0x19524bbc1971249 0xf641c143298652 0x19563ee89528707 0x3aa4a9c19b1315)) (q (w 0xfea074c0e9000e 0x66447140eb881a 0x3a60b980e891c7 0x262e38481530c65) (w 0xc3232fc6b90cbd 0xe542fc46b98592 0xe5431449938de2 0xcc421a49958bae))))) (q (q (q (q (w 0xb3c16485dc932f 0x10ac21684a68bbb 0x1bc419887189333 0x6d40d484649337) (w 0xabc0da865488cb 0x10f41a38466933b 0x268619687ca933f 0x1c7a4d1c3930c8d)) (q (w 0x8024d2c719088e 0x176238846f00ba 0xa0a0f7c47d03dd 0xe5c372447d83b2) (w 0x240c24949a78bda 0x3c476490388e2 0x94448c800d1353 0x3c2bc49198496))) (q (q (w 0x26ae3878009001a 0x1d0a496c92d0885 0x7cc11849ad8972 0xdee1bd806e935f) (w 0x25c24d8c25f096d 0x2e417a49b3916a 0x26de23584a6936b 0x187a4dcc48d09d1)) (q (w 0xbca30fc48d0986 0x3c0c349bb842a 0x26f62148009001a 0x6024dfc2790b39) (w 0x14bc2ac49c1801e 0x137e22284de8a5f 0x247a2acc2510619 0x45427b49c383f6)))) (q (q (q (w 0x21411b49c5822e 0x97413189be938f 0x6b44df82ac9393 0x24ec44e49cb805a) (w 0x273e072810c939b 0x27460148027055d 0xd361a6834b09b9 0x8da263c279098d)) (q (w 0x86423849d38366 0x90c2ec49039206 0x275e0da82aa93ab 0xab415781af137d) (w 0x276e1c5838693b3 0x13724eec3310c85 0x35c276486f90de 0x26f2276c2bd07b6))) (q (q (w 0x26f24efc93b1262 0x17fa4f0c2cd05ae 0x24308800d001e 0x74c3b745ff8c22) (w 0xc2420f836b041e 0x164c0498095060e 0xf541e9850f0aba 0x221c1dc85270e52)) (q (w 0x1dba308c075072a 0x83c0e9833f07a6 0xc243a2841f06d6 0x164c0498095060e) (w 0x149c394850f0aba 0xb540d482ae867f 0x3c004818286d7 0x34004866693c7))))))) (q (q (q (q (q (q (w 0xe924f2c6e9001e 0x279e25384ab0916 0x27a637581a30d35 0x5d24f5c27b0555) (w 0x1ff24f6c2af01ca 0x3c00680090306 0x259421784bd137a 0x21a6186825f10d2)) (q (w 0x6140c182f30cbd 0x27be43482dd05c6 0xb744f787a10011 0x27be23f886905c6) (w 0x11fc4f787a10019 0x27be43482dd05c6 0x11fc4f787a1001d 0x1e8643482e305ba))) (q (q (w 0x21a427284d5127d 0x135623f87a104be 0x1e8607080d30c19 0x3400780090cd9) (w 0x18f406a86b290d3 0x35434e49ef8c0a 0x17b23d0c7a10c06 0x424f8c15502b2)) (q (w 0x1c0443449f3801a 0x1ebe3d7822490d3 0x3400780090ad9 0x68c38b470b8e16) (w 0x2043a549f58d52 0x2041c449f792b2 0xa824fdc33113f3 0x11447449fd81c2)))) (q (q (q (w 0x24d2022c2270446 0x904183493583ee 0x28064e582ae93ff 0x602458c45b1161) (w 0xab4016805b136a 0x280e14982950556 0x1ad2502c0810fad 0xbcc35a4a079406)) (q (w 0x149c2a0822503da 0x1b9407080810292 0x1a1c14986470de6 0xc3c0a58a070d3e) (w 0x282614a830d0472 0x2422505c5411171 0x18b4040870502a2 0x48c32386e51092))) (q (q (w 0x1b24343870907ea 0x14a414982f51412 0x1a1e35a8a09140e 0x1a1e34384bd0e11) (w 0x242611f80730f9d 0x1a1c32380e10de5 0x135a343ca070d3e 0x1b42215c42f0856)) (q (w 0xc42390c8190e42 0xa94118481984ae 0xb9c4f24a0785e6 0xcc41c34a0d85be) (w 0x255e0da8956941f 0x2312508c0730c89 0x94c3354a1383f6 0xd7c23b4a15849a))))) (q (q (q (q (w 0xf7e1ef8858942f 0x21660dc80e5055d 0x1ea208dc11b0ecd 0x40bf4a1983fe) (w 0x20c3ea417f834e 0x23d647a892c8fab 0x19aa50dc45309b1 0x11ca50ec255049e)) (q (w 0x241a240c48106b6 0x67c1514247848e 0x28860388234943f 0x1ed2511c0dd09d5) (w 0x115c49f4a25851e 0x127448b841e944f 0x15842b187e30ed2 0x28a61ee8570922f))) (q (q (w 0x19aa515c8970f29 0x1a2426e4a2d897a 0x122e173848b08be 0x135a517c0c30275) (w 0x11743f0889709c2 0x1d061c987408fc3 0x522518c45909b9 0x3645114a338536)) (q (w 0x28d616e830e9447 0x13d251bc835101d 0x12a251cc07d00f2 0x1e843224a3b88fe) (w 0x28fe3ac8224947b 0x290616682d70cd5 0xf9618e858d07c9 0x1636108821908e5)))) (q (q (q (w 0x12a4255848f0b29 0xe7e1cf8968891f 0x236c1574595891e 0x1cac2ae80cf0e7e) (w 0x99c130866a91b7 0xaac4bf84a092d3 0x2552250c1b511d6 0x13924aac6550526)) (q (w 0x25fc4a84a43852a 0x291644b889e92a3 0x1d9a523c53b0d15 0xd3c26d4a4981c6) (w 0x118e43f84bd08c6 0x10d243fc3a1101d 0xe842554a4b833e 0xfa426e445588aa))) (q (q (w 0xa0a526c2d908b2 0x33c1574a4f8352 0x129a528c149033e 0x96443843bd877a) (w 0xc12529c2d308a6 0xf5c38f4a558576 0x296603a886494af 0x243252dc1fb0465)) (q (w 0x1aac32982bb1122 0x1c7c09180710daa 0x26064c0813e94bb 0x5e40a58a5d14b5) (w 0x297e3aa822494bb 0x8fc15d80730cdd 0x1c7c36a86ab0ca6 0x52c52e80030cdf)))))) (q (q (q (q (q (w 0x29863a5842094bb 0x3843e780750de1 0x1b5435586530576 0x52c52e871f0472) (w 0x7b40cf822094bb 0x44c06782f7055e 0x140429581470292 0x29960d9895094c7)) (q (w 0xe063b681f90701 0x264c2104a6594ca 0x29a6531859f14cf 0x29940018073047e) (w 0x29963ef86d50ca6 0xe063ef85230701 0x9ac535c21105ed 0x194c0398a6894db))) (q (q (w 0x29941c080030472 0x297452bca570703 0x29962fc814b02f2 0x281a52eca5d0bf1) (w 0x29a648e8a0783e2 0x2400681810561 0x158a537c9bf001e 0x93c184871d1182)) (q (w 0x1c4c1598a690472 0xe2c53684aa9183 0x108408984450e3a 0x1da40a384d3104e) (w 0x157c2b187290e6e 0x8fc03983090aba 0x194c53788c10006 0xacc0a583d70e26)))) (q (q (q (w 0x29a60f888c49183 0x29c617b8213027d 0x157439481470226 0xc11f80730612) (w 0x230432889ab14d2 0x1b540bc82b30296 0xf5c1ca86ee94d3 0x29a2539c41d083e)) (q (w 0xb2c16a810101f6 0x29762fc8a6514ba 0x21cc20e81310609 0x1ddc27f87690aba) (w 0x12ac38e4a658a9e 0xc2422284970472 0xe2c39b855d09a6 0x51442985250e52))) (q (q (w 0xa7c13b8735092f 0xaec39ac0e114ca 0xf5c35586330ca6 0x52c53ac71f14d3) (w 0x13d253bca5d02da 0x51c06f80db022e 0x147c08c4a798292 0x20437744f189e2)) (q (w 0x29dc36a451f90ca 0xab4177823294ef 0x5140a380cf00e2 0x1d641144a7b8226) (w 0x33c0f687598292 0xaac15682f9033e 0x29fe10a82f694fb 0x1db419a83f9137d))))) (q (q (q (q (w 0x1c4c3ef82f50a42 0xf7c1c887be9503 0x6e446547bf865e 0x39415682af05de) (w 0x2a0409383fd0eda 0x29de53b88cb8fbe 0x1b541eb82b30e69 0x29fc25447358c66)) (q (w 0x28e43f786929503 0x8e40e880710312 0xc240a384d305f6 0x15942958737060a) (w 0x1c44370859f0b2e 0x51a3f7c2030cee 0x12ac03d84450b72 0x15c438e84f704c2))) (q (q (w 0xe2c37883910726 0x10742108403080a 0x125c06f80db0fde 0xb2c53783f90226) (w 0x194c39a86ab05aa 0x1b5438986770c66 0xacc1eb86e10e22 0x3ec2dcc71f092f)) (q (w 0x29740b68a770e6b 0x1a9a3f7c7090296 0x1a6a52ec3ef08be 0xf3a53bc5e1072a) (w 0xa541c3150632 0x1c40cf821f046a 0xeb41ff4a858472 0x24140fd8002950f)))) (q (q (q (w 0x1ca41e888d69513 0x384427887291af 0x1674193806c909f 0xbdc09f821300a6) (w 0xbfe29782fe864f 0x137422282470f81 0x164c507842107a2 0x149c39487e30afa)) (q (w 0x1bc44c9807510ca 0x5b42fc87ef0296 0xbd2297c6ab0ca6 0xb7c1738101064e) (w 0x5b43f781230a5e 0x255412789be8203 0xabc53d88eb0352 0x51403980cf0006))) (q (q (w 0xc9e08987dd028e 0xabc0ef8a71137d 0x136c26c80fd0206 0x22081c2d90fba) (w 0x4fa297c33514e2 0x1caa538c2f700a6 0x29c43b64a7b80e6 0x40c26380c70a5e)) (q (w 0xb643ef87dd04f2 0x1fbc080812305ea 0x40e24484728203 0x1372244c3d10219) (w 0x10744ac83d10f82 0xf4c19881ca8a5f 0x25642978391071a 0x1b842648349083a))))))))) (q (q (q (q (q (q (q (q (w 0xcc43e041cb8e22 0x29c642983cd0726 0x214c0d183930f81 0x13644e383d10006) (w 0xa8c149819f09b6 0x44c13b82ef0502 0x12cc1e74a8b8d56 0x72e29781cb0662)) (q (w 0x8e412087c103d5 0x8a4112819f0346 0x7dc00186790102 0x150417981ed03f6) (w 0x44c35588730a4e 0xf4453844b38de2 0xef2538c4db09b2 0x68c11c871d0f82))) (q (q (w 0x20411482250482 0x210c0f681fb0006 0xe454584b314e2 0x49c09286f10eda) (w 0x149c27d85850a82 0x1aac07088730a4a 0x44c3f7814b0fba 0x1c62538c10102f2)) (q (w 0x9040d1871d12be 0xbcc0f882150006 0x15744fe83090472 0x1494394827709f6) (w 0x1aac33c8873109e 0x29c415982df05ce 0x194c08987ef0296 0x167c542886a909f)))) (q (q (q (w 0x136c1e8841d0f62 0xa3d8c2770526 0x2092435c0811272 0x20dc412c5270606) (w 0x7ec00180810292 0x271a49cc2f703da 0x118426e49c783f6 0x16ba546c32b14e3)) (q (w 0x21ac3784a8f833e 0x20944324a91921a 0x20960708081106e 0x2a4e13b80e11271) (w 0x14bc4ac81a30491 0x1ca427d85930546 0x219439585470a4a 0x1c44101886b0a5a))) (q (q (w 0x21ba101c0e10cee 0x1c74394845f0b26 0xc04089f710ca 0x80c33c82f703f6) (w 0x2a4c40082b7056a 0x22c07082f504ee 0x92644889388407 0x1ec426d88d710c9)) (q (w 0xbd4297c0e10526 0x38437882030492 0xf541c8883a8407 0x230c3954249865e) (w 0xbdc0fd80030102 0x9dc5498801056a 0x38433b871105ea 0x101437882490ace))))) (q (q (q (q (w 0x1c4437082030806 0x2a42197c0e10c66 0xb9c17a867904ee 0x5e419782b305be) (w 0x40442786ab0296 0x273a2a3c6530fde 0x131c1e281850072 0xf1616c87df09b6)) (q (w 0x1ec60cf80490451 0xab407281270ed9 0x1092400c2d90fbe 0xff423b876d10b2) (w 0x1f7c40082ef024e 0x7dc081480185b2 0x1a244df835b0207 0x5e43b683c5066a))) (q (q (w 0x1f7c40082f50a42 0x4042a382d90fba 0x1d2443241018fde 0x151e1ca8075083e) (w 0x287a080c1010da9 0x8fc53d474989f6 0x40608087088fdf 0x21923a4c7490a49)) (q (w 0xf5c2fb480180e2 0x18c44ca878a909f 0x1c7c4c9878a8c63 0x17a41c985f490d7) (w 0x90c3e048119022 0xccc4ae844102fa 0x67c0e38719065a 0x164c1518a0f070e)))) (q (q (q (w 0x14e427d850f0afa 0x149429387290a16 0x243420184050ae2 0x1d42a3824910ca) (w 0x17e4378899301c2 0x1b8438886330d56 0x1bc20bec0ef04ee 0x142e35585f90a8e)) (q (w 0xa14106824509f1 0x1f0433c8855093e 0xf443f288b1088a 0x164c50784210e32) (w 0x149c39487e30afa 0x1d412488650ae2 0x264c201840501c2 0x18cc35585f90de2))) (q (q (w 0x142c37087110cee 0x5bc0a5817d0f56 0x5f632982e502e6 0x21944398a890a79) (w 0x2964378420d8296 0x167c29586ab0bf2 0x5f4329814b10d6 0x117c4df417d82e6)) (q (w 0x29ac18642459362 0x16e02d800c8a1f 0x143c06789d90e31 0xc9c29cc149141e) (w 0x167c2c9852b0f76 0x2552193c0750fba 0x22943b689ed0372 0x1f9444782451016)))))) (q (q (q (q (q (w 0x264c193842107a2 0x5bc0a585f90de2 0xb443ee87df02e6 0x1db20dcc10102fa) (w 0x1f9444781df00b6 0xaac3d580fd01ca 0x1f7c3ee81b9055a 0x16e080817d05a2)) (q (w 0x25f43ed89191239 0x6e603880730006 0x14ac3dd81130a71 0x264c2cf85930772) (w 0x6e41eb886b0de2 0x9e438985f90e3e 0xbe40fc81808373 0x51448281130006))) (q (q (w 0x21ac2cf852b0292 0x39415680cf0556 0x52c02d81b9055a 0x5f416887df02e6) (w 0x1c6a02dc6530202 0x7b4431410187ae 0x27ec114843706ae 0x1c22193c1a30662)) (q (w 0x116c220405b80b6 0x10040a5850a8a73 0x2a14432450b80b6 0x15262a4829e8a8f) (w 0x3841eb82bb0e9d 0x1d3e36a86ab0e3e 0x52c36a82030d55 0x16c28583f50802)))) (q (q (q (w 0x10040a5874f0407 0x142e329827700b6 0x1b523a7c13505e9 0x1d3c0a5820314ea) (w 0x80e329805b0a16 0x19e2285c1f707dd 0x9dc1fa86ab1522 0xb7c159805b0296)) (q (w 0xbd23a7c20305ce 0x16c3a787db87ea 0x1074039884e8e9f 0x153c11a87690006) (w 0x384486829f00e2 0x19bc4a68002909f 0x52c0b6884f0bc2 0x9dc159805b0802))) (q (q (w 0xa3c17481e11256 0x5e2174c2030e9e 0x3ec0a582e90b72 0x1f6c329874f0406) (w 0xf04263420380b6 0x77c0fb89be85d3 0x136c26c80fd055e 0xba426482d911e6)) (q (w 0x16c09a82f70406 0x213e52b85f88e9f 0x218e0b682030296 0x1b542fc88c10e3d) (w 0x1d3c43180fb05aa 0x1d3e101827902da 0xabc0ef8103137d 0x132447984d901fa))))) (q (q (q (q (w 0xb6426d83bb082a 0x1d3c1f9820305d2 0x232c101410380b6 0x1d3c0bc814b0e6a) (w 0x40e02d87db0206 0x91415789d910f9 0x13643ee80fd07d2 0x194a101c2d109b6)) (q (w 0x52c17482030372 0x16c1fa850f02e6 0xbd4081817d05a2 0x16e384805b07ea) (w 0x13641dd834f07d5 0x204486410389b6 0x1d3445d860282fb 0x1d3440d86068373))) (q (q (w 0x1e8406b85fc8407 0xba60408148848b 0x344f143bb81aa 0x12f416f84da882b) (w 0x4fc242806c8e6b 0xa0410a800b0186 0x2ec086406d89d2 0x20b425d82810fa6)) (q (w 0x1d3639a803b05ce 0x1d3e21587350b3a 0x206e01d82e70219 0x218e2728293124d) (w 0x107243ec2050449 0x1cdc3b484d1100a 0x1f9a402c55f0ac6 0x8fc2b28a630566)))) (q (q (q (w 0x22c623f871a9123 0xc2245dc3350011 0x151e2b2852b0a8e 0x230616a82cb14dd) (w 0xab246bca0309c9 0x100442e48c19182 0x24ae27284e90972 0xbd245cc8b905e5)) (q (w 0x48c426806d80da 0x24e60bc88c50822 0x226e0cb82151135 0x121c24286890e9d) (w 0x253602d816d085a 0x1e544cac35b07fd 0xfa408387dd0d12 0x49405f83f90e9e))) (q (q (w 0x5b44a689610502 0x29a083c05b1272 0x1e34013837503ca 0xb9c01d881b09ba) (w 0x105425d80cd0d12 0x4941bd884d09ce 0xbcc17a87ad07ea 0xdd624289bb085a)) (q (w 0x41c02d893902da 0x1e363ed84e88e9f 0x1f6e22f8267094d 0x206e4de841508e1) (w 0x16c083874f0f19 0x9041c9895a820f 0xf4c202876e8e9f 0xad415b82fd07aa))))))) (q (q (q (q (q (q (w 0x1d5c183842112b2 0x16f42dd85650ed2 0x193c1208393093a 0x18d423c89bb12c6) (w 0x107a3b7c6490c82 0x10040f6894d8f5e 0x29124adc4e905ee 0x26c653f82f70422)) (q (w 0x26e23edc48b0fb5 0x278e4d889cf87ea 0x213439a83e90f29 0x295e53f8926943f) (w 0x67452cc46d07fd 0x48c27382f509d2 0x242a0cec8c50822 0xa7c2a3858b096a))) (q (q (w 0xaec1eb8a650542 0x1a6c377862901c2 0x147c32845478c86 0x173c293451f8d52) (w 0x147c12083930b9f 0xaec39e4a658e36 0x1d3c32786a710e6 0x44c1fa85b707ae)) (q (w 0xe4c48b87568e7b 0x5f4327474f8482 0x8920bec2bb0e9e 0x9041c984cb0e7e) (w 0x5f431d86a70102 0xbdc17a81ed04ee 0x11e4532817d8e7a 0xc2a384cb88fe)))) (q (q (q (w 0x24544fb4a65833a 0x1aa4328871b01c2 0x27d20bec54702fa 0x9dc3ca82a310fe) (w 0x1aa4387878d09d2 0x147c070852509f6 0x24aa28fc6a90ca2 0x133248ac3d70576)) (q (w 0x140439b82250cae 0xbdc2cf859703da 0x10041fa84b9083a 0x20432bc4e909ca) (w 0x147c1eb89150c76 0x52c532817d0a8e 0x752535c19d0006 0xe3418e85a9095a))) (q (q (w 0x10741d783310726 0x164c48583cd0842 0x149439487370b0a 0x38443287bf07ae) (w 0x1b1448986d30d2e 0x29ac36586c30c7e 0x1e320eac0030296 0x90418ec70508fe)) (q (w 0x38441b87cf04ee 0x1b9434f85290102 0x5e40ea86470d92 0x16c0a58107033a) (w 0x202c52c41078006 0x104409184e709d2 0x11844f241d5918a 0x12ec24284870656))))) (q (q (q (q (w 0x1f7439a84dd09b6 0x60409383fe94d7 0xdc413c859d035a 0xabc3ca83ad0922) (w 0xfa41f38689055a 0x1f7c3ee8a6b01fa 0x904436437185b2 0xf9c45d856e87cf)) (q (w 0x51c42685270fc6 0x1f7408983f5024e 0x21b604082d90fbe 0x9041f38a630b79) (w 0x202c1ff48bb8102 0x22ec0ff856e94d7 0xbd413c859d066a 0x1f7c3ee886d05ee))) (q (q (w 0x19c2436c47905b2 0x137426d892308c2 0x21b424286890e6a 0x11fc16c87dd090e) (w 0xdc6001814b06e2 0x26fc07281f511cd 0x137401e8461021a 0xb643ee86890656)) (q (w 0x10341e082f7019a 0x13a4272878d07ea 0xb643ef81d5019b 0xd7c239486d92c2) (w 0x2a160c082aa94f7 0x21b2544c009001a 0x394500437186e2 0x198a500c2d90fba)))) (q (q (q (w 0x121c5008a919432 0xdc443682d90fbe 0x21b650c866c86e3 0x280616c87df1402) (w 0x28040cb84870199 0xc1a066c2d90fbe 0xdc406648db91b6 0xb643ef81d502f2)) (q (w 0x1672066c05b020e 0xdc63d182f514ae 0x61401c89d1014d 0x86426283210746) (w 0x26e44dd821b0922 0x13a427387df032e 0x16744e5818a8437 0x124615682af04f2))) (q (q (w 0x199c45d847f0add 0x86c24880e50ad6 0xfd409384e908f2 0x199a248c7a30fbe) (w 0x22ec2b744c583fe 0x249c23c81ff0ad6 0xcd42628a0188fe 0xbd413c892706e2)) (q (w 0x1f7c001849105ee 0x13160408a7c8923 0x29f602d814b0921 0x223413c8925137d) (w 0x1f7c50c8663066a 0x6740bc8a7d0d9a 0x29f6083805b019a 0xdc41fa81270435)))))) (q (q (q (q (q (w 0x21b210dc1970322 0xa5a549c869066a 0x9e434382ad01ea 0x29f43ef821b1526) (w 0x3340ce8179020e 0xfd439240f580b6 0x86e3d1837114de 0x3d407d82d50596)) (q (w 0x33602d8107019a 0x3d64ac859b10a9 0x1bea07dc0cd0dfd 0x2532083c2410b2a) (w 0x166e00188110e42 0x1dae4ac876b0ead 0x21562ce841505f1 0x14ac3f38a33044d))) (q (q (w 0x253611f85650a02 0x217a19dc33b07c9 0x7b42cf82f70a56 0xf96408859b083e) (w 0x3ea2cdc5671185 0x253445e485f9272 0x81417f48bd872a 0x1b603682f69273)) (q (w 0x89416182bf1271 0x159428087e7060e 0x25660ce81789273 0x21a242fc0fb10be) (w 0x122e380848b091a 0x19aa281c5030ab9 0x1bdc50f87db13c6 0xa6c280804493c7)))) (q (q (q (w 0x27dc2cf80d901ba 0x173a022c393083e 0x4c4274814708f2 0xadc18380450802) (w 0x2043a78917056a 0x1bec022c2410726 0x1a74322862b13c6 0x1bd433486c70dc6)) (q (w 0x7dc44e40d98db2 0x5b40a580d88537 0x28ac4dc474f8de6 0xc2248bc48d04c2) (w 0xe3451445038a06 0x107c20e89c51373 0x1ca43b4814707be 0x2912514c55d0ac6))) (q (q (w 0x140c11c8a2b88fe 0x1bd436c80450df6 0x20434e86690dee 0x100c2b84a338006) (w 0x26e420e4a7d880a 0x28cc31549b9883e 0x1b1c37187910c8a 0x5b43a78a338de6)) (q (w 0x52c00180fb10be 0x100420f474f819a 0x1f7c0ea817890bf 0x3ee3a780fb05b2) (w 0x11e427483f512b5 0x1bec1c988bb0482 0x191404086ff13c6 0x52c37986c70dc6))))) (q (q (q (q (w 0x1d3c16c80cd0006 0x237415740fb81f6 0x256437f48dd8b3e 0x26e24acc0cd01f6) (w 0x298c27c859f07be 0xbf428182b30586 0x89a4dcc08105f6 0x1574514873f003e)) (q (w 0x2044dc83070e56 0x8e437b8a2a9373 0xc4f1c2410df6 0x1bd436c814b1372) (w 0x19140b6862b0cd2 0xf7c53e4a298006 0xb0c39484f90b26 0xbf40988503028e))) (q (q (w 0x29f2549c08105f6 0x2bc08b801f09ee 0x1da40a3822707be 0x15742b187290e7e) (w 0x20454983070e56 0x1ca42c983de9527 0x4c446181470ace 0x100c202808105f6)) (q (w 0x2a5e42486fa952b 0x28a42008a930482 0x5b431586450dfe 0x1b1c37186fd12b2) (w 0x1b6437a86690de6 0x334001874f0296 0x235c49340cd81f6 0x1d3e11f893881f7)))) (q (q (q (w 0xb5413387d9055d 0x23064df88c08fb3 0xcfa49cc0e10fdd 0xe5411f8909056a) (w 0x1adc2f180e110ca 0x1ad4358865d0d5e 0x52c4acc9050d2a 0x334001863d0d66)) (q (w 0x29f4229886e9453 0x68c15984f90d76 0x19743eb87cf0342 0x1aea437c6b70d5e) (w 0x29f40d1841f008e 0x8f418184f913fa 0x11435e886f0472 0x1abc32e82fb05fa))) (q (q (w 0x13ec07082490d6e 0x219439485930a4a 0xf4c43040458102 0x13e453e841d083e) (w 0xc1411d823d056a 0x15742c980450e56 0x38443282490e52 0x1abc35b86230102)) (q (w 0x1a54358863d0cba 0xc0a580458d82 0x1acc51486b502da 0x12bc2684047819a) (w 0x219448685250e6e 0x1afc04083d70576 0x1a5435a886f8d62 0x52c023863d0d66)))))))) (q (q (q (q (q (q (q (w 0x33435680cd0006 0x3f446e8744808f 0x1c9432f48dd87a2 0x1cd414181df1453) (w 0x237426e86c10822 0xe5411f82d902f2 0x178c02386b100ee 0x33431e80cd0006)) (q (w 0xe1c2e6886091bb 0x150c1e384ff0afe 0xf540408227140a 0x165435e43c787a6) (w 0x197c1e382390482 0x12ec141819f03be 0xf4426e84db0e6a 0x197416c87dd0006))) (q (q (w 0x29f21e3c6b70d5e 0x17343a2841d0722 0x15521eac4ff0ed2 0x89c17d82fd038e) (w 0x150c2b183070612 0x1aec0cf89968aab 0x1cd422284530506 0x1092430c2d909ba)) (q (w 0x7b449f87fd08a6 0x3f4157819f0452 0x8e412086bd10c2 0xf542a185a70aaa) (w 0x52c07786c1078e 0x197416c84c90532 0x5b431186b70d5e 0x1ac4001863d0102)))) (q (q (q (w 0x11c06686b311ba 0x29e2430c0cd0d6a 0x1d3c2cf48dd8a56 0x5e41ca81290e8a) (w 0x1adc32e814b0bc6 0x1d2c20e41798102 0x13e41578a7d019e 0xbf415982c3033e)) (q (w 0xc1c184822705f6 0xcc43dd89da8e97 0x111422685930956 0x14b4269841d0b52) (w 0x1efc17d8303152a 0xf5c04083d50b92 0x8f411d82410472 0x107446e859e889b))) (q (q (w 0xafc46184f914fa 0x8f435e844d060a 0x150c3a582410476 0x5b431183d50ac6) (w 0xf5c04087bf02f2 0x197435786b70d62 0xc359814b0d7e 0x1ad44308047019a)) (q (w 0x33431e4047819a 0x11ec3684047808e 0x28ec44b836e82f3 0x1ab21b7c47f08e6) (w 0x1372023c0cd008e 0x121c4de40cd88a6 0x8fc0af88da88f7 0x150452f452d80e6))))) (q (q (q (q (w 0x57c34d88650a4e 0x16a62f4823f120a 0xb643ef81d50de1 0x134c536883e8b93) (w 0xacc16a86ed0716 0xf5c1c088270e8a 0x172c2e486ef033a 0x48c2d488910b3e)) (q (w 0xc37189050bd2 0xf4c20e438182be 0xe641cd8a7d0ace 0xadc19f84f90312) (w 0x24242cf82fb05fa 0x8fc070894d0fde 0x17a4314869b10ca 0x1b5c33286e7120a))) (q (q (w 0xe04001815f0dc6 0xe6c0e980368733 0x13bc04980910a0e 0x454096811701be) (w 0x13fc0a381490a06 0x2462aa852d0a22 0x1ca42a0855d0e95 0xe6c53e85cd0a4e)) (q (w 0x4b653983d70e8a 0x74e27581d309e5 0x3bc26482d90121 0x199436b86e30532) (w 0x57c001823f0dce 0x24409686ee8123 0x18a411f88910b3e 0x199437389050bd2)))) (q (q (q (w 0xe041cc86e30dae 0x1052048c15f0006 0x1672096c2f31376 0xe063d1812d1136) (w 0x57c3ab877b13f9 0x28ec130881a8733 0xa6c40d439b88fe 0x111424f43d38702)) (q (w 0x105e1e8841709ba 0xe06426838109d1 0x1a22275c87d05fd 0x4ec09b84db06f2) (w 0x112e06282df0896 0x150415187eb0445 0x13be292852709f6 0xbf418388f10ab9))) (q (q (w 0x44c08a8a390312 0xad415b84ef10e6 0x904070815f0732 0x242c25684d0822b) (w 0x104451781d48733 0x141e09186f109df 0xdd6274828106e9 0x1ba450f83f5024a)) (q (w 0xffc003880a8b53 0x11043ca835b0fe2 0x116c1f4868909b2 0x67c0d186eb1146) (w 0x27943ed86ed022a 0x1b9c33286d707f2 0x1ba450f86e30d36 0x141c31486f10b52)))))) (q (q (q (q (q (w 0x45600180470122 0x45450685a907f1 0x24402385070de2 0x245c3ed89e4822b) (w 0x297a2e4c6e9143e 0x172437682410b52 0x45443285270a82 0x1b8c0af85070de2)) (q (w 0x11c00180910d36 0x151c0ce86f0822b 0x4560af86e3022a 0x46a283c1f505ed) (w 0x1a409e411b823e 0x4241df87d2823f 0x39444683bf821e 0x26fc17a45478072))) (q (q (w 0x1a410880a28b53 0xcd44e8800905ee 0x7523a7c3450072 0x48c37882f504fe) (w 0x1bbc10d84968ef7 0xcd42a382d90596 0x494333454781ca 0x9b405147d3824e)) (q (w 0x23044388a1b01fe 0x14c02b819309b6 0x65c13c8a0305f2 0x13641ae8a6a80a7) (w 0xd340f287950746 0x276207fc0a50146 0x1fec0a48425019e 0x57c038855509fe)))) (q (q (q (w 0x1b9c33286e90532 0xedc194842284db 0x9b407f80650d12 0x1bb44f282410076) (w 0x14c37885c90a0e 0x18a437480ef0992 0x151c3ef86670fa6 0x24408a86e30ef6)) (q (w 0x14e023800302be 0x45402984911195 0x1bc2029c15f0122 0xb5416589e514ae) (w 0x151c3e9805305b2 0x24408a86e30ef6 0x123a029c15f008e 0x102c20783e5069a))) (q (q (w 0x84c108813d0802 0x48c225800905ee 0x38435540658fba 0x57c39080918e56) (w 0x24207fc0030102 0x3fc22f83bd0472 0x57c3ee80030102 0x7b441286aa8123)) (q (w 0x24417a82f704ee 0xc04080650123 0x3fe023812302be 0x4561c3833b0e89) (w 0x9b617b8213026d 0x48c3b680c3128a 0x141c048800c8677 0x1bfc07f833b0896))))) (q (q (q (q (w 0xc0af80470fba 0xf92048c0530246 0x4f4200840f112e 0x29fc17b82130422) (w 0x17da07fc1230332 0x84e0af86a91272 0x17e219dc2bb1219 0xd7637f815f0cde)) (q (w 0x1b2048c0030122 0x48c0ce8411109a 0x38448485f080db 0x3fc1f780090747) (w 0x25121dec15f0006 0x57c3b680c301fe 0x1b409180030102 0xfbc1d1800c81ff))) (q (q (w 0x1bfc1de80ff0a0e 0xc040815f05ce 0x48c3f682b300da 0x11c036809106ba) (w 0x2aa036c0530006 0x4f4108840f069a 0xe4004806905ee 0x1db2048c7dd0246)) (q (w 0x215413685070186 0x2463ee81230122 0x1c5207fc7dd0895 0x68c0f5845b08be) (w 0x9cc114435d833e 0x297c11c824106ba 0x149429384fb0a82 0x9ce0af80e110ca)))) (q (q (q (w 0x1ca40a3804909e1 0xc1c06f80db0aba 0xd760af872d0e56 0x24401d82730d55) (w 0x1bfc091808101fe 0x243435340918006 0x9dc10882410b2a 0xbd417b8503018e)) (q (w 0x19e40af819904da 0x84408340ff8102 0x9b417b8503018e 0xb9c07f86f70cd6) (w 0x57c04882b30fda 0x24609180030102 0x10440ea80c311a1 0xaec38f40918122))) (q (q (w 0x2194394855d060a 0x243207fc08102be 0xbd452f82770606 0x219407f85270a82) (w 0xc355808102be 0x1bfc048819d0246 0x11c0368091033a 0x141c3b6406d80a6)) (q (w 0x57c03289bf0123 0x1f7c26488f30246 0x16b4008406585b2 0x2bc06f85e70bb6) (w 0x14240a3814912ba 0x154c2ab851109fe 0x167c14482c70a86 0x140c39682250b02))))))) (q (q (q (q (q (w 0xa64040815f14c6 0x8fc1f8801081ff 0x1940e1833501fe 0x20407782f703da) (w 0xb6426287df0992 0x1bfc0af80030246 0x19616c87df03aa 0xf1404481050145)) (q (w 0x1a413685070422 0x23cc3a782f7137e 0x15b2044c2d90992 0x276401f804b13f6) (w 0x147405780cf0232 0x13fc2a981470292 0x16042a18289058e 0x298c39682250a06))) (q (q (w 0x23cc14c808102be 0xf1422f88b4807f 0x8e412087e90ade 0x3bc17b81ed007e) (w 0xb6426287df0992 0xec0e1819102be 0x2941a6840e807f 0x1d9c0318057027a)) (q (w 0x22401d82f7007e 0x13140ea80650e9e 0x132416c88f30fbe 0xd14094800302be) (w 0x57c427403f8246 0x8fc2fc404b833a 0xc02582b30a06 0xc040819d02be)))) (q (q (q (w 0x1b401f819d0dfe 0x242025c053008e 0xd1438986790e9e 0x103c09e40658fbe) (w 0x1c740348a7f112e 0x8e412087130cf2 0xd14040815f0a06 0x48c0ce80650566)) (q (w 0xfc43b640658006 0x19416a83350fbe 0x1b401f804b033a 0xc1a01fc053008e) (w 0x8fc3f3833f0512 0x264c37086770e22 0x1574040815f0bf2 0x51c1c0804b8e52))) (q (q (w 0x57c040811307ea 0x24c099841e80cb 0x1da431085e114ee 0x1cb42a188250a22) (w 0x1b6040815f044a 0x14bc1d28a810b39 0xe04200840d0fc2 0x205c2f085f9104a)) (q (w 0x7b40368239047e 0x57c17a82f704ee 0x27ca044c7dd0006 0x222048c009001e) (w 0x892044c00300ca 0xbcc23f81ed0e42 0x150400184e90502 0x4940a385270096))))) (q (q (q (q (w 0x2040af811307ea 0x279a025c1930006 0x117c13984dd06a2 0x8fc40b85e10bf2) (w 0x7b403640ff8472 0x1b617a82f704ee 0x204044804b01fe 0x24342f0404b8006)) (q (w 0xbd42818277047e 0xacc173806502be 0x12e00180810096 0x167c20284030229) (w 0xe544a688bd0b02 0x1bd42f5869d0c56 0x57c077804b0db2 0xfc02980030102))) (q (q (w 0x166c112404b8992 0xa140f684050806 0x92425982f30396 0x1db407080391516) (w 0x18cc37086770e22 0x49c1fa83810d56 0x168c2c284fb024a 0x164c29385410a4a)) (q (w 0x20408981470e52 0x12ca032c00302be 0x1aac3b680e11516 0xdd4092812702be) (w 0x149427d812507ea 0x51c032803b0326 0xc0af80810226 0x196025803f00a6)))) (q (q (q (w 0xbdc17a81f70b39 0xcbc1c084010a5e 0x9dc3ee815f104a 0x22617b81ed05ea) (w 0x287c07fc50b05ed 0x2263ee80890d56 0x9040cf8a5d03d5 0x150c2aa82290472)) (q (w 0x1aac3a683d107aa 0x1a8432c86990c42 0x64c0c8803b04e6 0x1324040815f01de) (w 0x22417b81ed05ea 0xfc029800300ca 0x8544af40658096 0x9dc0d182f30e32))) (q (q (w 0x1aac33c890d13fa 0x1d5c11c83810e3a 0x1ca427d855d0612 0x44c1fa81470a4a) (w 0x243407f408982be 0x22404082f504ee 0x19415982df05ce 0x14c001808102be)) (w 0x19406c86fe80cb 0xfc001815f0096 0x97 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,1540295399897227286),(14,827042477460455760500823244872),(24,8560329705972183711912),(31,475425498787827096386751963167),(34,5050780560015760710538749846872096),(35,105564794527897),(37,5050795416808348987125625340305439),(40,76472675432724834878128272),(41,475425498787809051200641835039),(45,1135009921240342615),(46,1062973769357050028),(47,16980476130),(54,2085367427548801472375863849480820542040039455),(72,8412526040113757683728),(102,1121528813870317752),(116,869294794446397585),(117,2072781),(122,34156139369260889183739936),(125,1139547061005803703),(128,9150665986049667965015),(129,1121530462466408600),(141,842259452384034902),(143,8117346603139205382289),(150,8744783614469786189992),(160,827035228849661836432723279902),(177,702614870398582801),(188,9334989355580159500352),(189,80273610948643),(190,2821381867603736383618548583780589838361026592),(191,737901123225207328692987297831),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(196,14905419600110310195234),(197,92918531571846),(198,6899915550115495256198),(199,99515601338502),(206,139104865443997),(210,12027736546106405347334),(211,10847144912192706764806),(220,1116992773347090489),(221,819750800968704134),(222,1035927981531660455),(223,1035923583082487942),(224,1035927981128999046),(230,16980517090),(233,16616688727486171559200521059907477510),(234,139100771557522),(247,2434149150677748454006948261855266),(256,837765199746654346),(257,1116998270905163831),(262,86445095909888264046567455),(265,41209759624443259331873334520002764831),(269,76473708517959602950963350),(290,819738700904062999),(291,13577312602188029632529),(292,3579060206902842753046),(312,1080969475564880016),(318,102816485163155),(320,100067639189650),(321,837770698043064486),(333,102816552485037),(352,121509659500722),(372,10551893420373096783894),(373,9150454355355659141272),(376,6899902037667010003090),(383,30225396227354094496661532),(398,1139513522008227936),(401,16711983256),(403,59489727883929521748681010505543049230),(404,9335174029561080512725),(410,100616656593031),(411,12027736550504451858438),(413,299607786041963099761823440910),(418,102816619602074),(419,127008761258150),(420,29319845686869884500394006),(422,136903225057464),(428,181424519471114),(430,132044015058578268965682917339952088055822),(432,1504253408134668358),(433,1121523865061089449),(436,61146942257473754413815136910865662018),(437,824254950418882710),(438,1139543212178481356),(439,1139543208688435344),(440,9335169496821039169690),(441,125359158403281),(445,1067447680156934282),(449,3579060207452397232153),(460,931034277164691447956013244447),(461,76473450448203899634778257),(463,1085492868750647441),(469,129755929600173),(475,1121523315305275561),(476,3579064710499651502097),(477,86441406191725022686732313),(479,55617192357313042611093640),(483,1551071828269016855829246922565489811361674358407697784861),(489,9335079424828626075816),(490,39187627820238942663536384255086930921579285291022),(495,12987052816778052313120),(499,111225344855148633803726895),(502,16644776088),(503,819754099772031030),(508,12550774938),(509,16980345037),(515,30226576963107594317611036),(522,1026919682631098536),(523,911199131335221672207444549680),(525,1121523865061040297),(530,1884387),(533,16711983320),(537,29319698112943135964528654),(541,571996609764109550677930729494),(550,1477416253479619721446698216595994992530468183926372556829),(551,29319661219450040407744537),(552,6774572421017909044438524787998786),(554,1085494517279621265),(561,626472924366146514227314466984),(562,614091105974070521880817033383),(563,1117024664621220008),(564,1139547611097399465),(573,1139541013087813800),(574,6863017558368784359593),(576,16174915754),(580,6789090952341407989849),(581,76473745654671817061900384),(584,344406965185125270549090913396516746436640),(585,1135039063399170220),(587,2810155262947110830106063666522337343538126880),(588,8855274884291883630624),(592,1040432681274704047),(600,11437508292489815449622),(603,136902151168176),(607,9187582055974079889589),(609,136355885449396),(610,3793266213132243371076600690114591),(611,9298262511619103187123),(613,344406966199253178066837596110658703056928),(615,837770147146154130),(618,139104932995265),(623,1121530462130864233),(629,50180385232885341968731617218793799694),(630,4464580488031405129753),(631,9334894762398818975897),(632,19948530528354027813552134),(633,14315123789751604543522),(634,14942159955973048975366),(635,15089733908562725388294),(636,15089887040847405711394),(637,3449143),(638,34155991687204313848217632),(639,3514655),(640,3547439),(641,463009221803552495414615990286),(643,102815948292235),(646,3318029),(647,869297544769151130),(648,3514641),(649,3547409),(651,3449113),(652,3514649),(653,3547417),(655,344406966280504136119587727315524766785568),(656,12550619275),(657,828762948495417479),(660,1116998272918749241),(661,3547423),(662,455617246392228427711555821585),(664,3187015),(665,3186983),(666,102816082608267),(667,3186987),(668,1121523314097201318),(669,16175087821),(670,12550750235),(672,3481903),(674,34155991687194967395319822),(676,1589801458478759958),(677,1292586425543950368),(680,3547447),(682,4772522824638343840398824986836989585221943310),(684,106115221545129),(685,80273610948709),(690,3547457),(691,14942313105852063088706),(692,2028448957264014187361744988487686),(693,80273610948638),(695,1080944184179867760),(696,15052993570294320398402),(697,702641815480746012),(698,3187019),(700,1116972981198831736),(701,3023183),(702,3481935),(703,3514703),(705,3383639),(706,3449175),(708,3514711),(710,13557440685),(711,1445708812874612768),(712,3579060201952221806617),(714,75264524628591469214933137),(718,1026919683100868776),(720,3383655),(722,3481959),(724,8412557571358731862170),(725,16980394189),(727,102816082608270),(728,4464634531228745654297),(730,36574175493949131160223792),(731,16980344949),(732,2810231487028109254308088269959891917359210528),(735,14564253847),(736,24181431311140196295327758),(738,3088737),(739,23879015370781403396653070),(742,8296213655892576140887563882962958),(743,1292595222710714416),(744,299615645461891771489036132384),(745,12550750259),(750,7121276478999942758446),(751,11437373169657520209951),(767,810742502202212376),(768,1445708812606111776),(776,9135466937891663127740337780236323776850680823825),(782,34155069322960886986653713),(783,1139547061341290669),(792,871584746813756543213689372700),(795,128104850071694),(796,1085473625149415454),(810,9187577558973266985127),(811,42041724011776664822470506618462404622),(813,869287647553724561),(815,102266662387880),(817,864771402066083904),(821,98967590600790),(822,80273610948704),(824,9335174032309725266120),(825,15168258157),(826,792729753094414482),(828,138550546104488),(830,132505111208081),(835,134702322532448),(836,1121521666105114777),(837,9335174027361922941128),(838,34156139337730741036646417),(839,34156139337732942207516704),(840,1121502421899804825),(849,106115020095641),(860,106115154485424),(901,1035926881885814886),(913,12322934001327489499206),(914,16980345005),(915,11142049619144025038865),(916,3383583),(917,19647258394216945615552526),(919,1117024659184681049),(920,1950155949793017888),(921,1292568830941724704),(922,1139547609419391129),(923,3449209),(924,36573216146123571549315086),(925,36574286156377732283760672),(926,344405635855645618351489805525811143761952),(927,3383599),(928,299615645461932311582263738393),(929,36574286124865180886564896),(930,12986944725439260139551),(931,13872496542763753201752),(932,1292624905967648790),(933,131655531185366465591856469539362609605241557854309248569985703950),(936,1080943081916342302),(937,1508768004556062768),(938,12550619179),(939,11806425149669892284448),(940,14206428078128464511811598),(941,11475992606),(942,1364608281359892494),(943,10551974489564368805902),(944,139104396050640),(945,139104396001482),(946,1121523315976634537),(947,80273610948694),(948,3514721),(949,279803768724178326555694850080),(950,138548264124550),(951,189339823355419669402723282949976706962674210096529437),(952,1139531664957218976),(953,1040432131049119914),(954,1445681871819423758),(955,3383607),(956,36574286084320138514137113),(958,19647073926779507122053142),(959,1292563883072208918),(960,16980418780),(961,2810143),(962,1292581477405999126),(963,13873091075089707499576),(964,2547999),(965,12987052816778589241376),(966,139104060137650),(967,106114617548960),(968,1116998272918667321),(969,1040432131183337622),(970,139103523545288),(971,136351656386614),(972,2892119),(973,1135013221050490926),(974,14315123807345938333762),(975,9334921798841869369497),(976,100065758928919),(977,2072805),(978,869297544836251801),(979,12655605966224877092920),(980,12550750347),(981,869297544769192109),(982,12550815883),(983,1589797059895312398),(984,11142585547498675355659),(985,129755929600175),(986,132504104665263),(987,111230030526305587991805976),(988,19647258394225192422604814),(989,3383631),(990,34155733468823776722681870),(991,36573585103549435377614862),(992,1135044010932306022),(993,2744607),(994,6862837375893399404570),(995,132504104575136),(996,26599578080260235488075790),(997,1044962120432017583),(998,1040432130981970062),(999,19647110820264355939139598),(1000,783706608773414958),(1001,102814740168782),(1002,842269899086766219),(1003,14508844000472858901004302),(1004,72845455301567721759752337),(1005,76473745654666868521377937),(1006,16711983288),(1007,842274297670213779),(1009,3481969),(1010,1121523865061171353),(1011,11806208971939372072977),(1013,12549775403),(1014,102816753819802),(1017,2028404384168011861222355525255174),(1018,13872496542762679066649),(1019,132506990542897),(1020,1085497266260017296),(1022,139104396001450),(1023,864757652734271518),(1024,10552181672741024563231),(1025,139102986346675),(1026,97025631621564175435104288),(1027,931024605758134528723592339478),(1028,139104597278829),(1030,16980344941),(1031,1085497268072218825),(1032,131951059804241),(1033,1139547610224885960),(1034,8560226104488653357120),(1035,1080959577744744497),(1036,106114617442449),(1037,1062974868466008232),(1038,13872496542762007986201),(1039,1288112508703596558),(1040,1121515066820534441),(1041,96218408665227),(1042,14456956925470291855008006375962050591),(1043,12987016787981636993041),(1044,29319698112943136233275424),(1045,12986944727638752886809),(1046,136905573990569),(1047,26599578134303431016529942),(1048,10551929440923711389721),(1049,828762948898046099),(1050,127007620407462),(1051,16926990841650492131688462),(1052,1121528813870252208),(1053,29319698144468883111936022),(1054,106115221397657),(1056,7626978365443625745080110658355225),(1057,134702725243050),(1058,1292586425275514912),(1059,29319698112917294823981070),(1060,16980517084),(1061,710650428004830577800832614425),(1062,139104932823221),(1064,26599578134303431016497166),(1065,29319698112917294823981078),(1067,26599578080260235488083990),(1068,1040432681274515591),(1069,12987052816778924392473),(1070,36574286124867380446691360),(1071,1585388571379499040),(1073,139104865845427),(1074,10551929453568162258958),(1075,132506721845421),(1076,98967590600800),(1077,106394770402072395923513376),(1078,102814136189024),(1079,5030498124719889578488979244974111),(1080,8486331036855090659496),(1081,10551929453568162258970),(1082,824256049930616982),(1083,1892581),(1084,1121530463808970968),(1085,1121502422503882782),(1087,1085497268072161425),(1088,36574286156395326617550880),(1089,1585388571379564624),(1090,1121528814205984976),(1091,10551893412126692425745),(1092,1504311682318065678),(1093,96718234826095207838384153),(1094,101167352135815),(1095,1121530462130938039),(1096,8782746403266620561577615816794126),(1097,132504104468625),(1098,16980541597),(1099,132506990485680),(1100,1085495067505336465),(1102,102816552485034),(1103,139104060473544),(1104,139104395952333),(1105,1121523315305160857),(1106,120960373448843),(1107,34155991763778151360233489),(1108,10551929440923711381518),(1109,1139547609419415733),(1110,76473745668182069678473425),(1111,16926990841650492131713038),(1112,1139547061072363632),(1113,12953518129),(1114,9298280537014742220980),(1115,102816082509963),(1116,11142675691510643941390),(1117,254561786412725788297391331211218472140831),(1119,102816284008602),(1120,68915671624570731414888598),(1121,122105197422654854925770786),(1122,12550750365),(1123,792729752825897095),(1124,12550791322),(1125,1135009922784092313),(1126,1085463728604979342),(1127,106114483224721),(1128,8117409653533988520083),(1129,1040428282691272873),(1130,12550750355),(1131,1139540460647669941),(1132,869296444452053046),(1135,134702389682322),(1136,1657454962584191024),(1137,9150670557827942441133),(1138,1589864679927570446),(1139,98416425255046),(1140,16616688737389691836617105506075492358),(1141,1040432681274695830),(1142,788210208669253766),(1143,6863017558368784138386),(1146,127008760971407),(1147,1035927976296177703),(1148,1121528813870399654),(1149,132502963167313),(1150,139102986543277),(1151,842273197957398674),(1152,1121528814205796553),(1153,1135039062660751530),(1154,9664061455),(1155,13577312602188029493265),(1156,19647110815760756311769105),(1158,26296202859679909463449614),(1159,12322934001327489499150),(1160,100954161410866409458188302),(1161,105557411618831),(1162,626468990966308645054949285920),(1163,1139543212178120849),(1164,8412584591307564245134),(1165,68915892971992665942253714),(1166,8412526042313250930856),(1167,102816149790890),(1168,102816149790893),(1169,98967590600734),(1170,139104865386669),(1171,139104865845428),(1172,864790096045736000),(1173,76473265498816973340344352),(1174,127008760971398),(1175,1035933472713662528),(1176,101716571013289),(1177,96218878623886),(1178,139103389049005),(1179,139103388950701),(1181,102816753819818),(1182,1860030631871332366),(1183,139104396050608),(1184,12986944725439192760337),(1185,869297544567840928),(1187,124258371461295),(1188,102816753770665),(1189,1121502421899878560),(1191,36574175493945280184918033),(1192,828762948562706598),(1193,75263159357832243644145800),(1194,623997044287575777866839122087),(1195,1067480117562171565),(1196,460568706052008070023137722399),(1197,42041622478400548190619000529444143118),(1199,1121528814205984944),(1200,139104932954293),(1201,1139547611097038878),(1202,16980541681),(1203,136902151110825),(1204,1085466478122246230),(1205,1117024664621359272),(1206,8560117965864955469854),(1207,9150404799260976144438),(1208,1121523865061171383),(1209,10201538649),(1210,16644243545),(1211,16980574381),(1212,83569393999950),(1213,1103483076057931942),(1214,106115221545133),(1215,96768768655499),(1216,586850075887736166076705276042),(1217,127555698098265),(1218,842269347921715334),(1219,65288783476248604570755208),(1220,12987016787981637378080),(1221,138548934352927),(1222,14564303000),(1223,106115020071065),(1224,106114214731921),(1225,138548129570897),(1226,120960373596314),(1228,16175112368),(1229,138553900851271),(1230,75264635363083714307678358),(1231,9150666051479267508390),(1232,1044962119425318983),(1233,62127843434526),(1234,1135043460975173737),(1235,79172421288017),(1236,564555066033151200969620537478),(1237,1116991675178483832),(1238,74051171000359422397972512),(1239,96768768712870),(1240,9335137994164105748634),(1241,76171514159211574134759604),(1242,102816283811987),(1243,1085495068780265643),(1244,1146443612478817523951593528584397564342192309387533738013),(1246,124806650757288),(1247,8412557571359201657000),(1248,68915413320611904489603206),(1249,12550799535),(1250,123615100178952994481725446),(1251,842269348726972551),(1252,68915893003520062491336849),(1253,68915671629080378624761991),(1254,102816753828010),(1255,139104395567259),(1256,101167351849095),(1257,824254950485901447),(1258,648580472037040158),(1259,1040432681274720431),(1260,69823878640316744065187990),(1262,56630687883294),(1263,8375664084311025746090),(1264,1121521114201645228),(1265,1139457989087207471),(1266,98967590600782),(1268,1035927975088218151),(1269,828762948898177171),(1270,55617339958289979032076423),(1271,12483493911),(1272,79167052046361),(1274,9150620988537844391975),(1275,279803768724178316658479456278),(1276,12322780866295170981919),(1278,11437373169657520111647),(1279,11806425149670160719904),(1280,1551071084638759626505882907188684391952544932918704070688),(1281,134702725259445),(1282,23878056036510077672480790),(1283,6899915550115562381485),(1284,1103488023725981792),(1285,1914123853098246158),(1287,12322888959833724805134),(1288,47282154250255),(1289,12550791325),(1290,810745251450986582),(1291,15167996043),(1292,1532043),(1293,1121530463808970936),(1294,1085466478122491990),(1295,1139547610224697497),(1296,96768768655375),(1297,117570471175457090184601610),(1298,1085473625216540847),(1299,1139543212379472041),(1300,1139531664487514280),(1301,139104396017840),(1302,9335174032305966874710),(1304,1121523315305423032),(1305,5132063706018697409411572461912096),(1306,136902151151776),(1307,1085497268072161446),(1309,139104395854000),(1310,100065759379479),(1311,1292559484488859662),(1312,1121498024323154006),(1313,139104060121269),(1314,1139543212715442352),(1315,76473745654671270527910088),(1316,6752197464743073595478),(1317,1612380482799722566),(1318,1121523314298642585),(1319,6863017558368784343209),(1320,86444985328445285539766286),(1321,616566985941803192001534238888),(1322,11806461178467179749408),(1324,1067474072060125338),(1325,102816149790862),(1327,11142675678316504408078),(1328,29319698112917294823948302),(1330,42041865991119772713583793913379430432),(1331,12987642814168969183264),(1332,5111630264706794400663031490551840),(1335,68915671624575129729958038),(1336,1121515067961442473),(1338,5111781294903703879892675506741280),(1341,15839084683),(1342,123314123386407213708361757),(1345,188022327369750),(1346,6789226075723257692294),(1347,990908479811305618),(1348,564556275254154755074738684050),(1350,75264044959202359117283497),(1351,102816082411559),(1352,864793942591324224),(1353,139941066485911588892586921976812427112677226582368285),(1355,139102985781334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2067173,get4 s2067173 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2067173 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19600184cb09d1 0x2260af8a550425 0x164c43583f500c9 0x20408981470e52) (w 0x29d2032c15f0006 0x245428f40d982be 0xc06c8a6502fa 0x29943fb40d982be)) (q (w 0x29a439e8a930716 0x1e5c354841d0e8a 0x1a8432c86990c42 0x1ca42c9806501b2) (w 0x2040af8113028e 0x12c01f80530006 0x17bc22685f680cb 0x18c411f88170bb6))) (q (q (w 0x164c5418a5f0112 0x1ca42c285410aba 0x38443285250a4e 0x226001808102be) (w 0x2242f0823f00d9 0x195c0be406d8006 0x1e5c3548a6914ca 0x57c032806d01b2)) (q (w 0xfc02980030102 0x28cc37f40658096 0xfc0af804b00ca 0xabc01283be8097) (w 0x1db2032c0e5111a 0x1554120856f0ec6 0x5ec2ad818709fe 0x49c1fe81470ae6)))) (q (q (q (w 0xa640af80ef0226 0x14840c2406d8fbe 0x1b426287df0113 0xb6404084c900ca) (w 0x14c001804702be 0x1db2036c04b007e 0x232c38f849701ca 0x164c092812710d6)) (q (w 0x57c08981470e52 0xf5c1dc801081b3 0x57c03285790922 0x4609281270226) (w 0x13a410d82a70259 0x1e0400882d50596 0x20402383f501b2 0x22442fc40118006))) (q (q (w 0x3660af886b0b3e 0x1f7c03280890989 0x44001815f008e 0x14c01f804b00da) (w 0xa9c2dc80d88113 0x2040af808905ea 0x12c03680110006 0x249a044c053007e)) (q (w 0x1943ef82f71402 0x57c00184c504f2 0x3fe1ea856281b3 0x36416a82cb06e1) (w 0x11c03680110112 0x46025803f00a6 0x107c049812f028d 0x15542cf851109fe))))) (q (q (q (q (w 0x57c11f83951122 0x256a036c2990102 0x22ec120808988f2 0x17ac3ed86fb0726) (w 0x1bfc283866b00da 0x1d9c09384c504f2 0x132416c87df00ca 0x1bd4040815f01de)) (q (w 0x1b631586690dee 0x3660af8a931371 0x28ec1d087951091 0x1bf44f180d8820b) (w 0x1bd4334862b00da 0x12c00886ff0db2 0xc0238053007e 0xf425f84da8023))) (q (q (w 0x139a01fc9530d12 0xb7c25e803f0826 0x43c00480ec807f 0x12ec195803d08c2) (w 0xf634484dd09b6 0x1b02025c2e70cbd 0x117c26e40538022 0x3660af895880db)) (q (w 0x11cc242804b0079 0x4741fe87250402 0x10443c0803f0242 0xc941d68994820f) (w 0x47c3c0803f007a 0x1a24088403d8822 0x3c09c803b00d6 0x1e0401f803d0186)))) (q (q (q (w 0x47c0258411023e 0x1e0406c803f020e 0xc02380530822 0x21c201ec0110d66) (w 0x1f7452684610b3a 0x314084404b85b2 0x21c4154810e80a7 0x12ec1958a4d06a6)) (q (w 0x1f7434484dd09b6 0x104c47e406b85b2 0x364035828281b3 0x1ae16c81970322) (w 0x137426d804b0ce1 0xb643ee86890e6a 0x13740ef82828097 0x1460628050820f))) (q (q (w 0xa0c00680090301 0x2a22088c7dd020e 0x3e447741158b3a 0xcd40c580670272) (w 0xb643ee8111022a 0x77408440678826 0x30c071800f055e 0x94029406780ce)) (q (w 0x39419a82af0012 0x14e0c28a84804b 0x19a07cc121023a 0x142033c2d90fba) (w 0x9407c8067007e 0xb643ee806b0096 0x11c01e86c10822 0x11400140258022)))))) (q (q (q (q (q (w 0x9400886b302be 0x1844098841e807b 0x14b42aa82fb0ed2 0x178c311823f072a) (w 0x197435786b70d62 0xfe482829902be 0x12344af81bf0505 0x2282022c1970322)) (q (w 0x1140258051881a 0x3bc01f404585b2 0xfe16c84c90006 0x8e412080450d79) (w 0x2041e383d50aaa 0x1abc35b86b10c46 0x13240af80ef0cba 0x1b04001803f0532))) (q (q (w 0x9401e82d900ca 0x9600886b3008e 0xc0af886f0d29 0x2014184403d8d66) (w 0x14043a584ea807f 0x1af2022c15f0aca 0x10041c984e908fe 0x1142cf841d0e8a)) (q (w 0x57c01f82bf0586 0x20435b86af0cba 0x3fc18340458d82 0x1efc1eb804506ba) (w 0x1abc35b815f0102 0x207c3ec40458cba 0x172c1c5865f0a56 0x13a42688743091a)))) (q (q (q (w 0xbfc2088285051a 0x57c22683030c46 0x20435b86af0cba 0x8f411d86c107ae) (w 0x8fc2f182410d7a 0xabc3d884f480cf 0x52406780df01b6 0x1ae280852b028e)) (q (w 0x159c22283b30999 0x1d141c5838d0956 0x1ac2cf85cb083a 0xf5c15982bf1186) (w 0x8e40af80810f7e 0x134c47d874480d7 0x157c2b187370ed2 0x1af4033806b060a))) (q (q (w 0xf5c02282390482 0x1abc35b86b10d7e 0x9401e815f0cba 0x4600180110d66) (w 0x149c13b85411171 0x960708865106e 0x64c13c82cb10e1 0x10f4235895e807b)) (q (w 0x67c0d1870308a6 0x8e412082a30e0a 0x1494383872b09f6 0x384432833b104a) (w 0x1160f682770102 0x1a7c13f81d50e11 0xc17a82f7008a 0x4409186e50de6))))) (q (q (q (q (w 0x4940f688fe808b 0x2912033ca5f044a 0x8e412087050916 0x19e3808a1f00ce) (w 0xcec3ab82770639 0xc03387070a52 0x1ca42ae85270a82 0x1c24008869f10ca)) (q (w 0x19e00880030102 0x1ae3ef806510d9 0x1c142f689170e11 0x140c4348241047e) (w 0x1ac15982d50596 0x44380804700ce 0x1b9402280030102 0x1c22022c0110de6))) (q (q (w 0x18b4023812309de 0x1ad4008804502a2 0x76c21e40118022 0x44329404583ce) (w 0x594140876e80cf 0xfd4092861b09d2 0x59401f406b8246 0x6741eb82bb0c36)) (q (w 0x2ec084403f8ca2 0xb9c01d8281016e 0x1ac17a83f91246 0x1914482803f143e) (w 0x11c32187a30006 0x220c274403b8022 0xf9c222847912da 0xe4c3b485b3093e)))) (q (q (q (w 0x193c17385430e7e 0x7b44b18415044a 0x287c03582f707f2 0x190c3d18645007e) (w 0xc31d803b0c76 0x44033863d0022 0x19450c856a8077 0xfe16c87df03aa)) (q (w 0x186c3b481650841 0xe4c1f3819d0b76 0x11e423f864f0c86 0xfc32883d701f6) (w 0x4400186530c8a 0x4401d863d008e 0xfe173806c8077 0x193c2ec810500cd))) (q (q (w 0x8fc12082390c96 0xee00880030076 0x11e15d83d709a5 0x2ac054804f06f5) (w 0x1044274404f8952 0x24007856e80cb 0x5943144067801a 0x4401d864680d7)) (q (w 0x11fc45687608023 0x244c193403b88a6 0x2a32036c63f0d8a 0x24a401f82e70652) (w 0x1a2439a86ad126a 0x169403640f98d9a 0x162c2c385010afa 0x10942d580f880db))))))) (q (q (q (q (q (q (w 0x1b41e683d70da6 0x1b3c36486c5125e 0x1b1c34b863f01c2 0x1b6008867f0daa) (w 0xe5425482610bc9 0x9dc15140f98716 0x24d449440ff85e6 0x1b3435686d5143e)) (q (w 0x44636683d2820b 0xfa4344879507f5 0x1b5450f81111146 0x4403686cd0d5a) (w 0xe4c0bc84cc80db 0xf2c21084ad0716 0x1ca439b85850b26 0xf5c0a988650a4a))) (q (q (w 0x674363862501c2 0x1a5c36486d30d5a 0x19fc48986c50c7e 0x1b6008806d0daa) (w 0x64436a80eb0095 0x1094008806d020a 0x198c0ff8a16820b 0x24a416a83350fbe)) (q (w 0x1ab436a803d12ee 0x440368105084a 0x4160a98624807b 0x1e5439283fb0095) (w 0x4436a86cd149a 0x3e2025c06d007a 0x3e61c986d1091a 0x216435687df1521)))) (q (q (q (w 0xf6008803d00da 0xb2c49489770da9 0x44036803d05aa 0x84420a40118096) (w 0x107447282f6807b 0x175a025c40107ea 0x1e32036c15302ba 0x193a088c7a3025a)) (q (w 0x5cc188411993aa 0x47e4c58652823b 0xffa08ac00f0229 0x65c137412186ae) (w 0x217c274412d8326 0x1b40b185d8825f 0x1ac4040863c80db 0x4e602d86fe8267))) (q (q (w 0xc3c00841638626 0x11043f289f482f3 0x108419683d107ae 0x15f42c98227070e) (w 0x5ee29387290a82 0x225c3ca88a10749 0x11fc02f84291476 0x140dd883482fb)) (q (w 0x11cc2128201101e 0x97c27483f30f2a 0x17c214817d04ca 0x5e40b986c108fe) (w 0xc34008417d8022 0x1bb40f2817a8377 0x11e4243849d04de 0x107c0cf840109d2))))) (q (q (q (q (w 0x1f8c2a08593044e 0x24140a585270e52 0x8e40b988110006 0x5ec432869482f7) (w 0x5cc482814b0c7a 0x6ec00886b30006 0x18720bcc17902fa 0x5e4360417d86ae)) (q (w 0x249432f41798d6a 0x5e417282db05c2 0xbd20bcc6c10022 0x10542ce847707fa) (w 0x1f1c4cc81bb937a 0x5cc134865b0d46 0x1e7c0fb836e8387 0x58c0e5c1c3061a))) (q (q (w 0x16c14d866a82c7 0x58c17082db0622 0x4e418741638396 0x756149878c8397) (w 0x11fc27287a31036 0x5e40b1826504be 0x440bc81cb0022 0x16740ae85f08397)) (q (w 0x48c33582f5004a 0x1b4012866a8403 0x236443489230402 0x24140e582b305b6) (w 0x58c11c826504be 0x5e400880030386 0xfe41fe858c804b 0xc340b9826f02c7)))) (q (q (q (w 0x940bc8011061e 0xb6c14d87a48387 0x70e00881790386 0xf440f687af0841) (w 0xc3c0a587e5113a 0x20320e5c30d0472 0x19141eb868d0096 0x12e32786510bb2)) (q (w 0x1a9c37d817b0419 0x1274089808882f7 0x72c025817b028e 0x13fc408830f0296) (w 0x89439f85b30a86 0xc482889d03da 0x64c09c830d0472 0x264418681e5061e))) (q (q (w 0x5e401281c305c2 0x282c29340258022 0x191c379820d113a 0xc3411c80250d3e) (w 0xb844c88905061e 0xc0bc81c30326 0x21ac35940258022 0x5e63eb86528113)) (q (w 0x6020a7c14f0c59 0xab4155888d01c6 0xabc4f688e682f7 0x150c3b4841e8387) (w 0x203c0cf82210716 0x11cc21282ab03da 0xfcc3ca8a090526 0x139421489bd0802)))))) (q (q (q (q (q (w 0xc23f805f09d2 0x97c11c830f0296 0x67c0bc405f861a 0x52c15682ab019e) (w 0x241402f830d0472 0xb44001830f02e6 0x2220bcc011004a 0x7b453d84a312e2)) (q (w 0x15042c98239044a 0x194c0a485270e52 0x1ad40b989050296 0xabc0e180cf01fa) (w 0x14ea0e5c17305a2 0x286c4478689084a 0x1f742ce829305a2 0x1da4044420185a2))) (q (q (w 0x2242a182268113 0x67c10086b5120a 0x97c02f81790396 0xc3411c814b107a) (w 0xb441878173120a 0x17e0018011004a 0xe1404484170dd9 0x52c408841f0842)) (q (w 0x1da42bf8173120a 0x150c39f85b30d6a 0x70c274819f044e 0x29ec1ab83f302f6) (w 0x9bc10882190b1a 0x5cc11c890500be 0xc187883d061a 0x17e008802505a2)))) (q (q (q (w 0x1f4c3e88a050ad5 0xbd43d680cf033e 0x22615682ab111a 0x26fc33587a300b5) (w 0x8e4044816304f2 0x1f7c187830d0296 0x4401282d100be 0x17e1af818a80b7)) (q (w 0xc320b1ca0f0d75 0x64c168817988fa 0x5ee008802500b6 0x127421081010df5) (w 0x149c39487e30b26 0x2044482804b0292 0x218c23c886d0006 0x33c07e87e50272))) (q (q (w 0x7940ec8089055e 0xc340a5823904ca 0x26440bd87df061e 0x94168805b066a) (w 0x40c27340118022 0x181a025c4bd004b 0x17f202dc15f02b2 0x17fa080c15f02d2)) (q (w 0x5740ac85d504ba 0x97402581148273 0x12dc187817504c6 0x5640a985fa82f7) (w 0x17f40b0861a8387 0x9a40ba41c38386 0x4520e5c30f061a 0x1c3403342018f46))))) (q (q (q (q (w 0x83623f892a80cf 0xe4c42242119356 0x1af435882138776 0x26d4044421b8c0a) (w 0xc3411c89c9055a 0x22410d86b28113 0x97413182010336 0x72c187830d02ea)) (q (w 0x80610e801112ea 0x5ea110c3310e29 0x87400882010646 0x874008821a82f7) (w 0x97c2468a448403 0x80610082110332 0x4441fa8725137d 0xacc10087a306e2))) (q (q (w 0xb3c10e801112ea 0x8060bd82c905a6 0xb3c10089770cd5 0x5ee0bd82c905a6) (w 0x80630583e30ddd 0x2072108c2d312ed 0x100425c841d0b8a 0x191424384e909ca)) (q (w 0xb3c16489230566 0x17f4169865107c6 0x11e446b863c8437 0x10842cc87e3093a) (w 0x8a600885fd07c6 0x248c114804b0ca1 0x8e44d1825d04c6 0xc3c186864f02ea)))) (q (q (q (w 0x190c10d80110396 0x70c10e801102f6 0x1d0a025c21d0022 0x1dc432f417b9022) (w 0x139c25c817b02e2 0x1bf4109871a82f7 0x25d40bd89750c2e 0x5ee358821d0022)) (q (w 0x13a40bd848d0cbd 0xbca0bdc411033a 0x5c4467421b882a 0x123412f87f88453) (w 0x5ea06cc0d90452 0xacc16482d3059e 0x4d4274417b8096 0x14ac52882268477))) (q (q (w 0x2044097423d8a02 0x175211fc0d90432 0x8041ca85f707c6 0x2122136c41d083e) (w 0x135413682738802 0x8fc10e801104de 0xc3418781710b3e 0x13a4470872e84db)) (q (w 0x107c1e8840109ba 0x9940f288110842 0x8f42cf85bd04da 0xc340b88239120a) (w 0x874008817b061e 0xb3c09c417b8096 0x52c18783110592 0x5ee10e801102f6)))))))) (q (q (q (q (q (q (q (w 0x193c3468479124d 0x3641f185d90232 0xb3c49186510452 0x17f402582c905a6) (w 0x3660bd821d0022 0x164c28087bb0281 0x45410c823f0b3e 0x8e418781710c96)) (q (w 0x111c4534119861a 0x1044406868c8283 0x193c08c81e51306 0xc3411c80110c72) (w 0x46618781710bb2 0xd94030850d0311 0xe1402682070392 0x89c11280950126))) (q (q (w 0x164c28085130f76 0x19441f184210b3e 0x464142812d09aa 0x8e448285d9072a) (w 0x364187830d02e2 0x442fe804b0252 0x190c3248635043a 0x974491404b82f6)) (q (w 0xc442ec82c9059e 0x12c0a58167061e 0x874008817b0bfa 0x1361dd86c68097) (w 0x3662cf80618a56 0x36420f84010e49 0x181c49480f981f2 0x46610e801100b6)))) (q (q (q (w 0x5ee1c583931029 0xf8c0bd80d90841 0xb5c0f081e70da6 0x874008805b0c0e) (w 0x46414a889481b3 0x12c31f86c501b2 0x181c07c86c481b3 0x44025863f00b6)) (q (w 0x21243684119843a 0x108420e83930802 0xf8c45586d28313 0x1ca42c9818907a2) (w 0x16c30386c5009a 0x874008804b0c7e 0x99c51d40d981b2 0xe4c1ca86d10bca))) (q (q (w 0x16c36284210716 0x1b1a0e4c0110c7e 0x167c0e4820787b2 0x46406c892900c2) (w 0x18fc02d86070d8a 0x18610e80110096 0x181a06cc2070841 0x874008805b01f2)) (q (w 0x1ca42c9818881f3 0x44303805b009a 0x12c31f86c5043a 0x62616688aa8233) (w 0x4641e883e30da6 0x874008804b0c0e 0x5ec0f4804e8233 0xe5436885e504ce))))) (q (q (q (q (w 0x24a406c838b0726 0x13439485930232 0x16c030817701f2 0x12c31f86c50c0e) (w 0x242025c21d0022 0x8a42ec404d8be2 0xeec329404f9246 0x167c29580618c32)) (q (w 0x4435986b10123 0x4403040d9843a 0x19f438e4061843a 0x1bc41c583930cbe) (w 0x1acc06c842110d6 0xb2410e801112ea 0x13c30d40d985a6 0x4e42fe816102ce))) (q (q (w 0x3640a58311009f 0x36610e80110592 0x97c52982930229 0x3e644789710fba) (w 0x182a08cc23d0c89 0x46404886431152 0x442cf852b120a 0x17aa048c239043a)) (q (w 0x299a09cc6e3072a 0x52c10e801112ea 0x1bea0b0c30f02e2 0x107c20b83d101f2) (w 0x46409c85bd0842 0x1eda08cc9050472 0x260c07c84451022 0x16f453383d107b2)))) (q (q (q (w 0x8e410e8011047a 0x190c1ec894082f7 0x4640bd85fd0bb2 0x874008890502c2) (w 0xc3c0a581710122 0x1c72048c0d9061a 0x46630286f10426 0x4408c83d90c09)) (q (w 0x72c32986b3043a 0x364187814b0122 0x5e2048c21d0022 0x2460488193059e) (w 0x4544f283950be1 0x25d206cc123068a 0x36421083d101f2 0x48c28740d984be))) (q (q (w 0x440ba80d904de 0xe4c38640d9843a 0x9a421086f10112 0x10ac04440f9861a) (w 0x36407c83d112ea 0xc3c048821d0022 0xf6437f40d9861a 0x21ac09c40f98c32)) (q (w 0x1c7208cc42105a6 0x1c7c26984451132 0xe4c03085250e6e 0xe2c08c86ff0de2) (w 0x87400889750842 0x18606c82d30566 0x48c28783450229 0x24140ba823d0c96)))))) (q (q (q (q (q (w 0x8f206cc21d0022 0x22432586e90102 0x3641868239043a 0x2261868239061e) (w 0x17fc4f283bb0cd5 0x35437140d99246 0x51c0a280810c16 0x3641fc81130ca6)) (q (w 0xb24295821d0022 0x244030859f0112 0x894091875480c3 0x25d4210859f0a02) (w 0x2414408821d0022 0x9940f281751366 0xc3c186823904c6 0x440308193059e))) (q (q (w 0x13a030c091043a 0xc3c18882c9059e 0x87400880610296 0x98c0b8894a809f) (w 0x2264ec895480c3 0x2460ae81670bf9 0x2442ec81590ba9 0x12c02786d48123)) (q (w 0x13e19887c88097 0x17206cc1970c3d 0x204027405d88fe 0x4e61ca85e28233) (w 0x58621083930e39 0x59e040839314c1 0x5e62c983951279 0x27020bdc1ff08ed)))) (q (q (q (w 0x26fa0e4c00d0012 0xc3415682af03b2 0x86413741cb8f46 0x7fe071883283d3) (w 0x11ca103c75d0449 0xf6437d421387ee 0xf64359423d8c2a 0xa64122423f8c0a)) (q (w 0x2ee05d89b4848b 0x26c20f7c42703dd 0xb5c083425f8332 0x99e0ad8908820f) (w 0xbda136c1990b29 0x64c083426f87ee 0x986130826c820f 0xbe2136c3950709))) (q (q (w 0x85420a428d830a 0xbee164830e858f 0x1c24180c3010095 0xc764ee864c8607) (w 0x1b62191c57d141d 0x60449643279506 0x3e004800d001e 0x1ad2197c27f0309)) (q (w 0x19e219ac6b307ae 0x53c323433b859e 0x1bfa036c06d0bda 0x18b20a7c70907ae) (w 0x90c2f9414d829a 0xe5c2f9433f8e2a 0xc0c34943458dd6 0xd4e0f9823286a3))))) (q (q (q (q (w 0xb3c1aec193149d 0xd9612b830c86bf 0x1c6c37d83d70e09 0xdd619a86be86df) (w 0xc4a1bdc2cf1239 0x574413438184a2 0xaac11582f2871b 0xe8e0f884148743)) (q (w 0x17421d0c9bf0741 0x40431f43a5858a 0x18c0bb43ad80b6 0x16a2053c0a9014e) (w 0x60a1d9c2f703ea 0x60e17b82f504fe 0x285a082c1050c7d 0x9fc17c43b983fa))) (q (q (w 0x57c30d43bd83f6 0x18f2082c10502ca 0xa320b2c6ad02be 0x172146c3bd03f6) (w 0x6a4118405d81b2 0x120c47140d984aa 0xefe45b8182877b 0x167a1e2c92f0d89)) (q (w 0x7841d143c78e62 0x4fa1d1c235046e 0x7e417c413f8246 0xf4e230836285f3) (w 0xf563ab82410ee9 0x28f21f2c2b309bd 0xbd402e4245848a 0x1be10b806e80bb)))) (q (q (q (w 0x1a5a10bc7e3048d 0x1d42fc42038406 0x183c4f8864687d3 0x5ac2f440918122) (w 0x107a0b5c6e50d8a 0x5e61ca807702f2 0x252a1f8c45f06c5 0x19e21fdc2e31042)) (q (w 0xe021ffc991131e 0x54432342e185c2 0x41608286c90c5a 0x11520a8c77f0289) (w 0x11fc44b438184b6 0x190c1c9864e8807 0x10360b888188817 0x1782035c06b0d89))) (q (q (w 0x231a207c5f30346 0x1f0c3af4413836e 0x108e0d58538882f 0x182c0b4858f1115) (w 0x1b9436286ed0d36 0x109e11c891e82d3 0x892214c15b110d 0xc22215c2410266)) (q (w 0x1ac3724427884e 0x112e22f84a480d7 0x29bc4df893b0559 0x6a449882ae889b) (w 0x9c11b444d889a 0x115613f82a9030a 0x1f5a23ec02713a5 0xe8c00144838346))))))) (q (q (q (q (q (q (w 0x1e84122863a8917 0x123e04087c8848b 0x190a1e7c783079d 0x1246371869b121a) (w 0x1be2014c0290381 0x706322869d0906 0x522241ca110bd5 0xe3c1ac449780ea)) (q (w 0x419983870712 0x13cc2bb8533034e 0x15f4112820509f2 0x149c0e382890a82) (w 0xeec502872b0f9e 0x69e120808101aa 0xcce166897b09b5 0x2521c7c24d135d))) (q (q (w 0x1f0c48744a3873a 0x12de0f0835c8967 0x39a25fca3f0291 0x15a2262c0050016) (w 0x74a1dac3b5015a 0x2bc020820f002a 0x5240498095028e 0x23a200ac28900e6)) (q (w 0x2bc024801f038e 0x5240a38227044a 0x7e144852b0a02 0x20e2020c4bb10f1) (w 0xc1a024c8850432 0x7e2b28309003e 0x34407880ad0289 0x2561cf80a48127)))) (q (q (q (w 0x252056c29509cd 0x180204ac0f7018e 0x16dc40e40af8726 0x34616285250e6e) (w 0x3de29287370f0d 0x10ca0e3c4c109c5 0x20241f341d38726 0xe4c21085990fc6)) (q (w 0x8961218726841f 0xa2639283f507f1 0x602183c47d01cd 0xabc15681b304fe) (w 0x10ce2bd838487cf 0xfaa260c04b0d91 0x78400884dd069a 0xfae22f84a704aa))) (q (q (w 0x122e03880810915 0x129e25e8a4309b5 0x26a2264c9630ca1 0x1052006c00d0012) (w 0x109216fc2e705be 0x6e410142e79462 0x80e08985c68373 0x4ba265c47f148d)) (q (w 0x1f9c2b1812f8ed2 0x1b940b5824f0d06 0x9844af838b0bd2 0x1b144f2848d0092) (w 0x21e425e84690082 0x139a020c0cd0566 0x93c49040cd8f2a 0x1ac40fb87fc84c3))))) (q (q (q (q (w 0xfc40c489e5084a 0x123637484ca87e3 0x150a1f8c04107e1 0x1a0c4f48223025e) (w 0x1ac4372816b03f6 0x240411c838b073e 0x12340f683210806 0x109423f86e90ffa)) (q (w 0x1e32020c04107e2 0x14fc27d829d04ee 0x1a0c4f482410446 0x1a6c35881ed03f6) (w 0x1ac44b082b3113a 0x2794230836309ba 0x258402086ed0d8a 0x4be07586e90d16))) (q (q (w 0x7dc392826f08e9 0x11da097c6b1025e 0xf4c195416b87ee 0x213425d88df13ca) (w 0xbcc46a816b09ce 0x121c07586e905ee 0x34c0ab877c87a7 0x4bc1e986b087e3)) (q (w 0x441f8860a87a7 0xd8c34d89e90c86 0x12ec163832b08c2 0x1a0c37484e7109a) (w 0xc241f2849a87e3 0xb1a1f2c55d0b66 0x88c4f48189105a 0x104403583e50e7e)))) (q (q (q (w 0x1a0c12083f109c2 0x11e41e981ed03f6 0x1b1435880eb025e 0x109402086ed0dd2) (w 0x4be49d84da80d7 0x116c20d4223897a 0xa2448f822313ca 0x332163c6b103f6)) (q (w 0x33625e84d708b2 0x1b921e9c2890d61 0x182c200816907b2 0x13a4235889c82d3) (w 0x228c35886e302d2 0xf4c4f283b70eca 0x1ac1638683019a 0x10f2035c6e90082))) (q (q (w 0x3364cf88f50c6e 0x20c20b4c9190469 0xb3c2ac42c782ae 0xedc1d0830c876f) (w 0x13721d0c19b12fa 0x19aa1e9c2af0b7e 0x8c4469843910ce 0x9f21f2c1fb143a)) (q (w 0x191213ec7670236 0xb6c30686f302b2 0xc421f8c14b061e 0x233c1f8866b04c6) (w 0x57c32243f18296 0xfc61f886c70de6 0x17ac379815d0c89 0x48c35943f187e2)))))) (q (q (q (q (q (w 0x1bec4b480aa8837 0x1236399814688eb 0x4450a8a5b0d65 0x23443b3449b8326) (w 0x133420886fe899b 0x1d9c06186b302da 0x4424d8083010a 0x126e22b84aa8107)) (q (w 0x1aca266c0810dc5 0x1daa268c41b1192 0x141c3b344df8566 0x1acc03481370186) (w 0x2a2271c16d0836 0xf441b9841d078e 0x18c13e40a98802 0x106c33580c5026e))) (q (q (w 0x138c359808302da 0x1a43f6866a80c7 0x20c0b6841b026e 0x1e44054427d8d66) (w 0x9f44c3883d0d8e 0xde4034866b12a6 0xfc437b813b026e 0x5b420d80830de6)) (q (w 0x1b8a13ec0630072 0x25420086fb13ee 0x3143358069027a 0xfc437b80cf04fa) (w 0x1a1404186450de6 0x2560b684d10836 0x1bec37184df0d8d 0xdcc1cf825d021e)))) (q (q (q (w 0x4f405280a30802 0x31c062866b00d2 0x28e0b683f10dee 0x19ac16d80a90d8d) (w 0x42408580690566 0x254051813b026e 0xfc437b80630072 0x106c34280830de6)) (q (w 0xbfa031c16d09a2 0xc14150820b038a 0x254c36387910612 0x25c3358311050a) (w 0x4dc1bc80690132 0x30c27d855d0276 0x46c07685250e52 0x1bd406780270292))) (q (q (w 0x4a434e83f10cd2 0x1acc041864502da 0xbfa04ac06300e2 0xc14269820b03a2) (w 0x165c2b287370612 0x1bf4363841d0b3e 0x254c16d83d10566 0x19ac0858109050a)) (q (w 0x10041bc8069012e 0x19a437a813b026e 0x1bcc0b6812907e2 0x25604a80630106) (w 0x25e1c5839308e9 0x904055839f0df5 0x107c2cf801f0472 0x21434286e3012e))))) (q (q (q (q (w 0x1b6433486f50072 0x7e03883f10dee 0x7c3b3805705e1 0x4f420082290d8e) (w 0x30c062866b00d2 0x18c20d8095018e 0x5b437980830c8a 0x92c48f401f8d66)) (q (w 0xac19c403983e2 0x1c4444844080af 0x6ac469823703ca 0x1a610c89c280c7) (w 0xa611980290461 0x20e34284cd0c89 0x7040a381171445 0xfc436c86690c8a))) (q (q (w 0xbf427980958d3a 0x183427f801f0c56 0xae415b82b50a86 0x9041ea82270f72) (w 0xfc433486f50d8e 0x1a1434e81a30862 0x91445981c0803f 0xfc400f830f02e6)) (q (w 0x7e04186850862 0x15140eb8341006d 0x150c288839d0946 0x14143798243044e) (w 0x89c2a184ff012a 0x70406980dd0346 0x7c2f582430106 0x1a741f884310d0a)))) (q (q (q (w 0xe5c37140378c8a 0x1b1c1ea87b9002a 0x91401b862b107a 0x19a437a86450382) (w 0x144421883f10db2 0x90c113854309fe 0x1a740d1801f0bd6 0xe3200ac0830d0a)) (q (w 0xa0437980b70912 0x9142a182f50ed2 0x8940f18113019e 0x7b401e8207097e) (w 0x90c186812d113a 0x1bdc1f885eb0906 0x1acc3228685092a 0x7b426684be803f))) (q (q (w 0x7ba01bc3f105ee 0x6844b983e10412 0x59c25f849d093e 0x1b8c0408393140a) (w 0x44c0a285270fc6 0x9743358285006e 0x19a4186823904c6 0xc3c0b9860d07e2)) (q (w 0xc3c0b982450de6 0x1a1434e86b3003e 0x1f3a00ac645002a 0xfc430682450572) (w 0xa0200fc6450d3a 0x133400f4037817e 0x90432286850022 0x5634280150d8e))))))))) (q (q (q (q (q (q (q (q (w 0x7e379839d083d 0x4412282e90dc5 0x1d5c2ae87290c8a 0x54159868507e2) (w 0x273410a89268107 0x25617282db0f4a 0x1bca04bc4cd0d09 0x12bc29287370fea)) (q (w 0x1bf404b88af0292 0x54159869d07e2 0x105204bc2450c1a 0x25c17182dd03ee) (w 0x1b1c00a89cd0dee 0x5404a86b30106 0x191435980830d8e 0x7ec21340158dfe))) (q (q (w 0x12141ad87b28107 0x11c4173868a812b 0x1a24111889c812f 0x5437b81fb012a) (w 0x1a7415c860d0f22 0x26637f86b30d8e 0x7ec051c1971139 0x2ae22282468153)) (q (w 0x1ddc14e81fb0ba5 0xfc42ae8082816f 0x1acc00a86c70132 0x1acc00a869d016e) (w 0x49c3b340998132 0x232446a85af036e 0x164c00f40b783f6 0xfc403881470e52)))) (q (q (q (w 0x2dc32284010226 0x232448f82570bd6 0x10940b5401f83f6 0x227437f8803003e) (w 0x2640fd88c905e6 0x139200fc6b3002a 0xe5c24e86ff08f2 0x51c29386e30fc6)) (q (w 0x17ac42181130c8a 0x94412b866b1192 0xe411880710472 0x541f881fb0b5e) (w 0x26600f819f0d66 0x64c0cb89c704e9 0x235444e80550ece 0x16bc04c84951192))) (q (q (w 0x67c35981fb0462 0x139200ac015003e 0x7ec3fe401f9086 0x2de52189268133) (w 0x8d421f834300ad 0x15e22b81ab0936 0x5437d80990d65 0x11fc00f40bf8dfe)) (q (w 0x10941f281fb0dfe 0x5437d86b3017e 0x1acc00f889c817f 0x30e00a86fb08fe) (w 0x227c1cf826b0805 0x8e4222873a818b 0x1e4406284a9094a 0xfc433584bd0dfa))))) (q (q (q (q (w 0xf0425c86c70dee 0x1bec23f84e509d2 0xdcc23440c5802a 0x64c23f84e9124e) (w 0x1bdc21284570ec2 0x5437d80bf018a 0x30e35980c303ee 0xbd409a801102e9)) (q (w 0x249c186829304d2 0x13a427280b7061e 0x1acc23f80c309aa 0x1bfc00a86fb017e) (w 0x31600a8a968187 0xe7c37981790bd5 0x1b8c06284010812 0x1bfc23f846f06ae))) (q (q (w 0x5437d86f707e2 0x31606180bf0d0a 0x13941fb829300b9 0x79433584e912c2) (w 0x28ec3b081f708de 0x1bec37f87fd08fe 0x1acc06180bf002a 0x11fc5214015818a)) (q (w 0x15742e1884080bb 0x30e25683c8817f 0xc4418781e10079 0x3161ec8420807b) (w 0x1fca063c8e7117d 0x73c009820b0516 0x3cc184809301e2 0x103400840dd8292)))) (q (q (q (w 0x17d431786150da2 0x5740a9815902be 0x49c2b740ed8e0a 0x7ec0d983bf11aa) (w 0x8dc02a83be8213 0x1608481f9000a 0x246c4a8803906f5 0x1c34084827904fe)) (q (w 0x42e00283e68073 0x1574394853d110d 0xacc11882390612 0x17d4327815b0dda) (w 0x9e408483a3010a 0x9fc2b7870d0216 0x7ec01c86d1000a 0xc12002c1090562))) (q (q (w 0x15422a403981ba 0xbdc06ec2a9046e 0x7ec00282f30213 0x42e45a84dc800b) (w 0x5d2087c05b0d91 0x95446941178822 0x4de16483a08237 0x4f64be824b140d)) (q (w 0x5ae18889430259 0x197a020c36d0081 0x10cc24e416d88c2 0x28ec0f2876082f3) (w 0x8cc0ec85ae8343 0x210c44e41c183f6 0x39452441c589ce 0xae40ab88ae839f)))))) (q (q (q (q (q (w 0x44c0f6820683a3 0x75e12082f505e6 0x16c20f1c0191039 0x74a0f7c4af096a) (w 0xf3c43241f18102 0x93c2ce41f981c2 0x9e406c82310413 0x274415485ae81b3)) (q (w 0x4ea105c2a7065e 0x29403784110246 0x274208813e80df 0x1be131806f02ee) (w 0x191c379804f0c1d 0xc04138404f8e06 0x244001804f0ec2 0xc040208270813b))) (q (q (w 0x1bc482809d0dca 0x1f744e881eb0006 0xd3c1e8834d063e 0x7a411d817480df) (w 0x1354287830d061e 0x1bc49a8008813b 0xd3c220810b084a 0x1f7401780230552)) (q (w 0xc8406582a70416 0x9e413f832f01ca 0x2421289348047 0x1374263846108b2) (w 0xa9c3ee802309b6 0x8e13c832f0642 0x43a037c9c90625 0x183c32380a582ae)))) (q (q (q (w 0x24403780cb875a 0xf44194406f8296 0x2042d5804f0656 0x1bea027c6470e12) (w 0x193c30a87150232 0xca425d83d1041e 0x43e2d587950656 0x3e437f899b03e1)) (q (w 0x12c08786530e3a 0x266c247404f809e 0x194c07c86ff0c32 0x132c027410f8e12) (w 0x8c1058003021e 0xa9c07287dd00de 0x204a027c32f084a 0x1f7401186f10b56))) (q (q (w 0x13e0278425054e 0x186209dc7950e49 0x1bc43888677034e 0xa6438e86530dfe) (w 0xc09d87090096 0x110422d89bd08a6 0x1bc02784310886 0x9e43ee820b0046)) (q (w 0xbc07282a9054e 0x8f43824023865e 0x8e50c80228097 0x13e17487c313f1) (w 0x1be40889a70e09 0x42e16b845f0215 0x1ea209dc1990cf1 0x4ec2ce813f83ea))))) (q (q (q (q (w 0x19e2085c2790216 0x8c13c82af05ae 0xa943ee80888277 0x42c09f80230276) (w 0x42e09e83508113 0x8644e4809d124d 0x64413c8211061a 0x42c09e80110332)) (q (w 0x42e0ce8174813b 0xc340e589c90046 0xedc1678011061e 0x27413c87a30b3a) (w 0x9e43cd83030277 0x11c209fc30d0276 0xcec09f417783f6 0x27609d809d04f2))) (q (q (w 0x4de09b81a90229 0x2ec33683010fa1 0x27444682ad0f5a 0x27415587ab026e) (w 0x10b427287128177 0x2ee05d8137885e 0xb3c164813d0435 0x21a418085dc8277)) (q (w 0xbca09ec2cf0592 0x4dc09d813d03ee 0x11c204ec0bb013a 0xaac4eb822b084a) (w 0x139452186b90526 0x17fa05dc4e50986 0xb44033804d129e 0x45411c825904ae)))) (q (q (q (w 0x2044347404d923a 0x95c11c814b08f2 0x2ec3da82fb0d72 0xb2415588030802) (w 0xb2404e87b50d7a 0xa5c27089808277 0xab40ba80b90166 0x2ce029827b03fe)) (q (w 0x2cc0da84250771 0x1ae412b813b0366 0xedc02682fb0592 0x121c05d842d08f2) (w 0x13604e86bf0176 0x1e3a059c09d0d7d 0x12a440840b98296 0x1cdc2cb84210716))) (q (q (w 0xac3e5844509a6 0x6d44a882b3010a 0x2ec1c780868177 0x5a4125897f12ae) (w 0x2e40cb8199036a 0x92c4a882d112ea 0x1ef435e40bb836a 0x2cc05d84248277)) (q (w 0x11dc1ab813a8177 0x1bfc37880bb07ae 0x27402680b30172 0x8c40da83bd00e2) (w 0x27435a824b03e6 0x2e612581f30466 0x2ee025839312f1 0x2e605c82d312f9))))))) (q (q (q (q (q (q (w 0x1ad209dc1b51045 0x134360413d813a 0xab45128293133a 0x4fe164813d013a) (w 0x53c38e81410bf1 0x27402680b30d76 0x95c12c8239027a 0x50604e86c08167)) (q (w 0x62425e80fd0049 0x4fc16480b30282 0x2a1a012c6b90296 0x11cc249832506ee) (w 0x154026822d00b2 0x3f40c783330276 0x4fc09e80b90a46 0x6d4250825913d6))) (q (q (w 0x1b02026c2c9004a 0xbc221846b09ca 0x27ac04e80e7060e 0x4fc02689d70526) (w 0xc3c1648025036a 0xd7c32f40258592 0x9601280b9013a 0x9400183010279)) (q (w 0xbe1cb8386804b 0xf32026c2570625 0x200a02cc3d901ae 0xaba04ec2f304de) (w 0xf5c3a340238046 0x2e604081d68167 0x12aa06bc3d70839 0x8c15540e784b6)))) (q (q (q (w 0x662c180188047 0x3f60d682d70045 0x4ac32e86af09e1 0x3cc07880430026) (w 0x146c18281490126 0xf2c2c585650a56 0x4e06a8157105e 0x292095c9d70021)) (q (w 0x22c438f40a581de 0x4ee16581fe81df 0x227a034c06902ed 0x6841cd413d8f46) (w 0x37617780dc827f 0x15a020c4d50081 0xb34231405784aa 0x13c402188648283))) (q (q (w 0x55e3d383ca8087 0x68c0b4c44709d9 0x63e1eb885c8313 0xbe2009c3db0025) (w 0x12cc0a44191824e 0x6b63ff863a834f 0xa0e5c2391441 0x75e038808106a6)) (q (w 0x194a0ddc7a30375 0x53430741e987d2 0x216c328414d8386 0xb1435f41eb8c8e) (w 0x5bc3c741f18c0a 0x7fe0ec887483eb 0x82e003800b010d 0x242076c0ed0c9d))))) (q (q (q (q (w 0x6b432842118022 0x1b4415d871a835b 0x1e3c10842158d4e 0x269a108c14b0452) (w 0x178a10cc385121e 0x52424b81d7049a 0x1bbc10083a483af 0x80637586ed0c16)) (q (w 0x86e32780810dd9 0x52400180710381 0x82612a82088447 0x14a112c3310791) (w 0x8ae165813b0a46 0x197a110c2210dd9 0x6560cd81950332 0xc320ccc0eb0d81))) (q (q (w 0x275a0cdc25705ba 0xae408186951006 0x66c35680390566 0x1ec2f1800d097a) (w 0x52424b81d700e2 0x108c2b2852b0a36 0x59c35d859f0006 0x56419683311312)) (q (w 0x18144f783930706 0x1b041b686890d7a 0x1abc32e83d1032a 0x1ad4359863d0d6e) (w 0x1aea01cc6b10332 0x1f2419683310846 0x32c11a83d900e2 0x76c17181e10c0a)))) (q (q (q (w 0xcac23084dd05be 0x7cc32f882d0976 0x66401c81950d82 0x1ad4359863d0d62) (w 0x178c09f86bc8337 0x164c210838b072a 0x5641dd81670e52 0x4430283d901aa)) (q (w 0x1ac40ca86c10006 0x75e35a86b30c7a 0x12ec243816d0655 0x1b0426e84db012e) (w 0x25e0cc8039032a 0x75c04b89311451 0x75c0cd86c1109a 0x11ea0b6c6c1109a))) (q (q (w 0x25c23984771262 0xfcc36081d70336 0x111424c409782da 0x18140a684d707b2) (w 0x1cd425e847908fe 0x5b42088097094e 0x1b0431e86b30d6a 0x12d41e540398072)) (q (w 0xe4c3624097853e 0x56408c416d8da2 0x6562228a4a8233 0x6664c487990449) (w 0x66e2fe82c50ca1 0x2fa0ebc3bb0445 0x99424d40bf87b6 0x694298851483e7)))))) (q (q (q (q (q (w 0xec414380350182 0x2c428b80f101e6 0xf6c0a487390a4a 0x5c28b80f2806b) (w 0x22bc0a480350a4a 0xd615e83db01a6 0xf2a058c36b1181 0x3062c187770962)) (q (w 0xe5403a83230a4d 0x2a3c35641a5892e 0x1d8436a422380e2 0x2941f184210716) (w 0x1d7c11182a0845b 0x88e069852b0aa2 0x134c222822d02d9 0x88c2cf85cb0842))) (q (q (w 0x6e434b86d307c6 0x5b2111c607014a 0x134c22286d50ec2 0x8b61c583e30b96) (w 0x1e4119c33d0769 0x3cc07882a10036 0x146c2a8875f028a 0x10741b3822d0a56)) (q (w 0x198436186cb0842 0x6e06980a507c6 0x1cdc14f84af0fe9 0x6c2cf85970aa2) (w 0x181c06982230006 0x18fc0dc86970da6 0x17d4039864e8037 0x88e4b98778814b)))) (q (q (q (w 0x8b621e81e7133d 0x23e2057c0af0ead 0x1c1a11bc1c9137a 0x8ee34f860f09da) (w 0x8f60fd89031385 0xba2121ca350079 0xf5c1e6424781a6 0x27444e424b8662)) (q (w 0x97601281fb128e 0x9e01680270b5d 0x7ec49d884309b1 0x9960fd8842805b) (w 0x8c413b87490291 0x296c0fd88bf00e2 0x46c22b89b684d7 0x1e4a02bc25500ae))) (q (q (w 0x5bc1704255851e 0x74000835884df 0x11442988575066e 0xf7420283690f3a) (w 0x1da4210841f07be 0x15842b187bb0fc6 0x1082000c3930aba 0x110200ec0f3011e)) (q (w 0x24a2047c1e503b2 0x46c12789d71276 0x8c401286cd01b2 0x11143a9411b836a) (w 0xac1cb8441070a 0x9340c683570bca 0x1b340f089bf0b1a 0x8c411c85af00e2))))) (q (q (q (q (w 0x46c36881b50d8a 0x232208dc02503f6 0xbcc08d88eb01ba 0x9433f86ad03f6) (w 0x46e0aa849681bb 0x183a021c0430289 0x28d42ff41018202 0x2322030c0610452)) (q (w 0xf444234155824e 0x1c142e78872831b 0x191a0c6c18d0d3e 0x6342ec864f0d1a) (w 0x5d4037810d07a2 0x6dc2d780710042 0x10940aa8185004e 0xbcc46a829104ba))) (q (q (w 0x23240fd8113026a 0x5427284e708f2 0x52c12b8239004a 0x9440dd89430616) (w 0x9440dd826504b2 0x940fd89cc82ab 0x940548155061a 0x940fb80a28153)) (q (w 0x259c13181168147 0x227401e80a30376 0x12f408bc7a3004a 0x45c147810282ab) (w 0x2d4064411782aa 0xb7414b40b58786 0x259c13181748193 0x4d405a80c90376)))) (q (q (q (w 0x45c17a82f30486 0x2d605187a302aa 0xf417a812302e9 0x98c012889d0f46) (w 0x2d442681bb12ce 0xbbc52c403d8146 0x213444e803d006e 0xf601280b509d2)) (q (w 0x2d625f87eb106d 0x17dc20781690be5 0x29605280730baa 0x27d40d182bd0c25) (w 0x2d605287d7016a 0x193c32881890c99 0x27f2064c5fd0c76 0xc340d184fb0566))) (q (q (w 0x52411c833f0a4a 0x9406480a5016a 0x7b427d80fe814b 0x68c0a487590a4a) (w 0x3fe1fa84e6816b 0xbac08bc2950fda 0x48e01e8025061e 0x20419680330fa5)) (q (w 0x44c0f6820710ae 0x5a209ac2f505e6 0x1bac377860b13d2 0x12fa0aac6ed0d36) (w 0xbdc0f681550102 0x32409a880307ea 0x27c1228003004a 0x8e409680e90136)))))))) (q (q (q (q (q (q (w 0x64c0de8117061a 0x52c4ba8025002a 0x45e054803d0246 0x1c0c38284470475) (w 0x552096c70711ee 0xc3415988370102 0x9406480a504c6 0x1a9c0b38154814b)) (q (w 0x52c4ba8277014a 0x28c08b81bb0246 0xc0648245025a 0x9400a803d0152) (w 0x5540b38220814b 0x29417a811310ae 0x52c4ba82450192 0x2a4001812d0246))) (q (q (w 0x2960128015007a 0x1b92064c0250489 0x153c2c483cd0662 0x1a7c30782bd0542) (w 0xc38388f70e06 0x9400a803d12ea 0x107208bc0c90152 0x153c4e2876914fa)) (q (w 0x18a422482a102a2 0x5c427682bd00fa 0x1b5c33286e7016a 0x27a42f486eb0dde) (w 0x48c001814b0c86 0x9400a803d12ea 0x4b608b80c90152 0x14643b4801d044d)))) (q (q (q (w 0xa842a6854f0a82 0x68c05a84c9057a 0x3cc0468420803b 0xa842a785190ed2) (w 0x7403984c9057a 0xd43e4401d8346 0x74326871700e6 0x4b404581750252)) (q (w 0x294001814b0146 0x5401e89750246 0x45c06480a9004a 0x1c5c15e820c803b) (w 0xa8415e84c8806b 0x162c2958551048e 0xd40d18331079a 0xc0a580a3003a))) (q (q (w 0xf44ba8123014a 0x3240548025002a 0x204305401d822e 0x7430985fd016a) (w 0x2a409180030296 0x46434d401d8192 0x544ba80030c76 0x180c01e81170152)) (q (w 0x76012801d0d4a 0xd619883951075 0xc3c175805d02d5 0x22e012869a80e7) (w 0x2361be84210d3d 0x164c046826d0d3d 0x1f2429387290afa 0x52c122863b092e))))) (q (q (q (q (w 0x180c01e801512de 0x2a4012867b00ee 0x942f080730116 0x11140184073807a) (w 0x1a9c23c846b0b6a 0x8e40f0893b1486 0xc4417588930566 0x544b7801d061e)) (q (w 0x2a4012803d0d52 0x7cc0dd407780e6 0x1084186838b00ba 0x1ca4353859304d2) (w 0x91431d82e902ce 0x1cc03b814b0d3e 0x544b7867b0116 0xf405180a9004a))) (q (q (w 0x7bc3284073803a 0xbd408988730bfa 0x14ac2a8829f04ee 0x10fc19683cd0b16) (w 0x79c4e680b708d6 0x98c18682b303b6 0x1da40f54077804a 0xa840a8854f0bfa)) (q (w 0x22c0cf822c8117 0x44c273846b0802 0x1fb414a893b1486 0x22e0dd814b0566) (w 0x1bba046c46d0139 0x2040cf860b09da 0x7b423584bf068e 0xbdc1fa81c4813b)))) (q (q (q (w 0x22c1868239013a 0x1dc23384450006 0x1cc0a58975048a 0x2a4051803d003a) (w 0x139204ec025002a 0x1dc0dd809d03aa 0x1cc0a58975048a 0x28c01e8025002a)) (q (w 0xd543ca409d803a 0xbd40898857065a 0x5427484e50526 0xc2052c7a3004a) (w 0x2a401282f708d6 0xcc0c3843e8063 0x13ec25a82a3033e 0x215c292832d105e))) (q (q (w 0x44c0938125028a 0x9400a80a50062 0x6ec1f6897500e6 0xc600e80a3007a) (w 0x13a427282930581 0x2740184033811a 0x27c050809b01d2 0x91403b808b061a)) (q (w 0x74039814b12ea 0x28c0128015007a 0x108406085928063 0xaf4205808b8e86) (w 0xc42fe86510c8e 0x1cc0a58975048a 0xc60128015007a 0xc4134805d0619)))))) (q (q (q (w 0x25d412280770376 0x9401e80a3002a 0x42c0a58073003a 0x4200ec123007a) (w 0x62a00ec01d0152 0x225c09e40318362 0x1ce129826a807b 0x1114159839709f9)) (q (w 0x1f2c475815b0e36 0x1c3c10e80dd01b2 0x46a03bc6510dde 0x16f430b852b01a6) (w 0x1c6c4b58907021a 0x259438f408d888a 0x26c04684408137 0x9c4e182390dde))) (q (q (w 0x64c35489cd0bee 0x237c0fd889d0522 0x270c11c81fb00ee 0x1de2fb8651004e) (w 0x1c3c10482650135 0xcc11e408d9386 0x7ec212889d128e 0x5f44a34033811a)) (q (w 0x1b4c212871b02b6 0x1dc019802501b2 0xac01086510bee 0x270c2bc822f010a) (w 0x154089870f017a 0xbcc0fd86ef1192 0x92453e402183f6 0xae03f8143138a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53337727782236466855428567070469783581),(1,1425454),(2,1080966727188471920),(4,1026919682631073927),(6,8412526041763293757582),(7,8523422707025748263080),(8,1425561),(9,460550267830307604527801688089),(10,1491030),(12,1860050973440532502),(13,9150449851754152206400),(14,16980123835),(15,1139540460647653546),(16,1116995523670302840),(17,1121499123901980838),(18,1581239),(19,102816082485383),(20,8486322025807343861928),(21,1115169304938936697450249158450196148132208655),(22,1121523863114916015),(23,12322933991431280402446),(24,1040424433863508106),(26,255044967790932804960025493521),(27,116010692018355),(28,2039994),(29,9335174031760842088676),(30,139104396083376),(31,1121528812863299737),(32,9335174030110702010446),(33,389297484450782980684600217586529355317254),(34,127008761127081),(35,113643491624268673533354039),(36,1121528813870252205),(37,131951596798041),(38,869295894897623185),(39,23879015370789649801011222),(40,16980517069),(41,828762946549137542),(43,132506654728361),(44,12618009843414642122777),(45,864774697848676383),(46,139104395665589),(47,111611772813446),(48,75262753434885380256178200),(49,100953829121806994521063503),(50,16980476061),(51,1080962878159519856),(52,124257364730029),(53,1139547609419481166),(54,10470162465),(55,16107307089),(57,3793243925979410381319320543420438),(65,11806758476516061282336),(68,9298280512273448853643),(69,2454411749009051610380375347691542),(71,127006882013353),(72,10201727009),(73,708186330525489717430808944659),(74,139101979762863),(75,103374594954741094082338838),(76,1139543212044017839),(83,515041091275998237371667669128),(85,13577853039091116417041),(86,139102986379445),(87,279803768576604373966018437152),(88,68915671624572380950765718),(89,113643491678320666228826199),(91,139104865845433),(92,463043376061025054576750100511),(93,1080947479962918993),(95,1020135437826175645975857856537),(97,1540295399897227334),(98,12986944724889504055321),(99,6899870498174692049030),(101,12886147105),(102,9150666051479267565734),(104,86749762600709384632279065),(107,12987052816778924843040),(108,596756014607177867081553363110),(110,127005874454574),(115,1085495067505189009),(117,2072781),(118,16107044897),(119,136355347628144),(122,34156139369260889183739936),(123,10589570629969407311928),(124,138548666441817),(125,1139547061005803703),(126,1121499123834757255),(127,16980541595),(128,83567246057496),(129,1121530462466408600),(130,12886179873),(131,1121515066954801321),(132,6899906540717217235095),(135,9298194924632094924832),(136,1139513522142986408),(138,8412544060560386654376),(142,106114684493969),(143,16912711713),(144,120960373178443),(149,1040432681274720409),(151,9187577545776241746090),(153,12482633743),(155,229),(156,837748702038335567),(157,100617461899411),(158,16980476104),(159,9335137994165515092113),(160,76473745650164369345388712),(166,85772107784223),(167,16912425049),(171,626464155262989654142744985622),(176,106394770366017759777251360),(177,100953792277812807297785870),(178,105565599309857),(179,279803768576604364068803043350),(182,1080969470195408960),(187,129757540212911),(188,34156139261164601313984526),(189,124258371461259),(191,737901123225207328692987297831),(192,91819019944070),(193,842273745968119942),(194,98416089710726),(199,36574286124867380379582496),(200,102816284008587),(202,1612416770911297606),(204,279805582297415733729571758112),(205,1116976274834137118),(206,139104865443997),(208,139104395853993),(210,255044967754003262176997064721),(211,279803768244540444497489870862),(214,1116998272918429726),(220,1116998272919207993),(223,1035923583082487942),(224,102816082632846),(225,85772108308513),(227,1139540462862508213),(228,1026919682631073959),(229,96218407903247),(230,16980517090),(231,824242854582894678),(232,2398324455051618361358),(233,34155733468823776454246414),(235,5801232187299396441460599062470678),(241,931034277164691447956012998678),(244,138548129423375),(247,544983387359043609),(248,1116994972370346041),(250,869290946961055897),(252,26297162157928485549760526),(255,100617193595030),(256,5030631862443314122602504318738464),(257,46848790428935384109146126),(260,8892357563211104788655),(261,9866182799),(263,42041784819369028507202486142413168672),(264,106114483200033),(265,129757204529307),(266,9150666030035837517881),(267,15680241426590918516753),(268,12323073621712031006734),(269,131948911910927),(272,1080990361923018823),(273,45943645779875041280000025),(274,12618036865563303231567),(277,824258249356419210),(281,136128400686889749762659555718424179056646),(283,75264524642111064458494120),(286,1135039062660833455),(287,102264782725209),(290,12215058455),(291,86441110935733452277014553),(292,3579060206902842753046),(293,103367622153040725921095702),(298,8523229028602338467990),(303,1139543209426657434),(304,132503701938349),(306,134702725243055),(307,2398328957001978265617),(311,869290946692620441),(313,16980516957),(320,100067639189650),(321,837770698043064486),(324,16980074669),(326,6899906538516784431238),(333,102816552485037),(355,10551929459065653248025),(368,869290946692645017),(372,10551893420373096783894),(398,126449676247070),(403,22951780374),(407,842273747645841542),(410,12483240025),(418,1035907086716551249),(420,29319845686869884500394006),(430,837770698043023529),(432,1504253408134668358),(433,1121523865061089449),(434,106115221545105),(437,824254950418882710),(438,1139543212178481356),(439,136355548889177),(440,9335169496821039169690),(442,16644522073),(448,1085494517279613073),(449,3579060207452397232153),(455,96218878623889),(460,931034277164691447956013244447),(469,129755929600173),(473,8412557571358463312011),(476,15168037003),(477,86441406191725022686732313),(478,1117025214175502509),(482,126456722677824),(489,9187523493234663153830),(501,9187564045974153863337),(503,819754099772031030),(504,704545),(508,12550774938),(509,1121515067424448672),(511,9298028302446233854097),(515,30226576963107594317611036),(517,131947905556510),(521,1040428282691068039),(523,12359755408787904864270),(529,1121523314097250473),(530,1884387),(532,10551893430268634284049),(533,11142671152178029518890),(541,571996609764109550677930729494),(549,1121528814205796521),(550,68915671624572380950904982),(551,29319661219450040407744537),(562,614091105974070521880817033383),(564,1139547611097399465),(574,824254950485975175),(576,16174915754),(581,564557182022306435738145906703),(582,19647110820264355939172366),(584,6714966154390892969998),(587,10551893412126692392977),(603,837770147884556457),(607,14508844018487257410486286),(608,105565397712943),(610,10201784459),(615,837770147146154130),(630,4464580488031405129753),(633,14315123789751604543522),(635,15089733908562725388294),(637,3449143),(639,3514655),(652,3514649),(657,828762948495417479),(660,1116998272918749241),(661,3547423),(665,3186983),(666,102816082608267),(667,3186987),(669,16175087821),(670,12550750235),(672,3481903),(676,1589801458478759958),(677,1292586425543950368),(690,3547457),(696,15052993570294320398402),(702,3481935),(705,3383639),(706,3449175),(708,3514711),(712,3579060201952221806617),(720,3383655),(722,3481959),(727,102816082608270),(736,24181431311140196295327758),(739,23879015370781403396653070),(742,8296213655892576140887563882962958),(751,11437373169657520209951),(767,810742502202212376),(795,128104850071694),(810,9187577558973266985127),(815,102266662387880),(821,98967590600790),(822,80273610948704),(825,15168258157),(826,792729753094414482),(828,138550546104488),(835,134702322532448),(836,1121521666105114777),(840,1121502421899804825),(901,1035926881885814886),(913,12322934001327489499206),(914,16980345005),(916,3383583),(923,3449209),(928,299615645461932311582263738393),(929,36574286124865180886564896),(936,1080943081916342302),(939,11806425149669892284448),(941,11475992606),(943,10551974489564368805902),(944,139104396050640),(945,139104396001482),(947,80273610948694),(948,3514721),(950,138548264124550),(953,1040432131049119914),(955,3383607),(962,1292581477405999126),(964,2547999),(965,12987052816778589241376),(966,139104060137650),(969,1040432131183337622),(970,139103523545288),(971,136351656386614),(979,12655605966224877092920),(985,129755929600175),(989,3383631),(992,1135044010932306022),(994,6862837375893399404570),(996,26599578080260235488075790),(997,1044962120432017583),(998,1040432130981970062),(1001,102814740168782),(1002,842269899086766219),(1003,14508844000472858901004302),(1007,842274297670213779),(1009,3481969),(1014,102816753819802),(1024,10552181672741024563231),(1027,931024605758134528723592339478),(1037,1062974868466008232),(1044,29319698112943136233275424),(1045,12986944727638752886809),(1046,136905573990569),(1048,10551929440923711389721),(1051,16926990841650492131688462),(1052,1121528813870252208),(1053,29319698144468883111936022),(1054,106115221397657),(1057,134702725243050),(1058,1292586425275514912),(1059,29319698112917294823981070),(1060,16980517084),(1061,710650428004830577800832614425),(1062,139104932823221),(1064,26599578134303431016497166),(1065,29319698112917294823981078),(1068,1040432681274515591),(1070,36574286124867380446691360),(1074,10551929453568162258958),(1076,98967590600800),(1081,10551929453568162258970),(1083,1892581),(1085,1121502422503882782),(1087,1085497268072161425),(1088,36574286156395326617550880),(1093,96718234826095207838384153),(1097,132504104468625),(1105,1121523315305160857),(1106,120960373448843),(1109,1139547609419415733),(1122,12550750365),(1124,12550791322),(1126,1085463728604979342),(1131,1139540460647669941),(1136,1657454962584191024),(1139,98416425255046),(1141,1040432681274695830),(1142,788210208669253766),(1146,127008760971407),(1154,9664061455),(1158,26296202859679909463449614),(1159,12322934001327489499150),(1160,100954161410866409458188302),(1166,8412526042313250930856),(1169,98967590600734),(1177,96218878623886),(1178,139103389049005),(1179,139103388950701),(1183,139104396050608),(1184,12986944725439192760337),(1187,124258371461295),(1188,102816753770665),(1200,139104932954293),(1201,1139547611097038878),(1210,16644243545),(1211,16980574381),(1215,96768768655499),(1217,127555698098265),(1218,842269347921715334),(1220,12987016787981637378080),(1221,138548934352927),(1222,14564303000),(1223,106115020071065),(1225,138548129570897),(1229,138553900851271),(1232,1044962119425318983),(1234,1135043460975173737),(1238,74051171000359422397972512),(1239,96768768712870),(1242,102816283811987),(1246,124806650757288),(1247,8412557571359201657000),(1249,12550799535),(1251,842269348726972551),(1253,68915671629080378624761991),(1255,139104395567259),(1259,1040432681274720431),(1260,69823878640316744065187990),(1263,8375664084311025746090),(1264,1121521114201645228),(1266,98967590600782),(1271,12483493911),(1275,279803768724178316658479456278),(1276,12322780866295170981919),(1279,11806425149670160719904),(1281,134702725259445),(1282,23878056036510077672480790),(1289,12550791325),(1293,1121530463808970936),(1299,1139543212379472041),(1301,139104396017840),(1302,9335174032305966874710),(1307,1085497268072161446),(1309,139104395854000),(1312,1121498024323154006),(1325,102816149790862),(1331,12987642814168969183264),(1335,68915671624575129729958038),(1336,1121515067961442473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2067173 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xc3a019c1010c0d 0x844030815910f6 0x1560a581c30122 0x32030c2570d21) (w 0x26ba03bc253049a 0x152c24b407f849e 0x7401c408d872a 0x1360b9804c8137)) (q (w 0x20a204ec1930281 0x44c464409f8726 0x28e00e86aa8143 0x2961dd83d91089) (w 0x191a054c4110299 0x2a420880b58386 0x30600e86048153 0x3260da89af1239))) (q (q (w 0x39c38e40e985aa 0x39e1c589930f82 0x372085c1fd11d9 0x21dc064410d8982) (w 0xb344f0800e8193 0x136a007c87705ae 0x45e1e883d90d0e 0x181208cc14f0e3d)) (q (w 0x247208dc63d02b2 0xcaa091c13703ea 0x4dc3ca4129826e 0x2609b8008825b) (w 0x1a2209ac13706d9 0x4dc4df4141826e 0x53e09b84648287 0x27620a8c1371395)))) (q (q (q (w 0x4dc5374155826e 0x5a609b881a82b7 0x45209fc137027d 0x4dc01d4115826e) (w 0x5ae09b83b28077 0x11320b8c1370915 0x4dc0064175826e 0x10609b8040801b)) (q (w 0x3620bec1370391 0x4dc05840d9826e 0x61e09b82088163 0x8da0c4c1371455) (w 0x4dc03b418b826e 0x3a609b80e880ef 0xd9c078823301e5 0xc2410f82a081e3))) (q (q (w 0xae407885190ac6 0x1b9c332807900fa 0x1d7c0a286c50dae 0x1ddc39480d3048e) (w 0x1d4203cc41d0842 0x108420e865304e6 0x544011407d87ae 0xc9a078c197059a)) (q (w 0x48a09bc6d901c2 0x48e12c826f131e 0x192022c46b0089 0x1aba032c6e108fe) (w 0x1d42f3825b14b6 0xc6418a81f900e2 0x19431381530db2 0x1822032c6db0dae))))) (q (q (q (q (w 0x4404089f9082e 0x1b6c36b80650d02 0x622032c317062a 0x54e15d83090472) (w 0x1aba032c0650c81 0x10dc0cf80710b5e 0x161c2be85a50712 0x63618d8317062a)) (q (w 0x161c2be87230db5 0xc5c18a8641026e 0x19636b80650dbe 0x4430480d5009d) (w 0x1b5c18b83150d02 0x1b5c0c68326809f 0x1a40ba41378dba 0x19434c86af03f6))) (q (q (w 0x4de2128137019e 0x19040af804f0db1 0x19434c80250d86 0x4de09b804f8db6) (w 0x14ac18481cb0291 0x14f42e3418d8aca 0x6d40fd85af00e2 0x19040af8317062a)) (q (w 0x1b5c36d80250d86 0x19434c86af026e 0x4940c0404f809e 0x1960d983b9051a) (w 0x1ad41ba80c30165 0x169c2d085890b86 0x1acc2238331086a 0x19401c86b10d7e)))) (q (q (q (w 0x2ce2188425033e 0x4de0cc84ad1101 0xdd41c9863d02be 0x111c01286ad0d6a) (w 0x1ac435980390d7e 0xe4c22381368333 0xee43e9828c826f 0x68c01381748347)) (q (w 0x7ec24a823d126a 0x41410186468363 0x1bcc0428331051a 0x6c40bc839300de) (w 0x11e41ab80710472 0x251c2d788c50462 0x2cc0cc81fb02ee 0x10c421284950772))) (q (q (w 0x743644085804a 0x3f400440b38e12 0x182c16386e282f3 0x2141a2849c8333) (w 0x8e40a385270fc6 0x16bc118847900e2 0x5de21281fb02ee 0xaba002c0050d79)) (q (w 0x123415982ab0212 0x16bc11880710472 0x6d410e80dd03f6 0x149c22282168213) (w 0x178c19684290882 0x6d408487c50d62 0x1aea0d8c21d01ba 0x5da0d9c1b1010a)))))) (q (q (q (q (q (w 0x6c421281b300ca 0x3641794177800a 0x36603281fb02ee 0x14092890f0cd9) (w 0x271c12d81a3051a 0x51c293857d01b2 0x251c118807106ae 0xee403281fb0b5e)) (q (w 0x1aec042800481b3 0x1c41c585c08347 0x53e0a782350952 0xcc42f180750b8d) (w 0xd5c0a786b304b6 0x1aec0d1876308fe 0x36401c86b10d82 0x71c0b440d9884a))) (q (q (w 0x28dc02b8129025a 0x6d403f847f00a2 0x1dc09d84ce80a3 0x1c406789ef046a) (w 0xdd41c9884710a6 0x1435881b50d6a 0xe4360805102ee 0x5fa03bc0d90212)) (q (w 0xb0c27985330a6e 0x27fc1138205057e 0x1974120842b0eae 0x4f203fc1330d6e) (w 0x366113819f146e 0x11fc06c82390079 0x15042ae807f0d7a 0x4cc0a385270e52)))) (q (q (q (w 0xe435686c10d7e 0x1dc00180250532 0x2fc077403d8862 0x2941c588390952) (w 0x62437f86190e12 0x1c2203bc21d0022 0x12bc2a4407f82b2 0x34c0ac885d083a)) (q (w 0x912099c3e3057a 0x110209dc0cf055e 0x116c16b81af07a6 0xcb431b8440827b) (w 0x160c43283cd00e2 0x6ac2cf85930a56 0x1fc329414781c2 0x53e078817880ff))) (q (q (w 0x1eec2c9878b0d7d 0xd7425b80e882ef 0x178a074c1930022 0x1ac40b1817980ea) (w 0x2ac06e417f8c7a 0x219419686950f96 0x1af42f18075005e 0x167c2cc852b0fc6)) (q (w 0x18f41ba821d0842 0x1acc036806f02fe 0x1b435981770d62 0xbe03786b50022) (w 0x58c36080510d29 0x1eec2cf852b10ca 0x5e41eb84210b26 0xbc008806d0c7a))))) (q (q (q (q (w 0x4e435986bf0d6a 0xbe01c86b10d6a 0x1ad2037c9ef092d 0x1d6359806d018a) (w 0x1d435a83950d61 0x1ac4037863c80eb 0xbc036859f0a56 0x183c4a0860a80df)) (q (w 0xe44ba806f00ea 0x1b62f1802f00da 0x8a030c17300c1 0x1be16b836303be) (w 0x51203ac0a110e5 0x84a055c29f0f12 0x2439281f7090e 0x1af2004c0fd01e2))) (q (q (w 0xd9403640dd824a 0x3c600e871c80db 0x44078883d00d9 0xacc10a82bd0c2a) (w 0xe62036c71b0532 0x153c3bb85890b86 0x1c6c1b7806d0bbe 0x1b637d864f04ee)) (q (w 0x1d7c02c837f0189 0x13fc327861500aa 0x1af202ac7690b12 0x8e4038800314b6) (w 0x57c184890d05d2 0x13fc07087050dda 0x177c3bb855d0a9e 0x125a02cc6fb0c9e)))) (q (q (q (w 0x4403085f502ba 0x13fc02c86d100aa 0x1c1437685df0a9e 0x15637d864f01c2) (w 0x6d4126820b1265 0xc3436840598192 0x12fc15981d10472 0x86c12280550c2a)) (q (w 0x1b400880ed0c9e 0x1c00581830d4e 0xc17b81ed04ee 0xbd406e88c901ba) (w 0x13da003c6bd01ba 0x13c203400b809e 0x1b6027857080ab 0x206ec04f0b99))) (q (q (w 0x13c0214001809e 0xae027802a8087 0x432027c0250981 0x53405a40ed804a) (w 0x2360ae808c816b 0x75a052c1590149 0xdfc1e640f181aa 0x212c05f81490b06)) (q (w 0x2fe1c580d50e3e 0x3f647580e30215 0x1f7c0c080890321 0x4416c85230046) (w 0x18436a40898d82 0x5640af85f90c32 0x67c502410b82ba 0x1f0441c84410472))))))) (q (q (q (q (q (q (w 0xe2c19683310e3a 0x2943e48167021e 0x20430c80f902b2 0x38438480030022) (w 0x43637f86530d56 0x51c016c02d0cf1 0x1f040738261018a 0x39e218810b0e3a)) (q (w 0x167c09cc52b00e9 0x42c37880e71312 0x266c050859081cf 0x186407c80e7028f) (w 0x162a073c6530dfe 0x4e607083cd0272 0x7ec12d803f0051 0x4e41e88425047a))) (q (q (w 0x1c644cd81a50bf2 0x1aac07086f10216 0x210c1c786788053 0xacc26e84db0872) (w 0x228c03086d50106 0x8e4470403f83f6 0xd5c09286750f66 0xfc0f482191192)) (q (w 0x1ca43f1857d0aba 0x8f403a81fb0a4e 0x1aac086810b01ce 0x1c741c986ff0ca6) (w 0xb201fc6f10e12 0x228c01f845304c2 0x1aac378810d01ce 0x164c0b0402d8e12)))) (q (q (q (w 0x1d40fd87290902 0x1c2437886530dfe 0xa401683d10282 0xe4086810b01ce) (w 0x1bc432986ff0d56 0x167c0b040298e12 0xacc007818d04c2 0x1b5437881b50046)) (q (w 0x1bfc06a8147004a 0x19e45018a1a805b 0x43c09e8049001e 0x2940b3838b0e3a) (w 0x354360802d0006 0x22402d861901f2 0x194c37f8029004a 0x1c72014c7090de2))) (q (q (w 0x3540528167017e 0x1bfc00180110c32 0xb6384815f0232 0x266c2cf81b50319) (w 0x1b540af8383018a 0x1201fc0d5004a 0xb1401f8393017e 0x1c7c37886ff0c32)) (q (w 0xfe01286d502be 0x11144d289a10185 0x12638f874309a6 0x4ac47385350d81) (w 0xacc29181b511d6 0x160c2cb87370092 0x57c1c989890b26 0x1b54016803f0dfe))))) (q (q (q (q (w 0xa408c86f1004a 0x1c62024c6530e12 0x1bc437f8049026e 0x57c01481190e3e) (w 0x1c2432980250daa 0x1b0413081428093 0x12438e82b3055a 0x1c2408c803f06d6)) (q (w 0xa401286d5005a 0x2a02dc6530de2 0x1b402a80dd00f6 0x1d0c1b083af0722) (w 0x36c256805b031e 0x92c11280cf01be 0x1c4439487bb0b06 0x1b540af871f0cee))) (q (q (w 0xa408c86f1004a 0x266c38c86530e12 0x1f54029400b8dfe 0x16c29186c101c6) (w 0x12ac22284d30566 0x10841c5899304b6 0x57c38f85930b86 0x9436a802d007e)) (q (w 0x1c2401481190de2 0x2c024871d0ca6 0x17e412d897e8017 0x38c07284970eda) (w 0x61c064405b819e 0x1e4c475836b051e 0x164c12d8a6680c3 0x16c3b6872912fe)))) (q (q (q (w 0x57c37880e301ca 0x6d403080250daa 0xfc024871d0016 0x194c01286d5005a) (w 0xa408c87090de2 0x10e40c685ca8017 0xce4222843b008e 0x96c1c084130956)) (q (w 0x38408c838b1326 0x1c24329815f0dfe 0x1c7c00586ab0576 0x57c15d808b0052) (w 0xa408c871f0e12 0x194c00586ab01c2 0x384045402d8dfe 0x224a01fc6ff0d56))) (q (q (w 0xc32024c99302e6 0x262c024803f0566 0x12612c87090246 0x67c29588011199) (w 0x111426984ed0b96 0xfc1c589930956 0x12430c8159057a 0x1bfc01686d504b2)) (q (w 0x46438f87090ca6 0xb600586ab0052 0xaf442884b51219 0x44040861902b2) (w 0x12607087090006 0x186436a821107fd 0x5640af811f0bf2 0x16e384865302ba)))))) (q (q (q (q (q (w 0x1864432804d03d1 0xaec15e852b0daa 0x262401f859f0566 0x124016871d0726) (w 0x1c2437886530dfe 0x1aac01481190e3e 0x12aa016c05b0016 0x1c412d88cd032a)) (q (w 0x1c7417488650006 0xe2c1c9852b0b4a 0x20ec2c585870bf2 0x1c644cd824b034a) (w 0x1aac070805b005a 0xa438f81190016 0x1bfc32986f10e12 0xa61c588288017))) (q (q (w 0x201a016c0e10349 0x9c475403f8576 0xf3400b8042804f 0x13fc2c480f30126) (w 0x34c2ef854f0a32 0x10e12d893e802f 0x12619883d90f91 0x13615e80d30155)) (q (w 0x41a02dc25511d5 0xb8432f406180de 0x1ee0b286b480db 0x2261668a0309b5) (w 0xe2045c0150d66 0x25d427083f30756 0x24e30780f90e4a 0x1e340b88277106d)))) (q (q (q (w 0x260c15981db047e 0x182c2fe824508c2 0x183c27080a9025a 0x25d40308603097a) (w 0x44c03940a587a2 0x2ec4fb83490006 0x7401984690096 0x183c04685d50c0a)) (q (w 0xf444ba80610c06 0x29c409440738c16 0x482046c0951292 0x69c01b8281017a) (w 0x23400180810172 0x7430384690096 0x91403984190072 0x184052860b0bfa))) (q (q (w 0x12ec25e80930bfe 0x183c07c897507a2 0x109433980f4806f 0x182c22e84590096) (w 0x111405483f3025a 0xdc273840109ae 0xf444ba860f01f2 0x12e4e7825e806f)) (q (w 0xfe2039c12702d5 0x1cc3b380098012 0x19ac07c811104fe 0x54359806f0116) (w 0xf444ba803707b2 0x24e01c89748117 0x44413f80090309 0x22443480730013))))) (q (q (q (q (w 0x22c1e889750126 0xfd43f640898016 0x21a2049c84d1156 0xf4438480930536) (w 0x22c4ba80890072 0x1c1444580028113 0x12ec234855d011a 0x1c24059869f0e52)) (q (w 0x191c01c806f01e2 0x1bcc044882d0dca 0xdc4ba83d10116 0x95c16e81168113) (w 0x8441fd831110d2 0xf6406580b50122 0xf44044814b07e2 0xa01bc03712ea))) (q (q (w 0x99409740898846 0xba4001408b83f6 0x167c464852b011b 0x24620083f5083a) (w 0x514049c0a10005 0x1acc04880f705d2 0x28616286450dc6 0xdc4272804505ed)) (q (w 0xfd442e87ed0972 0x1d5a022c2c50802 0x67437d862b0002 0x7fc4a48a270006) (w 0x55402280ad02b6 0x33c37186f50d66 0x1b1c37f82c50142 0x1bea000c6fd004a)))) (q (q (q (w 0x1be42128741039a 0xb1437f89770002 0x1bf437986e30d8e 0x14ac1dd4001804a) (w 0x20ac464859f0006 0x1944377840107ea 0x262407784e88143 0x20c2052c7290b26)) (q (w 0x294054c3bb0126 0x1bbc32886bf0142 0x28600580370e0e 0x1d0c1b3813100a9) (w 0xea4256822310ba 0x1adc124803d0026 0xb1435a86b10c7a 0x12b41bf87428027))) (q (q (w 0x1e9c0ab8149079a 0xb14005809101a2 0x63c00c8592807b 0x212420540199056) (w 0x10040ab84ad0e86 0x2c01b803d0032 0x16140f1403d858a 0xeec00140558e6e)) (q (w 0x157c01e86470106 0xdc16280550a4a 0x640988628807b 0x1b943218199033a) (w 0x1494048c305007a 0xb1400980550abe 0x2c01b80ed0142 0x2a419887848027)))))))) (q (q (q (q (q (q (q (w 0x194435f87170143 0x10043d340a58dde 0x1aec0f8824b0032 0xdc35a86b10d5a) (w 0xc42482008157 0x157c00c80830802 0xb1401e80550dca 0x660058037014a)) (q (w 0xc1c1809902d9 0x1b2431f804f078a 0x109405280ab0032 0x2c01280370026) (w 0x102c4d6820e8027 0x25240c480030c9e 0x11405682ed03fe 0x1944321803702aa))) (q (q (w 0x25dc012863f0336 0x193c23f80fa8033 0x194400c864d026e 0x3544f786470c86) (w 0x40058013019e 0x161404b4001806e 0x14940dc801389f6 0x1afc35480a9003a)) (q (w 0x91400a86ef0ca2 0x13401588368033 0x7bc09982bd002e 0x1a5431e865d0d6e) (w 0x1b2200bc6b50d62 0x157c29280910036 0x5c00e81b900aa 0x54122800b0032)))) (q (q (q (w 0x1ad2000c0370002 0x32c03f801d0236 0xcb404740018002 0x660518696802f) (w 0x23200dc9890441 0x9c473402580ea 0x8e406c402793ae 0x18542a0807708fe)) (q (w 0x59c04085270e52 0x1314013800305d2 0x182c2fe803702aa 0x9e30281010c1e) (w 0x11fc1c588d7027d 0xd430a883b0baa 0xdc30981370662 0x4302860d0c2e))) (q (q (w 0x7ec4ef80cc8057 0xd64bb8051036a 0x175423f887f0259 0xba4133861501ee) (w 0xacc01a8003015e 0x18144bb802b004e 0x182c2fe8617006e 0x9e00081010c1e)) (q (w 0x13ec2c2803f0795 0xf6292802b8e6e 0x186201fc605004a 0xdc01f8603004e) (w 0x182c2fe86170c1a 0x430380010202 0xcbc02f817a804f 0x5440a1827f084a))))) (q (q (q (q (w 0x33c09d82ad02aa 0x7fc176403f848a 0x2bc30a818900ba 0x182c01b80350006) (w 0x33c30381010c1e 0x25dc01f82b3048a 0x11600080270c0a 0x4dc30a847f016d)) (q (w 0x25dc01f80450c26 0x185c30680370c0a 0x181c080860f0c16 0x30400580270002) (w 0x600086190002 0x1acc0258a2d0075 0x214a013c015027a 0x1bec1c981670126))) (q (q (w 0x43598037004e 0x552013c6f30dc6 0x11635980151482 0x26409a806f037d) (w 0x29040a7802301d6 0x1acc00a80010096 0x214001404b884a 0x1be402586fb02ce)) (q (w 0x5401b86e3004e 0x65c00440278de6 0x409e804500e6 0xfa004c6b3002a) (w 0x2421289351482 0x540008027019e 0x2004c6ff0d66 0x26d402940278072)))) (q (q (q (w 0x53c007814302aa 0x3e09e8073027a 0x122022c96102d1 0x4540be870b02e2) (w 0x126022847f013a 0x16142c9801b0799 0x3c409a85250e52 0x3c075804900c2)) (q (w 0xa2406a8001006e 0xd2c05381828037 0x12ec03889050252 0x19540ec81dd0fae) (w 0xc0118241033e 0x1bac4f2808505ae 0x3c04e86ed0fa6 0xa244c68135029e))) (q (q (w 0x400d86c500d6 0x6e013800901aa 0xa2400780a10e05 0xdc013801b0dca) (w 0x2c00480d50002 0x100442680668037 0x21340c5882b1312 0xc2011c82b0802)) (q (w 0x116c0d08441000e 0xdc4c482890046 0x1ca42c980c50716 0x112a003c0010152) (w 0xcc4488870b08fe 0xdf442688a5000e 0xcb4200838b06fe 0x20ac0628989074e)))))) (q (q (q (q (q (w 0x15f42c983cb079a 0x149429387290b0a 0xa2406a80370152 0x1fb408140078002) (w 0x442684bd07ea 0x124425a88508047 0x158c3b480788063 0x704001888b0aba)) (q (w 0x1bb44f2803100e2 0x1ac15c898d0082 0xdc00386c50d36 0x8c000828901aa) (w 0xae40098524800f 0x2cc372869f01e2 0xa24011800710d2 0x2406a801b004e))) (q (q (w 0x194a003c00b006e 0x2a004c0270046 0xcb404440138512 0x102c327844f015e) (w 0x18ec15c800b12c6 0x191c0098923027a 0x19140008037004e 0x1c31f80090c86)) (q (w 0xe4011800a8013 0xb5c01f401b8002 0x258c205883b048a 0xe4009800b1246) (w 0x6c3238645063a 0x240038001006e 0x26c00040078196 0x1e003800b0013)))) (q (q (q (w 0x11fc2ff84bb07d5 0x1864009803b0ec2 0x422980070072 0x180c12280248047) (w 0x167c009800f0a56 0x8c30a89890072 0x401b860b0036 0x17f430680330c1e)) (q (w 0x11a4022400f800e 0x429d847f026a 0xa00dc0070c32 0x74c1ab8081128e) (w 0x4c00d8615013e 0x109430583310072 0xdc2fe800f0c26 0xcc307860d0002))) (q (q (w 0x2430c4001800e 0x3f2000c0070002 0x1c415987cd10b2 0x6d40008149031a) (w 0x44c42c89848007 0x1e084803502ea 0x25dc0fd80150c8a 0x400883750232)) (q (w 0x440fd80068013 0x602003c9770002 0x16bc0928127036e 0x20a007c0211192) (w 0x1d4394855d0a52 0x4400387970037 0x1b2408c83750002 0x2400783d70c8e))))) (q (q (q (q (w 0x26000801106ea 0x5435980070c89 0x16432f40218016 0xc067805b099e) (w 0x1ac44c4859f0a56 0x1c00280e90d6a 0x4407681b500a2 0x1af2001c00b0002)) (q (w 0x157c2cb81531312 0x1a5435f86ad0056 0x35c1398214800b 0x15742c980831312) (w 0x7ec29e8144800f 0x35c139816c8047 0x1ca42c980070842 0x2c002800f0046))) (q (q (w 0x1ac401e8074800b 0x1437786c50d36 0x11fc00f83ee800b 0x1a540fd800b00ae) (w 0x99407f82f6801f 0x1a9c1c9806307de 0x25dc00387bb001e 0x64354869b03f6)) (q (w 0x2c00280e10d2a 0x384015855e800b 0x14a434f86b50106 0xc00287070d92) (w 0x8400480010022 0x50c00b883a8007 0x1dcc155840b019e 0x6d402880350162)))) (q (q (q (w 0x25dc10e875b0002 0x193a002c00b0c7a 0x262403e84450086 0x158c39b8769008e) (w 0x6b431d80830abe 0x191c321863d000a 0x8400186510c7e 0x400880090016)) (q (w 0x26f40be88f48007 0x504451808b001a 0xe4009800b012a 0xe00080110006) (w 0x160828a1300f5 0xe00080110006 0x435981cf0161 0xa0c16a865e800f))) (q (q (w 0x1c00a40098002 0x197c0d48008800f 0x11f404385ae8013 0x240fd80650162) (w 0x261dc80010456 0x1aec34a802d0bc5 0x251c1fe88c8801b 0x3c00686b0801f)) (q (w 0xee40038009084a 0x24dc3604009884a 0x4008800900d2 0x1ad2004c003084a) (w 0x10940008011001e 0xa2004c0030012 0x1b043b18a3b06ae 0x1afc35883350662))))))) (q (q (q (w 0xee41de80070d76 0x1e0008011084a 0x1ad2006c25b1385 0xc12d800d000e) (w 0x1e00480010022 0x2c41fe89c7018d 0x4034894700ca 0x400881a30772)) (q (w 0x4dc35e400d884a 0x1aec35f86b1066a 0x10940008011001e 0x24003800d002a) (w 0x6c34f40138006 0x5400986c90d6a 0xc0008011001a 0x3a003c0070012))) (q (q (w 0x440038039084a 0x3c31e80030002 0xc21280010022 0x400280108007) (w 0x95c08e40038006 0x160018001005e 0x263c0fa816f00d9 0x40088003000a)) (w 0x400e800a8003 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h61 h94 h95 h97 h109 h111 h117 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u53 := (R u117 Z2700 117)
  have u121 := (R u57 Z2912 57)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u62 := (R u63 (R u61 (R u57 Z3125 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3137 57) 61) 63)
  have good : Claims4 f s2067173 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1070,Z2329,Z3922⟩,⟨Z320,(R Z1285 u121 121),(R u117 Z2782 117),Z4020⟩,⟨Z603,Z1606,Z3339,(R Z4134 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1971,Z3688,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1150 u31 31),(R (R Z2460 u47 47) u64 64),Z3944⟩,⟨Z399,(R (R Z1366 u31 31) u59 59),Z2897,Z4042⟩,⟨(R u109 Z653 109),(R u98 Z1736 98),Z3446,(R u109 Z653 109)⟩,⟨Z922,Z2056,Z3784,Z922⟩⟩,⟨⟨(R u1 Z199 1),Z1191,(R (R Z2645 u119 119) u123 123),(R Z3967 u79 79)⟩,⟨(R Z484 u2 2),Z1410,Z3010,(R (R Z4064 u29 29) u62 62)⟩,⟨(R Z723 u94 94),(R u34 Z1815 34),Z3540,(R Z723 u94 94)⟩,⟨Z967,(R u98 Z2160 98),Z3854,Z967⟩⟩,⟨⟨(R Z272 u2 2),Z1224,Z2693,Z3987⟩,⟨Z531,Z1437,Z3220,(R Z4101 u62 62)⟩,⟨Z790,(R u34 Z1910 34),Z3617,Z790⟩,⟨(R u82 Z1007 82),Z2241,Z3901,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1083 18),(R u109 Z2361 109),Z3926⟩,⟨(R (R Z352 u79 79) u103 103),(R u18 Z1299 18),(R u117 Z2789 117),Z4026⟩,⟨Z612,(R (R Z1631 u31 31) u64 64),Z3355,(R (R Z4140 u62 62) u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1984 u47 47) u55 55),Z3722,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1155 u31 31) u55 55),(R u98 (R u82 Z2577 82) 98),(R Z3949 u103 103)⟩,⟨Z404,Z1381,(R (R Z2909 u119 119) u128 128),Z4048⟩,⟨Z671,(R u98 Z1742 98),Z3465,Z671⟩,⟨Z948,(R u57 Z2067 57),Z3794,Z948⟩⟩,⟨⟨(R u1 Z211 1),Z1205,Z2655,(R Z3973 u79 79)⟩,⟨(R Z507 u66 66),Z1421,Z3071,(R Z4070 u112 112)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1829 98),Z3572,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z973 18),(R (R Z2191 u47 47) u59 59),Z3863,(R u18 Z973 18)⟩⟩,⟨⟨Z287,Z1228,(R u117 Z2732 117),(R Z3995 u107 107)⟩,⟨(R (R Z561 u79 79) u107 107),Z1442,(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4107 u103 103)⟩,⟨Z796,(R u34 Z1922 34),Z3632,Z796⟩,⟨(R u82 Z1012 82),Z2269,(R Z3906 u103 103),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1103 82),(R u109 Z2365 109),Z3933⟩,⟨Z374,(R u82 Z1322 82),Z2799,Z4032⟩,⟨Z617,(R (R (R Z1656 u94 94) u95 95) u128 128),Z3397,(R Z4151 u62 62)⟩,⟨(R u82 Z906 82),Z2016,Z3756,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1177 u95 95) u119 119),Z2594,Z3959⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),(R u57 Z2922 57),(R (R Z4053 u29 29) u103 103)⟩,⟨Z681,Z1763,Z3493,Z681⟩,⟨Z953,(R u34 Z2126 34),Z3823,Z953⟩⟩,⟨⟨(R u65 Z225 65),Z1213,Z2673,(R Z3979 u79 79)⟩,⟨Z513,Z1426,(R (R Z3094 u59 59) u64 64),Z4075⟩,⟨Z780,(R u98 Z1840 98),Z3579,Z780⟩,⟨(R u18 Z983 18),Z2223,Z3875,(R u18 Z983 18)⟩⟩,⟨⟨Z300,Z1232,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4006⟩,⟨Z588,(R (R Z1494 u94 94) u95 95),Z3321,(R (R Z4113 u62 62) u103 103)⟩,⟨Z817,(R u98 Z1937 98),Z3641,Z817⟩,⟨Z1051,(R u111 (R u109 Z2303 109) 111),Z3911,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1115 82),Z2448,(R Z3939 u62 62)⟩,⟨Z382,Z1341,(R (R Z2880 u55 55) u64 64),Z4036⟩,⟨(R (R Z643 u29 29) u45 45),(R u34 (R u1 Z1668 1) 34),Z3437,(R Z4157 u62 62)⟩,⟨(R u82 Z912 82),Z2026,Z3761,(R u82 Z912 82)⟩⟩,⟨⟨Z172,Z1182,Z2624,(R Z3963 u79 79)⟩,⟨(R u65 Z443 65),Z1400,Z2965,(R Z4058 u29 29)⟩,⟨Z719,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3506,Z719⟩,⟨Z963,(R u98 Z2151 98),Z3830,Z963⟩⟩,⟨⟨(R u65 Z233 65),Z1217,Z2681,Z3983⟩,⟨Z524,Z1430,(R (R Z3119 u123 123) u128 128),(R Z4081 u107 107)⟩,⟨Z784,(R (R Z1877 u45 45) u53 53),Z3602,Z784⟩,⟨(R u82 Z997 82),Z2230,(R Z3897 u79 79),(R u82 Z997 82)⟩⟩,⟨⟨Z314,Z1262,Z2753,(R Z4016 u62 62)⟩,⟨Z595,(R (R Z1499 u95 95) u125 125),Z3328,(R Z4118 u107 107)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1949 98),Z3672,(R (R Z827 u79 79) u112 112)⟩,⟨Z1063,(R u111 (R u109 Z2313 109) 111),(R Z3917 u62 62),Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1076,Z2342,Z3923⟩,⟨Z329,(R Z1286 u121 121),(R u117 Z2783 117),(R Z4022 u103 103)⟩,⟨Z604,Z1617,Z3341,(R Z4135 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1979 u47 47) u55 55),Z3716,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1151 u31 31) u55 55),Z2488,(R Z3945 u29 29)⟩,⟨Z400,(R (R Z1367 u31 31) u59 59),Z2898,Z4043⟩,⟨(R u109 Z654 109),(R u98 Z1737 98),Z3460,(R u109 Z654 109)⟩,⟨Z935,(R (R Z2058 u103 103) u112 112),Z3787,Z935⟩⟩,⟨⟨(R u1 Z205 1),Z1192,(R (R Z2646 u119 119) u123 123),(R (R Z3969 u79 79) u103 103)⟩,⟨Z486,Z1412,(R Z3013 u121 121),Z4065⟩,⟨Z735,(R u98 Z1826 98),Z3542,Z735⟩,⟨Z970,(R u98 Z2161 98),Z3858,Z970⟩⟩,⟨⟨Z275,Z1225,Z2696,Z3988⟩,⟨Z541,Z1438,(R (R Z3224 u125 125) u128 128),(R (R Z4103 u103 103) u107 107)⟩,⟨Z792,(R u34 Z1911 34),Z3618,Z792⟩,⟨(R u82 Z1008 82),Z2242,(R Z3902 u29 29),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1087 18),(R u109 Z2362 109),(R Z3928 u103 103)⟩,⟨Z353,(R u18 Z1305 18),Z2793,Z4027⟩,⟨Z613,Z1649,Z3359,Z4142⟩,⟨(R u82 Z901 82),Z2011,Z3724,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1156,(R u98 (R u82 Z2583 82) 98),(R Z3950 u107 107)⟩,⟨Z405,(R (R Z1389 u95 95) u123 123),(R (R Z2910 u119 119) u128 128),(R Z4049 u62 62)⟩,⟨Z677,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3467,Z677⟩,⟨Z950,(R u57 Z2080 57),Z3799,Z950⟩⟩,⟨⟨(R u1 Z212 1),Z1210,Z2665,(R Z3974 u79 79)⟩,⟨(R Z509 u66 66),Z1423,Z3091,Z4071⟩,⟨Z777,(R u98 Z1836 98),Z3575,Z777⟩,⟨(R u18 Z974 18),(R (R Z2193 u47 47) u59 59),Z3864,(R u18 Z974 18)⟩⟩,⟨⟨Z288,Z1229,(R u117 Z2733 117),(R Z3996 u107 107)⟩,⟨(R (R Z563 u79 79) u107 107),Z1444,Z3317,(R Z4108 u103 103)⟩,⟨Z797,(R u34 Z1923 34),Z3633,Z797⟩,⟨Z1021,(R (R Z2271 u107 107) u112 112),(R Z3907 u107 107),Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1108 82),Z2375,Z3934⟩,⟨Z377,(R u82 Z1323 82),Z2805,(R Z4033 u62 62)⟩,⟨Z618,(R (R Z1657 u95 95) u128 128),Z3399,(R Z4152 u62 62)⟩,⟨(R u82 Z907 82),Z2019,Z3758,(R u82 Z907 82)⟩⟩,⟨⟨Z139,(R (R Z1179 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),(R Z3960 u62 62)⟩,⟨(R u65 Z434 65),Z1394,(R u61 (R u57 Z2929 57) 61),(R (R Z4054 u29 29) u107 107)⟩,⟨Z691,Z1764,Z3495,Z691⟩,⟨Z960,(R u34 Z2134 34),Z3826,Z960⟩⟩,⟨⟨(R u65 Z226 65),Z1214,Z2678,(R (R Z3980 u62 62) u79 79)⟩,⟨Z518,Z1427,(R (R Z3096 u59 59) u64 64),Z4077⟩,⟨Z781,(R u98 Z1841 98),Z3581,Z781⟩,⟨(R u18 Z984 18),Z2224,Z3881,(R u18 Z984 18)⟩⟩,⟨⟨Z308,Z1233,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4010⟩,⟨Z590,(R (R (R Z1495 u94 94) u95 95) u125 125),Z3323,(R (R Z4115 u107 107) u112 112)⟩,⟨Z820,(R u98 Z1942 98),Z3642,Z820⟩,⟨(R u117 Z1053 117),(R u111 (R u109 Z2304 109) 111),Z3912,(R u117 Z1053 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1121 82),(R (R Z2456 u47 47) u64 64),(R Z3940 u79 79)⟩,⟨Z387,Z1349,(R (R Z2881 u55 55) u64 64),(R Z4038 u103 103)⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),Z3439,Z4163⟩,⟨(R u82 Z914 82),Z2029,Z3762,(R u82 Z914 82)⟩⟩,⟨⟨Z184,Z1184,(R (R Z2641 u119 119) u123 123),(R Z3964 u79 79)⟩,⟨(R u65 Z446 65),Z1401,Z3003,(R Z4059 u29 29)⟩,⟨(R Z720 u94 94),(R u34 Z1801 34),Z3517,(R Z720 u94 94)⟩,⟨Z964,(R u98 Z2154 98),Z3831,Z964⟩⟩,⟨⟨(R u65 Z237 65),Z1218,Z2682,Z3984⟩,⟨Z525,Z1432,(R (R Z3120 u123 123) u128 128),(R Z4085 u112 112)⟩,⟨Z785,(R u117 (R u109 Z1886 109) 117),Z3613,Z785⟩,⟨(R u82 Z998 82),Z2233,Z3898,(R u82 Z998 82)⟩⟩,⟨⟨Z315,Z1264,Z2769,Z4017⟩,⟨Z597,Z1512,Z3333,(R Z4120 u107 107)⟩,⟨Z830,(R u98 Z1950 98),Z3680,Z830⟩,⟨(R u117 Z1064 117),(R u111 (R u109 Z2315 109) 111),Z3918,(R u117 Z1064 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1081 18),Z2344,(R Z3924 u29 29)⟩,⟨Z332,Z1288,(R u117 Z2787 117),(R Z4023 u107 107)⟩,⟨Z606,(R (R Z1629 u31 31) u64 64),Z3351,(R Z4137 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1982 u47 47) u55 55),Z3719,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1153 u31 31) u55 55),(R (R Z2538 u97 97) u121 121),Z3946⟩,⟨Z401,Z1369,(R (R Z2906 u119 119) u128 128),Z4044⟩,⟨(R u109 Z663 109),(R u98 Z1739 98),Z3463,(R u109 Z663 109)⟩,⟨Z940,(R (R Z2059 u103 103) u112 112),Z3789,Z940⟩⟩,⟨⟨(R u1 Z206 1),Z1201,Z2647,(R (R Z3970 u79 79) u107 107)⟩,⟨Z497,Z1413,(R Z3015 u121 121),(R Z4067 u103 103)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1827 98),Z3543,(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z971 18),(R u98 Z2163 98),Z3860,(R u18 Z971 18)⟩⟩,⟨⟨Z277,Z1226,Z2697,(R Z3993 u103 103)⟩,⟨Z546,Z1439,(R (R (R Z3225 u94 94) u125 125) u128 128),(R (R Z4105 u103 103) u112 112)⟩,⟨Z793,(R u34 Z1912 34),Z3619,Z793⟩,⟨(R u82 Z1009 82),Z2247,Z3903,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1089 18),(R u109 Z2363 109),(R Z3929 u107 107)⟩,⟨Z360,(R u18 Z1306 18),Z2794,Z4028⟩,⟨Z615,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3378,Z4146⟩,⟨(R u82 Z902 82),Z2013,Z3726,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1158,(R u98 (R u82 Z2586 82) 98),(R Z3952 u112 112)⟩,⟨(R u1 Z411 1),(R (R Z1390 u95 95) u123 123),(R u61 (R u57 Z2918 57) 61),(R Z4050 u29 29)⟩,⟨Z679,Z1746,Z3488,Z679⟩,⟨Z951,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3800,Z951⟩⟩,⟨⟨(R u1 Z213 1),Z1211,Z2670,(R Z3975 u79 79)⟩,⟨(R Z510 u66 66),Z1424,(R (R Z3092 u59 59) u64 64),Z4072⟩,⟨Z778,(R u98 Z1837 98),Z3577,Z778⟩,⟨(R u18 Z981 18),(R (R Z2195 u47 47) u59 59),Z3866,(R u18 Z981 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1230,(R u117 Z2736 117),(R Z4000 u112 112)⟩,⟨(R (R Z564 u79 79) u107 107),Z1446,Z3318,(R Z4110 u103 103)⟩,⟨Z814,Z1929,Z3635,Z814⟩,⟨Z1023,(R (R Z2272 u107 107) u112 112),(R Z3909 u112 112),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u82 Z1109 82),(R Z2381 u112 112),Z3936⟩,⟨Z378,(R u82 Z1329 82),Z2859,(R Z4034 u29 29)⟩,⟨Z619,(R u34 (R u1 Z1663 1) 34),Z3412,Z4154⟩,⟨(R u82 Z909 82),Z2020,Z3759,(R u82 Z909 82)⟩⟩,⟨⟨Z159,(R (R Z1180 u95 95) u119 119),(R (R Z2619 u55 55) u59 59),(R Z3961 u79 79)⟩,⟨(R u65 Z437 65),Z1395,(R u61 (R u57 Z2931 57) 61),(R (R Z4056 u29 29) u112 112)⟩,⟨Z701,Z1769,Z3496,Z701⟩,⟨Z961,(R u34 Z2135 34),Z3828,Z961⟩⟩,⟨⟨(R u65 Z231 65),Z1215,Z2679,Z3981⟩,⟨Z519,Z1428,Z3112,(R Z4078 u62 62)⟩,⟨Z782,Z1850,Z3582,Z782⟩,⟨(R u18 Z985 18),Z2228,Z3895,(R u18 Z985 18)⟩⟩,⟨⟨Z309,Z1234,(R (R u117 Z2751 117) u125 125),Z4014⟩,⟨Z592,(R (R (R Z1496 u94 94) u95 95) u125 125),Z3325,(R Z4116 u107 107)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1943 98),Z3661,(R (R Z825 u79 79) u112 112)⟩,⟨Z1057,(R u111 (R u109 Z2306 109) 111),Z3914,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1129,(R (R Z2458 u47 47) u64 64),Z3942⟩,⟨Z393,(R (R Z1363 u31 31) u59 59),(R (R Z2883 u55 55) u64 64),(R Z4039 u107 107)⟩,⟨(R u109 Z651 109),(R u34 (R Z1729 u2 2) 34),Z3441,(R Z4164 u62 62)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,Z3763,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z185,Z1187,(R (R Z2642 u119 119) u123 123),(R (R Z3965 u29 29) u79 79)⟩,⟨(R u65 Z449 65),Z1404,Z3004,(R Z4061 u29 29)⟩,⟨(R Z721 u94 94),(R u34 Z1812 34),Z3536,(R Z721 u94 94)⟩,⟨Z965,(R u98 Z2157 98),Z3832,Z965⟩⟩,⟨⟨(R u65 Z239 65),Z1222,Z2690,(R Z3985 u29 29)⟩,⟨Z529,Z1433,(R (R Z3122 u123 123) u128 128),Z4091⟩,⟨Z786,(R u109 Z1887 109),Z3614,Z786⟩,⟨(R u82 Z999 82),Z2235,Z3899,(R u82 Z999 82)⟩⟩,⟨⟨Z317,Z1267,(R (R Z2778 u53 53) u62 62),(R Z4018 u29 29)⟩,⟨Z598,Z1514,Z3335,(R Z4122 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1959,Z3684,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u117 Z1065 117),(R u111 (R u109 Z2317 109) 111),(R Z3919 u79 79),(R u117 Z1065 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1082 18),(R (R Z2354 u45 45) u62 62),Z3925⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1296 18),(R u117 Z2788 117),(R Z4025 u112 112)⟩,⟨Z610,(R (R Z1630 u31 31) u64 64),Z3352,(R Z4139 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1983 u47 47) u55 55),Z3721,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1154 u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),Z3947⟩,⟨Z402,Z1370,(R (R Z2907 u119 119) u128 128),Z4046⟩,⟨(R u109 Z664 109),(R u98 Z1740 98),Z3464,(R u109 Z664 109)⟩,⟨Z941,Z2064,Z3791,Z941⟩⟩,⟨⟨(R u1 Z207 1),Z1202,Z2652,(R (R Z3972 u79 79) u112 112)⟩,⟨Z498,Z1418,(R Z3016 u121 121),(R Z4068 u107 107)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1828 98),Z3546,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z972 18),Z2179,Z3861,(R u18 Z972 18)⟩⟩,⟨⟨Z282,Z1227,Z2699,(R Z3994 u103 103)⟩,⟨(R (R Z560 u79 79) u107 107),Z1440,(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4106 u103 103)⟩,⟨Z795,(R u34 Z1916 34),Z3620,Z795⟩,⟨(R u82 Z1011 82),Z2265,Z3904,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1093 18),(R u109 Z2364 109),(R Z3931 u112 112)⟩,⟨Z372,(R u82 Z1316 82),Z2795,Z4030⟩,⟨Z616,(R (R (R Z1655 u94 94) u95 95) u128 128),Z3395,Z4150⟩,⟨(R u82 Z903 82),Z2014,Z3745,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1161,(R u98 (R u82 Z2587 82) 98),Z3957⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),(R u61 (R u57 Z2919 57) 61),(R Z4051 u29 29)⟩,⟨Z680,Z1751,Z3489,Z680⟩,⟨Z952,(R u34 Z2122 34),Z3813,Z952⟩⟩,⟨⟨(R u65 Z221 65),Z1212,Z2671,(R Z3977 u79 79)⟩,⟨Z512,Z1425,(R (R Z3093 u59 59) u64 64),Z4073⟩,⟨Z779,(R u98 Z1839 98),Z3578,Z779⟩,⟨(R u18 Z982 18),(R (R Z2196 u47 47) u59 59),Z3868,(R u18 Z982 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1231,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4003⟩,⟨Z565,Z1490,Z3319,(R Z4112 u103 103)⟩,⟨Z815,(R u98 Z1932 98),Z3639,Z815⟩,⟨(R (R Z1048 u29 29) u53 53),(R (R Z2274 u107 107) u112 112),Z3910,(R (R Z1048 u29 29) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1114 82),Z2446,Z3938⟩,⟨Z380,(R Z1337 u94 94),Z2878,Z4035⟩,⟨Z620,(R u34 (R u1 Z1666 1) 34),Z3434,Z4156⟩,⟨(R u82 Z910 82),Z2021,Z3760,(R u82 Z910 82)⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1181 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),(R Z3962 u79 79)⟩,⟨(R u65 Z440 65),Z1399,(R (R u57 Z2936 57) u59 59),(R Z4057 u29 29)⟩,⟨(R Z718 u94 94),Z1770,Z3498,(R Z718 u94 94)⟩,⟨Z962,(R u98 Z2145 98),Z3829,Z962⟩⟩,⟨⟨(R u65 Z232 65),Z1216,Z2680,Z3982⟩,⟨Z522,Z1429,(R (R Z3118 u123 123) u128 128),(R Z4079 u103 103)⟩,⟨Z783,Z1852,Z3585,Z783⟩,⟨(R u18 Z986 18),Z2229,Z3896,(R u18 Z986 18)⟩⟩,⟨⟨Z310,Z1235,(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z4015 u62 62)⟩,⟨Z593,(R (R (R Z1497 u94 94) u95 95) u125 125),Z3327,(R Z4117 u107 107)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1948 98),Z3670,(R (R Z826 u79 79) u112 112)⟩,⟨(R u117 Z1058 117),(R u109 Z2311 109),Z3916,(R u117 Z1058 117)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1135,(R (R Z2459 u47 47) u64 64),Z3943⟩,⟨Z396,(R (R Z1364 u31 31) u59 59),(R (R Z2884 u55 55) u64 64),(R Z4041 u112 112)⟩,⟨Z652,(R u98 Z1735 98),Z3445,(R Z4167 u62 62)⟩,⟨Z917,Z2053,Z3764,Z917⟩⟩,⟨⟨Z194,Z1190,(R Z2643 u119 119),(R Z3966 u79 79)⟩,⟨(R u65 Z452 65),Z1407,Z3007,(R Z4063 u29 29)⟩,⟨(R Z722 u94 94),(R u34 Z1814 34),Z3539,(R Z722 u94 94)⟩,⟨Z966,(R u98 Z2158 98),Z3833,Z966⟩⟩,⟨⟨Z267,Z1223,Z2691,(R Z3986 u29 29)⟩,⟨Z530,Z1436,(R Z3123 u128 128),Z4095⟩,⟨Z787,(R u117 (R u109 Z1898 109) 117),Z3616,Z787⟩,⟨(R u82 Z1000 82),Z2240,Z3900,(R u82 Z1000 82)⟩⟩,⟨⟨Z318,Z1273,(R u117 Z2781 117),Z4019⟩,⟨Z600,(R (R Z1525 u29 29) u62 62),Z3337,(R (R Z4123 u62 62) u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1965,Z3686,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u117 Z1069 117),(R (R u109 Z2327 109) u125 125),Z3921,(R u117 Z1069 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
