import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102264782405656) (lf 90119) (lf 90119)) (lf 127005338443943) (lf 6241755211) (lf 1085497268139327664)) (node (node (lf 87420906365063) (lf 16107462768) (lf 87420906365063) (lf 87420906365063)) (lf 7583703057) (lf 120410819158163) (lf 3195139)) (node (node (lf 47832446984199) (lf 136353804124246) (lf 47832446984199) (lf 47832446984199)) (lf 833265998702641304) (lf 68725987057749) (lf 3506497)) (node (lf 8117414157133615890572) (lf 1876181) (lf 66528037642281) (lf 3539307))) (node (node (node (lf 4765048839) (lf 113260167282716) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 44535523139599) (lf 8389566549)) (node (node (lf 114910844559501) (lf 16107552880) (lf 114910844559501) (lf 114910844559501)) (lf 3691405331) (lf 16443482325) (lf 3162391)) (node (node (lf 10330428900450345598996) (lf 16912449632) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1548349) (lf 6510338139) (lf 3457359)) (node (lf 1318945) (lf 127008023060679) (lf 1630362445917274154) (lf 3539315))) (node (node (node (lf 1006739467) (lf 10603749406) (lf 1006739467) (lf 1006739467)) (lf 1417261) (lf 53331750412365) (lf 16712114409)) (node (node (lf 10403094675) (lf 12482797626) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 16711868569) (lf 3260709)) (node (node (lf 50029859659787) (lf 138554169589866) (lf 50029859659787) (lf 50029859659787)) (lf 139100906021037) (lf 12987084341976316379168) (lf 3490139)) (node (lf 6509830169) (lf 15638012103) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 86321394720907) (lf 12482723875) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 114912858284177) (lf 1139544861982818492)) (node (node (lf 117108525703317) (lf 119860592590926) (lf 117108525703317) (lf 117108525703317)) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3359031)) (node (lf 120409073901723) (lf 3825606689) (lf 1612345848116297798) (lf 3359079)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 9298240007367613317292) (lf 100065222246416)))) (node (node (node (node (lf 1335431) (lf 10201333784) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 7315628109) (lf 7852548179)) (node (node (lf 113810124972175) (lf 16912769148) (lf 113810124972175) (lf 113810124972175)) (lf 97318524493969) (lf 1744981) (lf 3326211)) (node (node (lf 87421443301511) (lf 15369715802) (lf 87421443301511) (lf 87421443301511)) (lf 33539064487963) (lf 68725987057693) (lf 3195205)) (node (lf 18144022421519) (lf 56630151028807) (lf 132506789404873) (lf 3342701))) (node (node (node (lf 11208351879) (lf 10469810204) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 12322848423588720623630) (lf 139104933028053)) (node (node (lf 7674638247921714299016) (lf 12214362166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 819754100241744018) (lf 1540282755446358086) (lf 3277083)) (node (node (lf 10805780629) (lf 16107044965) (lf 10805780629) (lf 10805780629)) (lf 8389107771) (lf 6376087639) (lf 3260753)) (node (lf 2214846489) (lf 127007486173319) (lf 129207851638955) (lf 3309941))) (node (node (node (lf 2885902347) (lf 10603986974) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 44535523123217) (lf 68727329366109)) (node (node (lf 12013723795) (lf 12483035194) (lf 12013723795) (lf 12013723795)) (lf 16443154581) (lf 117661972889752) (lf 3211559)) (node (lf 85232590831888008332066826) (lf 851282596235411612) (lf 126459139874978) (lf 3342685)) (node (lf 88521357598865) (lf 1908937) (lf 139104396091627) (lf 3383707))) (node (node (node (lf 918828892453707914) (lf 14362001443) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879702695) (lf 1080978823360118984) (lf 8658067577)) (node (node (lf 17044108140563) (lf 126457662455886) (lf 17044108140563) (lf 17044108140563)) (lf 3825655833) (lf 120960977617098) (lf 3506487)) (node (lf 8043618172539877081226) (lf 1441222253529661472) (lf 127558852821190) (lf 3506535)) (node (lf 1417385) (lf 129207314784459) (lf 62129722499121) (lf 9664503824)))) (node (node (node (node (lf 89070240874630) (lf 136349643374616) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 13758980237) (lf 203417436569682)) (node (node (lf 113810124955783) (lf 13825851470) (lf 113810124955783) (lf 113810124955783)) (lf 132503030800529) (lf 6241820693) (lf 3482023)) (node (node (lf 118209782161559) (lf 136354072559706) (lf 118209782161559) (lf 118209782161559)) (lf 1414163272303001642) (lf 121510733455517) (lf 3342661)) (node (lf 10551960966121102983182) (lf 56630151012359) (lf 136905372803273) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994520700901422022666) (lf 114912858300559) (lf 1117027413064843444)) (node (node (lf 1204243) (lf 12214599734) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 14430134471) (lf 3359007)) (node (node (lf 1269787) (lf 16912449637) (lf 1269787) (lf 1269787)) (lf 8389107765) (lf 6376054815) (lf 3359063)) (node (lf 6509830175) (lf 1035945575462789254) (lf 1062978719843958954) (lf 3408249))) (node (node (node (lf 10403029131) (lf 128653464518686) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 53331750395921) (lf 14020102025498824769596)) (node (node (lf 14161436819) (lf 128655343566906) (lf 14161436819) (lf 14161436819)) (lf 11437233557518980268054) (lf 1794139) (lf 3309867)) (node (lf 120407194837147) (lf 1532063) (lf 893029) (lf 3440993)) (node (lf 88521290481808) (lf 58829174317131) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 43431850270727) (lf 786467) (lf 43431850270727) (lf 43431850270727)) (lf 11745452175) (lf 5839167571) (lf 8658034801)) (node (node (lf 47830836387863) (lf 138552290541646) (lf 47830836387863) (lf 47830836387863)) (lf 8120639541) (lf 120410617757850) (lf 3506491)) (node (lf 86322065875085) (lf 680003) (lf 127008761233574) (lf 3260777)) (node (lf 1876141) (lf 120410416439435) (lf 13577380161132188794928) (lf 131951059927056)))) (node (node (node (node (lf 2617368583) (lf 10940022812) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 15906611405) (lf 2007157)) (node (node (lf 1187857) (lf 1425509) (lf 1187857) (lf 1187857)) (lf 32439150206995) (lf 14295916693) (lf 3178765)) (node (node (lf 118209782210711) (lf 15435874400) (lf 118209782210711) (lf 118209782210711)) (lf 12685107371) (lf 139103053717661) (lf 3162443)) (node (lf 10805829775) (lf 98531217821732469624815622) (lf 9150666052578913616040) (lf 3359091))) (node (node (node (lf 110511187435657) (lf 10940039198) (lf 110511187435657) (lf 110511187435657)) (lf 129204361715851) (lf 114363102478478) (lf 1693423836756607080)) (node (node (lf 5570224147) (lf 128655075131446) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 16711868629) (lf 3522847)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (lf 95509714816837451367415836) (lf 12987084341976450695248) (lf 3539287)) (node (lf 53328528777233) (lf 7047094345) (lf 62129722712109) (lf 3539321))) (node (node (node (lf 11476885643) (lf 1425443) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 101553901283135817486237712) (lf 139104597410012)) (node (node (lf 117108257235091) (lf 14362001475) (lf 117108257235091) (lf 117108257235091)) (lf 1396146124410372118) (lf 50033349713947) (lf 3277107)) (node (lf 120407060603019) (lf 102266796621982) (lf 1941733) (lf 3162467)) (node (lf 417827) (lf 58829174300683) (lf 132507057627309) (lf 86871082516496))) (node (node (node (lf 9961593089371192508422) (lf 15436374118) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3288702993) (lf 6107586579) (lf 1056881)) (node (node (lf 47832446984211) (lf 15369683030) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297269) (lf 68725987057755) (lf 3375425)) (node (lf 8117288054694580748428) (lf 1679561) (lf 62129454243881) (lf 3391851)) (node (lf 56628540153895) (lf 1053955576194228362) (lf 132507057660081) (lf 86871619387416))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113259898847256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 7315497035) (lf 132506990543024)) (node (node (lf 96216999387271) (lf 16643981347) (lf 96216999387271) (lf 96216999387271)) (lf 11216124826914660876304) (lf 120410953375891) (lf 3227907)) (node (node (lf 84022336846697872777953286) (lf 138552827412566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1116994424628740264) (lf 53332555767837) (lf 3522881)) (node (lf 1302559) (lf 125358554317000) (lf 108807456308923179341512744) (lf 3178861))) (node (node (node (lf 11208302727) (lf 117658213859356) (lf 11208302727) (lf 11208302727)) (lf 15637749927) (lf 44535523106831) (lf 8389566517)) (node (node (lf 114910844690577) (lf 16644423800) (lf 114910844690577) (lf 114910844690577)) (lf 3959840787) (lf 16443416725) (lf 3375385)) (node (node (lf 10330428900450345598984) (lf 15435874405) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4094124085) (lf 6510338135) (lf 3490127)) (node (lf 18144022470681) (lf 118210990497927) (lf 1630361895557480490) (lf 3178869))) (node (node (node (lf 1812062219) (lf 113260301500446) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 62127843434573) (lf 16712114361)) (node (node (lf 12013707411) (lf 113262180548666) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 16711852185) (lf 3309861)) (node (node (lf 50031738740763) (lf 136355548954736) (lf 50031738740763) (lf 50031738740763)) (lf 139100906021021) (lf 1859683) (lf 3539291)) (node (lf 6509830161) (lf 13490512009) (lf 110016382146554406048989228) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 12483584058) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 132505178595473) (lf 1139544861982818492)) (node (node (lf 954862087250813074) (lf 13825212494) (lf 954862087250813074) (lf 954862087250813074)) (lf 1515577) (lf 121510733439179) (lf 3408183)) (node (lf 120409073868947) (lf 1441184869865881632) (lf 1612345848116297766) (lf 3408231)) (node (lf 1859747) (lf 120410416455883) (lf 1974385) (lf 102264245534736)))) (node (node (node (node (lf 1204363) (lf 126454038577176) (lf 1204363) (lf 1204363)) (lf 6715398561535624495238) (lf 14027432139) (lf 7852548147)) (node (node (lf 113811198713999) (lf 12215238710) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 6241820755) (lf 3350935)) (node (node (lf 100615985504407) (lf 126458467762266) (lf 100615985504407) (lf 100615985504407)) (lf 33539064422427) (lf 105180088500219139439820828) (lf 3227973)) (node (lf 17044242358287) (lf 56630687899719) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 13355835527) (lf 15369207836) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 12322848423588720590862) (lf 139104933028021)) (node (node (lf 7674638256168252850316) (lf 113261912113206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 1540282755446358038) (lf 3293467)) (node (node (lf 10268876937) (lf 16108003440) (lf 10268876937) (lf 10268876937)) (lf 33539064504349) (lf 6376087631) (lf 3162451)) (node (lf 53328528793625) (lf 127008023044231) (lf 129758144512202) (lf 3342709))) (node (node (node (lf 5033385995) (lf 10604027934) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 62128917192783) (lf 68727329235005)) (node (node (lf 14161207443) (lf 12483076154) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 136353804877976) (lf 3309863)) (node (lf 85232590957988797898440714) (lf 1135011022429913260) (lf 128658163130530) (lf 3318163)) (node (lf 88521223381137) (lf 1646729) (lf 132507057873101) (lf 3408255))) (node (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (lf 97318524477583) (lf 941365585509941392) (lf 8658067569)) (node (node (lf 47830433718291) (lf 128656685744206) (lf 47830433718291) (lf 47830433718291)) (lf 8120639543) (lf 990912328639266970) (lf 3522871)) (node (lf 1286173) (lf 1441222253261226016) (lf 127558852821158) (lf 3539303)) (node (lf 1482921) (lf 120410282221707) (lf 62129454063665) (lf 15369109520)))) (node (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 14832771277) (lf 203417436569650)) (node (node (lf 113811198697607) (lf 14362722390) (lf 113811198697607) (lf 113811198697607)) (lf 797232803100295312) (lf 1745107) (lf 3514795)) (node (node (lf 118208171532435) (lf 138553095848026) (lf 118208171532435) (lf 118208171532435)) (lf 1414163272303001626) (lf 139103053766861) (lf 3162439)) (node (lf 10551960966121102950414) (lf 56630687883271) (lf 136905372803241) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 136349911810076) (lf 84122371432583) (lf 84122371432583)) (lf 10994736873683535806474) (lf 113813078204559) (lf 1135041811574325428)) (node (node (lf 1812111379) (lf 12214640694) (lf 1812111379) (lf 1812111379)) (lf 4094107701) (lf 14430036119) (lf 3408159)) (node (node (lf 17044376608779) (lf 16913309820) (lf 17044376608779) (lf 17044376608779)) (lf 4094009373) (lf 6375989279) (lf 3424599)) (node (lf 2214830105) (lf 1646665) (lf 129207784521898) (lf 3424633))) (node (node (node (lf 10403045515) (lf 131951999451166) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 62128917192777) (lf 14020102025498287898684)) (node (node (lf 7748434236364146507923) (lf 131953878499386) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828646) (lf 51133398278219) (lf 3326251)) (node (lf 102814874558611) (lf 1499311) (lf 958565) (lf 3490145)) (node (lf 1335331) (lf 58829979623499) (lf 130307900154029) (lf 3539327))) (node (node (node (lf 43432789811215) (lf 1335392) (lf 43432789811215) (lf 43432789811215)) (lf 11745419407) (lf 6107603027) (lf 8658034785)) (node (node (lf 47832447000599) (lf 119861129461846) (lf 47832447000599) (lf 47832447000599)) (lf 3825541145) (lf 1810525) (lf 3522875)) (node (lf 103914386186389) (lf 811075) (lf 1908841) (lf 3309929)) (node (lf 1876149) (lf 129206509461643) (lf 13577380161131920359472) (lf 136349106503696)))) (node (node (node (node (lf 4764852231) (lf 11678220316) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 15906480269) (lf 8389599349)) (node (node (lf 82209907429036952849072140) (lf 1876142) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3959857203) (lf 1810645) (lf 3211535)) (node (node (lf 118209782145159) (lf 15704342624) (lf 118209782145159) (lf 118209782145159)) (lf 12685107355) (lf 139103053652125) (lf 3195211)) (node (lf 10671579279) (lf 118211393167559) (lf 1925227) (lf 3391859))) (node (node (node (lf 900812294115631238) (lf 11678236702) (lf 900812294115631238) (lf 900812294115631238)) (lf 6862972516324592599178) (lf 114363102445710) (lf 13872528070710125199416)) (node (node (lf 3422773267) (lf 131953610063926) (lf 3422773267) (lf 3422773267)) (lf 93091568025198314593337364) (lf 14430150809) (lf 3178789)) (node (node (lf 32437673615379) (lf 138553901154406) (lf 32437673615379) (lf 32437673615379)) (lf 103916399665309) (lf 12987084341976450695200) (lf 3391835)) (node (lf 6509830173) (lf 5436416009) (lf 68726792478797) (lf 3187075))) (node (node (node (lf 13624369291) (lf 1425571) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 132505178595533) (lf 139104597409980)) (node (node (lf 99516339626131) (lf 786499) (lf 99516339626131) (lf 99516339626131)) (lf 12416639143) (lf 12765570287955625001034) (lf 3309875)) (node (lf 120409073885339) (lf 4094107697) (lf 2007269) (lf 3228003)) (node (lf 811043) (lf 58829979607051) (lf 139104127393965) (lf 9663963152))) (node (node (node (lf 87420906365067) (lf 15704342563) (lf 87420906365067) (lf 87420906365067)) (lf 7583703085) (lf 102157552558725185994768402) (lf 1056865)) (node (node (lf 30238650327047) (lf 126458199326806) (lf 30238650327047) (lf 30238650327047)) (lf 136901614297257) (lf 53332555816989) (lf 3408193)) (node (lf 8117414157133615939732) (lf 1745097) (lf 66527500755017) (lf 3441003)) (node (lf 56628540137479) (lf 1053962173263995018) (lf 132506789224625) (lf 10939990040))))) (node (node (node (node (node (lf 1138823) (lf 117657945423896) (lf 1138823) (lf 1138823)) (lf 127005875364007) (lf 6241787981) (lf 132506722107568)) (node (node (lf 113809185431687) (lf 16644333688) (lf 113809185431687) (lf 113809185431687)) (lf 97318524526737) (lf 117661972979858) (lf 3260675)) (node (node (lf 87421443301523) (lf 14630518874) (lf 87421443301523) (lf 87421443301523)) (lf 1531963) (lf 68725987057741) (lf 3547567)) (node (lf 18144022454295) (lf 1630279) (lf 108807751488355205353373736) (lf 3244397))) (node (node (node (lf 13355786375) (lf 119857237147676) (lf 13355786375) (lf 13355786375)) (lf 12416589993) (lf 43435743043599) (lf 66528305913909)) (node (node (lf 6493974569610265067656) (lf 16912859260) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92484965266054652776169490) (lf 1761367) (lf 3490073)) (node (node (lf 10268893333) (lf 15436914790) (lf 10268893333) (lf 10268893333)) (lf 4094124077) (lf 6510338127) (lf 3211601)) (node (lf 2214846493) (lf 127008023109831) (lf 130307900334283) (lf 3228021))) (node (node (node (lf 2885804043) (lf 117658348077086) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 53331750412361) (lf 136905574121656)) (node (node (lf 14161191059) (lf 117660227125306) (lf 14161191059) (lf 14161191059)) (lf 16443187381) (lf 16711753881) (lf 3326245)) (node (node (lf 50031738707987) (lf 138554572243056) (lf 50031738707987) (lf 50031738707987)) (lf 139100905971869) (lf 7181492323) (lf 3244381)) (node (lf 88521357631641) (lf 1712329) (lf 110016824868412175078228012) (lf 3539325))) (node (node (node (lf 112710479126669) (lf 13825064995) (lf 112710479126669) (lf 112710479126669)) (lf 11879702699) (lf 132505178579089) (lf 1056863)) (node (node (lf 954862087519248530) (lf 13825253454) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655861) (lf 121510733373595) (lf 3424567)) (node (lf 120409073868939) (lf 1441222253529727024) (lf 1612345298024710182) (lf 3424615)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 62129722695761) (lf 117657408552976)))) (node (node (node (node (lf 1335435) (lf 128653061865496) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 14832738507) (lf 7852417075)) (node (node (lf 113810124955787) (lf 12483674170) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849681) (lf 7852433491) (lf 3416479)) (node (node (lf 118208171548823) (lf 128657491050586) (lf 118208171548823) (lf 118208171548823)) (lf 32439015923739) (lf 105181121517887267174711324) (lf 3260741)) (node (lf 10551681742394114621454) (lf 56630687948871) (lf 136904835915977) (lf 3375473))) (node (node (node (lf 11208417415) (lf 126454307012636) (lf 11208417415) (lf 11208417415)) (lf 58827831877675) (lf 12322848423038629232654) (lf 139104664330421)) (node (node (lf 7674638256168252850312) (lf 117659958689846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3825639475) (lf 1540282755446259734) (lf 3490077)) (node (node (lf 12416393365) (lf 16643981413) (lf 12416393365) (lf 12416393365)) (lf 68723570860077) (lf 6376087583) (lf 3277139)) (node (lf 2214846481) (lf 963883583378350214) (lf 129758144512170) (lf 3252619))) (node (node (node (lf 5033517067) (lf 15369224222) (lf 5033517067) (lf 5033517067)) (lf 3288702989) (lf 53331750412305) (lf 14020102025498824900700)) (node (node (lf 12013756563) (lf 15369453626) (lf 12013756563) (lf 12013756563)) (lf 31339772796967) (lf 136353804779672) (lf 3162411)) (node (lf 87421711769747) (lf 1532087) (lf 827491) (lf 3375457)) (node (lf 88521290514584) (lf 1663051) (lf 132507057873069) (lf 3441023))) (node (node (node (lf 17043571204107) (lf 14630469667) (lf 17043571204107) (lf 17043571204107)) (lf 11879702671) (lf 1080978823225868432) (lf 8658067553)) (node (node (lf 17044108140551) (lf 131955220676686) (lf 17044108140551) (lf 17044108140551)) (lf 66524279136281) (lf 120960977617050) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 581699) (lf 1044962122311188646) (lf 3178857)) (node (lf 1876137) (lf 129206375243915) (lf 13577380161132188991568) (lf 126453501706256)))) (node (node (node (node (lf 1006706695) (lf 86871887822876) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 15906513101) (lf 203417436438578)) (node (node (lf 113811198828687) (lf 14631157850) (lf 113811198828687) (lf 113811198828687)) (lf 1466419) (lf 14832804051) (lf 3547567)) (node (node (lf 118209782145171) (lf 827488) (lf 118209782145171) (lf 118209782145171)) (lf 1414163272302936090) (lf 121510733389981) (lf 3211591)) (node (lf 10805829787) (lf 98530627489893313900199942) (lf 8855486620552901755048) (lf 3482023))) (node (node (node (lf 110510650499207) (lf 138548935098396) (lf 110510650499207) (lf 110510650499207)) (lf 129204361732267) (lf 114363102478534) (lf 2039929)) (node (node (lf 1812127763) (lf 15369420854) (lf 1812127763) (lf 1812127763)) (lf 7852204085) (lf 118211661586583) (lf 3440927)) (node (node (lf 32437673631771) (lf 128658296356966) (lf 32437673631771) (lf 32437673631771)) (lf 8389107757) (lf 70925010313297) (lf 3473751)) (node (lf 53328528777241) (lf 5436416071) (lf 1941613) (lf 3449251))) (node (node (node (lf 11476787339) (lf 136350046027806) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 53331750363153) (lf 139104664527069)) (node (node (lf 46732801122323) (lf 136351925076026) (lf 46732801122323) (lf 46732801122323)) (lf 1396146674501828630) (lf 51133398278171) (lf 3211569)) (node (lf 120407060603027) (lf 1499295) (lf 1876195) (lf 3514795)) (node (lf 319523) (lf 58829979639883) (lf 139104396091597) (lf 83572547584016))) (node (node (node (lf 43432789794827) (lf 1876131) (lf 43432789794827) (lf 43432789794827)) (lf 792729753094504590) (lf 6107619411) (lf 1056889)) (node (node (lf 30238650327059) (lf 14362083414) (lf 30238650327059) (lf 30238650327059)) (lf 8120639529) (lf 53332555817045) (lf 3277117)) (node (lf 103914386186381) (lf 630857) (lf 66528037642343) (lf 3342697)) (node (lf 1026919682631073954) (lf 129207314768011) (lf 132507057856721) (lf 138548129792016)))) (node (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 1695823) (lf 8121131093)) (node (node (lf 114908697059469) (lf 15436464230) (lf 114908697059469) (lf 114908697059469)) (lf 32439284424723) (lf 2007253) (lf 3244303)) (node (node (lf 7896026205551422750854) (lf 16107044960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550758555) (lf 1135028616763703500) (lf 3244363)) (node (lf 10671546511) (lf 127007486189767) (lf 1630362445917470794) (lf 3424627))) (node (node (node (lf 900812294652502150) (lf 100066161770526) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913991695816810658) (lf 113813011087502) (lf 1693423836756607032)) (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 16711868617) (lf 3195173)) (node (node (lf 50029859659795) (lf 131957099724906) (lf 50029859659795) (lf 50029859659795)) (lf 139100906021045) (lf 106390194929471084095471648) (lf 3440987)) (node (lf 2214797329) (lf 14027399367) (lf 68726792478765) (lf 3219847))) (node (node (node (lf 13624500363) (lf 12214255651) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 114912858316945) (lf 139104597278908)) (node (node (lf 117108525670547) (lf 16107044931) (lf 117108525670547) (lf 117108525670547)) (lf 12282388647) (lf 12765570287955625000986) (lf 3326259)) (node (lf 120407194820755) (lf 4094107681) (lf 1892455) (lf 3309923)) (node (lf 1368227) (lf 99739700883462732043010058) (lf 8855504637150434525356) (lf 10939924496))) (node (node (node (lf 96216999387275) (lf 15704809578) (lf 96216999387275) (lf 96216999387275)) (lf 3288670225) (lf 120410953392339) (lf 3162371)) (node (node (lf 47830836371463) (lf 128657222615126) (lf 47830836371463) (lf 47830836371463)) (lf 136901614280857) (lf 68725718605909) (lf 3440961)) (node (lf 8117414157133615939724) (lf 1876169) (lf 66527500754985) (lf 3457387)) (node (lf 10846928731713944436742) (lf 1679437) (lf 132506990739664) (lf 11678187544))))) (node (node (node (node (node (lf 1204359) (lf 119856968712216) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 96217938927759) (lf 16912449571) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849709) (lf 119860996235410) (lf 3293443)) (node (node (lf 118207768879251) (lf 14630559834) (lf 118207768879251) (lf 118207768879251)) (lf 33539064487979) (lf 53332555702301) (lf 3178821)) (node (lf 18144022454287) (lf 47834058006599) (lf 136905372803303) (lf 3309933))) (node (node (node (lf 10134610055) (lf 10469769244) (lf 10134610055) (lf 10134610055)) (lf 11879653513) (lf 12322848423588720623686) (lf 112434676557187076642734132)) (node (node (lf 7674566190327676371080) (lf 102266795671606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 837769598330101922) (lf 47834326425623) (lf 3244315)) (node (node (lf 10805780631) (lf 15704342629) (lf 10805780631) (lf 10805780631)) (lf 4094124061) (lf 6510338079) (lf 3244369)) (node (lf 53328528793629) (lf 118211393151111) (lf 130307900137643) (lf 3277173))) (node (node (node (lf 5033287691) (lf 119857371365406) (lf 5033287691) (lf 5033287691)) (lf 3020251149) (lf 62127843434569) (lf 2072701)) (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (lf 16443220149) (lf 136353804878024) (lf 3162407)) (node (node (lf 50031738707979) (lf 138555109113976) (lf 50031738707979) (lf 50031738707979)) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3277149)) (node (lf 88521357631633) (lf 15638077641) (lf 110016824881924623227781164) (lf 3359103))) (node (node (node (lf 918828891648401546) (lf 13825761358) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510351) (lf 132505178546321) (lf 25636634718)) (node (node (lf 1237015) (lf 15369617486) (lf 1237015) (lf 1237015)) (lf 3825655849) (lf 120410684874907) (lf 3473719)) (node (lf 6862900449933387776138) (lf 1441222253529727008) (lf 128108608413863) (lf 3457383)) (node (lf 1417379) (lf 113813212455051) (lf 62129722695729) (lf 9664462864)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 15906480331) (lf 6644457523)) (node (node (lf 113811198697611) (lf 1425475) (lf 113811198697611) (lf 113811198697611)) (lf 132503030833297) (lf 7852499029) (lf 3449251)) (node (node (lf 118207768879239) (lf 131956025983066) (lf 118207768879239) (lf 118207768879239)) (lf 11584825526706189451290) (lf 139103053766869) (lf 3293509)) (node (lf 10551960966121102983190) (lf 47834057990151) (lf 136904835915945) (lf 3408241))) (node (node (node (lf 13356032135) (lf 128653330300956) (lf 13356032135) (lf 13356032135)) (lf 58827831861259) (lf 114912858300615) (lf 1135043461982748852)) (node (node (lf 7674638256168252833928) (lf 119858981978166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074931) (lf 12617996332616565440534) (lf 3522845)) (node (node (lf 6789122479188201341064) (lf 16644874360) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570860061) (lf 6376054863) (lf 3342675)) (node (lf 53328528793617) (lf 1035941177416278150) (lf 129758144315562) (lf 3375481))) (node (node (node (lf 9597722763) (lf 126454441230366) (lf 9597722763) (lf 9597722763)) (lf 7315267629) (lf 62128917192781) (lf 14020102025498824900668)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (lf 31339772796951) (lf 136353670561944) (lf 3244331)) (node (lf 87421711769739) (lf 1532079) (lf 860261) (lf 3408225)) (node (lf 88521290514576) (lf 50033081294923) (lf 139104127639757) (lf 3473791))) (node (node (node (lf 17043571204103) (lf 14631067738) (lf 17043571204103) (lf 17043571204103)) (lf 11745452199) (lf 1728595) (lf 1056893)) (node (node (lf 30238650343447) (lf 136353267253326) (lf 30238650343447) (lf 30238650343447)) (lf 3825639449) (lf 120960977551514) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 614467) (lf 127558852591782) (lf 3211625)) (node (lf 1482925) (lf 129207314800843) (lf 13577380161132188991536) (lf 128652524994576)))) (node (node (node (node (lf 1543626759) (lf 10469269532) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 14027432077) (lf 203416228479026)) (node (node (lf 6420178585566483398790) (lf 1425504) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 32439284441139) (lf 16443416787) (lf 3383707)) (node (node (lf 118208171532423) (lf 1876064) (lf 118208171532423) (lf 118208171532423)) (lf 1414162721943142426) (lf 139103053766813) (lf 3293511)) (node (lf 10805829783) (lf 98531217785703672605851654) (lf 9150634525732254580904) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 10603487262) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431499) (lf 936862535504150670) (lf 66528306077753)) (node (node (lf 3422740499) (lf 126456051843126) (lf 3422740499) (lf 3422740499)) (lf 4094074901) (lf 118211594469526) (lf 3490079)) (node (node (lf 50029859676187) (lf 131956831289446) (lf 50029859676187) (lf 50029859676187)) (lf 8389107741) (lf 53332555735073) (lf 3490135)) (node (lf 2214830097) (lf 7047028807) (lf 68727060930667) (lf 3506553))) (node (node (node (lf 13624270987) (lf 138549069316126) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 62128917192721) (lf 139104127525053)) (node (node (lf 86321931657363) (lf 138550948364346) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501730326) (lf 51133398212635) (lf 3162419)) (node (lf 102814874558603) (lf 1433759) (lf 1908965) (lf 3539297)) (node (lf 352291) (lf 50033081278475) (lf 139104396091565) (lf 85771570872336))) (node (node (node (lf 43432789794823) (lf 15435874339) (lf 43432789794823) (lf 43432789794823)) (lf 1450033) (lf 5839151123) (lf 8657969249)) (node (node (lf 47830836371475) (lf 14362124374) (lf 47830836371475) (lf 47830836371475)) (lf 8120639513) (lf 53332555817037) (lf 3350935)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 62129454243913) (lf 3359083)) (node (lf 1368103) (lf 981897982156300426) (lf 132507057856689) (lf 85772107743256)))) (node (node (node (node (lf 4764917767) (lf 102265050841116) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 44535523139655) (lf 8121131061)) (node (node (lf 114909770817679) (lf 15704899690) (lf 114909770817679) (lf 114909770817679)) (lf 3959873587) (lf 1745045) (lf 3457297)) (node (node (lf 31337759301653) (lf 16643981408) (lf 31337759301653) (lf 31337759301653)) (lf 846779546229620890) (lf 995415378645057692) (lf 3342667)) (node (lf 720663361889681550) (lf 113812943986823) (lf 1630362445917470762) (lf 3506547))) (node (node (node (lf 1138699) (lf 102265185058846) (lf 1138699) (lf 1138699)) (lf 8633913990596238000266) (lf 1712209) (lf 1693423836756508728)) (node (node (lf 5570453523) (lf 138550679928886) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 14430052505) (lf 3227941)) (node (node (lf 32437673615371) (lf 136355146301546) (lf 32437673615371) (lf 32437673615371)) (lf 103916399599773) (lf 12987084341976450596896) (lf 3473755)) (node (lf 53328528744465) (lf 1646791) (lf 68727060930637) (lf 3375485))) (node (node (node (lf 9887797121271134789642) (lf 12215148598) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12684992653) (lf 132505178595529) (lf 139104060407996)) (node (node (lf 99516339658901) (lf 117661569302606) (lf 99516339658901) (lf 99516339658901)) (lf 12282290327) (lf 12765570287955624935450) (lf 3391797)) (node (lf 120407194820747) (lf 4094042145) (lf 57731273482311) (lf 3342691)) (node (lf 1400995) (lf 99740291179273090748661770) (lf 9298226494919463764140) (lf 11678122000))) (node (node (node (lf 113809185431691) (lf 16107044899) (lf 113809185431691) (lf 113809185431691)) (lf 7583703081) (lf 118211795902611) (lf 3187075)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 136901614182553) (lf 68725718605853) (lf 3473729)) (node (lf 8117414155484147122316) (lf 1745101) (lf 66528037642313) (lf 3506539)) (node (lf 10847144904496058220550) (lf 5436448843) (lf 132506990739632) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109a2e2c5510b89 0x15824a4c44b0a4a 0x158a4a5c36d06e6 0xe0a4a6c1d503b6) (w 0xef421c494f878a 0x1f243b04951887a 0x1ac63e486b08ec3 0x25560c789538df2)) (q (w 0x255e48c8575123d 0x63a4acc7c90df1 0x14840d8895b8286 0x2576488885511aa) (w 0x22c4afc45d0871 0x1c0e34a870292c3 0x1ed43d9496386d6 0x1e424b3c6fd12cb))) (q (q (w 0x23223c8c7b30f6a 0xf1426749698286 0x25b625f838292d7 0x1ecc4b7c7b50ea1) (w 0x14fa4b8c53f0f67 0x18e24b9c1b10a4e 0x50c46749758aea 0x1ac43a649779216)) (q (w 0x1a5c3e3866692f3 0x25f63e487ae92f7 0x1f1a4bfc7c90e99 0x199c3a689818f92) (w 0x1eba4c2c53f1307 0x15d44ba85610ec2 0x26263e486ec930f 0x262e42984570fb1)))) (q (q (q (w 0x15944c6c6910ecd 0x26064c087ae931f 0x25f437049918cce 0x264e1f784e892fb) (w 0x253a2ccc2230b31 0x265621d894f8816 0x265e3e387c90f19 0x266622e84610705)) (q (w 0x199a4cdc6950d71 0x1a543e9499d8fa2 0x10f235cc6b90cce 0xc9c418499f870a) (w 0x268e0a181909343 0x265421e49a58362 0x14842938846932b 0x24142968848934f))) (q (q (w 0x6b43f349a7934e 0x1d3429f49a98362 0x1b5e3dd86d69357 0x165a4d6c2eb05a5) (w 0xd924d7c3c10ace 0x116c1c149b18652 0x64a1d7c3bd075e 0x1be24d9c1ab01de)) (q (w 0xd9c18889b59312 0x26de33681b10652 0x253a4dcc5c90bf9 0x8142b549bb8926) (w 0x26f62e485aa840b 0x26fe3e087c30e9d 0x1d4a4e0c86b0021 0x271638089c38eaa))))) (q (q (q (q (w 0x2122390c7950e41 0x19ec40449c78cf6 0x1c8e3aa87229393 0x1b924e5c67b104d) (w 0x25e429e468f8d1e 0x1f043e186fa8dcb 0x273e2948846939b 0x27460aa81590021)) (q (w 0x1bba4e9c6930de1 0x275635986ef8f86 0x23224e9c9d30e81 0x19bc49049d78cf6) (w 0x276e33d890493b3 0x274643189d1118d 0x54c0ab886f0021 0x2482437c9d102b6))) (q (q (w 0x222400849d18a2e 0x277e439801093bb 0x1c42431c8630021 0x278636283770d16) (w 0x199a4f1c3a50869 0xf8c27747cd8f9a 0x12ec4b649e58a26 0x279e4e2836892db)) (q (w 0x27a6292852f11e9 0x27ae4718095112d 0x148c46f80951125 0x14c446f49eb93d6) (w 0x14bc42249ed9086 0x424f6c9ed0a66 0x1f24370487590ea 0x27c64b3863c93df)))) (q (q (q (w 0x1ba24f9c9ef0df1 0x156c32c49f58d26 0x1ed439949f78ab2 0x12b44fdc6b513f3) (w 0x1cc63e4873093fb 0x424ffc68f0d69 0x1e543e7485f90be 0x22b417589009403)) (q (w 0x281628983829407 0x1d32503c29f05b1 0x1f0c3e04a098e62 0x1a4e34986b69417) (w 0x1ade45882eb123d 0x21ae47c886b03e9 0x196a506c70706ed 0x7d2507c5590ab6))) (q (q (w 0x1b12444c9331112 0x1852345c1e50d16 0x2122346c68d0f36 0x10f2362c5310a46) (w 0x148c46244b5896a 0x1bbc37149339192 0x1502508c2d90626 0xa7c1894a13937e)) (q (w 0x285e291853c942b 0x10ea39dc7c30e75 0x19dc48f4a198736 0x19d448f4a1b8ce2) (w 0x14c44494a1d8cf6 0x27f40c94a1f9076 0x2112510c83b1126 0x14b447949cf939e)))))) (q (q (q (q (q (w 0x13a24e7c9cf0a62 0x11d44854a2387e2 0xca41938834944b 0xda44ac87c6944f) (w 0x28a619b89598cce 0x42515c85b0021 0x149c422486790ce 0x213a516c6c511ea)) (q (w 0x2142517c9190a4e 0x151448d4a318a8a 0x28d651885271467 0x28de4268527122d) (w 0x21ce43985271071 0x28e610f82230c09 0x64a3e8c7550fa1 0x19cc4a14a3b8d72))) (q (q (w 0x191250dca1b123a 0x181251ec5570ab6 0x1e4a51fc3c50792 0x13fc4824a418d22) (w 0x16ba27fc8271242 0x1782521c25504c2 0x11b2522c559082a 0x1dda523c37b06fe)) (q (w 0x18fa3bbc7af0f92 0x10ea3c8c5ed0f22 0x1ed43ce4a498752 0x293620583fa9497) (w 0x10ea3e4c7c90f31 0x7bc1814a4f874e 0x186c3284a5183d2 0x2956112829294a7)))) (q (q (q (w 0xe0a52bc7c90f19 0x1f0c3714a5988fa 0xe9c21e4a5b8f36 0x297e3d7863e94bb) (w 0x298608b81130021 0x177a531c43f0875 0x15d43c84a658ab2 0xc4a3c8c6650b6e)) (q (w 0x29a61b38a67936a 0x1aec535c7bb0cf9 0x18f2536c1e50006 0x186c42a4a6f8c3a) (w 0x1e6e3e1879a94e3 0x29ce3098a5b05a9 0x39253ac2770c05 0xf2c01d4a77893e))) (q (q (w 0x29ee175893e94f3 0xa538ca7110ad 0xec233ec67f0cfa 0x1b8416a467f877a) (w 0x282c3c746e18d2e 0x29f60ae89de8f1f 0x29fe16b897d0c7d 0x19fe21e867f0871)) (q (w 0x2852540c5450b45 0x1bb637c86970dda 0x2042541c29f05a9 0x222a408c2e905d6) (w 0x14944554a8585d6 0x14944774a879162 0x117c1c14a89923e 0x2a3614f83169517))))) (q (q (q (q (w 0x201234ac6950de5 0x15542a446f385d2 0x16c2d9454983c6 0xfbc21e4a8f80b2) (w 0x180c1e3846a9523 0x15c2d94a938bfe 0x148c46f4a9580aa 0x1ecc31f48df91c6)) (q (w 0x15d431f45418a82 0x2a662e485ac952f 0x210a348c6910dfd 0x212254dc5250a4e) (w 0x2a6e54d88e30a66 0x196254ec9a707de 0xc9c5344a9f8c32 0x1a443c94a698cca))) (q (q (w 0x1864190865c8d23 0x2a862e486588f27 0x2022534c29f14d1 0x20f2551c7f90a4e) (w 0x185a552c8b10a4e 0x143c5024aa7853e 0x237a554c4e9140b 0x21cc00848df93d2)) (q (w 0x2aae24e863090e7 0xd9c556c9f305a9 0x1cac3dd86ba955f 0x16d454f4ab183ca) (w 0x149c41d4a9f8c22 0x186432e4ab3912e 0x2ade0b184ec956b 0x2ae648d852710a1)))) (q (q (q (w 0x196255dc7950ef9 0x1de255ec65f058e 0x1ed43bd47798f86 0x1e76308859d0f3a) (w 0x17f255fc6950621 0x16d42ce4ac18b12 0x2b162da85fc9587 0x197a563c2770c09)) (q (w 0x1eec3954ac98942 0x1502565c7070e57 0x1c622a0c4570aea 0xf7438387198f76) (w 0x2545154acd86ee 0xfbc27840918122 0x2a5e3328a96959f 0x17c2568c5b70ca5))) (q (q (w 0x1ed43b24ad38b6e 0x1ed61d2843c8ecb 0x12da56ac0530871 0xe0a56bc02d005e) (w 0x104c1e28ad98936 0x2b761cd843495b7 0x165a56fc40d09d9 0x2b862fe86030452)) (q (w 0x12da571c49d0705 0x126c2764ae5874e 0xefc1c14ae78706 0x1a5c3cc861095d3) (w 0x1e6656d84ee8d2f 0x4254fca9f0b39 0x29ac38347fb8ff6 0x29b2383c3770006))))))) (q (q (q (q (q (q (w 0x79214bc297053a 0xc8432f429d93c2 0x29ae24e865893c3 0x1ff2575c49309d1) (w 0xeb2576c88b05d2 0x279c29d4aef877e 0x2bce22b853e95e3 0x2340cf805b0879)) (q (w 0x1e5e3aa879695eb 0x12da57bc3ef0869 0x19744524af9877e 0x2b7e56f84f095f7) (w 0x2bf629880f1031d 0x6b418989d50321 0x260431e4aff8652 0x2c0630d89818cce))) (q (q (w 0x1f2a581c9830a75 0x199c26d8b058e76 0x148433684f9160f 0xf3c1eb87069613) (w 0x2c2e130865887af 0x13b4274805b07f1 0xb544ff8192961b 0x19bc19b8366961f)) (q (w 0x19d44f883669623 0x177e20c85de93e3 0x2c4e2d1830d0c2d 0xf258ac5b70b39) (w 0x18121e1c0250786 0x282429f4b178b0e 0x15cc3024b19895a 0xdac31f82771637)))) (q (q (q (w 0x4dc26f4b1d85ee 0x9742ef4b1f87aa 0x18f22efc6050bfa 0x1cfa590c53b06ba) (w 0x168c26d877d0f2a 0x25e429f473f87aa 0x1cc22681910efb 0x2c9609a818e9647)) (q (w 0x2c9e1c1847d07ed 0x137a594c3a5096d 0x16c56a4b2b89f2 0x186c590865095ab) (w 0x1a2437b871e9643 0x16aa596c00307be 0x2cc61f28b2f8b9e 0x17b23a9c7970ea5))) (q (q (w 0x1cda2bbc57708a6 0x27d616a879793ea 0x63c599c9ff05a9 0x1ccc4b7853a966b) (w 0x25be22585ec8e67 0x14fa4fec9fd031d 0x112c4504b37888a 0x6ac3fe4b398a7e)) (q (w 0x199c3e887369677 0x199a59ec4ad0fa3 0x14245814b3f8f96 0x2d0e1a1881a9683) (w 0x2d1627c84fb114a 0x2c0a57dc4f915f6 0x13cc57d4b4789f2 0x1f043e187ca95f7))))) (q (q (q (q (w 0x1f2e32687c18cce 0x193a388c71106ed 0x28043b34b498f7e 0x22842ba85610cce) (w 0x27364e686528ecf 0x14e2500c3291119 0x1cda3e3c7c712fe 0x3fc59e47378eaa)) (q (w 0x2cf634a87d292ff 0x2c425a5c667062e 0x1baa5a6c7570e06 0xb543e986eb8e0a) (w 0x3cc1768b4f8cce 0x2d4e0e08b0296a3 0x2d5621c802b0869 0x2b941d380270879))) (q (q (w 0x20ec1a88a0096af 0x1f7c044883a9403 0x10d45aa83b096b3 0x26464c8897496b7) (w 0x199a5aec0ff031d 0x15d42b04997932e 0x163c101856a96bf 0x1c2e385837696c3)) (q (w 0x1e3e2f6878f0c99 0x15a42b5802f0759 0x15c25b2c57316c7 0x16642b84b678752) (w 0x2cec41d45998ad2 0x4453081071677 0x70c3ef485b90b6 0x2da61f28b5a94c3)))) (q (q (q (w 0x137a5b5c3511119 0x4442674b6d8286 0x1c3c1bb4111896e 0x2dbe17b87fc8e1f) (w 0x14ea3d9c7b30c71 0x8542c24b71834e 0x2d625b9c5610aca 0x199a5acc1b10386)) (q (w 0x2d0c44647c78f8e 0xdda5bac143026e 0x1d543a04acb9596 0x2dde0b284f08e83) (w 0xb5259ecb3d0ccd 0x26444504b7981fe 0x1d9e3b3889c96f7 0x14ea5bdcb7b1139))) (q (q (w 0x1741fb4b4d969a 0xc4a5bec5ad0b56 0x19644524b3d967a 0x2e0627984f916ff) (w 0x2c163338b0509b9 0x17f25c1c38d1291 0x1cc0c84b858b0e 0x82e0ee820a970f)) (q (w 0x18ca318c55b0c61 0x78c2a546338ab6 0xaa60f082a88a97 0x8f211dc1df0475) (w 0x77c11f423d83be 0x8360ee820c847f 0x18ba4d7c557135d 0x784153462f8ab6)))))) (q (q (q (q (q (w 0x17762ac85dc854f 0x17822cac5570b29 0x155c2cb45e18ab2 0x23604680908b2f) (w 0x8ca048c55b1555 0x19c44ba423383ae 0x160e2a785828ab7 0xe624b9c67b12e5)) (q (w 0xdbc1f0439986da 0xf7e1b783de87c3 0x16121eec36f07b9 0x154c31345858a9e) (w 0xa960ec82a48c4f 0x171a0fec1d503f9 0x15442e145c78aa2 0x11ee1b8847a8b87))) (q (q (w 0x7fa118c1d70461 0xdb41cb41ff83aa 0xe561b68394872f 0x26ca2a3c1db0a8d) (w 0x27ac51649758a4e 0x256e296895a9367 0x261a4f5c5211655 0x19dc57949878ce2)) (q (w 0x269629389a49557 0x2c62579c36f1659 0xdbc1eb4b198a46 0xf5e33d8af086df) (w 0x2d1a578c5331645 0x19bc5144b238a42 0x26ae33a89aa9453 0x150250fca1f1441)))) (q (q (q (w 0x1a1c00145418cee 0x1a2634480028d0f 0xa340c6810005 0x1a1400146838d06) (w 0x1a1635d81e48007 0x79235dc6bd03c9 0x1b040f246bd8d7e 0x79636181e48d7f)) (q (w 0xdda15dc6df0575 0x1c341bb46c18e12 0x1b0e3e9866686ef 0xaea333c7cf0ccd) (w 0x1e5434f42bb8f86 0x1a963aa86a48d3f 0x1aba356c7550d59 0x1eec3ac46af8e0a))) (q (q (w 0x1c163dd87128dbf 0x1b1a350c7bb0d41 0x1eec36646c78f76 0x1c263de871a8d9b) (w 0x1aea340c7bd0d01 0x1ef436046bb8f7a 0x1c363d6875a8d83 0x1a0a389c7ad0f49)) (q (w 0x1eb435e46838f5a 0x1c2e3d6870a8d7b 0x1dc238dc78b0e51 0x1e2c00147298f16) (w 0x1afe3c586be8007 0x1aaa1bbc78b06ed 0x1d2c38b46ab8e96 0x1a1e3a586868e2f))))) (q (q (q (q (w 0x1b4a387c74b0e1d 0x1bdc36e46d38dee 0x1a2637b86888dbb 0x420eec1dd0021) (w 0x74c00841e383c6 0x77e0ef801083a7 0x420f0c1e10021 0x20e400841e783ce)) (q (w 0x1d2e43c80108def 0x423aac8810021 0x221400847599032 0x1dc643e80108eb7) (w 0x7d2008c7dd0021 0x340fa40098012 0x3e00781f4801b 0x7d62a683730a8d))) (q (q (w 0x26ba2a3c5550a95 0x27a44d9454b8446 0x1e5633789b08f17 0x2bc23d2c53116b9) (w 0x19b459147ad835e 0x1ef6298897e8f77 0xc4a3e1c3850869 0x165c30247cf8dde)) (q (w 0x165e532825d03d2 0x180a3e9c32706cd 0x15f414e47dd8832 0x25ec37c48198af6) (w 0x21e64cb85f09073 0x2d6a43ec3551075 0x1f3c359488187c6 0x221637582d48f9f)))) (q (q (q (w 0xfea4bfc1911075 0x10ec21a89af80ae 0x181412e8a649363 0x2aec33349b38bfa) (w 0x27a644f88a1162a 0x288632e82610bb9 0x2bc607e80f70d11 0x1c1a591c3350d15)) (q (w 0xda2595c38f070e 0x150c5b249cd939a 0x2d1e10d868a965b 0x28aa5aec83906d5) (w 0x2d96006800f0012 0x2e262b981f70add 0xa725c5c0e7033d 0x161c2ef4b8d845a))) (q (q (w 0x16d413b89cc8bbf 0x27362c385fd0c0a 0xf725c7c5b710f1 0xf8c21c4b91809a) (w 0x2e5623784ec9727 0x1a4c0c74b978262 0x11e41b74b99933a 0x2e761c284269737)) (q (w 0xd9a5cfc7c10ca1 0x20e41b34ba18e06 0x141d8843a9073 0x2e961fd8ba380ae) (w 0x18343284ba796b6 0x16641c284a89753 0x1e6c39b86110a86 0x222a5d5cb3f133a)))))))) (q (q (q (q (q (q (q (w 0x5ea5d6c83b06aa 0x4dc32e881b0946 0x2cd2251c13116ea 0x63c41d4b35853e) (w 0x2ec612b85e0975f 0x12aa5d9c5ab0b66 0xa7c4fa4bb581e6 0x10a402184e093eb)) (q (w 0x2ee63448774976f 0x2cb63088b2d0c71 0x160a5ddc5c916f9 0x1cd25dec6bb0ede) (w 0x1514254859d1576 0x2efe23a83d5071a 0x15142ad87771629 0x151444e47778c36))) (q (q (w 0x227c2a389e90b32 0x13a44c983cd085e 0x2d545154bc19136 0x222a5e1c4e715aa) (w 0xa725e2c88d069a 0x28aa2dfc5c10b7e 0x19625e3c15f02ba 0x2f263148a219442)) (q (w 0x19625e5c13109d9 0xf342744bcd8c52 0x12bc2138bcf88de 0x1f344ce89f90e46) (w 0x2ece1f78bb297a3 0x2dfe30c861b16fd 0x18c25e9c2c70cbd 0x292c39e4bd5858e)))) (q (q (q (w 0x5f406080e297af 0x121c25b4bd98302 0x2f762b985fc97b7 0x1cf639e89650c72) (w 0x1f3452589651659 0x1cf426d4b2d96f6 0x19645ea865e8e7b 0x2f8620685aa97bf)) (q (w 0x1cf61e6840b0e79 0x2f8e2ce82490b8d 0x226c5b24be58b46 0xf5e0dd83d696cb) (w 0x2f9e2798b450cbd 0x1a22596cb7f1659 0x16842708049016a 0x2edc3444be987aa))) (q (q (w 0x7d430b80b706de 0x1d7459685b517d2 0x13dc27a870f0e22 0xe341c3838f09e6) (w 0x270c25484ab0a72 0x292c39d87790e46 0x1f3459f899d13f2 0x223c44c88a10896)) (q (w 0x224c23a889110b2 0x2c1e1ea8b0686df 0x12a426d841f0a71 0x26744fc873b1386) (w 0xe62596c7cd167e 0x10a44a483998036 0x90c18a4bb78896 0x19740f2888d0642))))) (q (q (q (q (w 0x226430c861f15f6 0x184257dc4f310b2 0x135c0fa8afb09a6 0x1c543ae8bb707aa) (w 0x16042bf86c10e1e 0x22642f685f10aea 0x112c27a84f7111e 0x1f3452586c30d2a)) (q (w 0x25ec3c6899d0e46 0x15cc0fb856a95f7 0x223414f863f135a 0xd541a8888b150a) (w 0x1dc3834bb79076 0x109c2168445008a 0x18e42b98569070a 0x128c27084790c12))) (q (q (w 0xe0c2a2889d176e 0x16d42ea859d0b42 0x216444788991136 0x128e2cd854707aa) (w 0x1f1a5dbc5c9113e 0x8742c14beb8896 0x26045f7c63917db 0x25942a2860917e3)) (q (w 0x1e145f28bf38f9a 0x11cc360870b0ede 0x2cfc3bc83d5160e 0x223414f888a97cb) (w 0x15142ce4bf586aa 0x172444f83d517ef 0x11d45964bf98b6a 0x146428d8382965b)))) (q (q (q (w 0x225c5f588a097f7 0x2bec252836e97fb 0x224445088a3112e 0x2e0424e8bde86df) (w 0x13cc44b836f0b6a 0xdbe452889117fa 0x1de429c84410945 0x1d044e186eb12ca)) (q (w 0x1b0c3e68b3f0e46 0x227c244849b133a 0x226c2ea85c90706 0x196a251c8a3114a) (w 0x6ec30c881b068a 0xa3c2b98b650c72 0x1f7c30185fd0522 0x259429c843f089a))) (q (q (w 0x26743e68b031386 0x126c5354afb914a 0x225c2518afa94d7 0xa3c5b244a39146) (w 0x128c4484bfd8522 0x2eda251c89506de 0x1d0437589650ef2 0x1b0c3e68b3f0e46)) (q (w 0x29ac5ef4bb7933a 0x13d44518bb717ff 0xdbc25184f309ee 0x229444a8891112e) (w 0x128e58984e086df 0x14e4222844117c9 0x2f960e08366976f 0x18ea600c61b0f95)))))) (q (q (q (q (q (w 0x300e2c085f3042e 0x2faa602c5b70c99 0xbc44c04c0789f2 0x9ec38781e50c3e) (w 0x17b42f885810afe 0x13dc3338a410896 0x10741b74c0989ea 0x14fa605cc0709a2)) (q (w 0x16d46044c0d8342 0x3034605837b17be 0x13cc225899d1386 0x228c60388a517d6) (w 0x301e44c888f10b2 0x15a2604c7850b85 0x2bea605c3a10b12 0x2b1257dc8a50b92))) (q (q (w 0x2b1631c864d0ae6 0x1f344b28afb0c36 0x14e421f8b3f1416 0x79257dc99d1386) (w 0x1944159821d0b7a 0x2c0438786390c9a 0x2c1c5db84730c36 0x11142208afb113e)) (q (w 0x270c4b28a0b0a72 0x22644ce87cd167e 0x22844518859111e 0x150c3094afb980e) (w 0x72c58e87fc976f 0x14fc21f844d0fbe 0x302c606c36f0342 0x17245fc8547113a)))) (q (q (q (w 0x270c45284d1083a 0x2f7a5fcc8a3133a 0xdbe1b78c0f86f6 0xdba608c8a50342) (w 0x14fc22687df0396 0xdbe452841d1822 0x70429f843f1639 0x13445fc836f0ffa)) (q (w 0xdbe451899d1386 0x16d42e48be9113d 0x15a25f4c859111e 0x303c6064bf98a8e) (w 0xe3c1c3871117d2 0x224c23a84ab0952 0x1c0c4b2877906de 0x2cfc39b87411386))) (q (q (w 0x22644ce86c30f9a 0x228c268841d111e 0x206c27a84f709e6 0x2bec27c88a509f6) (w 0x15a21b7cc071142 0xef42fe4afb8742 0xf1c2ff4be98782 0xe642134c078c06)) (q (w 0x5c21643998852 0x21f2606c38f095a 0x168444f487d8362 0x15ba607c5b50b92) (w 0x175458643a18742 0x304e20e8c118b92 0xacc387833503c9 0x18e4327821d0af6))))) (q (q (q (q (w 0x2294282861b1602 0x223c44c85b51826 0x2594279889510b2 0x122c2378b3f1416) (w 0xe343e689f90952 0x101420084268567 0x17fc5fe846a9827 0x2f7c1bd837f0bfa)) (q (w 0x186416386390ae6 0x2ff6451865f0cb2 0x1f7c02380710d11 0x10fc233842b084e) (w 0x1c642c888f0bfa 0x157444d843f15c1 0x11c00b8688982b 0x305260bc42b084e))) (q (q (w 0x12a405c8c1700e2 0x2164449838d095a 0x15cc2bd8711111e 0x2ff4452861b0c72) (w 0x12a424582b31826 0x26744fc89650e46 0x223c44c838d0f9a 0x13cc1b788a3083a)) (q (w 0xbd40f240719126 0xda41b582ab0666 0x226413b829116ca 0x182c2cf42b390b2) (w 0xbd414182430622 0xc8419e888d06d2 0x18fc5b286190cba 0x18142b9858b0c72)))) (q (q (q (w 0x1b543a2850d0566 0x2264360870b0e1e 0x1f7c2f184f3111e 0xe142b442b38c8e) (w 0x122c1c184a90b12 0x151c1598c158912 0x175c2e485d5113e 0x1a54381889d1136)) (q (w 0x1f344b289f90d86 0x10fc2da8b3f0ef2 0x186c5f78b008567 0x229428086c10ede) (w 0x110422685370566 0x228c4478899088a 0x1c42f1889306de 0x2eb2159c7cd12ca))) (q (q (w 0x305a5d6c0f901ee 0xe1c25484ad08ee 0x14343a287490e16 0x226c2a38c1517df) (w 0x227442c888f1132 0x191c39187cd13f2 0x14fc0dd85d50b92 0x2fca60ac99d1386)) (q (w 0x67a5dcc4771772 0x2fce0c4883b02a2 0x1145dc84ab01ce 0x3034607859d00d6) (w 0x30541ba84010852 0x172444f81bb1036 0x178c44a8859111e 0x2cfc3bc87cd13f2))))))) (q (q (q (q (q (q (w 0x14fc0d085b50e46 0x193a5dcc99d1386 0x229430d8b0106ba 0x228c159853f1772) (w 0x282c038889306de 0x16d44ce89c3167e 0x1f344b28bf08567 0x6840358bf29773)) (q (w 0x5442774bf181ce 0x1b043b78bb897e7 0x12b45f8842a9773 0x2ee422283870a7e) (w 0x1424282861b1036 0x223c44c8bfd114a 0xdbc44a88a3083a 0x1c42f1889309e6))) (q (q (w 0x1c8c3e6896513f2 0x1c6159899d1386 0x1c42808bfd1149 0x10743e689650566) (w 0x544276407189e6 0x18e45f6863c8567 0x303e360876f17db 0x8ea60ac0cb1455)) (q (w 0x150c2d6825306a2 0x13bc23783f50c22 0x6c441d815109da 0x17f42ff843f0a7e) (w 0x30662e48bde982f 0x17042f8824b0c9d 0x7d430982ad03ca 0x18e42bf870f0eba)))) (q (q (q (w 0x292c30d8b011806 0x2cfc50587cd12ca 0x18e22e0c6671482 0x1702601c5ed0c92) (w 0x216444788990b36 0x17c41b08b009837 0x306c44f8c1d8b6e 0x15d445086671482)) (q (w 0x259428285011806 0x14fc3338a410f9a 0x2284225899d1386 0x306e1b085f09807) (w 0x6ec5f78c1f8812 0x112c42c888f1132 0x22640dd8bee9843 0x2d925f7c859111e))) (q (q (w 0x2dfc32e85d1068a 0x5545154c238c32 0x15bc1018c22984b 0x12ac30682d51116) (w 0x206c214838517e2 0x13cc28384011826 0x260431f857317de 0x1b0c37588951842)) (q (w 0x1c8c3e6896513f2 0x270c29f86671482 0x2284452844b133a 0x228c44980711806) (w 0x18242554c2386de 0x206c214859d17e2 0x2fbc28384090802 0x27e444a8c211302))))) (q (q (q (q (w 0x1c8c59f87790f9a 0x270c29f86671482 0x14325f7c44b133a 0x227a3a2c70b0e8a) (w 0x228444e8c2317de 0x228c44980711806 0x18242544bef86de 0x15741c6855b0ece)) (q (w 0x27e444988a317de 0x1c445087cd12ca 0x18442a1856897df 0x18e41c2857317e3) (w 0x122c24784a916f6 0x27e4525896517de 0x228c44980710f9a 0x184405f847a80e3))) (q (q (w 0xfa42d54bef8c26 0x2b5c2b74c038b96 0xfd40aa8a2b0756 0x2962610c4e909da) (w 0x226c60b8c210b96 0x120c0ac8a2a94b3 0xeac60bc4e909de 0xf3452c85470ad2)) (q (w 0x11142b983b7084e 0x186c5dc86390766 0x2594525888f1132 0x26744e187230f9a) (w 0x13cc451855d0bc6 0x14141b7889500e2 0x2966284881b0a02 0xcd4327824f06d1)))) (q (q (q (w 0x226429b82f103ca 0x11c1f04c2190b2 0x157c2a2842b084e 0x1c743958c2117de) (w 0x15ec385870f141a 0x2c0430d86390afa 0x1b0c381888f1132 0x282c3e689651496)) (q (w 0x14144ce8723167e 0x112c5dc83e18a02 0x14144478899088a 0x22725dcc61b0a02) (w 0x12944518a5907c2 0x17021f0c36f00e2 0xf84450855b183a 0x140430d8bb90a7e))) (q (q (w 0x216444788990a0a 0x1c4252836f1146 0x26744e187cd12ca 0xc21f0c6671482) (w 0x45c04083a3006a 0x6440fb883b178e 0x107c21087df0aca 0x4c40dd853f089a)) (q (w 0xf341e884ef0e8a 0x1514308859d0c3a 0xe0c1d98c0b113a 0x151c586846f08fa) (w 0x16d42e485d5113e 0x223c44c889b17fa 0x1c427988a3083a 0x292c3b286c31336)))))) (q (q (q (q (q (w 0x2cfc3bc87cd12ca 0xf84452899d1386 0x1d1201ac36f112a 0x18e42bf81bb183e) (w 0x259444788991302 0x14fc3338a410f9a 0xe621d1c99d1386 0x9ec0f285750e2e)) (q (w 0x15fc0dd87450802 0x16d42f685f10b02 0x22641d1861f16fe 0x1c8c2798859111e) (w 0x112c29f86671482 0x306a1ccc99d1386 0x12245378bdf0b6a 0x2284225853f0732))) (q (q (w 0x129427988a3006a 0x270c3e6896500e2 0x22943338a41133a 0x2cea01ac36f07c2) (w 0x1c642d8117021e 0xe6620484010b39 0x197411783431119 0x303c38886190d12)) (q (w 0xe8e42c888f1132 0x18741c1858917e1 0x16845d683a30912 0xe341c7841f113a) (w 0x11bc25484ab070a 0x227c0dd8b0d1036 0x2ff42da85c90baa 0x11142208b21114a)))) (q (q (q (w 0x1de450589c30a72 0x2c0c4fc8a4b12ca 0x226c3e68b3f133a 0xdbc44a88a3083a) (w 0xd45f588a11126 0xe8e0dd881a871f 0x2c8445283e18a2e 0x2c0c4b28a0b1386)) (q (w 0xe3c3e68b3f133a 0xd41b788951146 0x26041ae8650871f 0x2c0c30d8b3f1416) (w 0x2ff42ea896c8ab7 0xf840e087fd1136 0x156c45287cd12ca 0x10745f588a11606))) (q (q (w 0x22541c780351146 0x2e843ab403586de 0xe3e30d8c0486df 0x67a1f0c1b11075) (w 0x1f7c08481510102 0x6ec0e187fd1036 0x156e41d81a10382 0x17062b883c10ad5)) (q (w 0xf5a38bcbdd0ac1 0x14245b843d7864e 0x56c0b0881b1076 0x216e21f85fc82c3) (w 0x63a52cc0750e0d 0xf244dc4b218dca 0x1be41b54b3b878a 0x13bc067848496e3))))) (q (q (q (q (w 0x20ec0d28368975b 0xf244d94bb986aa 0x2ff6194895897bb 0x26ca602c38d0951) (w 0x185260dc3790b12 0x2b1260ec4ed08de 0x2f7a562ca0b12ca 0xfe42774c1f8baa)) (q (w 0x2c34242800b019e 0xd601a889687f3 0x1e4e4c0879306cd 0x14242d28bf31035) (w 0x161c4e68b630bfa 0x3086261838297e7 0xda413b86030b96 0x226c19486c30e06))) (q (q (w 0xfa46104c23806a 0x270c50b4c2789de 0xc4c40d86f10a12 0xa7c613813102a2) (w 0x280444d83551116 0xd441d8c23087e 0x20ec5008bf2942f 0x206c23782b297e7)) (q (w 0x2c0c4fc85090952 0xdba611c38d0f9a 0x28041aa853f15da 0x308c44e8bf3087e) (w 0x129441d841d142e 0x3cc370436f806a 0x2bb43fe86f9053e 0xd5426283691116)))) (q (q (q (w 0x9dc452883b1402 0xf1401a85910c0a 0x20ec5b588a506de 0x112c4c2436f912e) (w 0xdbc50bc8a10dc3 0x1314613436f912e 0x7042ad87fd178e 0x2dae41d80351136)) (q (w 0x1ac0cf81091829 0x13bc1e683f50852 0x206c3fe815109da 0x2fce0d081bb0382) (w 0x228422586670e42 0x225c5b5836e982b 0x1444262838286df 0x6ec3fe881b0a2a))) (q (q (w 0xe0a5b5c89b0382 0xd2611c5150a22 0x2dae2798b0316d6 0x16ac2d984191761) (w 0x225c5b5836e9763 0x309e25e838286df 0x194417186190c89 0x1d3c3818a0b06ce)) (q (w 0x273421f853d0eae 0x1af43678232939b 0x85c17282431853 0xc4c1b383690092) (w 0x1b0c37787030622 0x2234445829f167e 0x2264500835106aa 0x22942cd883b10b2))))))))) (q (q (q (q (q (q (q (q (w 0x70426087fc9857 0x2732615c0351856 0x260c29e49cd8b0e 0xdbc61588929307) (w 0x253c277436f912e 0x18ac12c834902a2 0x197c2fe85ff0c52 0x226c2e48aa10b0e)) (q (w 0x20ec50b8c2b86a2 0x9dc1b44c2d806a 0xc841f48383180e 0x2a8432f85ab0c52) (w 0xc4a617c89b0b92 0x2234445829f064e 0x2ce2618c35106aa 0x1b0c4e18703185e))) (q (q (w 0x22546168549133a 0x30ac60a4c2d806a 0x8ea60ac0351076 0xfd412a81bb1686) (w 0x172432f85ab0b5a 0x22842258bf29687 0x152433387211686 0x225441d8c2d182a)) (q (w 0x22842c889b89687 0x14f25f9c43f0896 0x26744e18bf30376 0x13cc50285171036) (w 0xd444d836f1686 0x17fa1b7c895112e 0x87c51c840b14ca 0x2f1c10584ef03d2)))) (q (q (q (w 0x15a42b58355005e 0xd450b8b438b0e 0xc4c5cb8616942f 0xd54446888b053e) (w 0x2e5e41d8a0106a2 0x18445f9c6490b39 0x13b4277846f079a 0x3056284881b02a2)) (q (w 0x2cfc52586ef172d 0x30ae44e85450f9a 0x227c41d8895142e 0x12c42754a17914a) (w 0x14f44df8652985b 0x225a4dfc509065e 0x285e1b78547142e 0x112c4508b431855))) (q (q (w 0x229444f883b006a 0x7dc1b082d2985f 0x15ac327888b0c16 0x20ec5008355172e) (w 0x17b42f88573172f 0x292c3778a0b1482 0x1f3459f86670d1e 0x2d0c44f88a10b6e)) (q (w 0x30bc452883b006a 0x285c452889f1856 0xdbc2a38897112a 0x30ae017820a942f) (w 0x15ac2b483551472 0x175432c4c2f8b0e 0x11bc30c8b0d1867 0x2fd261ac6170c26))))) (q (q (q (q (w 0xf3454f4bf586a2 0x2a7e27684ef08de 0x1f345258bf51869 0x2284617889d0a8a) (w 0x227c20e843f0896 0x30ac2b44c2f806a 0x30bc4c24c2b8ad6 0x1912617c8950a8e)) (q (w 0x2d942ee859305fe 0x19641a28261081e 0x11bc30a86190cba 0x6ec27684ef1036) (w 0x7045fa8bc70ffa 0x1f34525883b0ab6 0x225c50b8c2f006a 0xdbe1b788951076))) (q (q (w 0x10fc22585df1141 0xefc2b445df9136 0x13cc5814a178b1a 0x225c5b5836e985f) (w 0x120c577436f912a 0x15a42b5802f1456 0x16944dd85fc96d7 0x13b427783f516d6)) (q (w 0xe0a5b5c5871136 0x12c425c84e907d2 0x15ac0178aef077e 0xb8c3224aef8ad2) (w 0x253c24e836b186b 0x16942ff85fd04ee 0x11942fe4c379136 0x271461b4c398b96)))) (q (q (q (w 0x121261bc1b10a7e 0x13a40678493184e 0x169442d8c36984f 0x1eb43ef8c39184e) (w 0x161c5b58aef0262 0x225c01a841d1136 0x2284225897295df 0x26744e1889715de)) (q (w 0x11dc07b84ae95df 0x309e2e585aa96d7 0x296261bc5910705 0x10b423884450882) (w 0x30345b584a9084e 0x12e41c14a59871a 0x2f3c2544c0d897a 0x3034449838d14b2))) (q (q (w 0x223c44c889b1806 0x2f3e2a4889d10b2 0x2f4421581890a7d 0x270c3338721071a) (w 0x14fa0c4c44b133a 0x224c26087fd0356 0x2f3c450844b0312 0x1c844e18aef113a)) (q (w 0x1f34333899d13f2 0x22541b78897006a 0x10ae02c823a8313 0x2bea577c58d0ad1) (w 0xefc5b14afb8b1a 0x13146104b638ad2 0xc7618e842a979f 0x270c215c1b10a75)))))) (q (q (q (q (q (w 0x62444b84f3133a 0x2eb4274418986de 0x1744521865e975b 0x2f462e783829487) (w 0x112c4ce89c312e5 0x279e4f3853e9843 0x6c41908277087e 0x161c32f85ff0bfa)) (q (w 0x30844504c398b92 0x290c18e85b29877 0x69c617431d89de 0xd9a617c5171036) (w 0x5542764c3d8652 0xfac5158483187f 0x2c0c284881b182e 0x161c2b483ab114a))) (q (q (w 0xda2620c0350a8e 0x6ac6204c438652 0x2d8c60684c10ffa 0xd420e889b0b0e) (w 0x15cc5b14c418a8e 0x13044bd878d0bda 0xd420e81ab0ffa 0x22842db86e10896)) (q (w 0x229444f85471882 0x188c14d86129883 0x2264369868b0462 0x18843264c4590b2) (w 0x15e462287110a02 0x167c2f685f10486 0x16dc1ec83d10aee 0x226445089e90896)))) (q (q (q (w 0x1efc3c68545111e 0x1de43e68a4b12f6 0x2fba2bcc89f167e 0x2dcc1c6841f17e6) (w 0x1c3c50687730e56 0x2c0c22284410a02 0x25ec3a685450a7e 0x1de43e68a4b0eca)) (q (w 0x15e42f181b1167e 0x22644528c41113a 0x225401a8635111e 0x62444f836f112e) (w 0x1cdc3918a58883f 0x17544a785fc8af3 0x12c460684b909d2 0x19362c3856916c6))) (q (q (w 0x296631582f90c89 0x107444d864d1875 0x1a1c365464d806a 0xf6410a801d03fa) (w 0x15945b587bd095a 0x22641c685790ac2 0x1cdc2a28859111e 0x1a242458710842b)) (q (w 0x3a403a8611088a 0x186429f8b0301da 0x19640d88b990322 0x1d3442c888f1132) (w 0x292c4ce869312f6 0x175459c45798f9a 0x1ff409885790356 0x30342608a9f07fa))))) (q (q (q (q (w 0x292c3bc82151126 0x1f3459f874d0eca 0x22742a2897b133a 0xd444d841f0c9a) (w 0x151c1b78897112a 0x1f1a20fc189113e 0x15e627980350bbe 0x8543fe84c11125)) (q (w 0x1f3458187650356 0xd42bc889d133a 0x107c61784f3113e 0xdbc44b88950312) (w 0x8561f48b2e8313 0xdbe315833d0cb9 0x1a14118c6cd0461 0x15e62a485b0883f))) (q (q (w 0x177e3e68a4b0c21 0x2f42326c5730ad1 0x18642a18659142e 0x226c5fa86150c2e) (w 0x2cbe1a3865e942f 0x15242d54b398ba2 0x16c25e8c40d16d7 0x18243c745b1879a)) (q (w 0x22844f4844b0b6e 0x62427c8b0707aa 0x16ec383478f913e 0x16741c883890092) (w 0x22742a285610b46 0x1de44f5878f0b0e 0x11cc23c87410eca 0x2c1c4ce87cd167e)))) (q (q (q (w 0xd442c888f1132 0x62427c889f07aa 0xd1c5b2478f8ae6 0x11e434449eb868a) (w 0x1c4444684a3045e 0x226427b84f517ce 0x16d42d18859111e 0x10fc5ce4bf38b3a)) (q (w 0x2e7645085fd0ad2 0x1eea5cdc4731735 0x30be26087fd0382 0x13e401a8b2d1126) (w 0x2eba620c1891877 0x19725d7c0e70232 0x13cc27d881b13d6 0x13ec59c881a988b))) (q (q (w 0x27ac3314b3989e6 0x13ec2da881b188f 0x112c5f585ed09e6 0x163c4bd88a10f1a) (w 0x6242b986410b0e 0x2fae01a8c41114a 0x22844dc8adb1871 0x2fac01a889b1842)) (q (w 0x2282610cc41114a 0x30e621f844b1372 0x13043fe81c11309 0x1c1a624cc39006a) (w 0x2d40808387028e 0x1d0425584a909c2 0x13d430b879f0e6e 0x11d4596854309ee))))))) (q (q (q (q (q (q (w 0x2234624889316c6 0xd545fa83511116 0x223c44c8c211076 0x22940c4841d10b2) (w 0x2e7205acbeb1882 0xe145b289490bb6 0x303452c856916c2 0x310445280351136)) (q (w 0x2cb64ce872317d6 0x151c5f5841d16c5 0x10fc3024b61816a 0x252421388a1173b) (w 0x15ac6158385043e 0x1c8c5b08b2d0ad2 0x2fac05a8547133a 0x185c3cd8b3e816b))) (q (q (w 0x224c5b184750a86 0x308441d8bf51892 0x107405a83d5113e 0x2fac62088a50312) (w 0x30ec44b40b5912e 0x70429d4b2d8312 0x173c3fe8b8116c3 0x225c44d8c0d0982)) (q (w 0x19040c4897b0e9a 0x2fae01a8b2d114a 0x2d82602c4751809 0x15841c8838917e6) (w 0x1e3c1ea8545114a 0x225c2b98beb113e 0x1d943a0897b0e9a 0x2cfc3bc87cd1496)))) (q (q (q (w 0x301444984c10ffa 0x2d444e899d0e6e 0x14fa3c7c0350312 0x2cb44528c390382) (w 0x1ff44bd874d112e 0x1cdc60288930982 0x62405a889d133a 0x225a3c7c78f006a)) (q (w 0x1ff44bd874d16c2 0x30144498b618982 0x2d444e899d0e6e 0x2fca01ac0350312) (w 0x15141ea83910712 0x111400c8bf297d7 0x2fac213842d0aca 0x151459688a5006a))) (q (q (w 0x1de43c7889f07aa 0x1c8c3a087651496 0x22744ce87cd167e 0xd60c48897016a) (w 0x273205ac28f0c0d 0x3bc0c741898652 0x106420784e88f1f 0x2cb62098382939b)) (q (w 0x196a5f5c0630149 0xf343e14c218bae 0x11d458484a90f87 0x30ee02a823a9873) (w 0x13045a9cb530ff9 0x2ec41bf8bac9883 0x124c5d64c499766 0x14e421f8c389897))))) (q (q (q (q (w 0x25ec4ce874d0e6e 0x172c1c14c399126 0x4c40cd897e989b 0x1cc4254846f09e2) (w 0x14ec3ab874d1336 0x10e41c28b5900d6 0x224c01a8891086a 0x31461d28568989f)) (q (w 0xd44488c2f1871 0x1ff41f18bce985f 0x224444d81c1189e 0x14e421f8b03006a) (w 0x2254620897b0e9a 0x2b32617c8a5185e 0x30bc44b4acd809a 0x10d41df8b5a985f))) (q (q (w 0x310624989929873 0x12a426d843f0f85 0x1d3439b87410a72 0xd4448897b133a) (w 0x2d8444987c388ea 0x2344bf4b61912e 0x266c4ca8c5380d6 0x120c258853b0eae)) (q (w 0x1ff427481310382 0x12e428983e313ca 0x224444d8c0d0982 0xf8c5d64c55806a) (w 0x130c502838318af 0x225462a8b53098a 0xd4448889b16c2 0x25fa5a9cc2f112e)))) (q (q (q (w 0x11bc2788131178e 0x2d541c2806b0952 0x8ea4bfc4350872 0x2d6421c4b6184ae) (w 0xa0c35d86d4985f 0x21403f8a2a8507 0x185c15886268dab 0x1d740fa82b18c22)) (q (w 0xdde1bb870f0f4e 0x315625084971325 0x1a2a16dc2db0415 0x120436a4c5984fe) (w 0x316e21c8bad09d2 0x315a5e4cbc90705 0x2f341c14c5d86fe 0x64c41d4bcd940a))) (q (q (w 0x31261f78c4898bf 0x13ba630c13118a5 0x7c1cb4c639846 0x317a632c4ab0952) (w 0x317e03580e7033a 0x319e1c185cf17bd 0x30ba3e3c43f0f8d 0x7043fe896d07ca)) (q (w 0x1f0c581843f1126 0xd4448889b0a72 0x225444b899d1386 0x1d3c5628750985f) (w 0x2b1602a84388e9f 0x131a634c3f30b66 0x31ae2e48b3b14d6 0x11bc3a685430d2d)))))) (q (q (q (q (q (w 0x2b6c5e085390b32 0xe944f1843f078a 0xd4448889b16f6 0x22441f788a30c36) (w 0x124c6334697806a 0x2f061e28adb1326 0x15241cd8a050639 0x2f041f789e3086a)) (q (w 0x224444d8697114a 0x126c6204697806a 0xfbc3e38c4e9783 0x225c620c0351122) (w 0x30bc5a988970d2e 0x2f044b6896a8d2f 0xfbc44d89e308b6 0x2292636c0351122))) (q (q (w 0x16ac2da85c91802 0x2d4c4518c6d0a92 0xd44488c2f07de 0x225c6178c410d2e) (w 0x2ca407381928d2f 0x2241c1847f1076 0x1ac44d845d0daa 0x309e1f28c269803)) (q (w 0x264c277848318c1 0x33c5e14c2f87de 0xfbc4c984ef1787 0x12a4629899e9883) (w 0x13bc2378131019e 0x1cf24cfc3ef1326 0x1034088846f16fe 0xfec105837f081e)))) (q (q (q (w 0xf2402b80290b32 0x228c44d89e30876 0xe942b8822316a6 0x224434b854718a2) (w 0x229239ec895006a 0x31b631c861b14d6 0xd44488c510ae6 0x225c29c875112ca)) (q (w 0xe0c2fa843f1146 0x2d4c1d2859908b6 0x151c628873d078e 0x226c01a88910d2e) (w 0x11f408a8b288e7b 0xa41c18a2b0416 0x10ec1e483e307e2 0x88c1d2889b13c6))) (q (q (w 0x2594636838298df 0x16643a885f508b6 0x31bc21f83c70a72 0x31442b885730e7a) (w 0x228c44b889b074a 0x224434b854716a6 0x1f0c44a473d806a 0x313e4498c4f0f87)) (q (w 0xe8a636cb590875 0x281423784ed02aa 0xea41ce84a91456 0xe3c4528c6d070a) (w 0x25ec4ce87bf0e6e 0x227c44d88a11606 0xe8e3e180351122 0x1ff409880d901a5))))) (q (q (q (q (w 0x259441d8b1d0322 0xb741aa87031336 0x1d5c3a8848105be 0x14ec1c18a2b0416) (w 0x88c2c4806b0052 0x15c42b4843b18da 0x36601a88911136 0x282c328842b1401)) (q (w 0x15cc3a786390f62 0xb7645289b30c36 0xa6c126804114d9 0xc4c0b78367042e) (w 0x64407e832707ae 0x266c3578695031e 0x69c29d87570e06 0x57440d888d1076))) (q (q (w 0x13b4098815502c6 0x2c424082dd140a 0xea41ce8a2b0706 0xf8c1f883a301b2) (w 0x223c44c889b189e 0x1f0c01a889110b2 0x229206cc5471126 0x18e430d8b7f140a)) (q (w 0xb7644d85730bea 0x36216fc42f09d1 0x228c44b873d0f8e 0xe5206cc69716a6) (w 0x158c36080210e2a 0x15d4229844f0c3a 0x2264450876716f6 0x1d9444e8035111e)))) (q (q (q (w 0x11bc25b43a38f9a 0xf3402b84db00e2 0x2982038c4350876 0xf3441d84390112) (w 0x2b842da859d0362 0x226c038842b8736 0x224458185390746 0x25ec3a68545006a)) (q (w 0x2cfc3bc899d0e82 0x225425288a3113a 0x10d41f1896c80e3 0x1cf60e087fd1136) (w 0x2c0c29c83a30856 0x151401a88911136 0x2cfc3bc897b0e9a 0x1c425288a3113a))) (q (q (w 0x1c421f853880e3 0x167a038c97b0e9a 0x7942dc85ef0486 0x18fc2b1870f0426) (w 0x114c227861d0c3e 0x22644508b7b0aea 0x1e342a28859111e 0x1f343b2897b0f5e)) (q (w 0x10ae44e8b3f0ef2 0x1d3e29c843f18d9 0x167c1ff804d0e0d 0x15ec2fe85b50b3a) (w 0x11c423b801d0ae6 0x159425484ad0ac2 0x10fc215874f070a 0x1c44498b030a72)))))))) (q (q (q (q (q (q (q (w 0x224442c888f1132 0x25ec3a68545006a 0x1f343b2899d0e6e 0x228c44e8b3f0ef2) (w 0x1b0438a4071913e 0x1a5c06c80708e9f 0x147a038cb53112e 0x9ec62c40d986f6)) (q (w 0x15f40fc85628d2f 0x20ec09881908ecf 0x1f0e30682d48f63 0x2fc23e3c0ff0325) (w 0x82a500c4a9070a 0x317c4ca4b1d8052 0xe9444d8b290972 0x2dee1a883e096a7))) (q (q (w 0x2b625f8c01b072d 0x2e2431f4ad9881a 0x313e03584389713 0x10e262cc2e305a5) (w 0x317e36a8a2b07e6 0x17f24afc3e512bd 0x116c2c389e3081e 0x2a2e22d8a8a98e3)) (q (w 0xe0c22f85911365 0x31d622f8adc98e7 0xe0a5b4c37916d1 0x31de2e48b3b14d6) (w 0x18124b1c9630ead 0x26bc21d4c79844a 0xb5a4d7c3a513c6 0x46444582ed1712)))) (q (q (q (w 0x2ca4073895b1076 0xdfc2634119874a 0x3fc4ad4b8986f2 0x31f61e484c698f7) (w 0x165e570840f0b2d 0x10fc2f687530a7d 0x31442b8857318de 0x15dc5664753874a)) (q (w 0x27a43bc8a410b3e 0x22642a28b3f0cce 0x22842db8035111e 0x2fc451d49e9913e) (w 0x2b363e689f9095a 0x4fc2d080470321 0x2bc45664bf1845e 0x114c3888a0d0e0a))) (q (q (w 0x3142566c5050a02 0x15cc4d94af18b0e 0x10e41c283e30ac2 0x10cc2754c7f8876) (w 0x10fc4b84c81896e 0x2e4c4d94c838c72 0x2c6450f843f00d6 0x266c6174a1f894a)) (q (w 0x14fc1d38757087a 0x31041f7843f182e 0x2254284881b09e6 0x224444b807109f2) (w 0x1d4c44e4b93806a 0x227c2a389e90b6e 0x140401a88911726 0x1c427c88950a0a))))) (q (q (q (q (w 0x1d4e45288a1112e 0x1b545c9c3a90879 0x33c0ac8a471456 0x31242778bad0a92) (w 0x305e620899307de 0x223425481611729 0x45f88705072e 0x14fc2298acd141a)) (q (w 0x13cc42c888f1132 0x13e444a85050a02 0x16dc01a889700e2 0x1cdc349897b0e9a) (w 0x27a459f8779133a 0x1d4c4498c17113e 0x13cc01a88911142 0x13e444a85050a02))) (q (q (w 0x225c03885091036 0x1cc44cf4001914a 0x14fc3ab874d1336 0x13cc620843f112e) (w 0x58601a889100e2 0x116c22f8bc10705 0x2254279889b1882 0x224444b807109f2)) (q (w 0x186c6414397806a 0x15c42b988a318de 0x267e1d28c5115e2 0x13b41f1847d18e5) (w 0x1ac0c8813109de 0xee45654acd98fe 0x228c30d863917de 0x1d9429f843f159a)))) (q (q (q (w 0x1d343d786930f36 0x25ec4ce8b3f0f9a 0x226c4cf889d0a8a 0x1404279888f1132) (w 0x1c427c88950a0a 0x224c44f88a5112e 0x315a4cfc0351122 0x3c43fe8bcf0986)) (q (w 0x161c2b48385143e 0x12942a381831136 0x18e41dc8c0e943f 0x1d343d7853f1597) (w 0x288c61284ec959b 0x15a450083a908de 0x13b2500c6390ae6 0x64451581310902))) (q (q (w 0x162403580290706 0x226c2b4843b0ae2 0x28ac2378c3e972b 0x2e541c283a90952) (w 0x10fc4bf83f107c6 0x28043db89c30a7e 0x2254284881b09e6 0x1ac401a889109f2)) (q (w 0x186c56687c90e62 0x140428285e30aba 0x2264447889700e2 0x22542798a1f1146) (w 0x224444b807109f2 0xe5c2a3899f006a 0x28323dbc001114a 0x1142b0867d0772)))))) (q (q (q (q (q (w 0x2e640c880fd094e 0x2fc23784ed0262 0x167432486130c22 0x10fc4bf83cd0b46) (w 0x1de43cd87650a7e 0x1f343a686930e6e 0x15144bd899d167e 0x223c44c87b7113a)) (q (w 0x141428084f310b2 0x225c03884f9112a 0x267c44f80351122 0x445283970a8e) (w 0x25ec3a68aaa8003 0x8bc2d143979142 0x23422f8a18894f 0x1d4c23e84830706))) (q (q (w 0x13bc1f184ed1136 0x206c000883b02a2 0xd444884f30a12 0x1c445284f9112a) (w 0x2e2c2554649912e 0x1f7c39b8089038e 0xd44488397133a 0x18521cbc89502a2)) (q (w 0x186c56687c917ea 0x22642ae8b431146 0xe5c2f18547111e 0x13b423786491126) (w 0x13cc0a884ef07de 0x20ec01a8891112a 0x1414284881b0002 0x229403884f90a02)))) (q (q (q (w 0x1e6c60a4397912e 0x227c2a28b3f0ef2 0x206c0a884ef07de 0x13e444a84f30a12) (w 0xd4448889700e2 0x19241cb889c8c93 0x645280011076 0x2ca41cbc493090d)) (q (w 0x10ec02b8a2b004e 0x121a3a9c3a513c6 0x133a3dbcb530972 0x291c0bf817d0252) (w 0x1b5402783c516ea 0x22541f9843d18a6 0x2232027c753074a 0x169408c8661168a))) (q (q (w 0x26542cc8493093a 0x266c279889b078a 0x1d444b287570dd6 0x1ff41d2843d1146) (w 0x226c21e83e512da 0x266c3db87530233 0x225403883a50eae 0xd44488001112e)) (q (w 0x291c2438b568253 0x28ac09486d50862 0x266c3db8753009e 0x13cc27d881b0eae) (w 0x444b889500e2 0x25aa027c0351122 0x45c4b68b290926 0x10f41f283f31456))))) (q (q (q (q (w 0x1edc027883b011a 0x22441d2889b0ea6 0x13e3ab899b006a 0x4a64d189751789) (w 0xf2462885a517bd 0x44c59484930706 0x30343fe81291076 0x10ec1f2896d00d6)) (q (w 0x13cc44b889b13c6 0x22441d2800100e2 0x285c04b4487806a 0x3034237899508ba) (w 0xe9444d8b530972 0x4661d281188f6f 0x4646008a4718cd 0x2c24387b7078a))) (q (q (w 0x266c3e4804f000e 0x13cc44d87570e9a 0xd4448889300e2 0x13e44b8001112a) (w 0x25b43fe86b90251 0x2241f2806b1076 0x10fc3ef89e30876 0x226c027853f1556)) (q (w 0x224444983a51142 0x13e44b8895006a 0x278c4d7840f0cbd 0x1d344f5853f087e) (w 0x15c42b4897b0446 0x13ec40d804f0a8e 0x13cc0008897112a 0xd444883a500e2)))) (q (q (q (w 0x87c2b7404f9126 0x197c4f5858b0bfe 0x31408844878b92 0xa41bf817f0416) (w 0x10ec4d787530822 0x15a42b8822313c6 0x198a088c3a50a8e 0x116c2fa8383093a)) (q (w 0x302c11189eb0222 0x151c2b8856915e2 0x13cc44d804f090e 0x225427d881b0002) (w 0x22441d2889700e2 0x2ca2027c893006a 0x462088c0cf018e 0x102c1fd8c0d090e))) (q (q (w 0x266c629843d00b6 0x1d4c21f853f0eae 0xe9402781310222 0x206c00084f31136) (w 0x225c038889509f6 0x13e01a88911126 0x46662f86d5149d 0x2dd406b81cb02f5)) (q (w 0x20ec09481910ffa 0x2dba094c06b0112 0x228c2ba863f12da 0xf941cd83830972) (w 0x46409484390876 0x206c00084f31136 0xd4448807109f6 0x267434987af113a))))))) (q (q (q (q (w 0x2aac3ef853f087e 0x225c450897b0e9a 0x158c0108560890f 0x134c2ce8bf30bca) (w 0x191c2a2842b0562 0x1de44ce8741113a 0x1f343b28b3f0f36 0x2284229870f0f52)) (q (w 0x13dc27a888f1132 0x228a215c071112e 0xc5c25c860f0746 0xe6c02284e10706) (w 0x10ec34483cd07ca 0x256c03580170872 0x4c4446883b0322 0x121c0588153029a))) (q (q (w 0x1c44215889f0232 0x2aac21f84530fbe 0x1a4c3a086ef0a7e 0x25ec4ce8b3f0e9a) (w 0x223c44c889b1142 0x13d427b800110b2 0x225c03884fb1036 0x46601a88911126)) (q (w 0x16ac2d683f30475 0xe8e2e48b3917ce 0x1e2423c80210d11 0x128c11785630ac2) (w 0x92444685730b8e 0x16742d18be70bfa 0x10d44d883cd0baa 0x13dc3238859111e)))) (q (q (q (w 0x227c2a285e3112a 0x12cc0a680d287e7 0x11fc06e8295012e 0x10e462986170016) (w 0xf3426b84d30132 0x1c942ce838308b2 0x17f436085b50baa 0xe9c2b085730772)) (q (w 0x10fc1f983850736 0x1de43cd87650a7e 0x1f343a686930e82 0x15144bd899d167e) (w 0x4642f183a3113e 0x226c027889d0a92 0x13d427b888f1132 0x225427d881b1126))) (w 0x22440388001112e 0x4f806a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1135002772199686176),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(26,95666102321231),(39,8043564112847580086304),(56,95666102321244),(70,113810124980367),(72,16645005492),(90,8892393620597372199057),(108,995415378108162204),(136,1040449725315375251),(148,214033720205642825572868783767063787407954119060316192),(176,71032472359960459013185568),(196,41377110001486974984899440450235490336),(233,80273610948643),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,14905419600110310195234),(243,95117554827398),(250,194620672491619),(254,1324087979945549830),(255,1324114368224616454),(258,1044962122311065775),(261,819750800968704134),(262,1035927981128999046),(266,1139539913509396685),(280,1751932143837470730),(281,1342130966025822218),(285,837765199746654346),(286,1053944579064430763),(287,1053944578930204810),(321,277328793864097631546246447120),(331,16616688732438838669006218255830958086),(334,2028448957264014187371642338213922),(338,11289668611578937106450),(339,102266796671155),(340,100067639189650),(344,112443752373287389384835154),(345,990912328638914717),(349,126034796609696959604080660),(365,833261599850815622),(366,7626782768499973240515387032862841),(367,8117553796213345214663),(398,76473229078274415552708782),(439,1139547609687875765),(443,503638508511075218679651506835639709007938),(455,114852675792889122701271132),(458,12027664488512367419398),(459,14631461010),(460,1630361895557636173),(464,1044962121573015718),(465,5132046387855538933572723572187227),(471,72846267160992591470190726),(481,109412682498185),(491,3579091739246120534045),(494,12175256455500821782538),(495,12175328513094859710474),(496,95668115611681),(508,70730278001254219290099916),(527,247605539200120032794440384522),(573,12470404365078758055954),(595,13355924648406880313355),(602,7933050325029493072014),(639,1135026963334561885),(672,299615645461932318729089318929),(675,1917155),(676,1884387),(677,136355079839911),(685,8080457604843490779166),(699,111225898279994892151955529),(700,1062978720112394410),(705,13282160193960348811304),(706,13282196226605859799080),(714,1080992019110232232),(715,5111781311226121239412233716981960),(716,74962256293719262832951494),(728,1062978719843696715),(735,20771479616325677961960456857401491490),(736,127008761258150),(737,13429734148749316948012),(738,13429788191944845393964),(739,13429788193594314162220),(750,1080994218401956012),(751,576524530555273298),(752,1135039063399170220),(787,13724936103172250435636),(791,138555110105268),(792,136355885252788),(793,138554908508340),(804,6420183080368809500766),(806,127008761233513),(819,28455207006),(830,14351864145614343323654),(831,8486466158039661658246),(832,14499438098204019736582),(833,14647012050793696149510),(834,14315123789751604543522),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,229255959691314),(839,3449143),(840,3023169),(841,3514655),(842,3547451),(843,15089945614031377539106),(847,3481873),(848,3186967),(850,3514649),(853,3318043),(854,3514653),(855,3547421),(856,3383583),(859,136351656443961),(861,14499591230488700059682),(862,14647165183078376472610),(863,14794739135668052885538),(864,14499591248083033849922),(865,28992077918),(866,10603978839),(867,3186983),(870,3186987),(873,3350827),(874,932340790176391311),(875,3186995),(878,3350835),(879,3187043),(880,4722875442960160907296),(882,86745150360733360006496288),(885,3547447),(886,1445688469694636058),(887,3416379),(889,963853888912826423),(891,711649014735487006),(897,3547457),(898,3187015),(899,2028448957264014187361744988487686),(900,3219787),(901,14647165200672710262850),(902,3252579),(903,14942313105852063088706),(904,15052993570294320398402),(905,3252597),(907,108207753249116707321823302),(908,3187019),(909,3285329),(912,3481935),(913,3514703),(916,3285353),(917,3187027),(920,3383639),(921,12655042948649678766112),(923,3514711),(925,3416411),(926,542282724644578735373324918817),(927,264948790558054204299589312554),(928,3514715),(930,2515266406971510306941989988876316),(933,1035908187906162790),(935,12064621030353373036610),(938,1080944184179867760),(940,702641815480746012),(941,1116972981198831736),(944,3383655),(946,3449191),(947,13208413748962376736809),(952,1053922586415644778),(955,4612231016111888195658),(956,3416427),(958,10589007612394208886816),(965,14362468447),(967,86441664338047417159204889),(968,309521583996834513707028054072),(969,792358097817877920942007975968),(970,1441220604195176496),(971,2810167),(972,1026941125591122074),(973,3416435),(974,4280131072690821414986),(978,10551929453568162258970),(982,4722803375466290036753),(984,86444616281037596499640334),(985,1589841045327085672),(986,1040449725315760270),(989,68725987041312),(990,576508585757302815),(992,25569525854),(993,11437508292489815449622),(995,86441664482175249685929998),(996,3383667),(997,4722929496601989464156),(998,28186771550),(999,1292566082363998234),(1000,23019389022),(1001,11806492700365767835677),(1006,1085489020191482032),(1021,684627416971264024),(1032,136349642858551),(1036,20106703344301110340738612848971055138),(1052,576512433376919584),(1069,132506990739537),(1071,819735405792378934),(1073,837749804301860922),(1075,927821796849270862),(1077,963869287847886934),(1079,707150362641645626),(1081,711649014735487071),(1082,125903880405126),(1084,4722875449007474868272),(1086,100616991678497),(1088,69521315265630145689002184),(1090,1950089428668399638),(1092,1135006073687965820),(1135,14362984543),(1177,117660227199034),(1188,12322934001327489499206),(1189,196819561537603),(1190,196819561537571),(1191,125358554357963),(1192,113813011112078),(1193,2629919),(1194,11843233051280771596310),(1195,1117019159009239136),(1196,576512433376854048),(1197,10551947470165694996502),(1198,708176663915671796788658708502),(1199,1058459725644046478),(1200,932357836364963985),(1201,1589841040964452384),(1202,3449209),(1203,3088705),(1204,837722313356206107),(1206,125358755643545),(1207,111225898279994892219064399),(1208,13909421545661928177696),(1209,193520556703775),(1210,10551974489564368805902),(1211,8486484160886587252763),(1212,2892063),(1213,27717009502),(1214,3088695),(1216,576527280542302264),(1217,4722803383716721328160),(1218,576514084926259232),(1219,4464634545523806453830),(1220,3383611),(1221,8855148803293056737310),(1222,3481959),(1223,1914086473058533414),(1224,4722911482203815600222),(1225,1058466873409683663),(1226,1026937277166174350),(1227,24764219486),(1228,1026937277300465809),(1229,3547423),(1230,28723642462),(1232,1080949679992578107),(1233,86441664500191847218667534),(1234,10551974509357457203214),(1235,14631026783),(1236,9663946783),(1237,15200662105624205197344),(1238,1396182408629731366),(1239,70730683825120790760251596),(1240,8634058125577939419334),(1241,9298244509318241714380),(1242,2629947),(1243,37782510797050629058805791),(1244,1139543212648366288),(1245,125358487249099),(1246,1139543212648317130),(1247,2596457946921811380661609713369117),(1248,963850593868234838),(1249,3514721),(1250,2892097),(1251,10604257310),(1252,10201604120),(1253,10470039580),(1254,130306826453197),(1255,119861130018911),(1256,995415924709228640),(1257,2842939),(1258,2580767),(1259,12483305530),(1260,16912490592),(1261,14630789210),(1262,1134987379708313724),(1263,80273610948704),(1264,139104060407869),(1265,1040449725382910154),(1266,1139531116141191322),(1267,38689205319400782708473888),(1268,326709955692433855182302099745399401775180),(1269,1139514621251879069),(1270,117661569892447),(1271,3383607),(1272,544999330613231648),(1273,2629943),(1274,1544767111539646486),(1275,16980418780),(1276,3449175),(1277,2810143),(1278,28412966809682179250143254),(1279,2547999),(1281,1117010367546572857),(1282,1139536064883155144),(1283,1396148323769171990),(1284,2892119),(1285,3416445),(1286,14315123807345938333762),(1287,16980418748),(1288,18136064257745605194104854),(1289,14056995498251470372896),(1290,1414163272303042586),(1292,968388282987126926),(1293,16644964481),(1294,2031745),(1296,9335151511563212128460),(1297,990912328639307915),(1298,1035947767908458579),(1299,138548934582331),(1300,563001633689305117),(1301,95667310641286),(1302,14362591327),(1303,126454441230431),(1304,1053929181136314398),(1305,128649773473888),(1306,1053929181136314463),(1307,15369224287),(1308,132505111175335),(1309,4722789838828884639758),(1310,16711983288),(1311,16174882992),(1312,3481969),(1313,1139539913106604205),(1314,1135039063399211180),(1315,131955691233424),(1316,1040445877024571527),(1317,3449203),(1318,1053962173599539338),(1320,136351858475181),(1321,14020102025499160313916),(1322,833263249520951440),(1323,3039601),(1324,1139547610493149365),(1325,3039543),(1326,968387732895285383),(1327,1855553423341846584),(1328,95667176087585),(1329,113812742193233),(1330,1135037413930401964),(1331,1445688469694595098),(1332,28714165183879958476595226),(1333,16980476117),(1334,2028404384168011861222355525255174),(1335,1693423836756353080),(1336,1135043456143368222),(1337,4280086008654115258390),(1338,132506990542897),(1339,98966516703378),(1340,92368641532038),(1341,1117021357562339383),(1342,8080390061846948790368),(1343,38690090808139122565496854),(1344,1630361895893024810),(1345,1396148323836420118),(1346,100067236061241),(1347,113261912252470),(1348,136353267253343),(1349,1085492868750647503),(1350,1414162722278686746),(1351,129207784136843),(1352,1058466322848465038),(1353,8892393606303452627088),(1354,129207784038539),(1355,13872496541113814605880),(1356,1139543212648317098),(1357,13825720415),(1358,129206240657503),(1359,916185046192899940987576344674),(1360,1139544862318485724),(1361,86871619919896),(1362,100066162106422),(1363,1666385743700254775),(1364,9335079442422691348680),(1365,12987016787982039646225),(1366,1445686270402904086),(1367,38687840089188797795008534),(1368,12507342870528068485154),(1369,11678236767),(1370,139102986403957),(1371,990912328639144083),(1372,128653464518751),(1373,3481963),(1374,139104060407989),(1375,1950091627960090666),(1376,1085497268072218825),(1377,1630433364417462346),(1378,936862535503929483),(1379,132506722107441),(1380,1139545411738575036),(1381,511805949951482805687534735418539180130370),(1382,37635094573679397771181485928570039609376673120288),(1383,1058466323049865370),(1384,114852675792884724251983932),(1385,111225898334040836727767088),(1386,114363102093451),(1387,118211594215559),(1388,125359158288584),(1389,15302631633),(1390,968388282987135177),(1391,120410617782426),(1392,74962293209726508034818248),(1393,134705476894920),(1394,968389382498336903),(1395,8412701701392362438810),(1396,125358554316999),(1397,120960977641674),(1398,100067236315193),(1399,1121523315976511686),(1401,262466865186225991416331452422),(1402,7637843847213575487627),(1403,1058466322915647686),(1404,118211594494102),(1405,1121523315976626377),(1406,10551929440923711389721),(1407,309513421755047010233657466894),(1408,576529479901102136),(1409,576514084926357536),(1410,4722789871818260496410),(1411,38689574254288856049926223),(1412,563003285842837578),(1413,1139544860908822701),(1414,8634067138824709456076),(1415,232749654376493142173167042574),(1416,1441220603993653277),(1417,916185040805901156987932467227),(1418,13356005721448725102666),(1419,1121528813870252208),(1420,38689205287875585987837974),(1421,132505111232617),(1422,819750800968704143),(1423,856686849419560108616812060701),(1424,2596388618048186500197491214073878),(1425,123617277192007761833295906),(1426,86441664356061815668711446),(1427,564565645462391544464620978314),(1428,1040449725517127830),(1429,16617114724944771795730637837180223498),(1430,1026942225304133832),(1431,1139540462862180509),(1432,1139539913509298381),(1433,1292563883072307222),(1434,232750561107773859290604060694),(1435,106390194929471083222999072),(1436,76473228844061388218015835),(1437,139104396075209),(1438,4722789854223926706202),(1439,27918336094),(1440,4722929486155688968221),(1443,123616539322239865447612450),(1444,15200693646216236204092),(1445,4722789853673566847002),(1446,316950432568012046781804445725),(1447,4722789852024635015190),(1448,38690090763120168722120729),(1450,114363102478471),(1451,968389382498762887),(1452,932340789974671393),(1453,8486466158589753508040),(1454,576512433108418592),(1455,13208413754460270772294),(1456,1067455377946534026),(1457,1044962122311319758),(1458,98967724851368),(1459,1040455772629418119),(1460,8671005660219488985293),(1461,129758144544970),(1462,104575551798932479471476767),(1464,1855553418979311648),(1465,7302553858654636807934968194465862),(1467,986403780672577675),(1468,11437373169657520209951),(1469,102816014934049),(1470,8707921672962785788108),(1471,1062970470016426101),(1472,9003074053146342563931),(1473,100949475365906288218857546),(1474,1121528814205984976),(1475,86441664446133808216096785),(1476,16644751565),(1478,145657470096019569166547312004427082432546),(1479,38690238422652149052342320),(1480,12175256455500821782571),(1481,1040445326933213319),(1482,1753355257463560561392051556183751860284830876291456827423),(1483,19084657603967005449409958289702472807698640642206005035540510),(1484,4722789838828884672534),(1485,247615513981987629636415406086),(1486,132506721845329),(1487,4722929496601049923644),(1488,1950129011422593056),(1489,69521130771167260804972683),(1490,4746653365566915466453483746058440),(1491,579425459663930110651060027592),(1492,114852675792873177769017395),(1493,41210936219634482761757641089460396114),(1494,990912328907784394),(1495,708166688986333843892734263322),(1496,9298240006267967611082),(1497,76171182131347190535807180),(1498,12617996332616565317657),(1499,203424885801010),(1500,96720817861198019605954589),(1501,76473450479738995181469900),(1502,2271889873848535090615370251567138),(1503,32644945196749206334398543),(1504,129207314849999),(1505,8080624278169261031579),(1507,986383986577334406),(1508,626472924366164552817562976456),(1509,120960977616923),(1510,76473745632148873740386504),(1511,136904500150425),(1512,1062978720112550093),(1513,1139545411738632373),(1514,136355885252797),(1515,3039579),(1516,544757697290793403921059741836),(1517,8043748806618770489490),(1518,9298244509316631068873),(1519,1139547061006074068),(1520,1062978719844114637),(1521,7383693401798483610300883088785451),(1522,11806492721256757395481),(1523,76473265796096880548749403),(1524,132506990485703),(1525,53199119357155448965939336),(1526,931039717589282765553613455432),(1527,111838108835818465202454612),(1529,276899940508884174517031575104895641277952276566704134),(1531,1630362445917511754),(1532,128658431598790),(1533,1139536064882999453),(1534,4722929484504072847392),(1535,139104865845468),(1537,1085496717980950733),(1538,12618036868862106591311),(1539,132506990485680),(1540,14610325769466728251436),(1541,1085494518957662409),(1542,136904500240588),(1544,76473450488742895968469198),(1545,12322848430735546228806),(1548,9335169526511544533204),(1549,9298244509318174605513),(1550,13651581526869948661810),(1551,9335169526510537834701),(1552,1139544862318100653),(1553,1026942225773822109),(1555,1085496717980852429),(1556,262473513392650549699564290058),(1557,8560329705972183711912),(1558,8117553798961654456474),(1559,47524667760327414506084244397086195744),(1560,1414225951176499226),(1561,1139544862318362829),(1562,136905574121529),(1563,9187564044325960188108),(1564,1035945575999725770),(1565,837765199746654351),(1566,11806492736649853075488),(1567,990912328638898323),(1568,8670960626971994349742),(1569,11806492736649853009952),(1570,76473560885451966210875483),(1571,76473561164703735578165405),(1572,76171182131347190535864527),(1573,990912328907776202),(1574,8892398125847609508040),(1575,114363102478351),(1576,1044962122311327951),(1577,708164270802527116120000036890),(1578,1103511116020621519),(1580,1396217593001820198),(1581,544759813870334547986121867409),(1582,990912328907743437),(1584,708164270802567650169202655264),(1585,8412701696994047139994),(1586,846849518089057877544720253000),(1587,76473708734157126761087176),(1588,1058470171206344843),(1589,1139547061341741270),(1590,7674777888649368051745),(1591,576949881853712245505601683623),(1592,9187564043225576104141),(1593,623997044324487280414646984908),(1594,1085485721589465289),(1595,1139543212648333516),(1596,1085495067505270953),(1597,86441553801713007995387935),(1598,136355079962836),(1599,59488064575352934710003715779228131426),(1600,544759813907237043329574289551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3762c786411889 0x18445768ba10f41 0xc844f586190406 0x150c2d2865f1702) (w 0x2f3c06e85690ade 0x13ec40d84f31136 0x15a41e4859881bb 0x18643d786388233)) (q (w 0x88c6328c450e62 0x15c42b487050ae6 0x2f7c1d985a5141a 0x223c44c889b18ce) (w 0x11d427a84f709e6 0x2eaa1f9c8a30aba 0xdec2cc85a516fe 0x1c4279889b07e6))) (q (q (w 0x22540278475112e 0xfce4518001006a 0x224421a83e501ba 0x22540278475006a) (w 0x10ae44b80710002 0x16ba23fc7b30a7d 0x121e59c8be71876 0x22424f87b102f1)) (q (w 0x11b41c1809f013a 0x10f403584870b9e 0x13ec40d84f31136 0x102c06e409f912e) (w 0x18d41bb83b3013e 0x4323888f1132 0x225c03884f509ee 0x157401a88910b36)))) (q (q (q (w 0x2243d88128813f 0x319206ec06b0daa 0x10f2094ca0d0e0a 0x319c52380dd07e6) (w 0x13ec40d84f31136 0x4a41d980011122 0x13dc27a855d0e62 0x2264447803500e2)) (q (w 0x266c3a687c9013e 0x225402784750eae 0x225c215843f0a7e 0xdde1908368813f) (w 0xfce1c287d10951 0x22540278475013e 0x1c0c13b8376813f 0x18442c587a10bfe))) (q (q (w 0x150c32f861913d6 0x27c1d185c91542 0x1c427d881b09e6 0x22540278475112e) (w 0x27e00080351122 0x1f7c1c280dd0875 0x14fc55584a9087e 0x26743a686930e6e)) (q (w 0x15241d188a112f6 0x13cc01a8891013e 0x1c427d881b0002 0x22540278475112e) (w 0x14fc2298128813f 0x25ec4ce874d0e6e 0xd444788991142 0x2d9452c820a81bb))))) (q (q (q (q (w 0x18142fe821f04ba 0x27e43a8853f087e 0x15ac1c283a90952 0x307a1d1c5870ad2) (w 0x162c563442b86fe 0x186432e8c4506ee 0x1ce43988703159a 0x10ac4d883850952)) (q (w 0x178c279888f1132 0x157406e83a31146 0x151c03884f709ea 0x13c44a8475013e) (w 0xd444888970002 0x80c2fa8c4686ef 0x186454285710ad2 0xe141db863f0c72))) (q (q (w 0x1cc44b284a90252 0x10fc29f874d0ea2 0x228c2ae888f1132 0x3741bb88910746) (w 0x427980350aba 0x13ec40d84f509ee 0x13c23a889700e2 0x37604f8547112a)) (q (w 0x1c445f983db0d11 0x185c00f838b016e 0x1de43cd84ab0952 0x267459f87370e82) (w 0x227c06e889d0a8a 0x21644478899013e 0x1c427a84f70002 0x22540278475112e)))) (q (q (q (w 0x10f43be8c2e809f 0x225c62083ef087e 0x22441d2807109e6 0x2ebc105409f806a) (w 0x13b45948ad70262 0x2794630843c81bb 0x11f4241838307c6 0x1df41d2889b01ba)) (q (w 0x31bc111843f078e 0x27c2a38c510ae2 0x1c42798897074a 0xd44488001009e) (w 0x224c0b0804e813f 0xe7457740dd813e 0x10bc51c82da82c3 0x15a42b586450752))) (q (q (w 0x2f241c185870c52 0xc9c18a420382c2 0xd34344888d045e 0x1e940c7888b01fa) (w 0x1c443a28c311076 0x1bbc29f840508a6 0x267459f874d0d26 0x223c44c88a112f6)) (q (w 0x1344323889710b2 0x11dc23880dd113e 0x13b4098809f1126 0x13c03884f308de) (w 0x183418942db8002 0xc9c28386ef159a 0x223440d86b30d62 0x20ec1a681550322)))))) (q (q (q (q (q (w 0xa40cd820b1456 0x225c447889900d6 0x27c44984710aba 0x228c27681311446) (w 0x11bc27483e30406 0x178c44d807109e6 0x88c027800105b6 0xd444885690ae2)) (q (w 0xb721bbc0dd0a8e 0xddc21d843f12e2 0x228c44b85690b12 0x11bc27483e30406) (w 0x1c427980dd0a8e 0x13c00082db1136 0x29b216ec0351122 0x85c1568243045e))) (q (q (w 0xda41b38313062a 0x1a540c780fd064e 0x22643ab87031336 0x27c21bbc859111e) (w 0xb8418982e30c1a 0x22344c48359064e 0xb8c17083588747 0x152c1d187af0c7e)) (q (w 0x80c45181310ae6 0x226c06e854707c6 0x31c0b18bc709d2 0x28ac0aa881b019a) (w 0x13b451182dd0752 0xd444884f308de 0x336038804f0002 0x2594189860d1595)))) (q (q (q (w 0x2ee437c86fd1312 0x18146158277064e 0x15744478899019a 0xf8c10188a308e2) (w 0xb6c2f1889b0a8e 0x22341bb853f0a0e 0x28ac0aa881b02c6 0xea45e3883b1446)) (q (w 0x4c427482dd085e 0x1c4279846f09da 0x37444f84770002 0x2244027809f1126) (w 0x15aa066c897006a 0x10bc066858b1472 0x3742a382db05ba 0xd4448846f09d2))) (q (q (w 0x33603884f3009e 0x314c0c8815d1075 0x2ad216dc06b0262 0x2f7c31c85dd04c2) (w 0x16644bd837b0f5e 0x4a216ec5690ae6 0x12a429f83b5080a 0xe0c4fc874d0912)) (q (w 0x2e542c486b50d62 0x82c1aa883b05ba 0x80c11180291146 0x226444d85710ad2) (w 0x1c42798897111e 0x27c449855d0002 0x10ec06680dd0a8e 0x224421a83e307e2))))) (q (q (q (q (w 0x82a06ec04f006a 0xfcc06e4129843e 0x27e066809f1126 0x225c04f843f1309) (w 0x17942fe88a0813f 0x16d41c285610ae6 0xb6c2ce843f0876 0x1a4c3bc87650a7e)) (q (w 0x267459f87cd0e9a 0xf3444f854512f6 0x225c27484ed1326 0xd4448807109e6) (w 0x33604f889d009e 0x2f0a06ec3ef0639 0x1e6c29f8a9f087e 0x25ec59f874d0ef2))) (q (q (w 0x225c06e889f0a8a 0x13c000807109e6 0x22742a480351122 0xe0a000c0cd013e) (w 0x17ac1b5404f882a 0x259437c853f0c7e 0x26743e6897b1386 0x3361cf843a813f)) (q (w 0x222a06ec3a50e79 0x2e5c44983850f7a 0x15cc06e856910fa 0x1efc37785f10bda) (w 0x2cfc3478a4b0f1a 0x22842db87cd12f6 0x13cc620889f0a6e 0x403884f9112a)))) (q (q (q (w 0x80e01a8891112e 0x28ac1c18481187d 0x1f7c62d83f107c6 0x37463681c30752) (w 0x151c1018c1b1136 0x142440d84f31882 0x229427c88950002 0xd4448889700e2)) (q (w 0xe143de889281bb 0x15cc2b48b9718a2 0x1efc37785ed0be2 0x2cfc3478a4b0f1a) (w 0x151c2db87cd12f6 0x11841c18bc1113e 0x21f43ef888b08ba 0x14dc279889b0386))) (q (q (w 0x1c427c88950002 0x229401a8891112e 0xf82101c8a101ba 0x229406e889d0c92) (w 0x27a206ec8970002 0x80c1c1889d1782 0x374231845d08c2 0x224444d81c30fbe)) (q (w 0x14142808001006a 0x1c445284f9112a 0x11d425540dd912e 0x7dc3758c588407) (w 0xcc0188743025e 0xf340988a2b09c2 0x39c21e819f15ea 0xc625484ab070a))))))) (q (q (q (q (q (q (w 0x39c1ac814d033d 0x29c11389ea85b7 0x11d425442dd8156 0x104416e865e85c3) (w 0xe6c25d8383081e 0x10ec1c282e11126 0x1ff45ac889b0872 0x206c0d084f30382)) (q (w 0x406e807109f6 0x1cdc01a8891112e 0x226c4b640dd933a 0xd6216ec1c10ffa) (w 0x11d425582db0062 0xa7c07082dd1126 0x2dec44587fd111a 0x40d0887d0382))) (q (q (w 0x11841c1899d0e6e 0x13ec40d80dd08ba 0x224444a8071112e 0x45ac889b006a) (w 0x298401a8891112e 0x28aa018c8970002 0x13bc08280dd87e2 0x6c40a8819f0ab6)) (q (w 0x2dec43e81a106b2 0xd444881c10ffa 0x403884f30062 0x225c0008b59112e) (w 0x6ec40d80351122 0x27c2000c8970002 0x274c18a40318c36 0xefc59d89b0806b)))) (q (q (q (w 0x18ac32e407186f2 0xb7624e864485b7 0x196218ecadb0cb1 0x1a5418a43778c82) (w 0xf8637582d68747 0xfce1c184190bf9 0x17f2000c67b0001 0x225a1bbc5d506ee)) (q (w 0x124c58640018002 0x1a1c3d444878706 0x12ce24e86328947 0x2072269c6b70c75) (w 0x13e427d88bf0686 0x5360a6885e89af 0x13c22a5c5091699 0x10ce24184b70866))) (q (q (w 0x10f22adc2f71179 0x166657283a709ce 0x2b941d384931329 0x5360a7814c8bcb) (w 0x22f2324c69115a5 0x4fc34446918c36 0xcc41b346b58276 0x50434346b985e2)) (q (w 0x13ec1eb46d5827a 0x1c961f2896087af 0x22d4007800d10bd 0xa413581288e63) (w 0x1cc600487308253 0x2fe239ec3571079 0x23c21e47438b0e 0x1d4e0238af28ea3))))) (q (q (q (q (w 0x33e27780cf09d1 0x15aa3bec3450cb9 0xca401847b18402 0x132c1bd84cc8f67) (w 0x133645a87308997 0xd0c398c15302f5 0x1f4633d899c8f6f 0x29c05582270785)) (q (w 0x36e06d87308157 0x3060be80c10301 0x217a113c2230419 0x180a1e1c08500fe) (w 0xe741c1473184b2 0x6940988a688fbf 0x23240aa88271092 0x202240dc9a702c6))) (q (q (w 0x216617486b70982 0x206e5528a2d1036 0x6d609881b514d1 0x265443ec5b514d5) (w 0x1b9c5388abb0b3a 0x39c01382d514e6 0x55443983a715ca 0xf3414f81b5102a)) (q (w 0x215417684e707e2 0xf8c4b68aa3181a 0x28dc51689a71536 0x2a7455c85450a4e) (w 0x20fc1a78ab2804f 0x15c2013c527004e 0xe944398ad70a8e 0x139c013884f0222)))) (q (q (q (w 0x2a6c5168a9d07e2 0x2aca013c527134e 0x14c43981b58126 0x28b408883a5087a) (w 0x6d421e41119536 0x6d654d8a2d074e 0xb7e25b8adb05bd 0x11f4273c49b09d1)) (q (w 0x28dc51689a70706 0x21cc08d8aa4911b 0x2b6c27680c7004e 0x2a6c16f888d07e2) (w 0x28dc1c1847d1092 0x117423089a7145a 0x31c43942df9536 0x29c44c340c789d6))) (q (q (w 0xe0a230c8550a8a 0x139e51b89a709ce 0x2aca446c4e9134d 0x2b7454d84e712c2) (w 0x139e16f8a9b145a 0xb7c54d807f0871 0xe9c04284369133 0x227627889a6886f)) (q (w 0x180238bc98d0e2d 0x2aca300c2770ae6 0x120c273489f8116 0x21ca273ca2d134e) (w 0x28b421b84e71132 0x10ea21bc2df1536 0x2aa273c3a7010a 0x2b841308069039a)))))) (q (q (q (q (q (w 0x303424e85970cba 0x2a741d284e502aa 0x10ec1cd83830976 0x139c4398a3707c6) (w 0x10dc1f88a2d05be 0x13b2055ca9b134e 0xf8c57341cd940a 0x120c21d839b0156)) (q (w 0xfc416f84e710e6 0x269c5168a9b086e 0x2ae54d889f146e 0x2a6c16f889f0875) (w 0x45408d887285bf 0xe6c16f44e5945a 0x2a9216fca2d1536 0x28b425b802709ca))) (q (q (w 0x139e54d89a707e2 0x2a9444cc3531565 0x281423e84ed004e 0x28b451b82df0706) (w 0x269c21b83e31092 0x303423042df9536 0xe141d28a2f08c3 0x269c1f18a2d146e)) (q (w 0x2ac42982df1536 0x227e21b8a9d1572 0x28dc606877710a9 0x269c1f183cd145a) (w 0x10dc54e8ab91536 0xb7c42b80ab10a6 0x30342a3811885bf 0x28ba3bbca2d146e)))) (q (q (q (w 0x2ac44f877705be 0x2a6c21b8a9d07c6 0x115c3c840ab934e 0x10de5ee859685bf) (w 0x10d451b8a2d181a 0x2d5c06347779536 0x31e4d38a9b145a 0x2b6c06384e709d9)) (q (w 0xbb416f88530eee 0x21244d384e5154a 0x2ae442b80ab0fb2 0x303442a84b70aba) (w 0x28dc516896d1546 0x2b6c02984ea85bf 0x139e1f88435087a 0x269c54d8a3705be))) (q (q (w 0x31e56d80c685bf 0xb7c1f1843509ce 0x2a6c5168a37096e 0x284c56842df934e) (w 0x9b4301477788ae 0x20fc197877710a6 0x2ae442b866502c6 0x20540dc8adb09e6)) (q (w 0x2a6c16f839b1846 0x212451b89a7145a 0x106427880ab0fb2 0x126c21c8383012e) (w 0x269c51b888d15b6 0xe9c439839b0156 0x25e54d8a2d05be 0x28dc44e8adb15a9))))) (q (q (q (q (w 0x25c51180971536 0x165a04bc9a71536 0x2ae42308853181a 0xf8c21783850aba) (w 0x269c04b8a370736 0x25e54d8a2d05be 0x17b20dcc29f0c25 0x29c42ba861114ae)) (q (w 0x21ca16fc66510aa 0x2aca217c08f0126 0xf9c21c8461811e 0xe6c43983af0706) (w 0x120c2ae8a37074e 0x28b44d3809708fa 0x31cc21b43af9536 0x269c51b843507c6))) (q (q (w 0x28dc1d78a8b1536 0x25c23e855d1536 0x1dda1d7ca2d134e 0x20fc40a832f0a12) (w 0x21cc0df816502b2 0x13bc26081b51546 0x199460683e30826 0x1f644248a9b146e)) (q (w 0x269c24188570156 0x10d20dfc853145a 0x30344d38a9b07c6 0x115c16f8a37037e) (w 0x16dc42480ab0fb2 0xebc4298ab910ae 0x25c2378a2d146a 0x25e51680970962)))) (q (q (q (w 0x21cc1c1841518d1 0x28b451b83a70736 0x6fe54e8a9b0b56 0x10545228c750705) (w 0x16cc12b81bf15ee 0x120c23e85490b56 0x269c54d8a2d146e 0x2b6c57b41bf953a)) (q (w 0x27345b542df9326 0xb7c1cd849b0706 0x25c54e81bf1326 0x269c54d8a2d146e) (w 0x14c3cc40978aba 0x10d421e81b510e6 0x269c2418a9b146e 0x83413a41bf945a))) (q (q (w 0xebe1a481e904b2 0x2f7c32f83530c56 0x2acc56a84150cb2 0x164029816502b2) (w 0x21cc502838309de 0x28dc0df83a70736 0x120c04b855d1536 0x6fe4d38a2d08fa)) (q (w 0x21cc04983c50875 0xe0c1cd848307e2 0x6fc1f18a3708fa 0x2acc51689a71536) (w 0x13a401384ec837f 0x28fc4294027934e 0x2154408826d0a82 0xe6c25e84bf132a)))))))) (q (q (q (q (q (q (q (w 0x70c2798a050a1e 0x2acc1a98aa5004e 0x28b451b8097037e 0x1f6442489a71536) (w 0x151c62840978156 0x2a940138a050792 0x2ca416f84e709ca 0x213c1d28849146e)) (q (w 0x269c5168a9b012e 0xe0c6058118804f 0x2a741f18547181a 0x25c42783a5146e) (w 0x269c516847d1536 0x278c08887988157 0x2a6c5168a370156 0x9c4d38097109e))) (q (q (w 0x1ee417683e0804f 0x39c2728639154a 0x2ca442a8a711546 0x7dc0558c0d12da) (w 0x151c2b485710ae6 0x213c1d28a370cca 0x2a740138a2d012e 0x2a6c4d383f107c6)) (q (w 0x21cc24184ea804f 0x269c51b802915b6 0x28b41d2843d13c6 0x213c01381111536) (w 0x120c4394029812e 0x15c42a382df036a 0x2a6c1d28a370052 0x269c0138097109e)))) (q (q (q (w 0x9c21e8461145a 0x25c4278a2d074a 0x7dc53f40279536 0x151c2b485710ae6) (w 0x12e4551891f05da 0x39c16f86650976 0xe9427384e5154a 0x28dc4d380270a4e)) (q (w 0xa654d8a2d1652 0xe0c1f180c713c5 0xa42a385690792 0xe9459482df09ce) (w 0x269c54d8a2d146e 0x12dc06384348053 0x2a6c4d38a2d09ce 0xd3c4644097946e))) (q (q (w 0x2ae16a829f1566 0x15cc31f87b90dd6 0x9c293891f0cca 0xbb407380aa818f) (w 0x13945528c0d123e 0x25b455184b709ce 0x269c54d809707c6 0x28b40138527146e)) (q (w 0x186c53589208223 0x1ebc2ce863d0b6a 0x199437389ef1576 0x2ae408880270a4e) (w 0x303448f82ed079a 0x12dc27384e5154a 0x25c1f1896d1546 0x9c29382df146a))))) (q (q (q (q (w 0x28dc5168a9b134e 0x2472088c029145e 0x167454b85b50bfa 0x1b9c4f78abb0f5e) (w 0x31c088894f0156 0x2ae40148a2f146a 0xbb41e680e705be 0x13945528c0d123e)) (q (w 0x25b455184b709ce 0x269c54d809707c6 0x9c2938a37145a 0x2ae44c881a812f) (w 0x149c4d3849b09da 0x25c1d38873004e 0x209a063ca9b145a 0x13cc2888651065e))) (q (q (w 0x13ac28888268223 0x28b20dac131026a 0x15f455841bf8972 0x15845f7822d0536) (w 0x1d843e483150626 0x1f143df832f0d2a 0x19942888111104e 0x24544d384d10d8a)) (q (w 0x1224013852710e2 0x6fc48f8a230c36 0x24845bb88c9036a 0x28d406383f11552) (w 0x28bc4d38a371572 0x25c1cd83850052 0x9c2938a2d1536 0xa654d89a71782)))) (q (q (q (w 0x104c56a80ab10e5 0xf8c27883a709d2 0x25c1cd80290706 0x2a6c0138527146e) (w 0x2652013ca2d134e 0x120c54d8a37085e 0x28b425889a708fa 0x2482013cab3004e)) (q (w 0xba45574029962a 0x2ae19380978cca 0x2cb2063c0c903c1 0x32627884ef092a) (w 0x10ea088ca4d0875 0x16f432741b59376 0x78656f8ae6837f 0xb7e14086491885))) (q (q (w 0x82a1cdc357004d 0x82e2b485710446 0xb4a1f0c39b1129 0x6dc1b443e7853e) (w 0x2164458442f864e 0xf842908896886f 0x57c53e43e18736 0x12561cd889688c3)) (q (w 0x16aa272caf903c1 0x2242273c5b316c2 0x144624a85250736 0x2a242a0c4c11005) (w 0x201408987fa8b2f 0x19961d285708c93 0x9a046c08d004d 0x13043ad419d833a)))))) (q (q (q (q (q (w 0x23604685108d8b 0x2340ae84330f15 0x674013851107c2 0xbac36287fa811b) (w 0x6ec534419d85d2 0x217c4318759033a 0x10ce5348a86833b 0x10cc17482eb0b2d)) (q (w 0x2a1c46188210376 0x1254292819d0b32 0x544098835106aa 0x2341f0819f02be) (w 0x1654322419d804e 0x22040f582c908b6 0x4bc2618bcf01ca 0x961d48025073e))) (q (q (w 0x10ec21e840b179d 0xb8c50186f3004a 0x270447c88df02a2 0x22b41f0819f02be) (w 0x9c1aa84950a46 0x24cc41181bb14d2 0x4c40a8819d115a 0x9c0cf835506a2)) (q (w 0x23424a852307c2 0x148c1cd8892804b 0xef406440e5892a 0x57c064c43d0872) (w 0x67608b8a2b07e2 0xfc40af84b509e1 0xe7c43a819c873f 0x940728891022e)))) (q (q (q (w 0x14941f0839b004e 0x240a012c08d092a 0x25c41183290a2e 0x13b40e0829f0156) (w 0x32c49988ad100a 0xd440738113020a 0x940ae8355033e 0x148c1f08027011a)) (q (w 0xe941054025892a 0x940ca8026811b 0x32e14f86148157 0x65601381970049) (w 0xe520cbca3d125d 0x11b20cec36d0e9e 0x120c06e43958826 0x179444a84e50192))) (q (q (w 0x65444b889b0a42 0x2492055c0ab0736 0x3762aa855718a2 0xe943da81b51651) (w 0x124c2588994832b 0xdcc2a68a6c836b 0x2ae05585108737 0x2aa1cfc79b0c2d)) (q (w 0x39401280270332 0x9e2c3856a804b 0x3132055c43f1635 0x151448640e5947e) (w 0xea61e083b08333 0x184a1d8c3bf0761 0x16442fe43bd8a8a 0x16b420785b28783))))) (q (q (q (q (w 0x10ce07f84aa87c3 0x234c42981351061 0x1256225842888db 0x1b0a25ac67712dd) (w 0x218a288c329157e 0x3c466800d0012 0x2400686f68b2b 0x165e426800f109a)) (q (w 0x197c32d84a10c61 0x181420a8a648b33 0x17041d646c58bfe 0x1b9e5648630875b) (w 0x1bce11a85d10b59 0x20d2317c6e70c5d 0x15aa373c4f909f6 0x13ec40f474f8a8e))) (q (q (w 0x17242ff47619192 0x1e2e1ea84268eef 0x1b9c41285091225 0x1cce39982028dcf) (w 0x4ba3c8c545116d 0x10642ee479994ee 0x13fe37384fe8bbb 0x1972373c5b710a1)) (q (w 0x165a2eec65b0bba 0x147a3dcc28b050e 0x12845fd8413140a 0x1fee0ac84ee8943) (w 0xd1c32d481b87ea 0x21ce1bf846a90b3 0x14f243ac38d16e5 0xa442cb48818896)))) (q (q (q (w 0x2f4c550488d851e 0x128432f48918b92 0x161c2ff44a18cb6 0x301c143883a912b) (w 0x19ec4c248978bae 0x6dc21f80251092 0x12841a388150fb2 0x226642685d7112e)) (q (w 0x6ec44dc4fb1605 0x15cc23f489d8cf6 0x196430c88550bfe 0x22744238bcd0a1e) (w 0x21241c181bb0cf6 0x205444c8465004a 0x225c250834704b2 0x225e2eb884d087e))) (q (q (w 0xcf6315833d0cb5 0x147a44cca4b0c2d 0x20540b584d10936 0x16445028bfb108e) (w 0xdbc20c884d0c0a 0x213456d451f867a 0x7044b1853a913b 0x2f3c17187f90cf6)) (q (w 0x18ac42680250c8a 0x17dc424889f89e6 0x106444e851f04ee 0x31e228fc36f067a) (w 0x213456d85f78b26 0x191432a85fc913b 0x164c4268adb113a 0x270c5ce853e913b))))))) (q (q (q (q (q (q (w 0x19ec0e083670e02 0xbfc11283210ff2 0x164c322865d05c6 0x101414e48a1804a) (w 0x14ec1258491056e 0xd9c1b581210a7e 0x25ec37c86a30e9a 0xecc17480f30382)) (q (w 0x2f3c1c188450ff2 0x20dc42685d5181a 0x19ec012884b1082 0x216c29f46a3907a) (w 0x216e01287011386 0x216c1b482770bfd 0xc841a188150376 0xd3433d86a30cbe))) (q (q (w 0x22843148593041e 0x147c2cb8849113a 0x1a8e2e4865a8a3f 0x8b4179838b0539) (w 0x26342cf83670ac2 0x2c0c20287790df2 0x261459f897b0cce 0x28c440a81b30cf6)) (q (w 0x122432e8321068a 0x2f3c1c188450ff2 0x19642da85d5181a 0x212c4208837109a) (w 0x212401282ab0ae6 0x190455088510b22 0xf5a179c587109e 0x20541c185d514ea)))) (q (q (q (w 0x2fec56d849b108e 0x9442482f3140a 0x21342c985910b2e 0x227a179c51f107e) (w 0x1754424860504ee 0x2b6c2fe884d15b6 0x22742cb43d7909a 0x20ea1ebc2f307ae)) (q (w 0x1ee6302851f8f72 0x21240e1867b13cd 0x21342508321004a 0x17e43ec83c5087e) (w 0x20ee3dc8277111a 0x1d5c3818c3506cd 0xc8433d81c10a7e 0x9442486290cba))) (q (q (w 0x17545e783830ff2 0x10fc426883b0bfe 0xf5c17987b9078a 0x20ee31586588f73) (w 0x18ac32e82c30c89 0xbce17983d70f72 0xe0a1ebc3d509bd 0x56c27647b988ce)) (q (w 0x216e27c88469083 0x180a446c58f0ad5 0xfbc21c4897912e 0x227e33d89d8913b) (w 0x22862a2898f0ccd 0x1b14322849d01c9 0x1b162c986c481cb 0x21e633c828110f1))))) (q (q (q (q (w 0x1c7a0d1c1a30f1d 0x70c42446d38da6 0x197a38fc9a90fb2 0x18b41c1478f8b9e) (w 0x197420a8ae28c5b 0x22961e28adb0942 0x42c082810910bd 0x4263378c42820b)) (q (w 0x2b4a085c52d16d9 0xcec06d48df8cd6 0x249622f83c081b7 0x2b42499c66914a5) (w 0x14c421949638cd6 0x80e29482028867 0x2e1a4b5c52b163d 0x14b44d145338a66))) (q (q (w 0x25c62958c0492df 0x1ae2038c3c500e1 0x14c43e346b98cd2 0x1f1e29387d08a63) (w 0x22021cdc1db0735 0x19ec5f247d18cee 0xb7e33c82de9103 0x2642362c1e90d89)) (q (w 0x19a4580497f8ce2 0x1cfe295873e930f 0x20622dfc5510b7d 0x19cc23f48198a9e) (w 0x15de33b857688ff 0xb82291c5231769 0x149424a42e18a52 0x1f4629287d0892b)))) (q (q (q (w 0x2c1a1c7c671071d 0x19b44df498f8a56 0x264e3378bfc9323 0x2efa288c66f0a21) (w 0x19ec0c4452f8a5e 0x267e19389588313 0x1a76341869d00f1 0x13b22cac8cd0b29)) (q (w 0x15142b149a389e6 0x26a61f780c8934f 0xbe0178567044d 0x89e2ab85590bfd) (w 0x8ea2b3c05d0cfd 0x8ee2d685ab00ba 0x1782163c2c70c89 0x1d6a4ddc5ad07c2))) (q (q (w 0x24bc004800d001e 0xeb61d68570937f 0x2766482820311e9 0x225a4f2c3d50b45) (w 0x106c03448978bae 0x2a604580a880d3 0x30824f3c4750c21 0x78a317c5d70c5e)) (q (w 0x1554004800d001e 0x27a600781dc8aab 0x1bd24f5c245083d 0x24c5c946f58d7e) (w 0x28060ad84ee93e3 0x184a509c6970e21 0x11bc4d14a178f36 0x19a43e089329347)))))) (q (q (q (q (q (w 0x287e1c688428f83 0x19223fec3570ff9 0x197208bc4a5022e 0x240ef46499616) (w 0x244334a2b801e 0x239e473800f001a 0x25bc516c1351049 0x161c6154a2f8322)) (q (w 0x238c1ea8904946b 0x28b60a18a2c946f 0x291e07f80ef1009 0x34007800913bd) (w 0x5ec0288066949b 0x19cc4c240518302 0x4e40a1881480cf 0x1ffc07888ac949f))) (q (q (w 0x245c5264a47948e 0x294e2318604949b 0xb5a52bc66b0ccd 0x4d40d14a6181fe) (w 0xba40d483668347 0xc4c024823294cb 0x106c2f04a698622 0x84c15a81e494e7)) (q (w 0x18ac50e4a758aa6 0x1cdc4ec4a77913e 0x32e23a80ca94fb 0x23cc41185170cb9) (w 0xbac5ae4a7f9206 0xd601a84de950b 0x2a1e4568a471669 0x1c3a544c66f0ca5)))) (q (q (q (w 0xbdc4404a978a02 0x2a6e1988b229103 0x2a7628285010e21 0x2d9a54bc505152d) (w 0x740ff4a9f840e 0x17bc31b864e9547 0x2abe045889c954b 0x7fa042c0851491)) (q (w 0x167a524c6850d8e 0x13e429e4ab19576 0x2ad61f780ce9567 0x10e255cc3ef16a9) (w 0x19f203fc07f07e2 0x161c3224abf827e 0x2236100888c9593 0x15aa565c6bd1811))) (q (q (w 0x2ac452b4acd8ae6 0xe8c3614ad18b6e 0x149c0d888388747 0x172c1f485ae95a7) (w 0x19bc56988f495ab 0x29a256bc8450652 0x264c12186bd0d9e 0x1b0c28881b10d2a)) (q (w 0x21a447b802511ea 0xb9c17283290cde 0x22b414f884515ae 0x1884396847a8d7b) (w 0x50c30986170d7e 0x2cf43cd822d0276 0xca43378b3f0a22 0x1be40c283668c43))))) (q (q (q (q (w 0x1b3e4bd8b3d169e 0x3ec16c80191475 0x8bc116813b0736 0x2cf431081b10dd6) (w 0x9447a86c30a22 0xca4337886911ee 0x2b5c17382e5053e 0x211446288ad0d7a)) (q (w 0x1af60d888f48c43 0x23cc4e781431679 0xd5c310472d908a 0x273e54b81e48c43) (w 0x29a633584571565 0x9d2559c0fb0cf9 0x2b760fb8ad78456 0x64c168831100d6))) (q (q (w 0x1be435889ef1312 0x2b8e4e1853a85a3 0x1dda572c3130de2 0x113c5094ae78b16) (w 0x2bb66038a049427 0x2b2577c06b15ad 0x13bc4794af18072 0x189a579c1310286)) (q (w 0x1b1c3424627891a 0x3ec022867c95eb 0x256c4b78b4b01ea 0x115c43c4af98286) (w 0xa2c14488ff0fca 0x197c2da825d10d6 0x1a1457c8a7f0c56 0x1c0c480836b05ce)))) (q (q (q (w 0x1f1c3618a850d26 0x236401288f50cf6 0xa7c481886911ee 0xc8413b816b115a) (w 0x21ae4228323064a 0x256443cc67b11e9 0x2406012827710d6 0x280c579840f179d)) (q (w 0xa7c47c86cf167a 0x1b3e32c8879115a 0x2cf43cd81311839 0x186443c872d167e) (w 0x22b414f88450d9e 0x18844818025118a 0x9d40fb82d28d9f 0x1a14035822b05ce))) (q (q (w 0x50c57c896f1696 0x1b0c375899d0d26 0x7dc17383e68e5b 0x1ac02282750736) (w 0x64407a80fb0456 0x13b40988b991696 0x1854237872d11e6 0x1e6c34986eb0c26)) (q (w 0x236459f899d0d86 0x21e414f886911ee 0xc94191865d0c32 0x9448086cf0642) (w 0x188448188ad118a 0x9459f439b908a 0x1cb618986ef0d9f 0x22b414f8845026a))))))))) (q (q (q (q (q (q (q (q (w 0xe6c4118879064e 0xa7c462439b918a 0x2ab41b14901915a 0xba44228a4704ee) (w 0x29921b1c8ad100a 0x291c04b82e905a2 0xd8c43c8805115a 0x1f3c0d14097908a)) (q (w 0x21ac41142d1826a 0x2a1a1b1c097064e 0x81c13a47cf9796 0x1514035822b11f6) (w 0x23f40c683171382 0xfc41f7813102aa 0x23cc4f684ed09d2 0x11bc3e7884512b6))) (q (q (w 0x197430c86130c2a 0x1bbc3cd895b11e6 0x2a0c37486e30d26 0xc84193882306c6) (w 0x201452382e9012e 0x240c45688c50736 0x25e48088450c42 0x23d40a1867b15c9)) (q (w 0x2114012851711e6 0x4d4533418d89e6 0x3ec020867c86c7 0x4d4592819101ea) (w 0x1a4c0b7824d0d0a 0xb9418986f10d5a 0x23641b4836705ce 0x13cc456886911ee)))) (q (q (q (w 0x208c1b18879026a 0x1060128845031a 0x42a0b7cae30e01 0x114023831713a6) (w 0x64407a80fb0cfa 0x14ea0c6c143031e 0x634126c6b10e9a 0x23dc46c82e70d0a)) (q (w 0xd8e33d88ad10d2 0x23fc0e5846715e1 0x1a1413e827f0fca 0x23640c8818d00d6) (w 0x9dc0a1886911ee 0x5bc1b1836b049a 0x2fec47988f50cf6 0xc9c19188230a2e))) (q (q (w 0x22b447c8041064a 0x10601284f3108a 0x23d44ad867b0499 0x5be279851711e6) (w 0x5bc411832705a1 0x940208805148e 0x22b44628901012e 0x1af442286211206)) (q (w 0x2a82020c357108a 0xe5421c40978c32 0xa7c59e416f92a2 0x15941db8584831b) (w 0x10641c1424d8ac6 0x224a168c603147e 0x4ec55f40418082 0x2aca1cac68506c7))))) (q (q (q (q (w 0x189c30b439b81ea 0x1eac0fa83b78c26 0x1616342868b0dbe 0x7940fa861f0c25) (w 0x172430146218eba 0x1ab652388448c4f 0x2b4a168c49b05a1 0x16406446df8cf6)) (q (w 0x16ba3aec5b3152a 0x30da3e7c25304ba 0x176630186050bb2 0x17643dcc4650f71) (w 0x1041a988928bb3 0x20162a286168fcb 0x208e27983210cc5 0x171a434c4671581))) (q (q (w 0x119c30244038806 0xefc2b7486b8b12 0x177631585dc915b 0x151459f87790b45) (w 0x23660388ba4918b 0x23d62a381611791 0x2072072c0e50bfd 0x13e448848fb85d6)) (q (w 0x162c52948fd928e 0x1a0c353814a9203 0x1a9e13e836a8297 0x2ccc3d2490385ce) (w 0x1bd419c49c181fe 0x16ba157c2af0673 0xb9434245d38ba6 0x98412c88948deb)))) (q (q (q (w 0xe1c2228b1893a7 0x22dc2c388ba870f 0x280e2c7856e93db 0x1812533c4f9173d) (w 0x29fe23185930522 0x156e408855b0ffd 0x129452380f30ff1 0x28ae0068a2a9023)) (q (w 0x30aa4cbc9970be5 0xe141704a87843e 0x1cdc26a84aa952b 0x2ab64ce8b031732) (w 0x2ace3f982eb0fc1 0x215a1fac3f50b5d 0x19f43c1485b90b6 0x141c2818710957f))) (q (q (w 0x2b4e0a18b989583 0x2b8e2a9854f0c71 0x215441e82eb1071 0x23cc07f88ae9073) (w 0x1cec1ff84de91e7 0x2b9627b8b3f1306 0x2a72578c06302f9 0x50c4534af39536)) (q (w 0x2bc61a38af095f3 0x2c0606f834502f5 0x2402583c4f31121 0x2e6c26e49018522) (w 0x70c3eb4b0b89be 0xbac31f4b1b8376 0xe342b24b1f8cf6 0x2c8e02286868acb)))))) (q (q (q (q (q (w 0x20ca596cadb02f1 0xbac47748fb91f6 0xbac4df4b339156 0x163c32249bf899a) (w 0xd142ca42ff85fe 0x11d430b4b35868e 0x6ec4cf4b39853e 0x237414e499f8cf6)) (q (w 0x5e214ec87f1252 0x1a1a12fc34b04be 0x12d21a5c145028e 0x1c1a326c3850c9a) (w 0x17545c248dd88e2 0x25ae27d896a967b 0x11d4101818509b9 0x5041ed84e0967f))) (q (q (w 0x94e1298a2a87b7 0x25ac40f42298452 0x25bc42b496b91a2 0x69c5924b4391ae) (w 0x6c40e087f8968b 0x2ab60788aac969b 0x8ea5a9c3ef09cd 0x27ec4ad423b8b92)) (q (w 0x2d0c4894b558406 0x235c0a189129687 0x2d661bf84ce96af 0x4625aec15909d5) (w 0x2d862ae83a501ba 0x27a25b2c5570ad1 0x297a004c00d0012 0xefc26749e992f6)))) (q (q (q (w 0x15d44f444cf896e 0x1d863b088c694bf 0x278c301840f1361 0x112c4014b67874a) (w 0x265e2ba899696d7 0x16ca46fc45711bd 0x2ec45d64b6d83be 0x20c25b7c37f07d2)) (q (w 0x1a23ebc7d708ae 0x98c539406984c6 0x45e086811684c7 0x2042539c1d514e9) (w 0xd0c59a48118596 0x1e2e295878a94eb 0xf6a59ac5271689 0x149459b43db8a5a))) (q (q (w 0x14b62908a688a4b 0x107a317c1ef0c5d 0x75c4f5441f83ae 0x29a62a88aca93d7) (w 0xa5a293c5271641 0x7c42ec429783b2 0x299e3368a668bb3 0x1cca2a5c66d0a95)) (q (w 0x14a459f47338a42 0x39611380e48a53 0x226a565c89d18fd 0x19cc292489b8a42) (w 0xf5e29583d68a4b 0x2e3a542c6751509 0x89c1684b218cd6 0x176614785d885a3))))) (q (q (q (q (w 0x152a290c52114cd 0x300c5b7454b8376 0x14ae2958b0a94cf 0x28aa439c37b10e5) (w 0x10ac3164b0b84ae 0x18b60f98a050cba 0x213a59bc5b71235 0x9844dd4a1f943e)) (q (w 0x20b409c890a84c3 0x158c010819c967f 0x15e41338438833b 0x15e609a831284cf) (w 0x6bc555432f865e 0x2dbe0ef89ba968b 0x33a5bac1c11001 0x25bbc3ef1762))) (q (q (w 0x72c0974b7b86a6 0x6c440a4b7f81ae 0x6c44214b818376 0x2e2e28b84ec970f) (w 0x4ba5c7c1b1109d 0x6c437b4a7994f2 0x79400b8b228def 0x2e4e192868a9647)) (q (w 0x228a5cac5171065 0x76c30b4b9786a6 0x1745624b9b83b2 0x201623a8804958b) (w 0x18ba353c2f50d4d 0x8ee11d8a9904aa 0x1e4e4bd86f90f25 0x10d232bc65715d9)))) (q (q (q (w 0xbd41414aed9516 0x7460e88050973b 0x1f525cfc3530475 0x1d625d0c1c30382) (w 0x6c442647598376 0x237623b88dc909b 0x13a203fc46300fd 0x103c5d64ba587d6)) (q (w 0x15642fe4bab86fe 0x124c1fc4baf8aae 0x4665b28118976b 0x1ab25b2cba51619) (w 0x79c5b746ad9022 0x2e9600283fa96df 0x28f25b7c1e316dd 0xc060f981ed0602))) (q (q (w 0x31ca5dcc58716c5 0x87c3624bbf975e 0x1b1651a85870ad6 0x16aa5e1c0c501c5) (w 0x263c4284bc5882a 0x13725e3c8471086 0x1fd226ec0250286 0x2e1c4714bcb80e6)) (q (w 0x2f4e0d8891a970f 0x21425eec1b1108d 0x3bc4aa4bd397a6 0x14724aac02514ca) (w 0x1f9a28ec37906f6 0x6f65d08809037a 0x2412581c0251605 0x1b942994ba197ba))))))) (q (q (q (q (q (q (w 0x1f72372c025089a 0x1f3e20687cf0826 0x2472373c6e710a5 0x112c48747dd966e) (w 0x6944244b3791c2 0x21aa5c0cb81104e 0x1724603486b851a 0x3661bc80d897bb)) (q (w 0x2f7e421844b10a5 0xc4a5f2c1bb1049 0x156c1b54be7949e 0xa3c148859497df) (w 0x8061008a0297e3 0x81e1d582070ae1 0xce22b8c7dd1241 0x1c343c243398572))) (q (q (w 0x247c0d888548e1b 0x22c40d8883c8fbb 0x2c160128b049407 0x1ac5f9c1f704e9) (w 0xdac0c982d704ee 0x94381899b0dd6 0x63e012818e97eb 0x12a20c9c0250325)) (q (w 0x9429f44a9804a 0x14ee012853a8a7f 0x137a0c8c0250321 0x9426d44df804a) (w 0x14f6012853c89b7 0x12b229cc0250a71 0x9425744ad804a 0x12ae01284aa895f)))) (q (q (q (w 0x26aa270c02509c1 0x9421449ab804a 0x109e01284268853 0x28ea216c0250859) (w 0x945144a3b804a 0x2c3e0128b0e9453 0x2aaa57fc02515fd 0x944c34aab804a)) (q (w 0x2c960128b24930f 0x2d425a7c025169d 0x944bd4b51804a 0x2606012898092f7) (w 0x1f32361c0250d85 0x944ce47cd804a 0x199e0128666933b 0x2e625a5c0251695))) (q (q (w 0x946094b99804a 0x626012818897f3 0x24c8c0251321 0x946324001804a) (w 0x264e012899297fb 0x14424c2c0251309 0x944504511804a 0x177e01285de9143)) (q (w 0x260a23fc02508fd 0x944bf4983804a 0x1f2e01287ca92ff 0x1f02517c025145d) (w 0x9401a47c1804a 0x68e01281a2806b 0x19a542c0251509 0x9452b4067804a))))) (q (q (q (q (w 0x2b460128ad094af 0x2562590c0251641 0x944624959804a 0x20e60128838918b) (w 0x2b922a5c0250a95 0x941d14ae5804a 0x267e012899e8747 0x632556c0251559)) (q (w 0x9452f418d804a 0x27a601289e894bf 0x2dea5a0c0251681 0x943704b7b804a) (w 0x27e012809e8dc3 0x27f24cbc025132d 0x9456949fd804a 0x2d160128b4495a7))) (q (q (w 0x12ca012c0250f25 0x1e4e44a8ac90bae 0x27f2600c7411339 0x1cdc2564c0581e2) (w 0x291c356883c9813 0xd609c80348d5b 0x136a4fdc9fb095d 0x1cc0c94c0f879a)) (q (w 0x30561f189e29827 0x14f260bc2750001 0x1840bc497992f2 0x10bc4a981909837) (w 0x10242f8442f826a 0x113c3a6878d0a7a 0x110427b853c889f 0x11a62058468983b)))) (q (q (q (w 0x1c1a60fc1350321 0x1c1a612c48b017a 0x2ca2248c4910166 0x175c39847078906) (w 0x2e1412e8b169653 0x30ae2e6889484bb 0x3a409080b3031d 0x26744e185388167)) (q (w 0x2b6c05745398ce6 0x30c64cd86c2985f 0x2ba61aca0b0d9d 0x30de03281790256) (w 0x30ee030814f02f1 0xb2431884c501c5 0xf61e5803c8c63 0xe0a285c7490a15))) (q (q (w 0x15ac0b0822105ba 0x116c63b42dd8b1e 0x2bda3a4c5c9170a 0x10f2620c3c5077e) (w 0x2f5c27041118222 0x11d45824bd78c2e 0x119c2328bcc9887 0x311e09a89c0988b)) (q (w 0xb82626c29f1381 0x11d42704c538e6e 0x3166179885498af 0x2d8a62dc28b0001) (w 0x2afc2e34c5f8a8e 0xfde20683f6957f 0x2a2630c3570001 0x19ec52640a9851a)))))) (q (q (q (q (q (w 0x19ec33c891c98cb 0x2bb456c8c328cf3 0x10346278a2e98cf 0x266c619851b140a) (w 0x319c1c285610ed6 0x246425e889f0a8a 0x19042b98c0d18e2 0x19e448b8a8b0bfa)) (q (w 0x19ec48d88490972 0x7c4632476b8e3e 0x3082517c1f303da 0x164c1ab82931652) (w 0x180c2fe876b0c82 0x227c6068a8b0baa 0x1dae51786790972 0xcf432d834118c9))) (q (q (w 0x99c149433d913e 0x1dac55083e50f9e 0x19042c9833d13ae 0x175463886030bfa) (w 0x19e45178c0d1516 0x99e50e889f0972 0x8fc002808f0acd 0x19ec48c423d847a)) (q (w 0xe0c5c28b68867b 0x246a2b3c9251516 0x3134458476b8cf6 0x16445d34b698cf6) (w 0x180c58b86050baa 0xb0c6324ba78c4e 0x2da2610c89f1652 0x19ec4584c4d8286)))) (q (q (q (w 0x2af45948c64989f 0x234a633c89f0cbe 0x9b40004c69853e 0xdec33c8995147e) (w 0x3082136c3bf06fa 0x305a2fbca1d0bee 0x31942fc84310442 0xc6c16185f7047a)) (q (w 0x29ac2eb82670c8a 0x124c3a181cd0cba 0xe0c24e889f140a 0xfbc13683e3145e) (w 0x1c7c0c889c68637 0x17d421d806b0336 0x7340988a6b0636 0x28bc1c1889f0926))) (q (q (w 0x2fda0cdc26d07c6 0xcf40cd86b30ef2 0xfbc1e687430ed6 0x28bc1c18a6b0b6a) (w 0x287444f826d07c6 0x271c60289c88337 0x2f3c43c8c610e3e 0x4c40cd8385143a)) (q (w 0x28bc1c18493039a 0xf8c44f826d04ce 0x312c554419b8cf2 0x227c1368267140a) (w 0x1d3a0cdca2f0336 0x12745648a5504d6 0x2e1412e85d50706 0x10e45d385870e92))))) (q (q (q (q (w 0x28bc50e819b16b6 0x9ae44f826704da 0xbe44eb83e7189d 0xbe6171889f06de) (w 0x31942eb89d30cc5 0x7dc39c86eb05f2 0x151c16e856b05c2 0x161c5648743070a)) (q (w 0x66c4ed826710f2 0x227c22d8c7715b6 0xb765178a8b093a 0xbe644f85d714d5) (w 0x319218dc01f0945 0x19142c985f5157a 0x31344eb4431913e 0xd5c1a7871f138e))) (q (q (w 0xb0c63282fb0002 0x10c432e82e310f2 0x2b6c0cd89db05f2 0x28bc1358a8b093a) (w 0x19e450e889f04ce 0xf9463b867884d7 0xfea17cc26b113e 0xc6a17dcba306ee)) (q (w 0x80c17082b101d6 0x3ae23a89f91496 0x3ac3bd887d0b39 0xfec404803f0a8a) (w 0x253c22d84890986 0x19d41e6889f0c8e 0x99c43c8679143a 0x236c19e819b13b6)))) (q (q (q (w 0xbe448d826b10e2 0xbe417d867b145e 0x287433c8a2f15b2 0x66c1368267113e) (w 0x17dc32e40eb84d6 0x17541c1849d1592 0x28bc16e8b8515b2 0x9b444f8a1d0cf2)) (q (w 0x2075c0eb04d6 0x1a603f80690152 0x8c045828d04e9 0x23640348001007a) (w 0x2f3c6068c39047a 0xd141b785d513ee 0x19742fb8ac90b92 0x319c2eb8c6514ee))) (q (q (w 0x3ac33c8a7f113e 0x118c33c4023943a 0xa34000403d81d6 0xf401182d100d3) (w 0x30e2011c67901d6 0x26c460683b1174a 0x8c33d88e2807b 0x16d438b87348153)) (q (w 0x15141c6852f12e2 0x1c2c22487e681d7 0x1384245853506e2 0xaac1db830d07ae) (w 0xa34143871318ca 0x8b42e380010f0a 0x1de43cd878b13ca 0x1da43b187230e82)))))))) (q (q (q (q (q (q (q (w 0x18d444f86470ac2 0xf5433c85e3143a 0x66e2a885450152 0x19f41a5847909c1) (w 0x8b42e387830f0e 0x1de44f281d7045e 0xf543b487630e82 0x11e41518bd6847b)) (q (w 0x8bc1168abe84cf 0xc5441183d684d7 0x1dfc34a874104db 0x99c13589e50f02) (w 0x1842168c3d50c8e 0x1dec39f8a4b091e 0x9ac50689e508e6 0xb440a381450cfa))) (q (q (w 0xe241c8823d129a 0x191c2a8819b06da 0x2a433c85e3113e 0x123c3ce419b8a8a) (w 0x1dec52584d50562 0x19ec48a423d8b3a 0x51c117826c85a3 0x99e0a2826684db)) (q (w 0x11cc270823d09b5 0x99c34487ab0e22 0x1584010838904da 0x1d044a5894d0ac6) (w 0x1dec3bf86950eca 0x164c0cd859d0f02 0x180c2fe85730c82 0x21e460683fd0baa)))) (q (q (q (w 0x227c323854501d6 0x287431a8a2f0cf2 0x276c05483d505a2 0x2da409a89ca81d7) (w 0xa341ab871f138e 0x21e432e85170002 0x31946068c2114b2 0x175c2ea82e3044a)) (q (w 0x3ac2fe86050c8a 0x19e4517833d0ed6 0x121a0cdc89f143a 0x66a11eca0506ee) (w 0xf0425e83f90caa 0x8f41bc837b0792 0x8c44f876b01d6 0xcf45178679143a))) (q (q (w 0x17245e8837681d7 0x287444f80eb18ee 0x2075ca2f0cf2 0x3ac4eb819b869e) (w 0x17546068c5e81d7 0x3ac2c38b851372 0x19e450e8023113e 0x2ee419e40eb945e)) (q (w 0x21e405485b50a5e 0x2c344ed876b0972 0x8c56d846518ee 0x19e407587b90926) (w 0x29ac44f8a1d145e 0x227c51780eb0f72 0x119463b85470cf2 0x19e40758a2f113e))))) (q (q (q (q (w 0xa2c41d8c648153 0x19e450e889f050e 0x17fc3208c32847b 0x2a42358415047a) (w 0x3ac56d83c50002 0x227c50e8679145e 0x92418a40238046 0xd4c45d40a984a2)) (q (w 0x8f62eb8b2e81d7 0x1972128c97b16e1 0x25ec3a64267940a 0xd9c4bd86f884db) (w 0x209a16ec02305a3 0xbe601188c90fa6 0x2df217dc5c90941 0x197a18dc5ab0816))) (q (q (w 0x175c54c87cf04aa 0xdb66088658867b 0x199a1c8c1a912a9 0xe2c2b043b19482) (w 0xfe623a8bfc87cb 0x1b4c11943fb8e0a 0x914026840107be 0xc5c18984dd09c2)) (q (w 0x1e843cf86950e82 0x12ba026c1430c2e 0x1a3436744318e6e 0x75c0ed85a28893) (w 0x121e1a8884488f3 0x2b2251c4630c05 0x1f9226dc0830066 0x2672243c6bd090e)))) (q (q (q (w 0x14be34984dd8046 0xb141814535831e 0x136c00042c58c86 0x19423280ae8607) (w 0x171e06b8178815f 0xb1a2fac0230a75 0x2aec33342c78586 0x19ac4bd8b488bef)) (q (w 0xf8c3ef45f98b6e 0x190e4cc84390876 0x14fa32ac4570a79 0x7bc2ee466b8896) (w 0x19e614088de8bbb 0x106020834f1125 0x932346c21b1779 0xbac16846bd859a))) (q (q (w 0x4a6094843a8da7 0x22421d47138ada 0x1cd61ea84e08e2f 0x29b2329cc350ca5) (w 0xc540228017045a 0x26743498b990322 0x1c4218ac6cf0dde 0x260a221c4470886)) (q (w 0x256239fc66d0a12 0x30244ce47438046 0x29b23a7c38d0e93 0x86400a824b056e) (w 0x48c1b580b30242 0xca432940b38326 0xade30d87ca8433 0x114622884551419)))))) (q (q (q (q (q (w 0xd9a329c1a50fa5 0x46c3aa40b38166 0x8c3674115822a 0x17de2fb85a28237) (w 0xb8425688f3108d 0x1d8e17588d48d9f 0x234a3b4c02304a1 0x29a23b5c90f0286)) (q (w 0x11c33e477b8812 0x1e0614f8b4a8eff 0x12b2197c9d5065d 0x30f23c2c0f313ea) (w 0x8fa3c3ca8313e6 0x9d456282570b4e 0x159e2e5856684af 0x169e32f82550b59))) (q (q (w 0x10e421d802f04ad 0xa340458a530946 0x642017c46306a6 0xb941738325072a) (w 0x9444ac899b01f6 0x95e01186c31476 0xe6c18983230d09 0xd8c37a43958316)) (q (w 0xa5c1ca8b99169e 0xa5e01186c30d2a 0xa5a1cac24f0ef5 0xc94173807500ee) (w 0x1be41b4836b04ae 0xd9a12bc02312f6 0x84410b82d3060e 0x3154550477b8046)))) (q (q (q (w 0x117e22f8a8b140a 0x2b4a3aec3ef0eb9 0xfbc4a8478b81de 0x1f2e1bc896c8f3b) (w 0x2ba23e7c15302ed 0x14c23efc6450c52 0x2122411c0ff13f6 0x21165a688090352)) (q (w 0x12aa43cca331231 0x1f344fc8b031346 0x224e1de890c90fb 0x46a1dec3bd105d) (w 0xfb42d7489f942e 0x236642d884887db 0x11a2426c84d122d 0x28c444f4469878e))) (q (q (w 0x3c4404489f909e 0x236e618896e81e3 0x2b2424e8a3f0991 0x252e07984ac91bf) (w 0x255621e840b0875 0x10ea197c32f1649 0x11bc25449958116 0x1ac437c83669347)) (q (w 0x144c62e49b18046 0xe9c1f1843c938f 0x18a413349c98126 0xe344d149cb86f6) (w 0x164e2c9860493ab 0x2e024ebc5591615 0x144c21549db9716 0x27d63378c3c93e7))))) (q (q (q (q (w 0x30ea24fc49f0c61 0x19dc32a4631838e 0xe061c089ca8cab 0x2eaa335c6770cd5) (w 0x288c5b244198832 0x113e33b844e9397 0x2b82353c6750d4d 0x283c2504a17975e)) (q (w 0x287610a8a668943 0x30a2372c1af0dc9 0x6942174a2383ae 0x1a362a7868c885f) (w 0x2ab23c3c66f0f0d 0x19b45a04a2f8356 0x265e33889968cdb 0x30da519c3711849))) (q (q (w 0x12943674a558396 0x23761b888dc8d9f 0x9aa04fc67b013d 0x19ec581426b83ae) (w 0x9633a80248cf7 0x1be41b4c02306d1 0x1f2a33ac1930d62 0x19c452f437d86fa)) (q (w 0x1e4e0f787928ce3 0x86215bc669056d 0x19dc37042198cde 0x52c02185308cd3) (w 0x19be175883c8297 0x21241b389c50a75 0x254402784388cef 0x6fe19681be809f)))) (q (q (q (w 0x2642196cbcb10ad 0x21bc40f46e18b6e 0x1344279850909de 0x1f2e5ba88c88a13) (w 0x17f208fc11f02d9 0x172c18d86030452 0x3bc457416d87c2 0x97c0bd4229900e)) (q (w 0x23840a188c284bf 0x50c39a431b9086 0x20243c588c88e6b 0x21be42489051162) (w 0x260a029c05302d1 0x2e020b4c1af089a 0x134a0d7c1a102fa 0x286c48e891f12ae))) (q (q (w 0x2646337885489a7 0x250a3b1c763114d 0x2eea50dc8bb05d6 0x19a44a1416d82da) (w 0x297e17589f494b3 0x1f6642982810fb1 0x1e62533c10716fd 0x8c1364799839e)) (q (w 0x29b6035897484db 0x235a083c10701a5 0xcde513881f066e 0x1db2513c38d0951) (w 0x16ca53bcbfd0e0a 0xfca4ebc5ab13ae 0x202a1f9c49b15b6 0x289c25588b701e6))))))) (q (q (q (q (q (q (w 0x209c0db87e694ff 0x112c46941b79636 0x164e1458592955b 0x14ec29f84451539) (w 0x1241218a228a77 0x2f9a55fc3130622 0x165a562c815064e 0x17e2144c2850512)) (q (w 0x14dc4244ae18c36 0x1f3e06b87ce8a6f 0x2ba6041803317d5 0x46a585c7d912b1) (w 0x161c1f94b1b9416 0x2d061ab8852965f 0xf5a5a4c2590c5d 0x293c40f43d79802))) (q (q (w 0x4de51688c7026e 0x201a516c3271041 0x2be44574a4f85d2 0xa2e1458ae695f3) (w 0x20c2585c0231615 0x15820d2c853034a 0x296448f419d833a 0x101c2ce4a5991de)) (q (w 0x84c2b143ff87fe 0x17442d34407843a 0x225420a8b168ac7 0x159e1bf85668b4f) (w 0x1fde3fb81bb1011 0x1fdc0e081b3104d 0x23442a288ce8367 0x1e463c888b88fef)))) (q (q (q (w 0xe0a5adc9f318ed 0x1b0a5b2cbc11882 0xeec2484b698046 0x1246391842c8777) (w 0x2eea5b8c0930001 0x214a5bac5c917c2 0x26e25bec7f1035a 0xb8c4c34b7f85f6)) (q (w 0xec61d885f29747 0x247448d88790051 0x94613b82508053 0x153448389e711ed) (w 0x201442848f78aa6 0x29f24f3c84f108e 0x247253ec99d130a 0x2e9e4298ba58362))) (q (q (w 0x28605180a102ed 0x231c051c7bb11ad 0x2bf61b18afc9757 0x2ebe32e86490691) (w 0x264c4c185e90431 0xe1403588229777 0x98613085ac9047 0x53e0a7807b033d)) (q (w 0x2ef60048555004d 0x314433285fb0251 0xb42f24129874a 0xb6332808d163a) (w 0x53a2fdc9550705 0x3742fd414f838e 0x279443d40dd874a 0x238a0e3c1d703b6))))) (q (q (q (q (w 0x14421ebc91b07ae 0x2aec2db859f0c16 0x17ee19485f914ae 0x10142fd83b91719) (w 0x1e5459085ef05ce 0x1b0c3818a571482 0x86419485f9091e 0x2d843f245fb8b6e)) (q (w 0x228c1ab88548f2b 0x63c03783629147 0x76c2cf49558326 0x17a423f4a4183ae) (w 0x1d745a9447f8bce 0x13d422287108bcf 0x270c60e8b03130a 0x2e42704a57933a))) (q (q (w 0x26743a0813d1732 0x2e6418482d48173 0x4f636186eb01de 0x2a82361c44b0e7d) (w 0x2f7417d46578cae 0x1cfe279802485f7 0x2a6c2fc82b505a1 0x2a6c36942b58d2e)) (q (w 0x26761dc868c8da7 0x11540f28a971605 0x1be435c86a704f2 0xbec3134b0392f6) (w 0xe9c049843c85f7 0xc245a743a787de 0x2c760118b9905a2 0x285e1bc85d5142d)))) (q (q (q (w 0xb46011863705a1 0x11bc27783cd1625 0x4c4589cb8b0a2e 0x52e0a5818e9643) (w 0xac208cc5430231 0x125c51042b18f52 0x63426a84488f53 0x2d4e30d829f0f82)) (q (w 0x28325c6c28d14a5 0x2d325ccc4f509ee 0x2ce23fec8090ffa 0x1cc4554b4d8a86) (w 0x1cc4774bcb8fc2 0x19cc29f4bd18fe6 0x202407989d88ce7 0xb0616082a693b3))) (q (q (w 0x12825ebc54513c9 0x15aa250c603180e 0xa6c1894a87950e 0x1634456432b8656) (w 0x228c09a8832915b 0x26443ec876897c3 0x26840d2895897cf 0x2ea24acc02311a6)) (q (w 0x25ec3968b050f7e 0xd844f44b058046 0x1e342bf84470be6 0x2a92223c02312f6) (w 0xd9417882f50b7e 0x8c1d8457f8046 0x16fe1278a688763 0x8c23a861b0bbd)))))) (q (q (w 0x50c1948312954b 0xa7c1728abe9753 0x25e46094abf842e 0x1b824bcc023089a) (w 0x308c5ae46e1834e 0x8c1b54b5d87e2 0xd96011836486d7 0x18f229fc0230a7d)) (w 0x63d8046 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(1,14794586003383372562438),(4,1026919682631073959),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,129),(18,1139531660124422176),(19,1121528813870399654),(20,109417084915129658790117450),(22,571997215260460429914624344232),(23,1085481322133446801),(24,563016477901783072),(26,27808651491857247890653213),(30,616564870211096047188646158540),(32,14362787926),(38,262472910368757936162890727455),(39,8744783628215493673102),(40,544755279439118145865691332752),(41,8043618172539877081231),(51,66526963695648),(52,16174686353),(56,1139543211507310793),(63,1085487920612253835),(66,1040445877024596103),(70,69823804979453883109982342),(72,16645005492),(75,1139543212648267893),(79,544997683828817952),(80,63173310847859545213141137),(81,9297996736012726255648),(84,1414190210337841178),(85,132502963167313),(87,72845344589573134576918664),(89,29233222134318968870970959371553380270423580786698),(90,8892393620597372199057),(92,4722776351119813894163),(96,8117414157133615882380),(99,98416425255046),(100,8412701699742960402574),(101,13651113082135461191735),(102,936862535436583047),(103,120960977551507),(108,121510666248348),(109,8117409665079062012051),(110,69823399137573463825432678),(114,76171514199765411257778348),(117,131953140301878),(120,684599925757173783),(130,716156463526002742),(131,64987511238522682488291475),(132,1441220604195110944),(133,12765561280205473407007),(136,8634058125027579117706),(138,8855405529915917942896),(139,968361341193633816),(140,1117024664486985827),(141,416),(143,5760432126540293277546574053056535),(148,72846304045475188767637681),(155,8043618172539943247899),(158,316931088352774505984667410457),(165,26125345419253054536899987026500122338348176130054),(166,6715331001493094449206),(167,716158662482206859),(176,1121523315976560841),(180,4722803382616336883729),(182,626470506330030860124707995828),(183,8855432564711244300430),(196,616566985867709923647262515232),(198,576493741612130330),(199,1288047087694594070),(200,1288047087694594062),(201,1288047087694561294),(202,8523422700980246069390),(203,15369437304),(204,1053962166485147738),(205,187),(206,59485062437019639940397353020015870024),(209,10551803352778528759833),(210,1080950782457413665),(215,8117414156033902870561),(217,10470228001),(218,1026938926702125198),(219,10470162465),(220,1666395640378646583),(222,10201727009),(223,114852675792886373519155245),(227,1630431714076123171),(230,9335079442422691332250),(232,4462635249165255841924544411631760),(233,80273610948643),(238,91819019944070),(239,94018043199622),(240,1026941125658214554),(241,124804368777350),(242,14905419600110310195234),(243,95117554827398),(250,194620672491619),(254,1324087979945549830),(255,1324114368224616454),(256,1121523314097250473),(257,188022595969046),(258,1044962122311065775),(259,1040455773166362759),(261,8523413684433464967302),(262,1035927981128999046),(266,1139539913509396685),(268,68726725247035),(275,16175112368),(276,8043600154838469697559),(280,1751932143837470730),(281,1342130966025822218),(285,76473708761182573218447534),(286,1139543211641249949),(287,1053944578930204810),(294,891425031574052344718489354278),(296,97315369451552),(297,1026919682966642856),(299,2028436574840827119644608366379039),(302,1121528813870252205),(303,623988277582909994478114914452),(304,9298240006267967348906),(305,138554573168781),(307,9335151504965135564988),(309,20605305834445075151186452002658992134),(310,353),(321,277328793864097631546246447120),(324,6641625099887354978334),(325,9335137998015349252265),(331,1115127104275570395223909618900013957127421958),(334,594245071879327059109264850984),(338,11289668611578937106450),(339,102266796671155),(340,100067639189650),(343,2515266397298923009767857142906908),(344,122115158930204422782484562),(345,990912328638914717),(346,67959377742452257339824201881264341024),(347,68727597793372),(349,126034796609696959604080660),(352,134702658142387),(354,134702591033512),(355,136904768463029),(360,544999883388977184),(365,1139547609687883957),(366,4026990624),(367,37783101309046964621672465),(368,188022595969094),(377,9335174030106943537182),(380,11806753962473153822752),(381,9335137998015148032176),(383,1121530463137374361),(384,136904567079064),(385,7674638256168789745799),(394,11693206324639258850398830625206598190873434079250),(397,8043708259925788049435),(398,1139544861982884049),(405,1414162722144362522),(406,9297870661063897899023),(407,37781108803955435071840278),(411,138550948626493),(412,2515308499047396165929477815418908),(414,9335137998015013953709),(421,122407096840672632358789126),(433,117570471193471488694116358),(434,175925887434800),(436,175925887369248),(437,175925618933792),(438,76473561187221736735260878),(439,1139547609687875765),(443,9335174030110165172429),(446,14430052505),(448,1139547609620979900),(451,38689205287875036433350678),(455,14020088512500718198876),(456,4722636729085937795097),(458,277331515939638287204775952418),(459,14631461010),(460,1630361895557636173),(461,117570471175457090184601610),(463,229254751731762),(464,1044962121573015718),(465,576493741612023834),(467,8670956121173276352647),(468,1049465171377447046),(470,8523413693231168536710),(471,38219138714800128892264596842663231622),(472,62129386946608),(475,112443752373287389384572978),(477,136128400686889749762659555718424179056646),(478,111834272093205015187308572),(480,1121528814205796553),(481,7637771781922016583734),(491,70729761082527710091894810),(493,12765628834200420605963),(494,12175256455500821782538),(495,12175328513094859710474),(496,129207784546474),(498,13208337187768711700553),(499,1396148323836420134),(502,1062978718434410635),(505,1085495068847743176),(506,1062978719373934731),(507,995415378242396298),(508,103375185313604048674996296),(509,117580653989886300183445576),(511,1630361895557537869),(513,13429788193594314154028),(515,1612345298024603689),(524,130306826485965),(527,30225285546889652440727562),(531,1504246261309063238),(532,1504246261309063182),(533,1139547061341618381),(534,1504245711217672206),(535,38687803159658657807998990),(536,1932092074401251350),(537,1540278906819895327),(539,118209714585657),(545,123314603015258981840576578),(547,544997682620997665),(548,70376529477682),(551,15200626076826045120544),(552,117269494288329120636485649),(559,76473450479740094760231119),(560,986375739971518560),(564,1080992017700995275),(566,8855274911783164182555),(572,199018785882147),(573,12470404365078758055954),(575,36574286196934320937377824),(579,14362001441),(584,1932087675817869326),(586,12322934001327489499150),(591,134703664504978),(592,1139543212715114672),(593,1085497266461343889),(595,13355924648406880313355),(596,188022327492678),(597,188022327492630),(598,188022327394326),(599,1540278906820018198),(601,16913440948),(602,13577312604388730871887),(613,16644751512),(614,819754099772031030),(615,9150553451042148909206),(617,113648177709826068980858976),(619,57128644878783260614418486),(621,62870636662092568835793031),(622,428),(623,1558296054712582170),(624,1558295504352788506),(626,8412701704141543784598),(627,8670987639222433071242),(639,138553096110173),(644,542278794823679445675146977338),(645,123313975794438577060413468),(648,68723436568618),(654,138553297944777),(655,1085466478122352670),(656,563013731606028348),(657,12618009843415447429145),(658,12987052816778052313120),(659,316941969902744220258676195350),(660,104584701383993040281280543),(661,7017961338679986557122570189225990),(662,106390084321065885076029457),(663,287),(664,10551929453568162258958),(665,10551893412126692425745),(666,17594266632214),(667,711619873851318302),(668,66526963794000),(669,8276094666767776804783862839787552),(670,12987084341976316379168),(671,193520556703776),(672,1121514518540304408),(675,1917155),(676,1884387),(677,68725986754589),(682,124806650757288),(685,136351656902713),(689,1139539913509404845),(690,13208332681419566997542),(691,75264524660125465249964237),(696,1135039063197065312),(699,13577312604388663763017),(700,11584825526706189361181),(703,4237642536536581450522740695024043710627577890),(705,13282160193960348811304),(706,503638508511075218679651362702857299361826),(713,1121528812326477993),(714,837768498281513018),(715,810742502202261534),(716,1139547061005811892),(723,1121528813870227632),(728,1062978719843696715),(735,277331515939561726011110653986),(736,127008761258150),(737,13429734148749316948012),(738,13429788191944845393964),(739,66496823744058005826723980),(745,1058458625931321514),(748,1121528812594897041),(750,9335174029561348718773),(751,70376529608786),(752,1135039063399170220),(754,8412683685340961161351),(755,71032804635591001771557038),(762,193520556802080),(763,576519582752784426),(764,563013732679901244),(765,174245343343131867210388476601327115698210),(768,1085497266527871025),(784,67133518578305132504567109716080394274),(787,1139543212648169648),(790,76473708761173775380611253),(791,1139547061341356205),(792,8117283551094550700171),(793,138554908508340),(798,206716307144760),(801,69823878784447326914224270),(804,139104597278893),(806,911193692718559914615343013959),(809,11806492700365767827485),(810,12987016787981905428497),(811,626471413245788026278073835696),(818,1040455773166624934),(819,3473536),(820,62128917176352),(821,1585329197751590944),(822,68725986557981),(823,819742001720664094),(824,66528037625912),(825,1585333595798110240),(826,2213825479221526577166),(827,47757292655624876871385118),(828,13577366650333239713809),(829,6510313504),(830,14351864145614343323654),(831,8486466158039661658246),(832,14499438098204019736582),(833,14647012050793696149510),(834,14315123789751604543522),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,277330306866150144393750085666),(839,3449143),(840,1116992771535577142),(841,3514655),(842,3547451),(843,15089945614031377539106),(846,193138594659002634868287946758),(847,3481873),(848,3186967),(849,1139544862318485692),(850,3514649),(851,1441218403963764753),(853,3318043),(854,963870386419859479),(855,3547421),(856,3383583),(858,123615100291544634567647238),(859,136351656443961),(860,1441220608355901472),(861,14499591230488700059682),(862,59822521210098784730594229708680224808),(863,14794739135668052885538),(864,14499591248083033849922),(865,4612194978516896579613),(866,623997044324487282064853745838),(867,3186983),(870,3186987),(871,12618554831202262114374),(873,8295822478326986686158001364287520),(874,122407096840658888262115334),(875,3186995),(878,3350835),(879,53330340937759),(880,309519165923789306921090277405),(882,38689205310393031751581713),(883,8855491084563197567006),(885,3547447),(886,1445688469694636058),(887,3416379),(889,1139539913509036205),(890,117269494108169190139822114),(891,5829828728713110102049),(897,3547457),(898,3187015),(899,8523382168583599734931),(900,3219787),(901,14647165200672710262850),(902,2990435),(903,14942313105852063088706),(904,15052993570294320398402),(905,574474002033364376239985836209),(907,936862535235395729),(908,3187019),(909,3285329),(911,10604380193),(912,3481935),(913,3514703),(914,1058459725644292241),(916,3285353),(917,3187027),(918,576493741612089370),(920,1085497266528559277),(921,38689205310399632579493910),(922,104576031409769848825667615),(923,3514711),(925,3416411),(926,100067302621214),(927,1139477232419799072),(928,3514715),(929,4026925088),(930,2515266406971510306941989988876316),(932,70374583222294),(933,1035908187906162790),(935,576517382991372310),(936,932356186829086859),(937,262466865186225991416331493382),(938,1080944184179867760),(940,5756041752418271895585),(941,1116972981198831736),(942,8670996659618042208395),(944,981886983817895994),(945,1116994974383554617),(946,3449191),(947,13208413748962376736809),(948,3758489632),(949,8855419042361449373723),(952,1053922586415644778),(955,1139543212648366256),(956,3416427),(957,792375319070627035314632597536),(958,1139544860908757149),(959,117570803266390011985125382),(960,576493191587774490),(962,3210048753238729482265),(963,4611951761595419590678),(965,38688983800832165461352473),(967,1139539913106628796),(968,1053968768856514614),(969,9187564043223495475373),(970,74962256293718162046140502),(971,2810167),(972,3732409073244376042967323861188744),(973,3416435),(974,1058466322848489614),(978,10551929453568162258970),(980,76473413581743949264609484),(982,4722803375466290036753),(984,1044962122311000233),(985,563016477834674208),(986,1040449725315760270),(987,76472675500278829288685715),(988,1085492868750647441),(989,68725987041312),(990,576508585757302815),(992,68727597662268),(993,11437508292489815449622),(995,28723388447),(996,3383667),(997,102264782405665),(998,3440768),(999,56826413324833400894414988),(1000,12987016787981905813536),(1001,11806492700365767835677),(1003,8855139796093801996316),(1004,1080950781651591198),(1006,136350046027809),(1007,76473745614134474224230584),(1010,14362820694),(1019,1053968769124950074),(1021,990912328102027403),(1022,10200817688),(1026,13651072556336153288754),(1032,711652309847171095),(1036,2454431560583041301546289728946210),(1037,1058466873409249419),(1041,60149335686491133622616095),(1052,74960116142588953004081182),(1053,1139547610761887925),(1056,990912328639144093),(1058,10604445729),(1062,15369224225),(1068,1139544861982433437),(1069,9298140884736309698590),(1071,819735405792378934),(1073,837749804301860922),(1075,927821796849270862),(1076,1085497268072161425),(1077,1085494517279613073),(1079,539798078894364375255517757472),(1081,117112015798416),(1082,59822521210098784730603259450071048264),(1084,128658296299616),(1086,66194370797589734313164822),(1088,1441218407722090521),(1090,1950089428668399638),(1092,1135006073687965820),(1094,1121523315976298665),(1096,1139543212648267957),(1097,111834272372428192084607026),(1098,1121528814205984944),(1099,9335137965575863779358),(1100,231453774987314),(1101,576514084724539421),(1102,1058466322915647630),(1103,8634112141279569002526),(1104,576519583088295974),(1105,16643981342),(1106,139103523446972),(1110,136904701452454),(1122,576519583088328746),(1132,1135026963468754974),(1133,4722776342873476685838),(1134,247614305056154502556540813318),(1135,75264524642103368145567896),(1139,927840490828922958),(1145,8043744286519219970071),(1146,5132066196407620030196673905549516),(1147,203424282624101),(1149,1116992773615460380),(1150,9298276025712023183453),(1152,1085494517682217105),(1153,11806492698165737947153),(1170,1121528814205788361),(1177,1711436585998450748),(1188,12322934001327489499206),(1189,1540278906014588953),(1190,196819561537571),(1191,125358554357963),(1192,113813011112078),(1193,2629919),(1194,7890565457472423925014783756255249),(1195,1117019159009239136),(1196,8855274911783164182576),(1197,10551947470165694996502),(1198,708176663915671796788658708502),(1199,1058459725644046478),(1200,932357836364963985),(1201,14020088508102268911676),(1202,3449209),(1203,3088705),(1204,837722313356206107),(1205,7018293135022669957784852675117087),(1206,125358755643545),(1207,10551947470165694996494),(1208,1540287703517159503),(1209,193520556703775),(1210,10551974489564368805902),(1211,8486484160886587252763),(1212,29319845682366284872990737),(1213,3383424),(1214,3088695),(1215,66528239034471),(1216,70376865300536),(1217,576514084792041504),(1218,70375254392864),(1219,8389599288),(1220,3383611),(1221,8855148803293056737310),(1222,3481959),(1223,4722848418613416312911),(1224,1116992773749678110),(1225,68723436552224),(1226,936862535235526801),(1227,544997684231667760),(1228,1026937277300465809),(1229,3547423),(1230,277330306866190676790396420130),(1231,53330273763357),(1232,1080949679992578107),(1233,188030649032774),(1234,10551974509357457203214),(1235,1612347497450889254),(1236,8670996655768945770638),(1237,1855549573440340000),(1238,1396182408629731366),(1239,70730683825120790760251596),(1240,157783945576480),(1241,9298244509318241714380),(1242,2629947),(1243,37782510797050629058805791),(1244,1139543212648366288),(1245,9298240006267967209642),(1246,1139543212648317130),(1247,9150404814659709632569),(1248,26296202859679909463449626),(1249,3514721),(1250,2892097),(1251,1139531116610969805),(1252,8080642292017880490119),(1253,1053963273782313099),(1254,130306826453197),(1255,20771215915288153484462606280588328994),(1256,995415924709228640),(1257,1121528813870096557),(1258,1540347077950365775),(1259,1058470170803470504),(1260,103371201321320821386043447),(1261,9335038905074752634913),(1262,1134987379708313724),(1263,80273610948704),(1264,139104060407869),(1265,1040449725382910154),(1266,13355924648408021327914),(1267,916146359718113004724490223646),(1268,70376865202232),(1269,30225396254380090508771338),(1270,9187527987483609186358),(1271,3383607),(1272,1040445326933483655),(1273,1139547061341610189),(1274,1441220604195176480),(1275,16980418780),(1276,3449175),(1277,1292580927314640918),(1278,3210048738393644548118),(1279,2547999),(1280,990912328102273181),(1281,100066161770529),(1282,1139536064883155144),(1283,1396148323769171990),(1284,2892119),(1285,3416445),(1286,14315123807345938333762),(1287,16980418748),(1288,18136064257745605194104854),(1289,18777373921608059924081185396179214370),(1290,1414163272303042586),(1291,9335169526511208890573),(1292,968388282987126926),(1293,1117024661197946937),(1294,1058470171944599757),(1295,8486430102296889712670),(1296,9335151511563212128460),(1297,32040223802813787805122570),(1298,1035947767908458579),(1299,1540287703248683087),(1300,68722698223645),(1301,1026919682631098536),(1302,927827290380279867),(1303,4722803382067117940761),(1304,1053929181136314398),(1305,2028471242300489109506482273075206),(1306,75264524642109965081100456),(1307,981897975645864011),(1308,132505111175335),(1309,576478346570022926),(1310,16711983288),(1311,16174882992),(1312,199018853261347),(1313,1139539913106604205),(1314,1135039063399211180),(1315,963870386016215063),(1316,252569993078367505851036745734),(1317,3449203),(1318,98967590600800),(1319,981868287690743863),(1320,136351858475181),(1321,1085495067438088337),(1322,544756488992145071750031548561),(1323,1010197761372883686390122430496),(1324,1117024662808625184),(1325,3039543),(1326,968387732895285383),(1327,11806479223651947700256),(1328,11437373169657520111647),(1329,113812742193233),(1330,11806492700915456532505),(1331,64986551913254707258335368),(1332,277331515939561726010775109666),(1333,16980476117),(1334,10552181678238582693913),(1335,1693423836756353080),(1336,1135043456143368222),(1337,1819518574713471015),(1338,1139514620849135674),(1339,109118173252581696601702472),(1340,455612715245090992391564951686),(1341,1117021357562339383),(1342,8043744256831734939670),(1343,103371643899063401735405647),(1344,1630361895893024810),(1345,1396148323836420118),(1346,66524144861216),(1347,8560329705972183736494),(1348,1711436585126035516),(1349,1085492868750647503),(1350,1414162722278686746),(1351,129207784136843),(1352,1058466322848465038),(1353,8892393606303452627088),(1354,188029843759191),(1355,122408351372412926619615298),(1356,1139543212648317098),(1357,15089999657227509891106),(1358,123315045737123898500644930),(1359,1040455772629491847),(1360,1139544862318485724),(1361,1324114368224616471),(1362,563016480452206679),(1363,1666385743700254775),(1364,9335079442422691348680),(1365,1585329197751205905),(1366,8855274878243026100282),(1367,8670956117324985655441),(1368,1914089222441812010),(1369,1116992772810154000),(1370,1058466873409659027),(1371,990912328639144083),(1372,1058466322915647623),(1373,3481963),(1374,139104060407989),(1375,777458384895057663468750954545),(1376,123314123386407213708361757),(1377,1630433364417462346),(1378,94906506713487256041439262),(1379,132506722107441),(1380,1121530463808970936),(1381,7261726632732959085979889155498082),(1382,127008760971369),(1383,1058466323049865370),(1384,563012083009732650),(1385,4722776342873476685846),(1386,1085496717511073962),(1387,792729752825872427),(1388,125359158288584),(1389,15302631633),(1390,792729751214448679),(1391,120410617782426),(1392,563016481458970684),(1393,206716776947813),(1394,4722803382066446860314),(1395,9335137998015349260457),(1396,435807790716356108556700885127),(1397,120960977641674),(1398,8892357580805170086086),(1399,792729752825061391),(1400,76472675437228434505547921),(1401,2535548817784198423396314847182882),(1402,10884029392041627942946),(1403,1058466322915647686),(1404,8043618185727237677083),(1405,1121523315976626377),(1406,64639512279609694986237617113154134022),(1407,37781108803954884980383758),(1408,76472675473257231524511897),(1409,174245343505373811972910913802193592385553),(1410,4612100399624912068634),(1411,1139543212647948381),(1412,563003285842837578),(1413,8855148803290573307934),(1414,8634067138824709456076),(1415,16926990841650492131688462),(1416,1441220603993653277),(1417,61484137663792735386492117807066996763),(1418,13356005721448725102666),(1419,1121528813870252208),(1420,38689205287875585987837974),(1421,381),(1422,2176968032515577339926),(1423,1693419987324903479),(1424,7505387898412199143833061971943451),(1425,16616688715104353277841031299877453839),(1426,10551803340134145040406),(1427,564565645462391544464620978314),(1428,1139543210836074669),(1429,16617114724944771795730637837180223498),(1430,68916483177718935928864908),(1431,9187564043226448634056),(1432,1139539913509298381),(1433,1117005969499996217),(1434,10551974491763392094230),(1435,8855419053355559501905),(1436,13651032017342168522807),(1437,139104396075209),(1438,9335174030110903369933),(1439,8486484144393913065499),(1440,131953140301854),(1441,708177872841491411418101317646),(1442,1585329197751197713),(1443,123616539322239865447612450),(1444,1139547061341266093),(1445,576493191252230170),(1446,13651612981694099316791),(1447,576491542320398358),(1448,4722911466257004249113),(1449,38690238458672147696410679),(1450,3357699267020460384278),(1451,9298140900131283918875),(1452,136353200799896),(1453,9335169526511544598747),(1454,68916852337807882366197899),(1455,13208413754460270772294),(1456,9150666051479267893455),(1457,1044962122311319758),(1458,1058471271456170188),(1459,596757829619378413292138127536),(1460,432),(1461,7600743167640612773912),(1462,8670987639219748421766),(1463,9298240006262598221958),(1464,13892706439),(1465,7302553858654636807934968194465862),(1466,76473450479738995382894798),(1467,76171182131347190535807123),(1468,11437373169657520209951),(1469,183),(1470,1080950781652107297),(1471,76473450479742294387392700),(1472,10604478497),(1473,100949475365906288218857546),(1474,1121528814205984976),(1475,113260301500449),(1476,16644751565),(1477,1139531116342124698),(1478,1085495067438080145),(1479,1035914782559707169),(1480,12175256455500821782571),(1481,123616354679162591376637986),(1482,9335169515515353694236),(1483,16644497528),(1484,117269494288334069109948482),(1485,24830951459),(1486,2454448890835900699883448677187600),(1487,76473708761182573218447543),(1488,119857371365409),(1489,12416163961),(1490,131948911796255),(1491,131951999451169),(1492,11585118278274758623263),(1493,9298140900129472200736),(1494,990912328907784394),(1495,9335151500564874297500),(1496,9298240006267967611082),(1497,76171182131347190535807180),(1498,70730278001254219222991052),(1499,203424885801010),(1500,9187564043226314358990),(1501,38690238422646651359813664),(1502,75264524642111064458494120),(1503,623997044324487271618285527244),(1504,129207314849999),(1505,954879131560116373),(1506,1058470171273437386),(1507,579421832443497163427190292510),(1508,626472924366164552817562976456),(1509,7600878292668978028559),(1510,76473745632148873740386504),(1511,136904500150425),(1512,9150512881256066441231),(1513,128653464518689),(1514,136355885252797),(1515,13355924651156800397354),(1516,544757697290793403921059741836),(1517,8043748806618770489490),(1518,1139543212648112304),(1519,8855364983771751915550),(1520,1116978477548396571),(1521,7383693401798483610300883088785451),(1522,981870487184031777),(1523,74962256073004392680521758),(1524,132506990485703),(1526,931039717589282765553613455432),(1527,96723215973969597569564704),(1528,8892168412026620747834),(1529,792729753094307879),(1530,8782716688778993129001801920798742),(1532,1504253408134668358),(1533,1139536064882999453),(1534,103375185313601849316196424),(1535,139104865845468),(1537,1085496717980950733),(1540,235851083202582),(1541,1085494518957662409),(1542,136904500240588),(1543,1558357077675171922),(1546,8523382168583667310797),(1547,96768433111182),(1548,9335169526511544533204),(1549,66496823744058005491163275),(1550,106390194929469433955590176),(1551,10551803340134145040398),(1553,1026942225773822109),(1555,1085496717980852429),(1557,9187564045425672847533),(1558,8117553798961654456474),(1559,68916925971635947659427976),(1567,990912328638898323),(1568,129207314800841),(1569,576511335945920538),(1570,626472924403067048164169752721),(1571,215419400557778545337688121373),(1572,76171182131347190535864527),(1576,1044962122311327951),(1577,235851351777350),(1579,1558295504688332826),(1580,9335137963375833579550),(1581,16174686377),(1582,990912328907743437),(1584,159),(1585,8412701696994047139994),(1588,1080966172666945587),(1589,1139547061341741270),(1592,9187564043225576104141),(1594,1085485721589465289),(1595,1139543212648333516),(1597,86441553801713007995387935),(1598,136355079962836),(1600,544759813907237043329574289551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e231fc0230c7d 0x8c31d46398046 0x17c601185f08c77 0x17ba2f6c0230bd9) (w 0x8c32745ef8046 0x14f6011853c8c9f 0xd9a328c0230ca1 0x8c2f943678046)) (q (w 0x28ee0118a3a8be7 0x2c62537c02314dd 0x8c3d64b198046 0x2d3e0118b4e8f5b) (w 0x1ef25a8c02316a1 0x8c4bd47bd8046 0x2606011898092f7 0x1f325f5c02317d9))) (q (q (w 0x8c33347cd8046 0x263e011898e8ccf 0x26125a5c0231695 0x8c45049858046) (w 0x177e01185de9143 0x149a4c1c0231305 0x8c39645278046 0x29960118a648e5b)) (q (w 0x20e2462c0231189 0x8c57148398046 0x2b960118ae495c7 0x240a1d1c0230745) (w 0x8c39949038046 0xe1e01183868e67 0x632517c023145d 0x8c4f4418d8046)))) (q (q (q (w 0x2b4e0118ad293d3 0x1b921c8c0230721 0x8c5f746e58046 0x2fbe0118bf497db) (w 0x30725e3c023178d 0x8c6214bf58046 0x194e011865297ef 0x1e02217c023085d)) (q (w 0x8c18a47818046 0x1e2e011878a862b 0x2ca3e9c0230fa5 0x8c3a740b38046) (w 0x17de01185f68e9f 0x21f244dc0231135 0x8c3a4487d8046 0x19de01186768e93))) (q (q (w 0x6fa224c0230891 0x8c46d41bf8046 0x14ee011853a91b7 0x942437c02310dd) (w 0x8c1eb42518046 0x2eee0118bba87af 0x17ea0b4c02302d1 0x8c52b45fb8046)) (q (w 0x29f60118a7c94af 0x2e209ec0230279 0x8c15a40b98046 0x1b4e01186d2856b) (w 0x2d4a581c0231605 0x90c1b440238046 0xb3c3428325061e 0x1a5438182e705ca))))) (q (q (q (q (w 0x2d4e4d088d2861f 0xb72600c97b0df1 0x15145584c0585d2 0xca43274ab18cce) (w 0x234445088ce980f 0x21244c585f09823 0x15d44d3498b90a6 0x298e0358a629827)) (q (w 0x13d4509c4531425 0xb744c2867b0646 0x1d8433d4c1d8ed2 0x19a44614c219192) (w 0x30a646988c9184b 0xba4618c29f169d 0x30d6279867a9867 0xf0c21d4c379162))) (q (q (w 0x115c45587e1074a 0x22ea61cc43f0cd2 0x140c4578a1313e6 0x19ec4c282f109f6) (w 0x22cc45e82dd133e 0x229c19388a910ba 0x22ea61dc81d0376 0xbbc509843f06ee)) (q (w 0x22cc16e899f130a 0x6ec19388a910ba 0x2074453850309e6 0x66c61d84c10ffe) (w 0x4d408f8b3485df 0x266c35783670e7a 0xbbc2fa87570e06 0x6ec61d84c10ffe)))) (q (q (q (w 0x66c453881d064e 0x47e45f80011162 0x22c42ad81bb05b9 0xc9c45a8c0d12da) (w 0xbbe0cd88a7103a 0x2074357c1bb0cd9 0x47e45882ef023e 0x22ea177c37916b1)) (q (w 0x2bac5d6473d8cd2 0x2d665da8b0c95d7 0x18e41da86090951 0x181434585731582) (w 0x16842ce82770486 0x2aa419083cd06d2 0xdec24e84930cba 0x1cdc4bd87af087e))) (q (q (w 0xbd43338abb09ba 0x96279802505e2 0x28fc2ce87130f21 0xe0c63e83cd077e) (w 0x2aec5ac8025175a 0x151c5b486670e06 0x2ffc63585b51172 0x217445988bd1712)) (q (w 0x47c02088b51152 0x207427d88af09e6 0x2b0a012c53f087e 0xf340b083c10f22) (w 0x317445a8bad0706 0x1e421e0c5471172 0x1674171827711be 0x16d416e8369079a)))))) (q (q (q (q (q (w 0x124c53583211552 0x2aec1e0837b0702 0x22e44bd86670df2 0x22d462e8b65179e) (w 0x1e4443a4381823e 0x10643b28b85116e 0x1044598b590f9a 0x22ac31a88bb023e)) (q (w 0x16861bb8c768783 0x111438787730781 0x22a445983811156 0x942d085030a0e) (w 0x22bc29f843f1176 0x22d4279881d09f6 0x197c1908742804b 0xf342ce85b50bd2))) (q (q (w 0xdec0b08bad0f22 0x31742f188b51792 0x199c55d85471172 0x1a2c19987428703) (w 0x27c17a82f11426 0x31745b28381117a 0x19ac22988ab1582 0x2174459853f004a)) (q (w 0x13cc08f88b51152 0x207427d88af0a06 0xdfc1f48bac804b 0x6ec1368024823f) (w 0x144c5d64025903a 0x19ea136c37f07d2 0x22c4012881d0376 0x207435788b0804b)))) (q (q (q (w 0x261a012c025117e 0x1f32199c8bd0ab6 0x22fa1c0c20313f2 0x22f43be855b130e) (w 0x127c24280e3181a 0x5ec20880c50706 0x940ad88b502fa 0x291c43e40c58926)) (q (w 0x104460640e38082 0x22fc5e181790666 0x124c06283430676 0x56c45a8a011082) (w 0x6ac0718c35004a 0x940ad88b10ffe 0x18e430088ba818b 0x1a4457081b10e86))) (q (q (w 0x1ebc1908343117e 0x10444bd88b902fa 0x22f420583e9081e 0x12fc260851518c6) (w 0x56c45888b512da 0x22fa071c0c5004a 0xf2c3db812f1746 0x124c24284c701ae)) (q (w 0x21f427980e71082 0x940ad88b10cf6 0x6c40bec8bd0082 0xf0607180c51162) (w 0x318c24284110b8d 0x13142618adf0a2a 0x31407183c1179e 0x31601288b502b6))))) (q (q (q (q (w 0x197c1ed85cf1171 0x13cc5cc84d70cfa 0x1eec33d83b5117e 0x22cc5e781b112e6) (w 0x22c445a88a910ba 0x13743a0897b0e9a 0x6440238c5681c7 0xed45cc867d0282)) (q (w 0x3dc07e80670cf6 0x13743a086930702 0x38c45e81b10783 0x3f407b87370d9e) (w 0x10423a838109ba 0x22c4454885d1166 0x22c2071c8af107a 0x4ac05343cb8362))) (q (q (w 0x3040c083c30257 0x2d1445587e100ca 0x135c21588bb0cd6 0x19ec45f843f09e6) (w 0x270c1e587bb00ce 0x25b426088bd09ba 0x22c401288b501c6 0x2f62060c8af107a)) (q (w 0xdfc177806506de 0x127c3be40e38686 0x14d407384ce8787 0xe5c1e1817b0262) (w 0x314265834301b6 0xe0c45887ff0356 0x24401280e3116a 0x941a1865d093a)))) (q (q (q (w 0x38c60640db89e6 0x9445a84f301b6 0x22bc3ff8a2f0082 0x6ac33d88b1018a) (w 0x2f6206dc8b10ffe 0x146c32f836f0836 0x38e1a18c0d0972 0x24416481ef00a1)) (q (w 0x38c1778c370cba 0x9445a834301b6 0x1ffc51780410356 0x14645880c5115e) (w 0x6ac02887bb117d 0x31445780c10ffe 0x30da028c83d1162 0x30641e88b10362))) (q (q (w 0x177c5fe85430f29 0x1a2c38a87110916 0x22ac1b483250d76 0x25fc33585eb116e) (w 0x22a442e88b31176 0x25ec3a686f9114e 0x19ec20284dd0e6e 0xbd417883b91162)) (q (w 0xda2062c8bd0c6e 0x114c50987111726 0x182c59088ae81b7 0xc941d183110286) (w 0x285c4b640e3845a 0x1ac07387e5032a 0x269456988ab0d9e 0x143422283b509a2))))))) (q (q (q (q (q (q (w 0x1afc34587470e22 0x22ec55088b901c6 0x187430d88bf01b6 0x156c17882f50c32) (w 0x2174459863f0c72 0x940b588b51152 0x1ebc37c88bd114e 0x292c26e87370d26)) (q (w 0x2aec5b486950f9a 0x19ec202843f0cce 0x6c44bd874d12e6 0x1da2071c8b1107a) (w 0x18dc3888325168e 0xb4630e861f05a2 0x15742ef89b90f21 0x2a745f5848b117e))) (q (q (w 0x1aec345876f0e22 0x22c4454885d1166 0xdbe2f1897b0f5e 0xdbc1928ac706d1) (w 0x260417882f5018a 0x38c2b983b905a2 0x25cc33d843f080a 0x25ec37c874d0362)) (q (w 0x22a442e88b3117a 0x144453883d1162 0x180c45d40518182 0x22c44c2843f0cd2) (w 0x29c03081048183 0xd5c44540e3833e 0x171c42f436f9406 0x27403d8081029a)))) (q (q (q (w 0x204092819e8103 0x2740b988a4813b 0x894097409d916a 0xd141a38105099a) (w 0x29404e81810c62 0x5d4452409d8102 0x2740308105033e 0xb12040c8b50102)) (q (w 0x414097865d044a 0x38c030817102ea 0x20604080ad014e 0x20604080871115) (w 0x5345788b010999 0x2060408033006e 0x1da2043cc0106c9 0x13e44c1409d85c6))) (q (q (w 0x41621f853881c7 0x942092c2870001 0x17d4303880905d2 0x16442898adb179e) (w 0x7c42eb84f3140a 0x2d20a6c97b0e9a 0x6dc0a640b588ce 0x7c45028591016a)) (q (w 0x19220a6c5170bae 0x9642ff814d0c82 0x5362eb814d0cbe 0xb740b8c1bb1191) (w 0x225a0b9c81f0ec6 0xb74541818506ae 0x18bc190818d04b2 0x5d65b486eb029a))))) (q (q (q (q (w 0xbac47d81351145 0xb2c0c6800102ea 0x53431783470642 0xd0419082cb02e6) (w 0x5360a6862f068e 0x18ba0b9c29f0891 0x2d243034175868e 0x126c5c483830792)) (q (w 0x19242eb81f115b6 0x1662162c1ef0122 0x6ca1b2c1ef0682 0x6dc398846512da) (w 0x18bc1a385d703e2 0x5c440f42c5858a 0xe5e6308b8082e3 0x8f205ac5910169))) (q (q (w 0x175c0f880b517f6 0x8f428d8bce816b 0x7c41cb80b5037a 0xa1c51a40b5858a) (w 0x2762162c1e9112a 0x1043e6867b13f2 0x13cc28d8c0d179e 0x5340f882cb047a)) (q (w 0x20fa1cbc175016a 0xeda1e1ca6107ce 0x1a2c3d387750d7a 0xf2e17282e70d7e) (w 0x94416e83210941 0x178c46588610796 0x2d42eb82410c8e 0x66c3e68a4b0eca)))) (q (q (q (w 0x7c419e8c7687b7 0x190449283f2867b 0x175c09284a08817 0x18d41ed87f70682) (w 0xb721edc549067a 0x18bc1b287630642 0x94425044118bae 0x102128c3410bae)) (q (w 0x263c512841b8982 0x102c474442b9216 0x944174880b0856 0xd0432f865b09e6) (w 0xcf41ed88cf126a 0x175c0f882cb0822 0x9462a4814d016a 0x2cfc41683270319))) (q (q (w 0x2a640cc83ca8683 0x4e40eb822b120e 0x1f4c50a831105d6 0x90432385e3064e) (w 0x1c0c14f8549016a 0x292c3b28b690d2a 0xe5c12883410f9a 0x15144174139829a)) (q (w 0x186419e83bc8333 0xf2a19ec5d70cb6 0xb7454c82eb0332 0x20a419e832104aa) (w 0x292c1a08139102e 0x94414f87cd0eca 0x90432385e30a92 0x4e60a68397016a)))))) (q (q (q (q (q (w 0x18bc30c8bb70589 0xbe20ccc5d70cb6 0xbac16e42518d6e 0xc844e98a1517c2) (w 0x2d4165829f0332 0x2da434a8139072e 0x197a0ccc7cd1496 0x274c2a38b7f01b2)) (q (w 0x175c0f882c50b0e 0x13cc29e88c881b3 0x270c31d86190cb2 0xd9c37e870112ca) (w 0x17fc2b988d50ec6 0x18ec4b3836684ab 0x10fc0cc825485f3 0xd9419082591652))) (q (q (w 0xb2c09c80d90c5e 0xe5c05a814d0bae 0x36617582f8816b 0xb4a09cc74d0a79) (w 0x20f20ccc2d51546 0x95645388af11b6 0x137439b87410a51 0x2e841c184bf090e)) (q (w 0x145c28c84f3108a 0x2f1a12ccb810a36 0x2cec423807108ea 0x13cc42284bf090e) (w 0x146428d83830a2e 0x1c642682591702 0x211212cc6eb16d1 0xc8450742f998c2)))) (q (q (q (w 0xfcc4dc851c867b 0x1dcc5f5434195b6 0x18e41dc870f06cb 0x2614202850112ca) (w 0x22f4348867b0f9a 0x22a4459855d0d8a 0x22ec32388b106de 0x10fc4c243978a8e)) (q (w 0xf6e458836f077b 0xf6c0428c3f10bd 0x2d744c284570fc2 0x9445a83830926) (w 0xdbc458867b09e6 0x167411783dc810b 0x21445b87911562 0xe0c2498841114e))) (q (q (w 0x22e42db84d1004a 0x1de427988b516ca 0x114c50687190236 0x261433d84050a02) (w 0x22cc458841d06de 0x2e442ce40859152 0x22e445b87911562 0x283445d87190b6e)) (q (w 0xdec1d98161177e 0x22ac32388a91166 0x2832205c5471172 0xe2c1c9883d15fa) (w 0x1e445658561012a 0x26cc2b9858713da 0x22ec420888b114e 0x102c1c180850926))))) (q (q (q (q (w 0x217445988ab16ca 0x13cc1ed80251152 0x1f343b28985080a 0x1374349811b0ef2) (w 0x2f3c3ff8c0d0082 0x19ec2808647116a 0xdbc45887bb115e 0x1ab40a881e0810b)) (q (w 0x9445a88b70e9e 0x9dc04e40958082 0x124c04a8b171592 0x30341ed8383093a) (w 0x1eec45788b5179e 0x2614042844b1176 0x222a04ac8b106de 0xacc356438b90d6))) (q (q (w 0x22dc53f874f08de 0x22ec3f080950716 0x22bc042844b089a 0x19ec27980250f76) (w 0x27e4458836f130a 0x2f3c60680410f9a 0x11c43a24085916a 0x22cc45b8a7f12e2)) (q (w 0x31dc2a38bb91152 0x107422584451176 0x1014458802502d6 0x22d46068041179e) (w 0x18ac5644095917e 0x1ec41b584cd05c6 0x161c2a38277150e 0x22d463b8b1704ba)))) (q (q (q (w 0x22fc4bd86f907b6 0x1c5a159c36f010a 0x28bc170883d070a 0x23d41c5cb65115e) (w 0xacc45d84570fc2 0x303402084f307b6 0x22fc45a8bcf0ffe 0x27e404280951156)) (q (w 0x22c433d89850f9a 0xf6c1c542b386de 0x2f3c3ff8c0d0082 0x21404a88ab116a) (w 0x19ec4c287cd13f2 0xf21c5c36f1162 0x177a01ec8b509a2 0xac21c9c471091e))) (q (q (w 0xe4c3a2870f08ea 0x115c3f0838b0f22 0x5ac45488b308a6 0x261433d8405004a) (w 0x1f3452588b106de 0x22d460680410c6a 0xf92158c2b3010a 0xe4c3a2838b8772)) (q (w 0x22ec63b803d0f22 0x22ac15988b70562 0x10404288bf012a 0x22d445488b3181a) (w 0x10141ed802502d6 0x22c41b789850cf6 0xf63e6876513f2 0x11dc40c81bf0549)))))))) (q (q (q (q (q (q (q (w 0x177c3098639055a 0x1c3c34889870db6 0x1e441c9838b0e8a 0x22a442e88b3116e) (w 0x19ec202802502d6 0x2594458836f130a 0x282c3e68a4b0eca 0x21645c88bd0236)) (q (w 0x1dcc5f58af315c1 0x18e41dc821d0e1e 0x22cc2808691130e 0x101445888a910ba) (w 0xfe40204095917a 0x13442ae88ab135e 0x86c10e8768855b 0x15741b7844b0b06))) (q (q (w 0xac61bb89f2843b 0x169c45e86910c71 0xe5c3b9828d043a 0x22cc15888bf152e) (w 0x259433d84f31152 0x11343f0843f0f9a 0xdbc33488bb130a 0x1a441b2421d9162)) (q (w 0x22f445488b3152e 0xe0c6058b588563 0xf415887450912 0x10742ae8547043a) (w 0x22bc45a88a91166 0x2594279802502d6 0x22ec33d84050f9a 0x22c41b789850cd2)))) (q (q (q (w 0x88c139802c843b 0xe9462886650876 0x122c53b8bea8447 0x1c1415642b3891e) (w 0x1041598745141a 0x25944fc84050446 0x19ec3e6898507b6 0x15743238c770a8e)) (q (w 0x22d41b788a91166 0x22ac458802502d6 0x259415842ad8bc6 0xab445f867b0f9a) (w 0x22c41b7855d0bc6 0x25445c42ad917a 0x15743dd88af16ca 0x261433d88ab116a))) (q (q (w 0x1f344b288b106de 0x31431c4095807a 0x22bc3a2817d091e 0x25940b588a91166) (w 0x27c22984050f9a 0x115c3f084cb0396 0x22f433d8025130a 0x3161b788b11176)) (q (w 0x10406283fb1731 0x27e433d88a91166 0xdbc4c284530f9a 0x2e62062c8b11176) (w 0x22bc07681410cfa 0x20f45b28a3b0322 0x1ffc2a380b100d6 0x2d8461c843b0e2e))))) (q (q (q (q (w 0x25406283a512da 0x1a4c22b84530fc2 0x13744c283db007a 0x2174459855d0cf6) (w 0x22c445a836f1152 0x22ba062c8bb1156 0x133417083450c5a 0x1f8411189010082)) (q (w 0x11541da854702ea 0x22fc1568c770766 0xf404a80c513f2 0x22ac3e6898507b6) (w 0x22c401288b506de 0x8742228984812b 0x31604a88b106de 0x111463b82b1117d))) (q (q (w 0x261401e80c512ca 0x1574268867b0f9a 0x25445888b506de 0x51418b40c58bc6) (w 0x794081822d0546 0x22e45cc870f0d42 0xb8463b801f076a 0x36c02088bb0702)) (q (w 0xbdc17a82f112da 0x22a442e88b30ab6 0x13dc27a8985116a 0x46c37787cd13f2) (w 0x60c45e897b0df2 0x1eec45f8351114e 0xdbc458867b007a 0xee416840db915e)))) (q (q (q (w 0x22cc06d89e91302 0x13dc4c288a910ba 0xf41a888a7117a 0x22bc1b788b10cf6) (w 0x40e1e086ce81b7 0x92c1dc82d10671 0x22044f489810436 0x25b43ff855b17da)) (q (w 0x36c41e81030082 0x13dc4fc86f9117a 0x25ec4c2803d0f76 0x22cc457867b0f9a) (w 0x22d41b788a910ba 0x36e458802502d6 0x29bc4f483b90e89 0x22a445983330ab6))) (q (q (w 0x1f344b2802502d6 0x22c433d8985080a 0x25b4081c8bd06de 0xf406d84d1116a) (w 0x5d601e8050828b 0x21604a8b650109 0x72c3f0844d1156 0x51402084cb02ea)) (q (w 0x36c2688025116a 0xf4458836f130a 0x22d420e8084812b 0x21601e80db09a2) (w 0x31445b89d509d9 0x21445586691176 0x13cc45a896d0082 0x27e41b788b10cf6)))))) (q (q (q (q (q (w 0x25401281510f9a 0x134401e810301b6 0x204028403d81b6 0xbbc012851b0396) (w 0xa440604081807a 0x175432f8345099a 0xdbc22588bb047a 0xf4012851b1162)) (q (w 0x25614685a6810b 0x217a060c34f1115 0x136c062c15502b2 0x1f8414681cb14aa) (w 0x13cc334844d1176 0xdbc4c2843f0cf6 0x1c4407e86b481b7 0x140422a84ad0322))) (q (q (w 0x22fc3f0838500d6 0x271c4b084350872 0x22cc06d88ab07c6 0xff401288a910ba) (w 0x304453883d1116 0xf41bf83790992 0x1a4c3e689f90cf6 0x1044c2843f09ba)) (q (w 0x315a081c8b106de 0x7c07b8a0d0efe 0x236c27a8143076a 0x40c45786cf0702) (w 0x46c4c289f90e76 0x22cc020867b0f9a 0x22c41b788a910ba 0x229c41e803d07fa)))) (q (q (q (w 0x17dc45c401f8182 0xc5c270895f0c1e 0x11402387e11156 0x1bbc0a1806d00ea) (w 0x236c035811b0e76 0x114434e410386de 0x40c344867d14ae 0x2b4c27a80ed01d2)) (q (w 0x22cc33d898511b6 0x22c41b788a910ba 0x304453883d007a 0x3b600f84c10ffe) (w 0x214344853b117d 0x3a44558bcb00ea 0x6440c780131392 0x21744598131018a))) (q (q (w 0x222c01e80251152 0x7c26087ff107a 0xdbc4c280ed115e 0x1a4c4bd874d1162) (w 0x103c631408589ba 0x3a61bc828d0c06 0x19a445583e312c1 0x22d41b780e91176)) (q (w 0xf8c616843481d3 0x3a43f0844d1156 0x14544c2843f010a 0xdbc00f80ed115e) (w 0x222c01e88b1004a 0x3142588c80803f 0xf8c4e484350872 0x36c02888ab024e))))) (q (q (q (q (w 0xbbc5c4888b004a 0x10fc33d84f3007a 0x22c41b7801f130a 0x20421c8bca804b) (w 0x236c0358985087e 0x22fc06088a7107a 0x22c401288af0f76 0x19f2028c36f003e)) (q (w 0x1f841e684510172 0x5c45f808100a2 0x2b4c3dd810309ea 0x261401288af11b6) (w 0x304453801f0cf6 0x22a442e88b3107a 0xd5c01e88b106de 0xafc153401f9116))) (q (q (w 0x22ac39e88b0804b 0x292c3e6403d86de 0x20623a852280a3 0xd9a042c8fd123d) (w 0x1c342e140c185d6 0x192c22440c583ea 0xa7c23a818d17ee 0x3a658d896281b7)) (q (w 0x3b606089c50be9 0x18ea081c5b71561 0xd4c45a41278afa 0x5d628b8348828b) (w 0xd3449789bf130d 0x7cc0f881ed1112 0x284190808682fb 0x9dc0f881ed0526)))) (q (q (q (w 0x152c415834f02b6 0x17f4113812d05c6 0xd340be8301147a 0x222448b85590aae) (w 0x21e0f981f103da 0x10fc07183511099 0x245c2ac85570bfa 0x7cc0f881ed1112)) (q (w 0xdaa043c0871212 0xb8c0cb40a1938a 0x1fac0e1899282b7 0x245c1138277051a) (w 0x7cc0f881ed1112 0x21e0008087119a 0xa343f581c30e85 0x245c000822704ee))) (q (q (w 0x27a043c087067a 0x5d44fb417d85d6 0x5d60f881f3141e 0x245a0cbc3571099) (w 0x24bc043892b013e 0xb2c0f681f3137e 0x1304180408783e2 0x65c0a282cb010e)) (q (w 0x3fc2cb408791f2 0x27dc27983570e66 0x245c0f881f303da 0x24241a988b5032e) (w 0x21e000808702ea 0x56a0a2c1970001 0x22d40a289f50182 0x21c444832916f6))))))) (q (q (q (q (q (q (w 0x7c4466897b0df2 0x41a781f303da 0x51637b89de810f 0x306a0adc43109b9) (w 0x9dc3a141758396 0xa7c44c419784ea 0x1d2c43185450f9a 0x7c610581ed8ee2)) (q (w 0x7ce29f8a09095d 0x78c42f835103e1 0x82e043838283e3 0x25b210ec087129d) (w 0x21c56d4223810e 0x9d60438a04844f 0x3a156c087164d 0x21c006400f810e))) (q (q (w 0xace0438bcc801b 0x2f22168c0871819 0x21c63b42ef810e 0xc060438c2285ef) (w 0x2f3a18ec0870639 0x21c2724333810e 0xcf60438bfa8673 0x6521b2c0870bc9)) (q (w 0x21c0644195810e 0x78604381e08193 0x7321c1c0871551 0x21c0da41cd810e) (w 0xe2e0438a8a836b 0x28aa1c9c08715b1 0x21c6314397810e 0xf060438aec8767)))) (q (q (q (w 0x1ee21edc0871889 0x21c13343e5810e 0xfee0438c2e84cf 0x94a1fec0871659) (w 0x21c4cc4253810e 0x103e043845e8817 0x22208c0870eb9 0x21c3ef4009810e)) (q (w 0x13e043804e8857 0x190a1f9c08707e5 0x21c2b34431810e 0x112604389a8886b) (w 0x2cba0b6c08702d9 0x21c0164451810e 0x117e0438b7e805b 0x179a233c0871779))) (q (q (w 0x21c32b4485810e 0x12760438b648937 0xbea24fc08716b5 0x21c1a042fb810e) (w 0x4841dd8122810f 0x1f641b44121880a 0xeee63882d08683 0x1286180815502f5)) (q (w 0xca44fa8abf0211 0x9dc19082fa895f 0x12c6175836b0182 0xc8419e809701b1) (w 0x17fc17d8bdd0ae6 0x2f041e040978b92 0x2a9a1e0c3a507de 0xdc6028837106e6))))) (q (q (q (q (w 0x2ffa1b9c0ff02b5 0x131e2e482f718e2 0x199a1b8c3711181 0xd3c44744c9931a) (w 0x143c177437186e2 0xe7e1cf811a8997 0x13b2266c3270af1 0x278a156c3e9055a)) (q (w 0xd4c45444cf844e 0x6421b8c88f06e2 0x180a26bc0750282 0x3bc29a44db87ca) (w 0x63a272c8091092 0x6b43b444f79362 0x254c1b541ad8502 0x187c34645078322))) (q (q (w 0x2ae2286c63f0c7a 0x143e5d983ef178a 0x82a28cc4830671 0x33c0b3451d88fa) (w 0x11f41c1416789de 0x2b4c48245298416 0x12aa29cc67b1192 0x28432a454b9466)) (q (w 0x1ef402040a18386 0x234a1d2c385074a 0x251445d894314be 0x15661a888528aaf) (w 0x18e22adc0e70329 0x2dd444845678af6 0x76c2b288768af3 0xe6c5cc456583aa)))) (q (q (q (w 0x19ec349844509ae 0x15f61b884dd130a 0x2caa0b6c57902d9 0x27fc0c7457986e2) (w 0xf241d042d585aa 0x160e2608b608743 0xe422c8cb5305b9 0x286a1c8c85316a6)) (q (w 0x1e9432988ff0982 0x1bc44c486930df2 0xe4440781a5099a 0x20c40ae88530262) (w 0x58c469829f02aa 0x2c8c60f41639176 0x1a4c14d8243042e 0x1cb41d1859112b2))) (q (q (w 0x24a443f84dd0a6a 0x2d4c41888d310a6 0x58a1c8c371034a 0xce20b1c00106a6) (w 0x2e2c5a94115822a 0x22ec2ab80ed0b23 0x250c2fa87570e06 0x1d24211898481db)) (q (w 0x1b922ccca3b0aaf 0x11b4276891d09e6 0x1fc4476835710a6 0x9e413e89ce8b43) (w 0xca433a838712f2 0x251448e80ff00e6 0x16840e28b8b10a6 0x1c3f88a790342)))))) (q (q (q (q (q (w 0x234c0b1892910fe 0x7161b888bb11da 0x6840e5832f1061 0x20c40d2832e8397) (w 0x4bc01c84a1065f 0x31c06182950396 0xe642980070016 0x69448e84f301d9)) (q (w 0x7345c584ed098a 0x214c07f8039128a 0x30c0b181c506ae 0x344003800b018e) (w 0x7ac01288bb11a6 0x415382bd0556 0x78201cc8ff16f6 0x2d444a186450792))) (q (q (w 0x203c068829502c6 0xaf447f80391176 0xe60008353054e 0x2c061c0c70671) (w 0x4be0b180d1000e 0x31c0b183390071 0xe606880070016 0xb6453981fb0d0d)) (q (w 0x31e1b880ff16f2 0x184c1ab885301d6 0x8b43cd868f0002 0x151408d87cd045e) (w 0x21fc0588937118a 0x2b3c49e88d3052a 0x34427883cd11fe 0xcbc42941a582c6)))) (q (q (q (w 0x24740d880ec838b 0x234c0e2830102c2 0x214c07f84ed09e6 0x3b647f8b7b1176) (w 0x276c2368a1b09ed 0x25145c585dd0b22 0xd5c42980ff01da 0x22ec01282a70002)) (q (w 0x151c14a81a516f6 0x3440b18039159e 0x214a012c12f11fe 0x298c29840398362) (w 0x1a4c48e80390a7a 0xe627988531386 0x22ec42980ff1811 0xe1401c40d191fe))) (q (q (w 0x22ec47f8ab701a2 0xe423784328073 0x23fc45d88530e6e 0x11b41c8403986a2) (w 0x3b62b6893681a3 0x3b2097c4e30191 0x10ec2a281f7078e 0x1a3c1c2861705b2)) (q (w 0x46c3e6815b0f36 0x120c47f846f01fe 0x151c49e835710a6 0x82c07581630892) (w 0x234a076c48107c6 0x22ec0adc29f069e 0x13bc03580ed06a6 0x6960b1806b025e))))) (q (q (q (q (w 0x58c09780ed09dd 0x28ea075c0eb02b6 0x3ac04581a516fa 0x214c1a988bb01fe) (w 0x424188ff06ae 0x11244118af681d7 0x4be377811a81db 0x28ea0adc30109d9)) (q (w 0x1a3c16c8019174a 0xb9434283630f9a 0x214c494887f05ce 0xa7c618837111a6) (w 0x234c567893d045a 0x39c09783130622 0x25141948c61053e 0x234c0b180eb1716))) (q (q (w 0x3bc0d48786825f 0x961608024834b 0x203c0d2c2e90349 0x234c09780d301ae) (w 0xb2c0128c6110a6 0x58c0758b8b128a 0x34e0588c6101a2 0x34c097cb7b1175)) (q (w 0xe20d4c34f01a7 0xe626e80d3069a 0xc841a88a6510a5 0x203c4bd86f91176) (w 0x34c56f834d0446 0x71601c80eb02c6 0x8ac0e280c3063d 0x23449b85450bee)))) (q (q (q (w 0x13c41e681a90072 0x24f42a380d3069a 0x2c00380eb159e 0x2dec012403982c6) (w 0x1bbc26640258336 0x6c42cc408d8d66 0x3fc01c891d11da 0x2cd2061c85311fe)) (q (w 0x30c097408d811a 0x58c00581148187 0x56a069c0c30906 0x20c41768943097a) (w 0x203c07781a3169e 0xa7c26e869310a6 0x35c06840eb9176 0x2c406980eb020e))) (q (q (w 0x940cd88d302c6 0x9663080c30906 0x2260e48089033d 0xb52058c0ff0701) (w 0x30e469876b053e 0x2792068c0ff09ed 0x342069c3d517c6 0x1162068c8bb1436)) (q (w 0xe6c39384d700da 0xdc427a8b990e16 0x4561b8868281d7 0x1a1a001c3710005) (w 0xdc4344412f86e2 0x58e1b8874482b7 0x1c420d1c3711419 0xdc436041a986e2))))))))) (q (q (q (q (q (q (q (q (w 0x7261b8867c838b 0x1b520e5c3710d01 0xdc435a41e186e2 0xa9e1b88a96852b) (w 0xe6a15ec3711539 0xdc41b142c186e2 0xd2e1b8834a865f 0xc52135c37104d5)) (q (w 0xdc414b431586e2 0x2ce1b880b2852f 0x110a12bc37104ad 0xdc434e436386e2) (w 0xe461b88a12870f 0x17ea1cdc3710a75 0xdc44aa43c786e2 0x110e1b88b028793))) (q (q (w 0x2bca0a5c3710295 0xdc45cc448186e2 0x13161b8857e8943 0x482271c3711839) (w 0x6c42ac412186e2 0x23c3aa4371923a 0xc1618287e489db 0x4da017c34f005d)) (q (w 0x69c44d41378306 0x13de09a83a2834f 0x13c55e83af0cbd 0x25441c1827508fa) (w 0x2dec02c8159069e 0x23c00283f10f6a 0xdbc4598314875f 0xa6c151883d1172)))) (q (q (q (w 0x83c396818d03b2 0x140fb820d1822 0x15242088197070a 0xebc19b81310ea2) (w 0x2dec02c8b81069e 0x57c04783f10f6a 0x23c1f880c902b2 0x1e6452389fc832f)) (q (w 0x124c11389ca83b3 0x22fc16f87e0841b 0x83e45d88b9114e 0x83c07f89fb0f49) (w 0x104c274846f1616 0x2544106820b0816 0x10e421f8751070a 0x23c0cb8b7b0082))) (q (q (w 0x57c5c0813107e2 0x83e0b28159066e 0x2544107845115d5 0x1404781970cfe) (w 0x271c177420f87e2 0x83c13a8aea85bf 0x65c1f8808f12a2 0x294401d81d8841f)) (q (w 0x197c5f3834903d2 0x2544027840b157a 0xee020811d0872 0xee01d837f0f51) (w 0x7cc027c9fd1091 0xb0c0f58a790d5a 0x125c24c865d175e 0xec03f838b039e))))) (q (q (q (q (w 0x25441c1827508de 0x10e421f8751070a 0x59409883f1011e 0x2e04002800b023a) (w 0x104107815902be 0xe2a002cb7b032e 0xfc40478439041a 0x10458c804e8077)) (q (w 0x1fe4c88676809f 0x3fc45c80e9117d 0x104027807f01a2 0x22fc37088b0809f) (w 0xdcc45c88a7103a 0x11bc41c833701a2 0xec02784f309d2 0xe141078005066e))) (q (q (w 0x23c21c843f0ea2 0x2dec0cb804107e2 0x57c5c081650262 0x105424e400582b2) (w 0x23c21c80050b5e 0x23c064805907e2 0x297c49f400587e2 0xee4a088b911a2)) (q (w 0x14c421f86b10271 0x14000404f81da 0x1455a8b6c800b 0x166067800503c6) (w 0x1fe42b81b11241 0x28ca047c4c9134d 0x18f2068c3b5080a 0x1a12076c2eb0f86)))) (q (q (q (w 0x1d0c3b4833505ea 0x4764bd86f90d72 0xaea09cc3d9094d 0xbc431280d50532) (w 0x72c0e286bb0646 0x2d0206ac1fd0d92 0x234c19186850582 0xc4a0b2c87f1252)) (q (w 0x14d20cbc3110092 0xda20e2c72d059e 0x292c1e541cf8dda 0x1da42a28325131a) (w 0x264c3a186670f9a 0x21fc494893d150a 0xba407780c283b3 0x39c0ca87e483d3))) (q (q (w 0x234c14f80c31382 0x11451141eb8ed6 0x1e0446d832503e7 0xb94173829f0e5a) (w 0x8bc3bd8296841b 0x1e0446d86f90dd6 0x764107c97b16d2 0x24f443f8929126e)) (q (w 0x23b410782568533 0x21fc49482990b06 0xb72107c547127a 0x203c487820f064a) (w 0x1f9406180fb03d2 0x234c14f876b1382 0x83e26087e48187 0xaee3b5852f0f4a)))))) (q (q (q (q (q (w 0x7a615d81e9101d 0x14fc00a81410241 0x48c0c789750bea 0x6ac35286931386) (w 0x724342401581de 0x2ae41f780588243 0x5060d8883e8247 0x63e03183470301)) (q (w 0x13720d5c4f90e65 0xfd215dc38d0922 0x31a445d42398472 0x13cc32f88d88587) (w 0xd263a6866a8627 0x3921a7c5a705a1 0xb52072c5870f26 0xbb6176837381de))) (q (q (w 0xbb21bfc045070d 0x26d406042ed853e 0xb0425043af942a 0x1a4c4e184d70a4a) (w 0xfc627c88871262 0x260a1fac68d0c75 0x1c8c22084290802 0x1dc295440189ba)) (q (w 0x14d40c880eb0322 0x104627c82b681d7 0x1104222844b01d5 0x3ae26e87410d26) (w 0xc8c19282110505 0x10a60608a85135a 0x2b3a142c2850e3d 0xf9a23ec48302aa)))) (q (q (q (w 0x63c007425984b2 0x50c582418f81ae 0x124e1f583b28923 0x29224cc2a703c9) (w 0xc02052c0ad082e 0x20c00040ad86fa 0x6841118065014e 0x20e38f80331702)) (q (w 0x23221becb8f1231 0x318404141418282 0x1c7a041cc61108a 0xcc42244a798c2) (w 0x265a019cc61094e 0xeac052837d04ee 0xcc21f81a10056 0x2e9c11184c10fba))) (q (q (w 0x1c7c42284bb07ca 0x12da015cc610106 0xce6308845021e 0x15d433883610761) (w 0x13043ee843f014b 0x211425d83e5174e 0x132663080830e3e 0xdf430d81190bbd)) (q (w 0x11bc32c807f0992 0x1f74113802b0066 0xf9411184150982 0x20c38f88450976) (w 0x12ec2608bd518c2 0x2f6a015cc61108a 0x2804052837d0756 0x1f74087843f000e))))) (q (q (q (q (w 0xf945d3821d0982 0x20c113871f0976 0x1e63088451702 0x11bc1b781730ec5) (w 0xeac2b780330412 0x29431c837d0ae6 0x1fc3d789870c36 0x1c048866312f6)) (q (w 0x2e9c015818101be 0x1f741f28417082a 0x89c26084bb0446 0x10fc4228b810e3e) (w 0x1e0d08c610106 0xae241815509d5 0x1c01587fb0289 0x2b442240339702))) (q (q (w 0x1fa019cb810066 0x2e04241815513b6 0x2461f582228107 0x21140038083028a) (w 0x24442240838066 0x5ec15f825e8123 0x35c2418107015a 0x1c0d08091028a)) (q (w 0x2463238b81108a 0x2440ac81550289 0x1c5c080330106 0x44c0ae85188067) (w 0x88c60181f08107 0x10b424a83850eaa 0x7b2048c35503c6 0xf341d984e70b82)))) (q (q (q (w 0x77426e87230122 0xce4433806b08de 0x45c1ab8089033e 0x7041b780110ffa) (w 0x277c0f183550386 0xcc0d08083000e 0x15c25f83b28023 0x15e0d0810d033e)) (q (w 0x6f40a780e71865 0x1f2c1aa836f0ffa 0x46019801100ae 0x67c03d875913bd) (w 0x440d981b7021a 0xcc0d08083000e 0x5443ac84608023 0xcc041801102be))) (q (q (w 0x6341b74011800e 0x15e19487c08067 0x1ee0c6835d1861 0x20e1a383450019) (w 0xd8427e88710989 0x1484381878d0f7e 0x2da44bd89870f82 0xca430d8ba7088e)) (q (w 0x10543ee8bff00fe 0x12ec11184c107ca 0x50438f8845044e 0x31845c380111742) (w 0x130401187dc8113 0x3840ba4023908a 0x8e19480228123 0x211438f845d0445))))))) (q (q (q (q (q (q (w 0x2044c08918c2 0xbc00040a58116 0x2b630d8c06805f 0xdba083c68b0351) (w 0x8e03f83530046 0x1fc26080570fb9 0x13cc630833d0282 0x41a98032821b)) (q (w 0x60409883210282 0x82c086806502f2 0x12ec63081a1097e 0x2e04630871f01ae) (w 0x14c095403398c2 0x2e040d081af0302 0x13cc02b40538e3e 0x224029833d00fe))) (q (q (w 0x1f740088141097e 0xcc0a280610982 0x318438f8b81000e 0x51403e800080a7) (w 0x318438f80070066 0x20c011800080fb 0x14c03e80a7006e 0x5045d0814500c2)) (q (w 0x6840198b810e3e 0x2246308011000e 0x5da008cc61108a 0xc7a011c0df0676) (w 0x8dc019c34d0552 0xcfc3e7814502ae 0x1c0d081ef00c6 0x1c7c5c088450022)))) (q (q (q (w 0x44011803280a7 0xd3400840338342 0x18e14880ae80c3 0x16d42088437130d) (w 0x2f4c24983ed1742 0x184031837115c2 0x12fc26082230fba 0x3401b81570342)) (q (w 0xc8438f884500a6 0x2e04008834300fe 0x18e58d864e80c3 0x8c00580610065) (w 0x444228b8102ae 0xc640d7400b8342 0x3841e2820b0826 0x2c02a80a707fa))) (q (q (w 0x55c011800d006e 0x2e0442280110342 0xfea005c0530e3e 0x3c01b8a67044a) (w 0x54c06b802302f2 0x1c0d0800b028a 0x1c7c5c088450022 0x194111400780a6)) (q (w 0x21145c0871f000e 0x203a003c01106a2 0x130421b88030cd2 0x6d425b400b800e) (w 0x3e23784aa801b 0x2a0a008cc6117a5 0x15f4569402381fe 0x12b41da853e8067))))) (q (q (q (q (w 0x1dc14a4037857a 0x261405589e880a7 0x6400d88a080ab 0x1961ba83dc80c3) (w 0x1f6024804b0bed 0x3012041c2010001 0x80c48840898652 0x2ae02180b2814f)) (q (w 0x209a057c73f0cf5 0x3b425540b38a2e 0x35e4b2868f13f2 0x152a03ec07d0321) (w 0xed400d8043080a 0x14d451d867b0e6e 0x29f448284dd0e92 0x37e1c0886d120e))) (q (q (w 0x2614472886501a1 0x10c00d85990cf6 0x1cdc25585351476 0x3b63a480d189ba) (w 0x1a9434986f90155 0x25ec29a8a3b149e 0x21b448388af09ba 0x24140ad80368157)) (q (w 0x2d5c26a886d120e 0x2f402189c30a72 0x12b400d85350956 0x6e51d84dd0e6e) (w 0x1cdc47180d10959 0x246201bc4dd0e9e 0xde01b88e90b32 0x43646381ab11ad)))) (q (q (q (w 0xed41fc87050941 0x19ec4c2873705c2 0x9dc58b410f89ba 0x1cac0d14113887e) (w 0xdc50f8748822f 0x43608688c8806f 0xaea08cc5930001 0x237403a81910096)) (q (w 0x1c845fc8445144e 0x261407e899b13f2 0x2da43e686670cf6 0x204a025c38d0e9e) (w 0x4bc365412b8f76 0x11d4463414f83fe 0x25a44824153853e 0x315c3a9819082af))) (q (q (w 0x13743a0869315ca 0x57e1ad8abe82bb 0x35c05341739506 0x12c448940a793f2) (w 0x29c48886fd14be 0x29e18280ff16aa 0x1bac34a81730211 0x25f41f341758e06)) (q (w 0x2e320bbc5730c7e 0x3fc50341798b0e 0x67e07f859882f7 0x6a607f817304ad) (w 0x245447188c91162 0x1bac08d86ef10e2 0x9dc02a41ab96d2 0x264404f885280ab)))))) (q (q (q (q (q (w 0x12c45541b390aa 0x3fc45980ff10ba 0x23a433489368097 0x70e0258036836b) (w 0x6d20eec1c90ed9 0xc4201bc0370096 0x12ba025c29f06be 0x46c377897b0df2)) (q (w 0x2c408788b0836b 0x10408d879b11ee 0x22c40d3881c8163 0x1f9429a80ff11e6) (w 0xca407441f1826e 0x2eea074c07f11b2 0x1ef2100c85711b2 0x1fca068c0ff01a2))) (q (q (w 0x80e46a885515fe 0x24b2104caf50331 0x69c457421d95c6 0x108426f41a7903a) (w 0x10a441942259306 0x13ec14f88171052 0x1bac38182250ec2 0xc9c1d7423796d2)) (q (w 0x8dc4638911104a 0x14cc1a98251034e 0x1cec34987030322 0x46c26e8b690002) (w 0x4dc0c18b810bc6 0x235402a8768834f 0x8de0ab81430ec6 0x8f611e8abd0aa9)))) (q (q (q (w 0xa2c11e851b05ed 0x229a11ec5c902da 0x22f212fc8cb0afa 0x249a148c92d0afa) (w 0xaa63c1854d01a6 0x2fd400f82c10afa 0x137434984d71386 0x10a215fc1c70a6a)) (q (w 0x247c45882e1853e 0x71c15f89151192 0x191c11b8533047a 0x46c3bc841d0bc6) (w 0x1bac38184dd0d26 0x8de0d3835316d2 0x1da4292833507e9 0x2354060861b0d72))) (q (q (w 0x2be45ab88610ec6 0x13744e181570286 0x25ec3d78b690e06 0x13e41f888be857f) (w 0x64429a8225010a 0x2482182c4dd0d26 0x247c18cc8b114be 0x8dc15f83051192)) (q (w 0x46c39d85e30aba 0x8de1a98b690e06 0x1494060824b0a19 0x2444457825705d6) (w 0x21b44838905118e 0x178c2ae8353046e 0x2da438184dd1386 0x31211bc97b0f5e))))) (q (q (q (q (w 0x1fc0568aa50152 0x13845e983cf047a 0x1f7423a81430e6a 0x1c2438ba10282) (w 0x10742f1855d046e 0x282c39d86ef034e 0x2a600081830236 0x722062c25f1191)) (q (w 0x22e40d183d50172 0x137434984d71166 0xcc16082a8834f 0xa4427a8525034e) (w 0x71c4e18bf5044a 0x64403b853509ae 0x229a0d3c4dd0d26 0xca450a422586a6))) (q (q (w 0xeba11bc8bd128e 0x1ac2ad423d8652 0x23bc25888aa84bf 0x2cec1c984ce8523) (w 0xa4405882a9898e 0x2da438180a90aba 0x8bc14b429196f6 0xf9c07d83250422)) (q (w 0x236c1d78a850f02 0x23ac4558b3315a6 0x2194461831b11de 0x2da4375818311ca) (w 0x55c11184e4857f 0x2d9c21f845b130a 0x60c0588129003e 0xa4415f85470aba)))) (q (q (q (w 0x23c2094c0a916f6 0x230c47788ab14be 0x1d8c4c388d68523 0x97c46d430591aa) (w 0x2c4182825f95a6 0x2dec5b487030522 0x4a6054855d0252 0x2a447082a9014d)) (q (w 0x4a45bd88af118e 0x31440fb8176814f 0xee428641778cca 0x21b44828b1f0ce6) (w 0xdac192891105d6 0x270c37c87af0182 0x1f945bc86e913de 0x1574053854702ee))) (q (q (w 0xbac05488e10bc6 0x2dec457829f1222 0x244a053c129118e 0xbac46380a70f66) (w 0x4a44888b7b115e 0x5040ab807a814f 0x2dec1b780ff0306 0x2a60d88007090e)) (q (w 0x112c03340a7814e 0x230c46a88c911a6 0xaa616086848253 0xc94191804504fe) (w 0x2d2c12b88db15a6 0x22f44a1829f0e5a 0xc7e0a1892d1106 0x22ec43f89290065)))))))) (q (q (q (q (q (q (w 0x27a19cc669014e 0x23b4477833b9666 0x29c5bd8c290672 0x1d413f82968673) (w 0xc9407d88db150a 0x247414f83af05aa 0x1adc4388915123e 0x50c19c88e31162)) (q (w 0xce65bd80a71852 0x238448786691209 0x26aa19cc0a70672 0x1ac46d433f88ae) (w 0x22ec4698a1b03d6 0x7ae5bd8339014e 0x23543b1809f1191 0x1574058825f0687))) (q (q (w 0x7ac5bd8339083a 0x24140be88ae83d7 0x29c0f58911121e 0x22c2053c0a916f6) (w 0x24c276409f813e 0x1104282853c8153 0x126c24b81cc83d7 0x27cc17d8bdd0416)) (q (w 0x2244279853c839b 0x53438085951386 0xc1400084b10516 0x229c46487e3089a) (w 0x2dec05388c311aa 0x26fc583816884bf 0x1da459986b71566 0x9dc5bd828b050e)))) (q (q (q (w 0x29c4f985c91526 0xa1e5bd818306b2 0x7ac34c824700bd 0x270c16083110136) (w 0x1c0409f89890d3e 0x80c33a86f90dfe 0x113421783290212 0x1fcc5e88947053e)) (q (w 0x17e0c18883117a 0x26e4c98a85117d 0x26c477405f80be 0xb041e4405f80be) (w 0x1bc43428693048f 0x9f413c815f05ca 0x8cc09786d085f7 0x1e1c4db80fb0673))) (q (q (w 0x80c09f813b05f6 0x2f444a3829f04f2 0x24b444188bd0fe6 0x296c0cc42038306) (w 0x1eb20ccc6cb0c42 0x3ec0cc812f027e 0x9e413e8b0f01ea 0x24c43fa829f05d6)) (q (w 0x9f62ae88bf110e 0x7a17dc44d1309 0xbac018434d96f6 0x80c13e8329069a) (w 0x2dec12f828700be 0x62c3c340318b36 0x2f2c19682eb047a 0x17c10181830062))))) (q (q (q (q (w 0x166c5bd825f050e 0x17e0da88f08063 0x166c01888e51156 0xc6143825f16f6) (w 0x247c49086b70f65 0x97c14380310317 0x2b9c2ca403196f6 0x21a413a889117e2)) (q (w 0x229c18285c9029a 0x5360188b7b014e 0x251c496859b0369 0x14941584203917a) (w 0x282c4b289c31266 0x8f637d86fd0e02 0x85c141824f00c5 0x8f435c810913ea))) (q (q (w 0x217445f83290c36 0xeca031c55d1166 0x2a3211ec81b055a 0x8f4098850715de) (w 0x1f9441a83a10602 0x26b45bc84cd03ee 0xdac37c89ef1312 0x96211ec2eb053e)) (q (w 0xc9419182830422 0x221c17580990bc6 0x4bc0cc42599262 0xc4400e82110486) (w 0x27bc4c489ad1506 0x4ec12c80c10df2 0xa7c2cd855d027e 0x666498888705d6)))) (q (q (q (w 0x64454680750671 0x1ba437186930dde 0x3ec141821107ce 0xb54192832301ea) (w 0x24c411e8199075e 0x2642f1859b110e 0xbac14f8001051a 0x80c03182eb0f66)) (q (w 0xc404c814d093e 0xc605385e316f6 0xc459987b311e1 0x2dec0a6849f0406) (w 0x53424f818b014e 0x4a4018c0a716f6 0x161419182dc80c7 0x9fc34a879b02be))) (q (q (w 0x95c5b4811b04f6 0x220c45e8943053e 0x7d41cf4099925a 0x1d5400982950ebe) (w 0x2e2c28b881b08de 0x166c0c1813108da 0x88a094c02510fe 0x203c3f285170f1e)) (q (w 0xbb44e083211342 0x22ec50d8129075e 0x191c04c80a70586 0x2dec334855d0b36) (w 0xcea04cc0630062 0x23b4477800106a6 0x251a04cc0310132 0x4a649688bd036a)))))) (q (q (q (w 0x4a450d87b31289 0xc45bd86690b36 0x22aa0a6c09900c6 0x23c40008353036a) (w 0x166c04c814d11ca 0x9fc104409980c6 0x95c0a6c3250646 0x22c435b829f0182)) (q (w 0x2da437c86eb16f6 0x245448f88e312f6 0x18c04c891d10e2 0xa5a018c55d0062) (w 0x9ec13f807500ee 0x48a031c2571476 0x13a04cc40f04ea 0x1e74278806b08de))) (q (q (w 0x234419830102aa 0x13cc26787e501fe 0x44f8875b00b2 0x235445e891f053e) (w 0x35a0c5c00507de 0x10fc03340d781fe 0x66661a812300cf 0x311c3c389d1104d)) (q (w 0x16426787e501fe 0x1adc14f800113e2 0x62c0cc88c91162 0x29c01883ef16f6) (w 0x63 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(1,1805962143481282566),(2,14698537099),(3,1761313),(4,98967590600871),(5,75264487676553228506832920),(6,968387732626915470),(7,188030649032726),(8,15704342561),(10,8701401337294232373236341236031513),(13,76170370253855136965451798),(15,1490998),(17,11437373171306854801439),(18,131956093378672),(19,1121528813870399654),(20,109417084915129658790117450),(21,8117553798961654112403),(22,69823804979453883109982376),(23,16174932113),(24,9150643533478445187103),(25,2028481148238765653707132259008543),(26,27808651491857247890653213),(27,4868347819560867213292099957162015),(28,1080984320984899696),(29,792357796619918102712984354848),(30,131955221250102),(32,14362787926),(37,11584821020907471716385),(38,262472910368757936162890727455),(39,2620635682577669083426277507141292302430101518),(40,371),(41,123615579906890551015989263),(42,8891875632412988153888),(43,68727597662267),(44,8670960626971927199878),(47,623984043390701958425731325984),(48,58830784421895),(49,2292159897098957734867316498489366),(50,12175256455500754657290),(51,114907086069792),(52,16174686353),(56,1139543211708235809),(61,265742616799428630),(62,86442144147048117584379915),(63,138549069316129),(64,12618009845614806229017),(65,136904701427881),(66,1135043460169924701),(67,1085496718383620314),(68,562982392705581081),(70,3578934090167539179542),(71,58830852251686),(72,66498779098929819039178891),(74,9187564043224904753297),(75,626470506329796635004422774816),(76,9335137998014544208072),(77,9297978734806208741408),(78,12415533088),(79,6715159840511354126368),(80,4169401060403506970641),(81,9297996736012726255648),(82,13892722831),(83,1117019715812147231),(84,8855369496720516964464),(85,539796868861433805451900952598),(86,1711436585998581819),(87,1139477232688234528),(88,539806541374849442542147338271),(89,1139532216457232412),(90,139104395567159),(92,409868250168680467),(96,1441218405239021600),(97,4868357726708106321942651355791391),(98,3772978823959487820298184087035927),(99,421969577030705656456758333513648002187274),(100,986402131404865678),(101,13651113082135461191735),(102,936862535436583047),(103,120960977551507),(104,7600495455364637261855),(105,7383693401798483610300884095459404),(106,38091735754146744303198525659444054403482143244294),(107,1896081969415381023),(108,4464634540573118095392),(109,4612095893826194300954),(110,69823399137573463825432678),(111,8043744234288525336598),(113,563003285842821152),(114,9298280541963484070064),(116,623987672086680748717123051550),(117,16617317566372573435948397728767402010),(118,7600495455363093749782),(120,684599925757173783),(129,563012083009773610),(130,114907086069852),(131,247613398103517349159771635746),(132,1441220604195110944),(133,12765561280205473407007),(134,76170370253855138710290454),(135,30831298185886983338442784),(136,8634058125027579117706),(137,1121528813869211697),(138,1787947744971800582),(139,1526775254897754184),(140,136905372598441),(141,416),(142,117270416733627991049125920),(143,1058466873409716429),(144,247603725516224686323537100806),(145,1058466873409667279),(146,16174686381),(147,13872496542763081728041),(148,76171477040503307937210400),(149,9297843613625395445784),(151,1823976541990764550),(155,981886983817388059),(156,13355924648407215857675),(158,18438295717155610491609113),(160,102265185058849),(162,711649014735487009),(165,3189129079498501617188107814150684140422447110),(166,421968912396457542649912455943330197807138),(167,30829084315358019092299782),(169,8043618133502381711411),(171,981886979790856219),(173,1841990940500246534),(174,144295842309841499687875462173221342822406),(175,94904587999884418795102257),(176,1121523315976560841),(177,307039356319764441765379637276),(178,39880612835046621321395870992745816074),(179,66499000662538279307149450),(180,436899746691670033),(182,9335137998015014060238),(183,8855432564711244300430),(184,102265050841121),(185,777520040333399082426136141846),(186,1072093856864162411252797407254),(187,571996610391686176894152540215),(188,9187564043225038971025),(189,11437373171306787553311),(190,544997683828809760),(196,616566985867709923647262515232),(198,32989308706842),(199,5131994377749018893908951772061841),(200,1288047087694594062),(201,1288047087694561294),(202,1040449725315334286),(203,1414163272303001611),(205,187),(206,59485062437019639940397353020015870024),(207,3579060206901634793503),(209,1747451636638908488),(210,562982392705572889),(211,270912167207977090402837384497282558464616821443256346),(212,427446162587718407892059098375722723704863),(213,510087517951281030688237944863),(214,62126165319697),(215,8117414156033902870561),(217,74962256073004389526405150),(218,4612163454967430438944),(219,10470162465),(220,1666395640378646583),(222,10201727009),(223,14020088509751536082989),(225,4665464295148024201698139674247199),(226,18136064266755552825303066),(227,1630431714076123171),(228,1751918947952836614),(229,1769933346462318598),(230,76473708761182572748603546),(231,2213875031462952304666),(232,4462635249165255841924544411631760),(233,80273610948643),(236,594281945149964563470143062048),(238,1625818158386462726),(239,94018043199622),(240,14942272545964605792262),(241,124804368777350),(242,14905419600110310195234),(243,95117554827398),(244,616566683156914401894644056095),(245,12987070831176561827872),(246,579425458483032206671180611639),(248,65894353213230434427863071),(249,32040223802813787805122575),(254,1324087979945549830),(255,1324114368224616454),(256,623987672086680743219564904478),(258,1044962122311065775),(259,1040455773166362759),(260,51509653890049997393332488773183012898),(261,14228750536),(262,2150183033500173509762317390438426),(263,136901681160278),(266,1139539913509396685),(268,68726725247035),(270,25234964581),(274,102266325909558),(275,1810641),(276,8043600154838469697559),(280,1751932143837470730),(281,1342130966025822218),(283,94909975115754311028006938),(284,1062978719373975691),(285,76473708761182573218447534),(287,1053944578930204810),(291,7890565455356656166736593024065546),(294,891425031574052344718489354278),(296,96723215992000490632904736),(297,98967926169768),(298,65893320177534707198853134),(299,247611886318976968973818789919),(302,1121528813870252205),(304,9298240006267967348906),(305,138554573168781),(307,1139544860841803964),(309,2515296122368783587787465577086982),(310,1139539913039593677),(314,139103053766856),(321,277328793864097631546246447120),(322,797233352923136033),(324,6641625099887354978334),(325,9335137998015349252265),(328,792357796619792001923417751584),(330,15089702383366206349318),(331,136122750940485778154724214206602305159174),(332,2676407966336689509400949079540844488856649734),(334,594245071879327059109264850984),(338,11289668611578937106450),(339,14942425704640249831496),(340,2028377149487147582856308617043978),(343,2515266397298923009767857142906908),(345,9335174027361318961352),(346,8295815047059457006195102043095072),(347,68727597793372),(349,463918595677175822),(350,15053106169082507141192),(351,41210814492983770222041676369155588127),(352,14351814606019314769930),(353,1080966177365033011),(354,75264524664630714949877933),(355,136904768463029),(360,16711868620),(365,1139547609687883957),(366,4026990624),(367,5132066196407619980652129799495880),(368,53175407677989110053609499560369192976),(375,76473745650166570851860680),(377,9335174030106943537182),(379,139104396075212),(380,1245217),(381,53331615809553),(383,1121530463137374361),(384,121510733349021),(385,7674638256168789745799),(386,1135043458022948922),(391,71952335094390630085134960507564015639),(393,8707845090874372104222),(394,145657469609199642671983077534381105168402),(396,96723363547905142668353568),(397,8043708259925788049435),(398,139104597410001),(399,5030631847935023668585188399775775),(405,1414162722144362522),(407,14351832620417824284678),(409,16711778457),(411,138550948626493),(412,32038157726939636452900870),(413,614080525880418610266568769568),(414,139103053611165),(415,15200662114420499152913),(416,96722920717973624549802014),(417,9150422830153770418208),(420,1855545175393820704),(421,14942272559708702466054),(422,54),(423,1121528813870309552),(433,15053052125886106181711),(434,968387729405624455),(435,175925887434784),(436,175925887369248),(437,175925618933792),(438,76473561187221736735260878),(439,12214255649),(441,16926990841650492131721241),(443,9335174030110165172429),(446,126454441230369),(447,23575640055607891937320966),(448,6107619350),(449,1139531116342493384),(451,23575307942155871548686342),(453,132505379938511),(455,14020088512500718198876),(456,279804675603033005058632851490),(458,277331515939638287204775952418),(459,98967590625448),(460,1630361895557636173),(461,123323420671525002857275424),(465,32989308600346),(466,8523328116590299766815),(467,8670956121173276352647),(468,1049465171377447046),(470,8523413693231168536710),(472,62129386946608),(473,986399382491603098),(475,112443752373287389384572978),(477,1121528813870309583),(478,14026547232),(480,8892389116448727556303),(481,93698613920545754631823398),(483,2535581007247792588184224021217314),(485,4126125166683064166212123992908129399002726434),(491,8634004020802041372698),(493,76473745654671269923790993),(495,12175328513094859710474),(496,129207784546474),(498,132505379938449),(499,1396148323836420134),(505,132506722214088),(507,995415378242396298),(511,1630361895557537869),(512,436892599731879950),(513,13429788193594314154028),(515,1612345298024603689),(517,116562259992721),(519,9335137998014544224463),(524,130306826485965),(525,136901412724822),(527,30225285546889652440727562),(531,1504246261309063238),(532,435612939698086789559169020407340656230416),(533,9335174025161289031864),(536,8523382166934332252302),(537,1540278906819895327),(538,9187564045424532250829),(539,118209714585657),(545,2535600812172690388554471153336337),(548,1058466322848104590),(551,15200626076826045120544),(552,1121528813870358728),(559,9335137998015416565948),(563,9187564043223227007144),(564,1080992017700995275),(572,199018785882147),(573,12470404365078758055954),(574,8670956121173276205203),(575,36574286196934320937377824),(576,309515236545922659105659748386),(578,8670987648569691291822),(579,14362001441),(584,4612100399624912068639),(585,8080597252170094690443),(588,2535548817784198423388617124937762),(590,129207314800844),(591,1139547061341741275),(593,1085497266461343889),(595,1179681),(596,188022327492678),(600,96723400707168341942788128),(601,16913440948),(602,13577312604388730871887),(613,626472924366164547869290889416),(614,1414162721943052317),(617,113648177709826068980858976),(619,10551947481160811274251),(621,1085497266796888209),(622,428),(624,1558295504352788506),(625,279804675603064518161664852000),(626,5829855727215828008986),(635,270248416054075421),(639,138553096110173),(644,542278794823679445675146977338),(645,123313975794438577060413468),(647,76171182131347190535807111),(648,68723436568618),(654,986406530055766216),(655,1085466478122352670),(656,563013731606028348),(657,12618009843415447429145),(658,12987052816778052313120),(659,29319845686869884500394006),(660,9335038907826619105480),(662,106390084321065885076029457),(663,287),(664,10551929453568162258958),(665,10551893412126692425745),(666,17594266632214),(667,711619873851318302),(671,193520556703776),(672,1121514518540304408),(675,1917155),(676,1884387),(682,124806650757288),(683,3579060206900091207695),(689,1139539913509404845),(690,1612415116274950179),(691,1693419988130259017),(696,1135039063197065312),(699,13577312604388663763017),(700,2028456387322359838346022978994186),(702,2028481148238765635681188743208983),(705,8855477611153751400601),(706,503638508511075218679651362702857299361826),(713,1121528812326477993),(714,837768498281513018),(715,810742502202261534),(723,1121528813870227632),(728,1062978719843696715),(735,277331515939561726011110653986),(738,13429788191944845393964),(745,1058458625931321514),(748,1121528812594897041),(750,9335174029561348718773),(751,7785431122),(752,1135039063399170220),(758,1657386792527921232),(759,1657386792527921200),(760,1657386792527724592),(761,1657386792259289136),(762,193520556802080),(763,58830449360938),(764,563013732679901244),(787,1139543212648169648),(793,138554908508340),(806,911193692718559914615343013959),(807,1711436585663037500),(808,1711436585662906428),(809,1441184320109928477),(818,1040455773166624934),(820,62128917176352),(821,1585329197751590944),(822,68725986557981),(823,819742001720664094),(824,66528037625912),(828,13577366650333239713809),(829,6510313504),(831,8486466158039661658246),(834,14315123789751604543522),(837,15089887040847405711394),(839,3449143),(841,3514655),(842,3547451),(843,15089945614031377539106),(849,1139544862318485692),(851,1441218403963764753),(853,3318043),(859,136351656443961),(860,1441220608355901472),(861,14499591230488700059682),(863,14794739135668052885538),(865,4612194978516896579613),(867,3186983),(870,3186987),(871,12618554831202262114374),(873,1012672735531866478068896120864),(875,3186995),(878,3350835),(879,53330340937759),(883,8855491084563197567006),(885,3547447),(887,3416379),(889,1139539913509036205),(890,117269494108169190139822114),(897,3547457),(899,8523382168583599734931),(900,3219787),(909,3285329),(911,10604380193),(913,3514703),(914,1058459725644292241),(916,3285353),(918,32989308665882),(922,104576031409769848825667615),(923,3514711),(928,3514715),(929,4026925088),(933,1035908187906162790),(938,1080944184179867760),(941,1116972981198831736),(945,1116994974383554617),(946,3449191),(947,13208413748962376736809),(948,3758489632),(949,8855419042361449373723),(952,1053922586415644778),(955,1139543212648366256),(956,3416427),(957,792375319070627035314632597536),(958,1139544860908757149),(960,32439284351002),(962,3210048753238729482265),(963,4611951761595419590678),(965,3357573164031870754841),(968,1053968768856514614),(971,2810167),(973,3416435),(974,1058466322848489614),(978,10551929453568162258970),(982,436892596644823057),(984,1044962122311000233),(989,68725987041312),(992,68727597662268),(995,28723388447),(996,3383667),(998,420),(1000,12987016787981905813536),(1003,8855139796093801996316),(1006,136350046027809),(1010,14362820694),(1019,1053968769124950074),(1022,10200817688),(1026,13651072556336153288754),(1032,711652309847171095),(1053,1139547610761887925),(1058,10604445729),(1068,1139544861982433437),(1069,9298140884736309698590),(1073,837749804301860922),(1077,1085494517279613073),(1079,65893320177534713776046112),(1081,117112015798416),(1084,128658296299616),(1086,8080367511959551344662),(1090,1950089428668399638),(1094,1121523315976298665),(1097,111834272372428192084607026),(1098,1121528814205984944),(1102,1058466322915647630),(1103,8634112141279569002526),(1104,58830784872486),(1110,136904701452454),(1132,1135026963468754974),(1133,409860003831472142),(1139,927840490828922958),(1149,1116992773615460380),(1150,9298276025712023183453),(1153,1441182120080048145),(1188,12322934001327489499206),(1189,1540278906014588953),(1190,196819561537571),(1195,1117019159009239136),(1197,10551947470165694996502),(1198,708176663915671796788658708502),(1199,1058459725644046478),(1200,932357836364963985),(1201,14020088508102268911676),(1205,7018293135022669957784852675117087),(1207,10551947470165694996494),(1209,193520556703775),(1211,8486484160886587252763),(1213,413),(1215,66528239034471),(1216,8121122872),(1217,53332488618016),(1218,6510215200),(1219,8389599288),(1220,3383611),(1221,111230030553349177867632670),(1223,481935743771099215),(1224,1116992773749678110),(1225,68723436552224),(1226,936862535235526801),(1229,3547423),(1230,277330306866190676790396420130),(1231,53330273763357),(1233,188030649032774),(1234,10551974509357457203214),(1238,1396182408629731366),(1244,1139543212648366288),(1245,9298240006267967209642),(1246,1139543212648317130),(1249,3514721),(1251,1139531116610969805),(1252,8080642292017880490119),(1254,130306826453197),(1257,1121528813870096557),(1259,1058470170803470504),(1261,9335038905074752634913),(1262,1134987379708313724),(1263,80273610948704),(1264,139104060407869),(1267,916146359718113004724490223646),(1268,8121024568),(1269,30225396254380090508771338),(1271,3383607),(1272,1040445326933483655),(1273,1139547061341610189),(1274,1441220604195176480),(1288,18136064257745605194104854),(1290,1414163272303042586),(1292,968388282987126926),(1293,1117024661197946937),(1294,1058470171944599757),(1296,9335151511563212128460),(1297,32040223802813787805122570),(1300,68722698223645),(1302,927827290380279867),(1304,1053929181136314398),(1307,981897975645864011),(1308,132505111175335),(1309,17594266599438),(1312,199018853261347),(1313,1139539913106604205),(1314,1135039063399211180),(1316,252569993078367505851036745734),(1317,3449203),(1318,98967590600800),(1319,981868287690743863),(1321,1085495067438088337),(1324,1117024662808625184),(1326,968387732895285383),(1327,11806479223651947700256),(1329,113812741693455),(1330,1441184869798633497),(1332,277331515939561726010775109666),(1334,10552181678238582693913),(1336,1135043456143368222),(1337,1819518574713471015),(1338,1139514620849135674),(1341,1117021357562339383),(1344,1630361895893024810),(1345,1396148323836420118),(1346,66524144861216),(1348,1711436585126035516),(1350,1414162722278686746),(1351,129207784136843),(1352,1058466322848465038),(1354,188029843759191),(1356,1139543212648317098),(1357,15089999657227509891106),(1359,1040455772629491847),(1360,1139544862318485724),(1365,1585329197751205905),(1366,8855274878243026100282),(1367,8670956117324985655441),(1368,59380809392170),(1370,1058466873409659027),(1374,139104060407989),(1378,94906506713487256041439262),(1380,1121530463808970936),(1382,127008760971369),(1383,1058466323049865370),(1384,563012083009732650),(1385,409860003831472150),(1386,1085496717511073962),(1387,792729752825872427),(1390,792729751214448679),(1392,563016481458970684),(1394,436899196801646618),(1396,435807790716356108556700885127),(1397,120960977649866),(1399,792729752825061391),(1400,76472675437228434505547921),(1403,1058466322915647686),(1404,8043618185727237677083),(1405,1121523315976626377),(1412,563003285842837578),(1414,8634067138824709456076),(1416,1441220603993653277),(1417,61484137663792735386492117807066996763),(1418,13356005721448725102666),(1419,1121528813870252208),(1422,2176968032515577339926),(1423,1693419987324903479),(1426,10551803340134145040406),(1432,1139539913509298381),(1433,1117005969499996217),(1435,8855419053355559501905),(1436,13651032017342168522807),(1438,9335174030110903369933),(1441,708177872841491411418101317646),(1445,32438948806682),(1446,13651612981694099316791),(1447,30790016974870),(1451,9298140900131283918875),(1452,8634067138824977891532),(1455,13208413754460270772294),(1456,9150666051479267893455),(1457,1044962122311319758),(1460,432),(1461,7600743167640612773912),(1463,9298240006262598221958),(1464,13892706439),(1465,7302553858654636807934968194465862),(1467,76171182131347190535807123),(1468,11437373169657520209951),(1469,183),(1472,10604478497),(1473,100949475365906288218857546),(1474,1121528814205984976),(1475,113260301500449),(1477,1139531116342124698),(1482,9335169515515353694236),(1483,16644497528),(1485,24830951459),(1486,2454448890835900699883448677187600),(1487,76473708761182573218447543),(1488,119857371365409),(1491,131951999451169),(1492,11585118278274758623263),(1493,9298140900129472200736),(1496,9298240006267967611082),(1500,9187564043226314358990),(1501,4612194978517769216032),(1513,128653464518689),(1515,13355924651156800397354),(1518,1139543212648112304),(1519,8855364983771751915550),(1522,981870487184031777),(1524,132506990485703),(1527,1072108970797892674968132771862),(1529,792729753094307879),(1530,12986944727088460570656),(1532,1504253408134668358),(1537,1085496717980950733),(1541,1085494518957662409),(1543,1558357077675171922),(1545,13208413754460539248678),(1546,8523382168583667310797),(1547,96768433111182),(1548,9335169526511544533204),(1551,10551803340134145040398),(1552,981886983817609248),(1554,7600896290027943182368),(1555,1085496717980852429),(1556,1080977172749303840),(1557,9187564045425672847533),(1560,32439351566358),(1562,14831853600),(1568,129207314800841),(1572,76171182131347190535864527),(1576,1044962122311327951),(1577,235851351777350),(1579,1558295504688332826),(1580,9335137963375833579550),(1581,16174686377),(1584,159),(1594,1085485721589465289),(1597,86441553801713007995387935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc35b80ff1861 0x1c0a0848716f6 0xc40c5c1830362 0x1be433d82508063) (w 0x6665bd84f312f6 0x151c2c482050001 0x22f40cf891e83eb 0x80c2fa83188407)) (q (w 0x25ec37c874d0522 0x302c0fa87e5060a 0x24720fac0310a8e 0x246c48f8921071e) (w 0x25ec3a687bf0bea 0x66428b830103ea 0x6662798031014e 0x6c428b80571241))) (q (q (w 0x6640a087dd1702 0x15e053818309e6 0x22f4419829f0999 0x1474586419991aa) (w 0x7d62a38c0b13e6 0xb9411682fb0505 0x95c4fa8511042e 0x22f448f8947053e)) (q (w 0x178c496888311aa 0x25ec37c803b0522 0xb82101cb7b0062 0x81645f88871262) (w 0x6fc459885d1739 0x186c52f89f50d72 0x1efc37c82fb040a 0x26c3e6868f12f6)))) (q (q (q (w 0xec10183050632 0x29c0fa803b8522 0x25ec37c85e300ae 0x2d620fac03116f6) (w 0x1be40fa803b13e6 0x29c2f18b7b12f6 0x82201dc0570062 0xf9c19283230422)) (q (w 0x286c1618a850182 0x1be443f89291176 0x15e3e6868f12f6 0x7d6204864d17f1) (w 0x80e2a785510969 0x88e2ae866900ad 0x1b7c1b5829f0299 0x23944328b331156))) (q (q (w 0x1a3c4bd86f90446 0x88e2ae80570f9a 0xa7c0a6c14d0181 0x245445886b7150a) (w 0x30a402b822310e2 0x1f3437c868f14b2 0x157401d8b7b12f6 0x1d4160403b8316)) (q (w 0x58c0d18c1f164a 0x39c383875a80af 0x7dc01682d9153e 0x1462886650b16) (w 0x8b4188402d917a 0xb9c14b83250447 0x14c45bc813f0032 0xb43f2817b0f4a))))) (q (q (q (q (w 0xa7c349868f0d2a 0x22f426e87cd16d2 0x220c46a893f16f6 0xc42a380a7125a) (w 0x92c30f899c805b 0x2a14060898113d2 0x23244538763130a 0x5da11ec55d10c2)) (q (w 0x7a0bbc01f05d6 0x151c0bb87e501ae 0x1c0c5bd823d0f9a 0xc42f1802d16d2) (w 0x11c4254402d8076 0x87421d8163070a 0x17d4227843f08a6 0x25ec3d7874d130a))) (q (q (w 0x234a0b1c4dd0e6e 0x4c443e41778686 0x22f407f87a5047b 0x96626e8693123e) (w 0xe44084899f02c5 0x1be426884310912 0x26144bd87af043a 0xcfc17887e1014a)) (q (w 0x35c42e88bb013e 0x8a04fc97b0f9a 0x96404f88b10d6e 0x1f343478b7b02ee) (w 0x29c0168b610fca 0x62c01d80310a8e 0xc9c0e286528047 0xb64bd86f9026a)))) (q (q (q (w 0x14d201dc0fb0325 0x14c29a409f847a 0x3d40ad40539476 0xe1a029c05301f6) (w 0x2322053c0430176 0x2ee46388c312d6 0x229a06bc3d71209 0x2be40d3415b96f6)) (q (w 0x2dec45788b11156 0x46c3a0877902b6 0x8c2a4816d09ba 0x2e7a0b1c5e30c8e) (w 0x13da0e2c0230a92 0x4c41d1421d864e 0x197c24b83211716 0x207428b8c191542))) (q (q (w 0x8ac11281c5043a 0x15242e4823b1532 0x2e720e2c1630046 0xcac10e82430a66) (w 0x20744cf81350ca6 0x1374349897b0df2 0x22ac4588b690d2a 0x89642e88bd1166)) (q (w 0x2ac417a830d0629 0x196419085b50dbe 0xa8c14d86190cba 0x2c3423786170c22) (w 0x22e43c882250a2e 0x22c445988bd10ba 0x292c0ad8b7b116e 0x58c4f981c50f9a)))))) (q (q (q (q (q (w 0x5b20adc5e30046 0x58e0118549093e 0x75c41288290065 0x28543c0802d145a) (w 0xb2c09b80bb04a2 0x13743a0897b0df2 0xaba019cb690d2a 0x2f5c3b38b4f0486)) (q (w 0x1fdc0628a850182 0x23544688763119e 0x231c46588611186 0x1d944bd86f90596) (w 0x8c08d87790f9a 0x69a019c03302d6 0x2ee26e87410286 0x1cc0b4840100ad))) (q (q (w 0x224c21485250c3a 0x21b448389111216 0x1d3437c82cb0176 0x1a3c26e869312f6) (w 0x15e14f87cd1496 0x10a2039c2bf11c1 0x21c448a891f0a66 0xa7c039805702ae)) (q (w 0x25ec37c82cb0066 0x1f3434784dd0d26 0xce011811b0ef2 0x232402bc763015d) (w 0x48205dc2cb11aa 0x7e40fd813901ea 0x151458e8323064a 0x20a447d80c1135a)))) (q (q (q (w 0x664416882f102e 0x1a3c4bd86f90596 0xa7c5b486950f9a 0x151449c40c5805a) (w 0xc8416e80c114f6 0x185c30a86190cba 0x25ec37c8b0d08de 0x208209bc7cd1496)) (q (w 0xb409b8517018a 0xcc4f980bb053e 0x56c0b1811b0ef2 0x2ee2f186470046) (w 0xd627d83270069 0x1524062cc2705ed 0x2a1209bc0bb0046 0x31d4294405580aa))) (q (q (w 0x23245bd805682b7 0x2e4135405791aa 0x236c00b85f70b3a 0xef421c416395a6) (w 0x1ac3bc8163079a 0x236c2a2811b15ca 0x244449c893f0286 0x58a0b4c5e30046)) (q (w 0x69e2ce810b0812 0x15ec0fe86c70345 0x122445085610d4e 0x118c1c583850fce) (w 0xf341e98439087a 0x5c3b28779034e 0x46c3a0870300d6 0x2da446d8ad30f9a))))) (q (q (q (q (w 0x245448f891909ba 0x178c43c89051236 0xf340338438834f 0x46c572877902c6) (w 0x22e43c8825500d6 0x5a45bd88af15f2 0x191c0118183034e 0x15c09b80bb0bc6)) (q (w 0x58e56b800080cf 0x236c0d3c78100d6 0xbac02a41c58286 0x386070817e83fb) (w 0x2ec32381fd02d1 0x5a602b8067026e 0x1be414b86a7070d 0x18407a822d045e))) (q (q (w 0x236c569878112f6 0x21c448a891f1232 0x5a448281571236 0x2ec20e802300ce) (w 0x13ba033c057026e 0x5a60988135172a 0x1c741c2806516e5 0x72408a843d0eda)) (q (w 0x3f407b806b008e 0x1f940b485350322 0x10742f183cd02b6 0x1a4c441892d09a2) (w 0x1963e6876509ba 0xf2c28b89e105b9 0x8b42da88bd0332 0x1942fb859d172e)))) (q (q (q (w 0x1d9452586950ef2 0x15143e68b690236 0x24b44418939127e 0x27cc2f186470046) (w 0xd3417580ae80cb 0x4dc02b806700ca 0x2c4c41340af8176 0x207ec131026a)) (q (w 0xf9c11f827717e6 0x22c435b80b5150a 0x3f40c8806b16f6 0x1a4c3478a4b0ef2) (w 0x246c26e87cd0236 0x1403280af10f2 0x2ec09b805700ce 0x2dec1a140578046))) (q (q (w 0x22f2032c05711a6 0xd4c01e406796f6 0x23ba057c0570002 0x1a1205dc911063e) (w 0xc6c3b5832f0406 0x2bbc3c041158306 0x7410881150322 0xc8c19281f703aa)) (q (w 0x3044d68277163a 0x405d8a8505d6 0x15c05782cb053e 0x1a4c4bd878d0df2) (w 0x2be3e6868f09ba 0x187c121877b1445 0x22c42698781150a 0x238c26b800106a6))))))) (q (q (q (q (q (q (w 0x24140ab8915123e 0x1ebc37c8057015e 0x1a3c26e869312f6 0x572057c0230f9a) (w 0xc9419c40bb81ee 0x1e040c680f5008a 0x236c00b8b7b117a 0x220c488895d0286)) (q (w 0x3de26e86930306 0x183c30685670339 0x42c2708b4b09ea 0x25ec3d78047008a) (w 0x1f343b284dd0e82 0x1a6c38483de8217 0x42c1c380790172 0x2b9419f80170176))) (q (q (w 0x22ec2ba88db15a6 0x22cc42e88af15f2 0x1e6011897b116e 0x50c19789070d09) (w 0x2ec0d381908177 0x7dc0ea801d0422 0x9dc58e8323064a 0x2a1417580c1135a)) (q (w 0x3dc5bd8079053e 0x1374349897b0df2 0x7620e87cd0d1e 0x187c13d827f03e5) (w 0x22c42698a850f02 0x247c48e88db16f6 0x744828157122a 0x8c4bd87af015e)))) (q (q (q (w 0x76032859b00ae 0xb0419780750321 0x3ec16e83230d0a 0x18c0af827b04fe) (w 0x41a988bd04ae 0x2354441892d11de 0x1a5426e86931286 0xd4c45e406596d2)) (q (w 0x5a4115878100f3 0x19424283ef0b66 0x1962cd854911aa 0x2be02b8c2511a5) (w 0x17b43f1843f155d 0x28205dc78d067e 0x25ec05d40a18502 0x12141f785ab0b6a))) (q (q (w 0x234c4678575015e 0x15c00e80650a92 0x4fc0b240af8046 0x10a419281f90a66) (w 0x40608b1d07ce 0x2dec45d8a1b0586 0x23b443f8929126e 0x1374349897b0df2)) (q (w 0x2ee01187cd0d1e 0x9fc07d83231491 0x18c06089ad04f6 0x21dc45b829f150a) (w 0x25ec37c88e91246 0xcea07bc7cd0d1e 0x2ec00083530cd2 0x2bc02b801d00ca))))) (q (q (q (q (w 0x268c3f240bb8046 0x2a4452e8383070a 0xe405487550f3a 0x1212054c3ef000a) (w 0x1122085c54906a6 0x1fb43c0808b0262 0x145c3eb4115916e 0x10fc44e81230116)) (q (w 0x42c08a85750bda 0x8ac10e80a9067e 0xfbc2d585b30b6a 0x1e3439b80bb090a) (w 0x1524057897b09ba 0x8c02b801d00ca 0x16d41b185ec8117 0x187419086610d2e))) (q (q (w 0x30428b86190c3e 0x22c412884d3150a 0x21c4471800106a6 0x19448c8575122a) (w 0x1be402b891d003a 0x22c4bd87af0f1a 0x145c09140a98046 0x17b410e843f104e)) (q (w 0x16ac2d985b50456 0x15d43c680a907de 0x232448c891d12f6 0x8c2a480650116) (w 0x22ea00ec01d00ae 0x7402b86470066 0x745bd80730cd2 0xe1c48182968067)))) (q (q (q (w 0x3d43c0822d045e 0x22f40a188db01f6 0x220c488893f12ba 0x25ec37c8183125a) (w 0x22ea032c4dd0d26 0xe1a039ca1b0186 0x10f401f83cd0172 0xfe035841d0222)) (q (w 0x9545af8061070a 0x22dc42e88af0f22 0x1f343b281831172 0x5dc0328073067e) (w 0x25ec019841d16f6 0x5f402b8023003a 0x2dec0bb806500e6 0x15c00e8033083a))) (q (q (w 0x72423981a28067 0x1cd41c483990172 0x238c06b8a370272 0x246c48284dd0e82) (w 0x6b2032c91510e2 0x401f83530d6e 0x304c1c2802100ca 0x246448e8b5f11b6)) (q (w 0x246c4648871123e 0xcc43c890502ae 0x46c3bc87cd0eca 0xce0118057003a) (w 0x1d9c09c832502c9 0x22ec2a28b1d05ba 0x23b449b893d1436 0x46c3bc87cd0eca)))))) (q (q (q (q (q (w 0x35201fc0230002 0xe6413d827f0042 0x1f441d88b5f0272 0x1e4460985250896) (w 0x1d3445c88ab1166 0x15d44a6877912f6 0x3dc0be87cd0eca 0x2dec6148a59007e)) (q (w 0x8c02b801d0236 0x13a41f18a208043 0x184c30b861908de 0x6642a2829f0a2e) (w 0x292c49c893f117a 0xfe5b486950f9a 0xa7c54282eb0299 0x24dc4918877116e))) (q (q (w 0x1f34347897b0df2 0x39c1b287e480cb 0x458e8b790126 0x286c16188bb0eaa) (w 0x143e6868f0072 0xef44ca800080e7 0x1f843c88b5f070a 0x1d94032897b067e)) (q (w 0x1cc0be80230f9a 0x845bd8177007e 0xcc0118057003a 0x168c13b8ad68043) (w 0x108c21280010be6 0x1ac4bd878d11c6 0x22c43d287e4807f 0xfc0008353001a)))) (q (q (q (w 0xe140fb80e700d6 0x304c4ab85350322 0x246448e80fd16be 0x21e448d88c9123e) (w 0x292c3bc80330042 0x1f3408d86930eca 0x8c02b801d09ba 0x763dd88c6801b)) (q (w 0x229c3b181270da5 0x230c30d839b16f6 0x218446a88d7119e 0x25ec3d7874d1196) (w 0x193a010c023001a 0xcbc29940338b7e 0x7ec10882830d0a 0x3044d68323064a))) (q (q (w 0x22fc4988887053e 0xbd42df403f9276 0x27d435c864f10ba 0x186c52f81eb0652) (w 0xa44094809b007e 0x1be42f1802116f6 0x1a4c4bd87bf0e9a 0x343e6868f09ba)) (q (w 0xe52010c0230b36 0x1ae4328864f05ea 0x186c19489f51326 0x2324438891f1242) (w 0x1be43df8021007f 0x178c2cd800d12f6 0x244447e84908043 0x6d403c4057928e))))) (q (q (q (q (w 0x251c1948057090a 0x15e2cd892d11aa 0x1eec463810b0609 0x1dec154407391ae) (w 0x2a341918325008a 0x2dec04d88bf0182 0x24c44438b4315a6 0x1be40c1891316ae)) (q (w 0x1a3c26e869312f6 0x1e65b486950f9a 0x1414127886d14d1 0x19ec327852105ea) (w 0xca44c989f50d72 0x1efc37c80790c36 0xcbc342408b92f6 0x9e419180fb0127))) (q (q (w 0x3040b98a8d0d4e 0x24c444388bf040a 0x26c2da822b015a 0xfbc08585ab0b66) (w 0x152402b80730116 0x25ec3df86f90b36 0x2da434a87cd0d1e 0x1be43df803f0046)) (q (w 0x178c2cd800d12f6 0xe9c43140218042 0x22c201fc00508fa 0x186c4bf405786a6) (w 0x235446988d7119e 0x141d38b6e80e7 0x1e45bb8c49090a 0x251c4a2866911e2)))) (q (q (q (w 0x19a03cc0730a92 0x286a033c92d036a 0xca416e806512fe 0x1e40338b7b0c36) (w 0x166c006802300e6 0x36402b40658042 0x186c2ba83290002 0x247c48c891d1242)) (q (w 0x8c01080651192 0x110c22c4021801a 0x47415b89830b76 0x1b5c38d82a70736) (w 0x15e36c86db0dba 0x15c15282cb0609 0x1ae42b38613017e 0x1c0c4e187af1496))) (q (q (w 0x177c4bd87cd0bc6 0x1cc5b4861b09ba 0x234446b88cf0fee 0x15e465886111aa) (w 0x1a2c0e2872f08f5 0xc940fb80f5091a 0x2de430b86130646 0xf9c3b38277169e)) (q (w 0x26c14f82eb0182 0x1d945258b7b117e 0x15143e687030dd6 0x24c4443894116d2) (w 0x8402b893b128e 0x167a032c023001a 0xa0a033c22d0b7a 0xb9409f8685048e)))))))) (q (q (q (q (q (q (q (w 0x41a988bd046e 0x1a543bc821700ce 0x46c4c982dd0d26 0x24fc26e854516d2) (w 0x178c49688831272 0x8402b80650652 0xca039c023001a 0x1efc28282f105ea)) (q (w 0x25ec4c9867b05ba 0x41a019c87b0652 0x22dc459885d0ace 0xbac17882f5037e) (w 0x1ebc3df85050a02 0x25ec33d82dd0066 0x1cc5bd861b0652 0x8402b85e300ca))) (q (q (w 0x22fa019c023001a 0x251c4a28b7b02fa 0x1ce2bb82bc80cb 0x258c03cc2b50b6e) (w 0x220c49c893f1286 0x25ec3df878d125a 0x26e23f893c8117 0x2b8449b85670539)) (q (w 0x1414280824f0136 0x186c35c867b0c9e 0x264c4fa82170116 0x1ebc3df80650652) (w 0x15c019897b0df2 0xce010800d0046 0x85c1cc848b020d 0x1f0435c8567037e)))) (q (q (q (w 0x1ebc3df877905ba 0xca44c985df0df2 0x248430d897b0236 0x21c448a891f1232) (w 0xcc43c891b1192 0x36011800d0042 0xc1c2cf84030bed 0x1a2c3c487ab076e)) (q (w 0x1f345258323064a 0x8b4127859e8043 0x86c108808e8067 0x151416e87690042) (w 0x5c023812e80af 0xc1c29a81910bee 0x1eac1db82a30612 0xc8c192868b03ca))) (q (q (w 0x1f3452584dd0d26 0x1960368190808f 0x1cb405b829b0629 0x9dc0b1408b8a6a) (w 0x102c50c820a8137 0x9fc13d82968153 0xc3a03ac25700ea 0x2da40d6806d0582)) (q (w 0xfa41c140ad8a6a 0x154c2a8864e815f 0x2e614684a2816f 0x14c4098806b0891) (w 0x62c00640bb8f4a 0x121c00789da801b 0x60c26e8737000e 0x1eb2007c1850262))))) (q (q (q (q (w 0x248447887f516ae 0xc841e2845e817f 0x26e43bb82770e86 0x2fc4c988c88183) (w 0x82c2d38277130a 0x2fe21f83c510e6 0xccc25982c903a1 0xc8419b8ac9010e)) (q (w 0x172c3b4874305c6 0x97458b8b8504ee 0x161c0c180c1017e 0x18a41f24087801a) (w 0x30e2e489b9063a 0xf9206ac069162d 0x3c206bc00d0972 0x1f94199801b130a))) (q (q (w 0x35421f846501ae 0x342c380870186 0x20ec09280088037 0x2cf42ea8413043e) (w 0x3401382d10b4e 0x28e413482928013 0x2fc043c25d162e 0x151c0138bb90012)) (q (w 0x354004c00d0036 0x245dc80d7001a 0x26006801b0a8e 0x3aa00dc15709c9) (w 0x1dac476887f1252 0x5c03a40bf966e 0x30e458806311b6 0x2cdc05f878b16d5)))) (q (q (q (w 0x6e00f8c290036 0x1f9406f80ff0699 0x2414061891c817f 0x2324438891511c6) (w 0x13045bd801a8187 0x6e004800d0306 0x2fa06ac0ff01bd 0x25ec3c6401b8036)) (q (w 0x261406140bf8406 0x26004801b16f6 0x63200dc27f06d5 0x251446988bb0652) (w 0x38c46b40c38ed6 0x2ab446140d7918e 0x6e173801a81b3 0x1e0a01dc0770075))) (q (q (w 0x167406982490462 0x17dc3bc8bf509ae 0xf5408d874d0d26 0x1fdc468897b09ba) (w 0x8404540779186 0x1d943bc8057080e 0x23ac3e6811b0a8a 0x18d447488e510ca)) (q (w 0x151402340d3801a 0xb4c13b8adc81c7 0xa7c1068257151a 0x23c449888870002) (w 0x50c03587bb117e 0x1a543e6868f11b6 0x6d448940eb96d2 0x2eac0758907115e)))))) (q (q (q (q (q (w 0x3ae2a4859b02da 0x19a400681e91175 0x11409040f181d6 0x1e0407a8323064a) (w 0x2194455801b142a 0x5c07888e511da 0x1be456988db0286 0x3ac5b4869512f6)) (q (w 0x3de59b898481e3 0x3da01bc0370fc9 0x240758c2901e2 0x7403b40eb96f6) (w 0x15f200ec5e3118e 0xc8c3d583b70a9a 0x71c14f8a1500a6 0x1eec069801f09ae))) (q (q (w 0x1a4c31a814315a6 0x1a543e68a4b09ba 0x3408d877916d2 0x201a03bc01d0bc6) (w 0x11ec26080f50156 0x31a055c8af094a 0x1cbc05587e508ee 0x224c30b8053091a)) (q (w 0xa7c2a281390066 0x2384457890d04ae 0x1dc485886d120e 0x1f34525868f003a) (w 0x76006811b0ef2 0xc9414c80bf00e9 0x1a5400f81c7142a 0x2b4c00b814316d2)))) (q (q (q (w 0x38c50a405391b6 0x219445588eb0036 0x14c47488e511da 0x1be431a81430f76) (w 0x3dc5b4869512f6 0x46c3bc801d1852 0x3ac5bd8009001a 0x2b4c07f820e803b)) (q (w 0x232448288b110de 0x340c18b7b003a 0x3042a38bb8803b 0xb8c07240538b0e) (w 0x1de08489f504ee 0x239a055cbb109dd 0x2fe2ee865f0bb6 0xd3a069c1590925))) (q (q (w 0x230c17d87e300d2 0x3fc2ab853081c7 0x137434980e30fca 0x38e00688c3114e) (w 0x151c0138269069d 0x3062c383590182 0xbec3fa828d069d 0x25ec37c807711e2)) (q (w 0x340c180c106b2 0x166c0d440c181c6 0x22fc498888711e2 0x1a545dc80770a8e) (w 0x2da402986f90d1e 0x3043f2897b0f9a 0x189a029c00d01c6 0x200203bc5c907b6))))) (q (q (q (q (w 0xcc1e540c18982 0xdda019c54500ae 0xb444b98275087e 0x38e4bd874d097a) (w 0x3ae0c181c3119d 0x23a2078c19f003d 0x1f9407881830386 0x745bd805301c6)) (q (w 0x90c3a140e3801a 0xf640fc89eb083e 0xaac558859d011e 0x18142ca85b50ae6) (w 0xa342c984db0bb2 0x1fdc00083e51196 0xbec60187e311a2 0x233c46188a70416))) (q (q (w 0xa0a047c4b90a92 0x19c10b80f185ca 0x1fbc4c989f50a8a 0x1fd43f687e90fb6) (w 0x250207bc97b0df2 0xf2a07ec927036a 0x2ac42a28057045a 0x292c3b2893b1262)) (q (w 0x3c2083ca410f9a 0x144405b82170486 0x41c194899313ea 0x136c2da80fd1482) (w 0x7c14f80f7051a 0x178c31a820b1806 0x15244bd87bf0df2 0x12e404782fb0002)))) (q (q (q (w 0x6942a040b7897a 0x2dc45580f191e2 0x22da047c4bd011e 0x2de0c1819f0386) (w 0x144403581f70135 0xa7c298817b1326 0x3ac05b88ab11e2 0x1de4071808f0fca)) (q (w 0x1f3408d86930d1e 0x74006805309ba 0x23e614805396f6 0x11bc25e80af05a1) (w 0x26e2a185470c2e 0x24a2057c21505a1 0x2de4bd82570692 0x9441880d30ea9))) (q (q (w 0x1d414a8190804b 0x1d626e86930076 0x9d417786690049 0x26c016820715f6) (w 0x43e68a4b053e 0xbbc1a380be804b 0x2fe4468afb11ce 0x405f862b0ef9)) (q (w 0x2bc01288210a2e 0x7c016829f0136 0x2dec04787cd1496 0x96006801d00a6) (w 0x7c07f80ed0fc9 0x965bd80250fca 0x7541f382e90015 0x3204dc7cd0d1e))))))) (q (q (q (q (q (q (w 0xcc0ec40bf815e 0x19a449b8929127a 0x1d943238635017e 0x46c3bc87cd1496) (w 0x1962019c00d0a92 0x18642378a21139a 0x151405fc6130c2e 0x208428b80af11d6)) (q (w 0xa7c04d803311d2 0x14c00f808f005a 0x2dec00e87cd1496 0xdc00680250a92) (w 0x14c5bd8183004a 0x90c09d8120804b 0x6340cb82e705ca 0x2dc19489f50a22))) (q (q (w 0x1be443f8929128a 0xec5b4869512f6 0xce14f84dd0d26 0x76c43d8ad1110d) (w 0x19a4019403783ae 0x941a68033811e 0x3c4461403b80a6 0x34012834d0076)) (q (w 0x1f94068803c8077 0xee0298b7b0076 0x1ca019c033003d 0x6c03c403d856a) (w 0x6d4039cbbb1326 0x230c43288f111da 0x7c01988e911ca 0xce4bd878d0df2)))) (q (q (q (w 0x1e610981d5029d 0x1304114812b1011 0x4ec03c82d8811f 0x261203cc29f1506) (w 0x26e1d28a3b14c6 0x1ac114896f1001 0x3bc3f281950982 0x37205bc0e701fe)) (q (w 0x2da069c55d0972 0x37626e8a3b0d26 0x38e1e084350939 0xc02073c5171701) (w 0x141408b40eb9882 0x1234063896308f6 0x224c30b80670616 0x1efc14f85450206))) (q (q (w 0x1de43e68a4b0d1e 0x21b409d813f0236 0x16dc2bb8143120e 0x24ea076c97b0f1a) (w 0x19ea078c90b0f76 0x1a140478767010a 0x184c16085530572 0x1e042a28245045e)) (q (w 0x292c3b2818d053e 0x21629a80ef0f9a 0x75c02282450671 0x5c0c6878101ea) (w 0x13a022c191002f 0x192027c46f09e6 0x14b446940658266 0x23e46387e311ae))))) (q (q (q (q (w 0x2642e48be915ed 0x36406b4099881e 0x210c334885281b3 0x3de25e80d281df) (w 0x20640980811225 0x213c5188a710371 0x16d42d84103907e 0x42e11a8000820f)) (q (w 0x208ac26f0001 0x9cc000411784e2 0x4861348000823b 0x2091c2650001) (w 0x1c94000412592c2 0x4a65f78000824f 0x2095c88d0001 0x21ac0004133840e))) (q (q (w 0x4de3798000826b 0x209dc7b10001 0x2ba4000414d9392 0x56e1448000829f) (w 0x20aec3a70001 0x5e40004095812a 0x59611c800082c7 0x20b4c2850001)) (q (w 0x27c400041738516 0x2e605c800082ef 0x121a000c03f0001 0x7dc508403f800e) (w 0x2154338885282f3 0xb2c0068991109e 0xc941a581e482fb 0xc5c15581fb03f2)))) (q (q (q (w 0x262428f83e70622 0x205437c809713de 0x211c38f80350962 0x212c41b80990172) (w 0xd614f85c91092 0x12c40e680690e3d 0x25ec3c086f90262 0xf34115803502da)) (q (w 0x20fc2a489bd0b5a 0x344c8884f10aa 0xd60be85c90596 0xd404bc98710ad) (w 0x3442a82cb1322 0x13cc082403598c2 0x18642b98aa11372 0xb4205cc98113d2))) (q (q (w 0x5f62a481059662 0x14c45bc81fb014d 0x233c46981ad0f4a 0x2da4375899b107e) (w 0xccc40840a783aa 0x1bac1e180a71506 0x37a053c41d16d2 0x3fc098806b0892)) (q (w 0x20fc06fc7a50a62 0xb2c0208b691336 0xb2c06f804082ff 0x157c44e86ce81bf) (w 0x262c2f7843f014a 0x1e241db85c50a7e 0xc9435f868b0f4e 0x214c0af844f0e86)))))) (q (q (q (q (q (w 0x20dc4258849109e 0xb940bf829f01be 0x5f402080a705ce 0x166c16585491662) (w 0x1e6c37786470c6a 0x25ec3c6874d0236 0x137439b8b691336 0x9446440a7806a)) (q (w 0x2bc00e417d907e 0x210a0c1c0350a92 0x3bc42441858cd2 0x60e053818301df) (w 0x3bc0c5c0250355 0x166c16581830082 0x3c0ab40a7814e 0xfc0d880ff00f6))) (q (q (w 0x2944af8332801f 0x16d402585f08307 0xf342d985ab0456 0x60c4218bdf1706) (w 0xfc2a4800f1092 0x1bbc0a088450e3e 0x1c8c4bd878d0236 0x29c1be8ba709ba)) (q (w 0x184a007cc61006a 0x20fa025c5530a9a 0x75404940a798c2 0x14c40bd87a50032) (w 0x2a424483908127 0x409380a501ae 0x6b440f83310fc6 0x218458886df0ed2)))) (q (q (q (w 0x25ec37c88d71196 0x2a417480c08153 0x232441f803b02fe 0x31844698035001e) (w 0x1a1419780448153 0x2c74125832301f6 0x2da44cd86df0ed2 0xa7c3e68a4b0096)) (q (w 0x204c26080de808b 0xec00d804505d2 0x215c4438921128a 0x266c525804b036a) (w 0x25ec5b487cd0df2 0xa7c00780350b36 0x2ec402c40a98152 0x2a2060c3ef0a1e))) (q (q (w 0x8ac08340a998c2 0x23642888b090432 0x11d406d81431092 0xa7c03f803f1742) (w 0x86427981ae81af 0x16b413085b504c6 0x14440c6822b0262 0x50414f807f0652)) (q (w 0x31840548549001e 0x2d5c00b8534801f 0x12c0da88571686 0x2da43e6899b1496) (w 0x2ec0204017853e 0x11f40ae89dc8153 0xb441a80a9000a 0x2da44cd82cb10ae))))) (q (q (q (q (w 0x13bc035804e8153 0x13e1f78449159e 0x2a2205dc7a50262 0x40ae83370a12) (w 0x16ac2da80bb0082 0xb2c04c83ef11ae 0x266c4bd87bf001e 0x314051400196d2)) (q (w 0x232441f8001118e 0x2a2000c549001e 0x5c0da8c0305ee 0x3c2a480c50b36) (w 0x1f34525829f0096 0xdca000cc610002 0x3cc086409985d2 0x28e16580411002))) (q (q (w 0x1ce417480f31109 0x129a040c0811026 0x35c0a040a9805e 0x3c0548000818b) (w 0x2324029883e8003 0xc8431586a280a7 0x2f741888c5b04a6 0x172454c82b30456)) (q (w 0x67c49040a99806 0x36e0da88f110ae 0x12c05482d10082 0x2da43e686951496) (w 0x1524601859b0596 0x401a8053053e 0x61c29b40a9801e 0xf3410c82bb084e)))) (q (q (q (w 0x8ac2d685b30b6a 0x1c8c1948511031a 0x1a403b84dd00fe 0x1c7c5c3838d053e) (w 0x2a401f837d0282 0x1524000800f006a 0x166c00b8052806b 0x3c2a4803502da)) (q (w 0xd40b680c50002 0x62a48001001e 0x1f34525804b00bd 0x3cc3c3400f853e) (w 0x3184000403585d2 0xba409e8a648003 0x25ec37c88571026 0x52400186a880bf))) (q (q (w 0x1cb40cb80f90202 0xe5b48695169e 0x318403bc1b31091 0x2a616580010062) (w 0xc8c10881d50411 0xb743b483e7064a 0x292c0258b690dd6 0x65a062c29f0f9a)) (q (w 0x1b240e586bb064a 0x160430f83c303fe 0x1bbc375810101f2 0x2da45a789e91302) (w 0x2ad206fc29f0236 0x157406f40eb81d6 0x215433780a9007e 0x20dc41f88530596))))))))) (q (q (q (q (q (q (q (q (w 0x318400080311096 0x212405c80968153 0xc416588550cde 0xc663080a90002) (w 0xb5a054c1510765 0x1a4c05d40b98f2e 0x166c16587c70316 0x2bc083c0410203)) (q (w 0x20fa086c2cb0062 0x1574086813d818a 0x414012410d8002 0x35402040258062) (w 0x9601280d58596 0x42ae810d027a 0x43619987f8820b 0x2bc10a80410202))) (q (q (w 0x612080c2cb0062 0x214c3fc83331662 0x4141748101004a 0xb4401840258062) (w 0x15541d580828203 0x59c0158a4303c6 0x144c1f48165157a 0xc400081010b9e)) (q (w 0xac16581068057 0x15740624101804a 0x414174810c820b 0xac1368101107e) (w 0x40601280310002 0x2406e806b01ed 0x2601880010596 0x35206ec51b0ef9)))) (q (q (q (w 0x31206ac1010012 0x157426087f905d2 0xccc2e7865a81ef 0x20a082c62b068a) (w 0x303c2d74083952a 0x174408583470626 0x1fe408280830aaa 0x1cdc3a08ac50a46)) (q (w 0x11d43d0879f0d2a 0xa7c07b8041169a 0x40406a883f108e 0xb2c0188001004a) (w 0x18c24e88e2804b 0x2bc10a804101fe 0x21c446480310596 0x4742b74083922a))) (q (q (w 0x9d42c6839d0f3a 0x238c1f7817700b2 0xac02080ff00c6 0xb2c01880010106) (w 0x212448a88711192 0x7c2015c025123a 0x4dc52684c1020a 0x401882cb0256)) (q (w 0xa7c0ab80991012 0x18c02640839192 0x2402080ff08ea 0xac48280830a86) (w 0x2454424891d053e 0x166c01288c910e2 0x18ac18e40098596 0x17240b989b908ce))))) (q (q (q (q (w 0xc40048587016a 0x163c5b140098002 0xae1998800804b 0x15ac2b482210855) (w 0x3184004404d8b1e 0x20e19988448013 0x2e0408281b10b2d 0x31840958137108a)) (q (w 0x26600480010062 0x2be003826d0665 0x1ff206ac33305f1 0x9b401881c10666) (w 0x2f9207bc009000e 0x40601f8171169a 0x37631580dd01a9 0x292c30981530bbd))) (q (q (w 0x174442c41058f9a 0x41430c82ff0aaa 0x40406e81c10ffa 0x150c3e68a4b01ee) (w 0xfc00080310132 0x287406a40998012 0x1741fb40f7800e 0xf8459885ab157a)) (q (w 0x13202ec0d50b9e 0xcca012c0251662 0x29342b182f9081a 0x3dc02e802513ae) (w 0x2400380010062 0x2bc42240258132 0x136004803118c2 0x13448280511699)))) (q (q (q (w 0xfc04c88c9004a 0x34446440098012 0xb9c2c24025907e 0x6d419280c5110e) (w 0x9414f804b0622 0x18d4000855d0b36 0x292c5b486950012 0x102026c0310f9a)) (q (w 0x304165804d05a2 0xeb2026c0310012 0x1c38f88450606 0xaac234804d0342) (w 0x45409183970ad6 0x8ac2d58c610256 0xc406089bb0bc2 0x2ee2026c0010012))) (q (q (w 0xc402680e305a2 0x4cc0ef404d8002 0x2ac5d880cf151e 0x300c1f483e1143a) (w 0x1360048001009a 0x185c098846f09e1 0x1f34525829f0f02 0x232401d883e80a3)) (q (w 0x20fc0a080ba80bb 0x14463080999192 0x266c1f785af0456 0x50401240ab96d2) (w 0x242cd80da804b 0x292c012829f0096 0x16a402840258f9a 0x2e02028c5430456)))))) (q (q (q (q (q (w 0x20c01240af81d6 0x17842a180ab18c2 0x2402682d10082 0x11aa041c0310596) (w 0x2e1444a83c500d2 0x2ee0a0805c8157 0x89c09a80871159 0x2ac2d28aeb07e6)) (q (w 0x20c16880e30b0e 0x20e02680010062 0x5dc02c811702dd 0x20c1f485af024e) (w 0x2a440f40878002 0x235c461805d0d86 0x2402888d31192 0x2e040124051800e))) (q (q (w 0x10408f851518c2 0xb2c2d7808700a2 0x20c1f48379009a 0xa7c630805c804b) (w 0x11bc3e68a4b0c2e 0x29144e68007182a 0x2400080250832 0x96041804d0a86)) (q (w 0x9456a81230b4d 0x9600080310106 0x2400bc59b002d 0x35a028cc61009b) (w 0x31845d0408398c2 0x240288083169a 0xaa028c7cd1496 0x232446384750a46)))) (q (q (q (w 0x9426e873700a2 0xb2c01882d10082 0x14663081408057 0x2322040c0811241) (w 0x3184004801701b2 0x20e63080ba802f 0xfc06b8b4d1741 0x64c03781e0810f)) (q (w 0x79441f80b70a4e 0x266c1b4833518c2 0x1d5c17282e70e06 0x23c22b80a10502) (w 0x235c46387e309f2 0x218446588d31192 0x1be01880010596 0x940158127009a))) (q (q (w 0x49c2538c610012 0xd244a2402b8056 0x292c02581b51242 0xa7c4bd87cd001e) (w 0x1f345258086801f 0x5c0418c610012 0xae012802b002f 0x24043c3330145)) (q (w 0xac1dd8435004a 0x132047c0010062 0x31840478025804a 0xac0008163094e) (w 0x9463080bb0062 0x23e27c8188804b 0xcca012cc610049 0x318438f8845012a))))) (q (q (q (q (w 0xc4000802b004a 0xae2978098804b 0x3fc0aa808d1069 0x13e10c8857009e) (w 0x3fc54481750f89 0x245449088490652 0x13cc015829f009e 0x31840f380590082)) (q (w 0x174c0bb85b505a2 0xb2c00283ef0b5e 0x2401880010b36 0x20fa015c0250216) (w 0x49c63082d10162 0x157416588c700de 0x107400480310002 0xac026404f8056))) (q (q (w 0x21a015cc61009e 0xeec21a800901c6 0x13600080310056 0x13e14f83330101) (w 0x23c40380e109fd 0x2ce448240598312 0x1be409887c900b2 0xca401a8109039e)) (q (w 0x11442a1804d009e 0xb1413b825b0082 0xeec21a83c50716 0x9742e68c2b13a6) (w 0xc4165802b01c6 0xae01280090002 0xac614859b001d 0x274564400f8012)))) (q (q (q (w 0x9dc14788730c66 0xac007825d1856 0x7bc00480010062 0x2bc0f3400f804a) (w 0xfbc002817718c2 0xae00780250002 0x12417282e71445 0xca4288872d0006)) (q (w 0x318403f88371096 0x6ec268803f0b36 0x1bd201ac29f0362 0x1b340bd8b790426) (w 0x166c63082331092 0x2454438829f007e 0x2da439680490dd6 0xd449083290a22))) (q (q (w 0x9040048083053e 0xae015800f004a 0x7043fe81830e3d 0x5e460b403598c2) (w 0x212405280ff02ae 0x42c01f871f02d2 0x24841948c6100a2 0xc4028829f006a)) (q (w 0xac00780250012 0xd40158016806b 0x18cc0968ac8802f 0x6f40db88730302) (w 0xf14147825b08a2 0x5c12e8c2b13a6 0x7bc00781a1006a 0x240008031004a))))))) (q (q (q (q (q (q (w 0xb2c00680768003 0x3e1bd84ca8013 0x292c5188c35017d 0x53416840178f9a) (w 0xde41f18382804b 0x494168402b85a2 0x2c5433c83cd0fc6 0x218c241802b11ae)) (q (w 0x1fdc46888d31192 0x46c3bc897b0f1a 0xc601280050002 0x4237848303d9) (w 0x74c0398770806b 0x27744ef874b0eaa 0x1264bd878d0df2 0x864405803d1011))) (q (q (w 0x17c2db80891326 0x1e3437c80fd0036 0x292c14f804b12f6 0xe426080370f9a) (w 0x12c01a802b0092 0x292c0128031053e 0x1400480010f9a 0x4a4172841e804b)) (q (w 0x17dc2ce822b0b72 0x4c402180c9079a 0x3fc29887a500d6 0x2344469883f0036) (w 0x25ec37c88cb0fee 0x46c3bc8b691336 0xb2c01280410002 0xc65b880cc8057)))) (q (q (q (w 0xb8c21d83a90855 0x1042988b7900d6 0x5c42440358596 0xf140188035109e) (w 0x266c4e3800f0416 0x240008b690dd6 0x3e015829f004a 0x1e41e6822d1501)) (q (w 0x4fc00c867f052e 0x14c43d2817b00d6 0x2da4375899b01fe 0xb2c020811b0ef2) (w 0x1f34525829f0096 0x19c2bb8498802f 0x215c3738bbb0c46 0x213c4248a31113e))) (q (q (w 0x3f400d80170063 0x1be40248039006e 0x46c3bc897b0f1a 0x292c14f804b000a) (w 0x19c1db40058f9a 0xb943d182970a8a 0x2de4197813f00f2 0x266c07f85310f4a)) (q (w 0x46c3bc8b690dd6 0x1f34525829f0096 0xdc00d8031006b 0x1de44bd878d0df2) (w 0x292c14f804b0236 0xd2018c0fd0f9a 0x214c0ec85110ef6 0xc443f8937128a))))) (q (q (q (q (w 0x1bac4bd86f901fa 0x1201cc29f16d2 0xac00780390026 0x416580250082) (w 0x2fa002c0090c6a 0xec01680b310f2 0xa7c3e68a4b01de 0x142a007c0010176)) (q (w 0x1d430b83d10916 0x238c43c80290432 0x21c42b88921123a 0x1de41658033005a) (w 0xa7c02584d10236 0x3bc00087cd1496 0x3c07e80bb001e 0x1600080050176))) (q (q (w 0x130440082e90029 0x231c26e88cb10c2 0x10423a8432801f 0x137439b82cb001e) (w 0x24464883f118e 0x50c106400f800a 0x12c43d8045121a 0x563e68a4b053e)) (q (w 0xb740a184c1149d 0x18d42a280470116 0x1f34525829f0096 0x25ec37c801b0c8e) (w 0x3d407d837e804b 0x256c4d28781015a 0x266c012890b12ee 0x292c14f804b16d2)))) (q (q (q (w 0x1be400d80150f9a 0x1e02014c00112f6 0x2e6c23c886d09b2 0x6c00a802903ae) (w 0x1f34525897b0df2 0x56000811b0ef2 0x1dac02b835b0319 0x21fc49b893d03b2)) (q (w 0xa7c025811b0ef2 0xa600087cd1496 0x21c448c80251235 0x4014841d002a) (w 0x243200ac6350c8e 0x31ec00c81d5006a 0x54020853102f6 0x1be416580290036))) (q (q (w 0x2da4375899b12f6 0x5632386350002 0x130427182e90ff1 0x211c41b89e70082) (w 0xb2c00a884910a6 0xa7c02580050012 0x43e68a4b001e 0x2140768b56802b)) (q (w 0x3c400080370596 0x24845d48904804b 0x5c00980308053 0x6c01480250082) (w 0xb2c07e80c3006e 0x2da434a897b0df2 0x1400486350002 0x2600a800f053e)))))) (q (q (q (q (q (w 0x24424820110a5 0x26002800f002a 0x14004801d01dd 0x31c09f807a800b) (w 0x1bac07f817b03aa 0x2614f803f16d2 0xca41e383610005 0x188c0048853106e)) (q (w 0x2ce408d877900ce 0x185c23b804b0c26 0xa7c3e68a4b0a8a 0x39c05f400f807e) (w 0x2ce45d0800f00fe 0x2e042a2829f02d6 0xfc5e9837d00a2 0x43e68a4b000a))) (q (q (w 0x24c020400598c2 0x215c1948340801f 0x3463081028027 0x1e200ac7cd1496) (w 0x14c43d2813f0032 0x29a00bc17b01fe 0x200200cc0050046 0x1742c180d314da)) (q (w 0x266c0028547107e 0x6e464800116d2 0x42a38afb18c2 0xbba00ec019000a) (w 0xe0446389c704ea 0x20fc02e80ff02c2 0x10400280010a8e 0x6400e8c610596)))) (q (q (q (w 0x8c63089908033 0x762ae80c50596 0x203c0528aab0fa9 0x2bec2c180d3086e) (w 0x1d34165800b004b 0x157406282e912f6 0x6400e80010a8e 0x43c423400b800a)) (q (w 0xa7c025841d138e 0xb2c02087cd1496 0xae33588428053 0x214c3fc83330052) (w 0x2c02080171092 0x266c4bd874d0596 0x3141748b690dd6 0x1400c801d0aba))) (q (q (w 0x37c429400b98c2 0x8c3ee8991106e 0xfc002855d0596 0x2c028829f0096) (w 0x102a00cc7cd1496 0x10ec088805b0122 0xb7c3678385087a 0x29400c8161067a)) (q (w 0xb2c38f8b81108a 0xfc00380050a8e 0x400584dd0e6e 0x1ec0988af08047) (w 0x6840d880ff149a 0x5640a24029807e 0x165c0ad8af1029e 0x39c06e818f0052))))) (q (q (q (q (w 0x2e0438f81a11742 0x7d42bc4029908a 0x123c42481471292 0x263c39a80f918ae) (w 0x32c1c081c707aa 0x4ac5d3802908ea 0x151c0088019170e 0x25ec3c6803f000a)) (q (w 0x1de426e87410e46 0x14414f804b0236 0x43e68a4b0016 0x26a005cc610046) (w 0x6c00cc04101fe 0xb2c46480bb02c2 0x20fc00680010a8e 0x65c154401b800a))) (q (q (w 0xf1c194806304f6 0x21c448e892111c6 0x12c5b486950076 0x8e3e68a4b053e) (w 0x8c424802b10a5 0xb9c172897b0e9a 0x216c26184308047 0x1fe442980a51776)) (q (w 0x5c42b80131092 0xb2c01180250082 0x25ec3a686f90a8e 0x3f45b486eb1336) (w 0x314174800b0002 0x1400d801d0aba 0x1344074400598c2 0xf1c1b08b790006)))) (q (q (q (w 0x1bac01f85f90c46 0x1f34525804b16d2 0x75c1948b8102d6 0x2e9c14f807f0a22) (w 0x14400580010022 0x29a002cc61000a 0x154002400b801a 0x15cc529836c8027)) (q (w 0x1c458f89e700d2 0x11bc009803f0e3e 0x213c30c85450c2e 0x26444288849113e) (w 0x292c4bd87af0596 0x215400080050f9a 0x4e005829f001a 0x21242a38acd163d))) (q (q (w 0x26b40fb897b0f5e 0x21540008b690dd6 0x2c009829f001a 0x29d416d400b98c2) (w 0x10fc27981190b2a 0x2c05a89850cf6 0x62009c8c9000a 0xb2c41f803b0776)) (q (w 0x3184464800b000a 0xb0404f80408033 0x140c1bb81a305a2 0x10fc1ff845509e6) (w 0x30844c2867b00ca 0x1fdc0be802f0fc6 0x234446588610596 0x207c00288c90002)))))))) (q (q (q (w 0x1de45b4899b0026 0x318441f800b0236 0x44c3b440138032 0x2f40a44019930a) (w 0x7663082f28037 0x7e402b80451235 0x1bac1f380c503aa 0x12c08d877916d2)) (q (w 0x8e3e68a4b053e 0x1d0c19284c1001d 0x266c165815f101a 0x12c5b486950dd6) (w 0xb943e68a4b053e 0x316401182e705d2 0x2c31a8013016a 0x400285e30c8e))) (q (q (w 0x9611183ca801f 0x2da434a8545008e 0x292c14f804b0eca 0x106a014c2e70f9a) (w 0x266c165880b002e 0x8c1748b690dd6 0x18d400980b518b2 0x142f186470016)) (w 0x178002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15772106807),(1,14955579670786459701862723332285382684),(2,16107651127),(3,1761313),(4,289709101209597583896346877970),(5,139104865435703),(6,16644522015),(7,9334890257696256614432),(8,15704342561),(9,1139512964198883360),(10,9298276034515498909751),(11,76473044430655600648970272),(12,9187564043217656021024),(13,85232591070579888161513482),(14,1139547611097038878),(15,1490998),(16,492749472769620044640452281518257154097186),(17,4746390892656140578366385996169247),(18,18582415905333118220100196889755401931828217704246883811475490),(19,1121528813870399654),(20,168799994684617077525338348865798382288927),(23,16174932113),(31,704545),(32,14362787926),(37,24831107122),(40,12482723873),(41,8892258487316427259936),(48,58830784421895),(51,13356005718149585920045),(52,16174686353),(62,86442144147048117584379915),(63,138549069316129),(75,1134993975636590622),(90,139104395567159),(92,1544765462204956694),(98,459399601343356960),(99,421969577030705656456758333513648002187274),(114,9298280541963484070064),(126,9298212913740494856224),(141,416),(144,1450151),(149,136904701657257),(151,1823976541990764550),(156,13355924648407215857675),(157,127558852821161),(165,3189129079498501617188107814150684140422447110),(177,1121528813870243985),(198,32989308706842),(201,1288047087694561294),(203,1414163272303001611),(205,187),(238,1625818158386462726),(242,14905419600110310195234),(291,7890565455356656166736593024065546),(294,891425031574052344718489354278),(307,1139544860841803964),(321,277328793864097631546246447120),(352,14351814606019314769930),(355,136904768463029),(360,16711868620),(435,175925887434784),(446,126454441230369),(475,112443752373287389384572978),(499,1396148323836420134),(505,132506722214088),(563,9187564043223227007144),(576,309515236545922659105659748386),(648,68723436568618),(664,10551929453568162258958),(675,1917155),(690,1612415116274950179),(822,68725986557981),(829,6510313504),(834,14315123789751604543522),(842,3547451),(853,3318043),(885,3547447),(911,10604380193),(916,3285353),(929,4026925088),(946,3449191),(956,3416427),(962,3210048753238729482265),(989,68725987041312),(998,420),(1019,1053968769124950074),(1026,13651072556336153288754),(1053,1139547610761887925),(1104,58830784872486),(1153,1441182120080048145),(1189,1540278906014588953),(1213,413),(1218,6510215200),(1224,1116992773749678110),(1225,68723436552224),(1229,3547423),(1274,1441220604195176480),(1300,68722698223645),(1304,1053929181136314398),(1317,3449203),(1337,1819518574713471015),(1357,15089999657227509891106),(1380,1121530463808970936),(1447,30790016974870),(1460,432),(1468,11437373169657520209951),(1469,183),(1472,10604478497),(1475,113260301500449),(1500,9187564043226314358990),(1577,235851351777350),(1580,9335137963375833579550),(1584,159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x7543d387290499 0x5c2a28029076e 0x8c17282e7001e 0x191c2f1800118b2) (w 0x292c3b28635016a 0xa7c00580050f9a 0x84012400f8026 0x1d945b486950a8a)) (q (w 0xa7c025811b0ef2 0x5e17387cd1496 0x2b22007cc61001d 0x7dc31583e705c6) (w 0x151c095856b08ce 0x3c010c587016a 0x4c5b486eb0002 0x252a007c00b000a))) (q (q (w 0x4e40080f30172 0x1e143748c53100d 0xb4402080130042 0x99c1f9883b0baa) (w 0x2b241df82e305fa 0xe14233862b058e 0x15ac2b4813b03ee 0x2d400082cb0a8e)) (q (w 0x4e002800b0b0e 0x72010c051001d 0x1bac00280b516f2 0x3c01f800b16d2) (w 0xdf200ec021053e 0xc4463081d7002e 0x8414f801d06ba 0x142f18b690d2a)))) (q (q (q (w 0x4400586350c8e 0x2e009800f0002 0x1f2007c001002a 0x4e5b4899b00da) (w 0x4bc16082a1169d 0x1a143ba824d03f6 0xcc419a8a9b03ca 0x1d944bd86f906ce)) (q (w 0x9e451440158f9a 0x11dc030814b018e 0x10440280ff0a62 0xb2c30986170982) (w 0x292c5b486eb1336 0x77200ec0130f9a 0xb340c9824d00c2 0x200400e82a1059e))) (q (q (w 0x240c009801505d2 0x20fc029802f0fc6 0x266c4bd86f90bc6 0x18d43e6876516d2) (w 0x232c4308005001e 0x233c00087f711a2 0x4e630800b11ae 0x1be44fa802310ad)) (q (w 0x5c49d401592f6 0x6c30b4017910e 0x213c51887bb0cda 0xa0c35582471092) (w 0x75c12181e50d0a 0x264c288818d032e 0xb9417380170652 0x266c2f180fd002a))))) (q (q (q (w 0x12c31a8b690d2a 0x31843e68a4b053e 0x400580050026 0x4e028800f801e) (w 0x63453986ab0291 0xca400480031142 0x11dc2b28139071a 0x19c3098617170e)) (q (w 0x1514402816b005e 0x1fc1be8b810e3e 0x4401f800518c2 0x1f345258765001e) (w 0x4005811b0ef2 0x2152001c013053e 0x341658991012e 0x12004cc610016))) (q (q (w 0x3600480030032 0x1d0c3f184550901 0x9dc03489850cf6 0x3417182e701ca) (w 0x218446588d71192 0xc00480050016 0xb8c09080e4801b 0x1574005800d018a)) (q (w 0x140008547004e 0x1c7a005c0090006 0x1c6308bb902c6 0xc00085470016) (w 0x2dec00f80050012 0x336 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h55 h57 h59 h61 h95 h96 h97 h108 h112
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3924,(R u1 Z8 1),(R u1 Z8 1)⟩,Z950,(R u34 Z1910 34),(R Z2908 u119 119)⟩,⟨⟨Z331,Z4010,Z331,Z331⟩,(R u32 Z1202 32),Z2097,Z3319⟩,⟨⟨Z532,Z4122,Z532,Z532⟩,(R Z1441 u96 96),Z2341,Z3618⟩,⟨Z723,(R u98 Z1742 98),Z2665,Z3809⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),Z1962,(R u57 Z2971 57)⟩,⟨⟨Z395,(R Z4030 u23 23),Z395,Z395⟩,(R u57 Z1251 57),(R u98 Z2160 98),Z3422⟩,⟨⟨(R Z588 u44 44),(R Z4140 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1500,(R u63 Z2385 63),Z3684⟩,⟨Z777,Z1780,(R (R Z2724 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3967,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1076,Z2013,(R u108 Z3111 108)⟩,⟨⟨(R u65 Z437 65),Z4051,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),(R u108 Z2259 108),Z3493⟩,⟨⟨Z633,Z4161,Z633,Z633⟩,Z1535,(R Z2461 u44 44),Z3739⟩,⟨(R u32 Z796 32),(R u98 Z1828 98),Z2768,Z3874⟩⟩,⟨⟨⟨Z275,Z3985,Z275,Z275⟩,(R u82 Z1120 82),Z2044,(R Z3228 u125 125)⟩,⟨⟨Z498,Z4104,Z498,Z498⟩,(R Z1391 u123 123),(R Z2302 u61 61),Z3572⟩,⟨Z660,(R u32 Z1623 32),(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,Z2805,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3931 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,(R u34 Z1922 34),(R u57 Z2920 57)⟩,⟨⟨Z335,Z4016,Z335,Z335⟩,Z1214,Z2117,Z3327⟩,⟨⟨Z543,Z4126,Z543,Z543⟩,Z1453,Z2345,Z3633⟩,⟨Z729,Z1752,Z2679,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3953,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R Z1982 u55 55),Z3003⟩,⟨⟨Z402,Z4036,Z402,Z402⟩,(R Z1285 u121 121),(R (R Z2191 u44 44) u59 59),Z3446⟩,⟨⟨(R u108 Z604 108),Z4145,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u32 Z1504 32),(R u63 Z2394 63),Z3692⟩,⟨(R u32 Z783 32),Z1791,Z2745,Z3848⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3972 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),Z2018,Z3194⟩,⟨⟨(R u65 Z446 65),(R Z4056 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1334 82),(R (R u108 Z2271 108) u112 112),Z3500⟩,⟨Z640,(R Z1547 u96 96),(R (R Z2538 u97 97) u121 121),Z3749⟩,⟨Z808,(R u108 (R u98 Z1839 98) 108),Z2781,Z3881⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3995,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u95 Z1160 95),(R Z2058 u112 112),(R u63 Z3265 63)⟩,⟨⟨Z513,Z4108,Z513,Z513⟩,(R u32 Z1400 32),(R (R Z2323 u111 111) u125 125),Z3578⟩,⟨Z670,(R u32 (R Z1630 u31 31) 32),(R (R Z2641 u119 119) u123 123),Z3791⟩,⟨(R u82 Z906 82),Z1886,Z2875,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3938,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),(R u98 Z1938 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z344,(R Z4022 u23 23),Z344,Z344⟩,Z1227,(R u34 Z2135 34),Z3335⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,(R (R Z1469 u31 31) u61 61),Z2362,Z3641⟩,⟨(R Z748 u31 31),Z1765,Z2690,Z3828⟩⟩,⟨⟨⟨Z139,Z3957,Z139,Z139⟩,(R Z1044 u23 23),Z1988,(R Z3015 u121 121)⟩,⟨⟨Z406,(R Z4041 u112 112),Z406,Z406⟩,(R u18 Z1297 18),(R u108 Z2198 108),Z3460⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,(R u32 Z1513 32),(R u63 Z2401 63),Z3716⟩,⟨(R u32 Z787 32),(R Z1796 u97 97),(R Z2751 u125 125),Z3859⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3976,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),Z2026,(R Z3200 u61 61)⟩,⟨⟨(R u65 Z452 65),Z4060,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1362 u31 31),Z2276,Z3524⟩,⟨Z648,(R u127 (R u95 Z1595 95) 127),(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨(R (R Z828 u96 96) u112 112),Z1855,Z2788,Z3885⟩⟩,⟨⟨⟨Z307,(R Z3999 u112 112),Z307,Z307⟩,(R u95 Z1169 95),(R u57 Z2067 57),(R u63 Z3269 63)⟩,⟨⟨Z519,Z4113,Z519,Z519⟩,(R u32 Z1407 32),(R (R Z2328 u111 111) u125 125),Z3595⟩,⟨Z702,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3797⟩,⟨(R u82 Z912 82),Z1893,(R Z2883 u55 55),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3942,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),(R u98 Z1948 98),Z2965⟩,⟨⟨Z353,(R Z4026 u23 23),Z353,Z353⟩,Z1241,(R u98 Z2152 98),Z3372⟩,⟨⟨Z557,(R Z4135 u112 112),Z557,Z557⟩,(R u95 Z1475 95),Z2374,Z3661⟩,⟨(R u95 Z758 95),Z1770,Z2699,Z3833⟩⟩,⟨⟨⟨Z185,Z3962,Z185,Z185⟩,Z1065,(R (R Z2008 u111 111) u119 119),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨(R u1 Z421 1),Z4045,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),(R u108 Z2252 108),Z3467⟩,⟨⟨Z628,Z4156,Z628,Z628⟩,Z1525,(R Z2456 u44 44),Z3724⟩,⟨Z792,(R u34 Z1811 34),Z2757,Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3981 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),Z2034,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z489,Z4081,Z489,Z489⟩,(R (R Z1367 u31 31) u59 59),Z2294,Z3559⟩,⟨Z653,(R (R u95 Z1600 95) u96 96),(R u98 (R u82 Z2586 82) 98),Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,Z2795,Z3897⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4006,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u32 Z1196 32),(R u57 Z2083 57),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z528,Z4117,Z528,Z528⟩,Z1424,Z2332,Z3614⟩,⟨Z719,(R u98 Z1735 98),Z2654,Z3803⟩,⟨Z926,(R Z1901 u97 97),Z2901,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3928,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z332,Z4013,Z332,Z332⟩,(R Z1205 u23 23),Z2103,Z3321⟩,⟨⟨Z533,Z4123,Z533,Z533⟩,(R Z1442 u96 96),Z2342,Z3619⟩,⟨Z724,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2670,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1000 82),Z1965,(R u57 Z2972 57)⟩,⟨⟨Z399,(R Z4032 u23 23),Z399,Z399⟩,(R u57 Z1254 57),(R u98 Z2163 98),Z3432⟩,⟨⟨(R Z590 u44 44),Z4141,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u32 Z1501 32),(R u63 Z2388 63),Z3686⟩,⟨Z778,Z1781,(R (R Z2726 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3969,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),Z2014,(R u108 Z3113 108)⟩,⟨⟨(R u65 Z440 65),Z4053,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),(R u108 Z2265 108),Z3495⟩,⟨⟨Z634,Z4163,Z634,Z634⟩,Z1536,Z2488,Z3741⟩,⟨(R u32 Z797 32),(R u98 Z1829 98),Z2776,Z3875⟩⟩,⟨⟨⟨Z287,Z3986,Z287,Z287⟩,(R u82 Z1121 82),Z2047,(R Z3229 u128 128)⟩,⟨⟨(R Z509 u66 66),(R Z4105 u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1394,Z2307,Z3574⟩,⟨Z663,(R u32 (R Z1627 u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3786⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,Z2859,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3934,(R u65 Z28 65),(R u65 Z28 65)⟩,Z964,(R u98 Z1932 98),(R u57 Z2921 57)⟩,⟨⟨Z336,(R Z4017 u23 23),Z336,Z336⟩,Z1215,(R u34 Z2122 34),Z3328⟩,⟨⟨Z544,Z4127,Z544,Z544⟩,Z1455,Z2351,Z3635⟩,⟨Z735,Z1754,Z2680,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3954,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R Z1983 u55 55),Z3004⟩,⟨⟨Z403,Z4038,Z403,Z403⟩,Z1288,(R (R Z2193 u44 44) u59 59),Z3447⟩,⟨⟨(R u108 Z606 108),Z4146,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1506,(R u63 Z2396 63),Z3697⟩,⟨Z784,Z1792,(R (R Z2747 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3973,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),Z2019,Z3196⟩,⟨⟨(R u65 Z447 65),Z4057,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1341,(R (R u108 Z2272 108) u112 112),Z3505⟩,⟨Z643,(R Z1548 u96 96),(R (R Z2539 u97 97) u121 121),Z3756⟩,⟨Z814,(R u108 (R u98 Z1840 98) 108),Z2782,Z3882⟩⟩,⟨⟨⟨Z300,Z3996,Z300,Z300⟩,Z1161,(R Z2059 u112 112),(R u63 Z3266 63)⟩,⟨⟨Z516,Z4109,Z516,Z516⟩,(R u32 Z1401 32),(R Z2324 u111 111),Z3579⟩,⟨Z671,(R u32 (R Z1631 u31 31) 32),(R (R Z2642 u119 119) u123 123),Z3792⟩,⟨(R u82 Z907 82),Z1887,Z2878,Z3911⟩⟩⟩,⟨⟨⟨⟨Z88,Z3939,Z88,Z88⟩,(R u18 Z972 18),(R u98 Z1942 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z345,(R Z4023 u23 23),Z345,Z345⟩,(R Z1229 u96 96),(R u108 (R u98 Z2145 98) 108),Z3337⟩,⟨⟨Z551,Z4132,Z551,Z551⟩,(R (R Z1470 u31 31) u61 61),Z2363,Z3642⟩,⟨(R Z749 u31 31),Z1766,Z2691,Z3829⟩⟩,⟨⟨⟨Z172,Z3959,Z172,Z172⟩,(R Z1046 u23 23),Z1997,(R Z3016 u121 121)⟩,⟨⟨(R u1 Z411 1),Z4042,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1299 18),(R u108 Z2205 108),Z3462⟩,⟨⟨Z620,Z4152,Z620,Z620⟩,(R u32 Z1514 32),(R u63 Z2402 63),Z3719⟩,⟨(R u32 Z789 32),Z1799,(R (R Z2752 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3977,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z2028,(R Z3201 u61 61)⟩,⟨⟨Z455,Z4061,Z455,Z455⟩,(R (R Z1363 u31 31) u59 59),Z2281,Z3525⟩,⟨Z650,(R u127 (R u95 Z1597 95) 127),(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨Z830,Z1860,Z2789,Z3886⟩⟩,⟨⟨⟨Z309,(R Z4000 u112 112),Z309,Z309⟩,(R u95 Z1172 95),(R u57 Z2070 57),(R u63 Z3270 63)⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,(R u32 Z1411 32),Z2329,Z3596⟩,⟨Z703,(R u34 (R u1 Z1669 1) 34),Z2647,Z3799⟩,⟨(R u82 Z914 82),Z1894,(R Z2884 u55 55),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3943 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R u98 Z1950 98),(R u57 Z2966 57)⟩,⟨⟨Z377,(R Z4027 u23 23),Z377,Z377⟩,(R u57 Z1242 57),(R u108 (R u98 Z2154 98) 108),Z3384⟩,⟨⟨Z558,(R Z4136 u112 112),Z558,Z558⟩,(R u95 Z1476 95),Z2375,Z3663⟩,⟨(R u95 Z764 95),Z1777,Z2700,Z3835⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3963 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1070,(R (R Z2009 u111 111) u119 119),(R Z3093 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4046,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1311,(R u108 Z2253 108),Z3488⟩,⟨⟨Z630,Z4157,Z630,Z630⟩,Z1532,(R Z2458 u44 44),Z3735⟩,⟨(R u32 Z793 32),(R u34 Z1812 34),Z2761,Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3982 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),Z2040,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z491,(R Z4085 u112 112),Z491,Z491⟩,(R u95 Z1372 95),(R Z2297 u61 61),Z3560⟩,⟨Z654,(R u32 Z1617 32),(R u98 (R u82 Z2587 82) 98),Z3769⟩,⟨(R u18 (R u1 Z840 1) 18),Z1872,Z2799,Z3898⟩⟩,⟨⟨⟨Z328,Z4007,Z328,Z328⟩,(R u32 Z1197 32),Z2086,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z529,Z4118,Z529,Z529⟩,Z1429,Z2333,Z3615⟩,⟨Z720,(R u98 Z1736 98),Z2655,Z3805⟩,⟨Z937,(R Z1903 u97 97),Z2904,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3929,(R u65 Z24 65),(R u65 Z24 65)⟩,Z961,(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z333,Z4014,Z333,Z333⟩,Z1211,(R (R Z2114 u97 97) u121 121),Z3323⟩,⟨⟨Z539,(R Z4124 u112 112),Z539,Z539⟩,Z1447,Z2343,Z3620⟩,⟨Z725,Z1746,Z2673,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1007 82),Z1971,Z2981⟩,⟨⟨Z400,(R Z4033 u23 23),Z400,Z400⟩,Z1256,Z2170,Z3437⟩,⟨⟨(R u108 Z595 108),Z4142,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u32 Z1502 32),(R u63 Z2390 63),Z3690⟩,⟨(R u32 Z780 32),Z1789,Z2732,Z3845⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3970,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),Z2016,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1329 82),(R u108 Z2269 108),Z3496⟩,⟨⟨Z637,Z4164,Z637,Z637⟩,Z1545,(R u57 Z2499 57),Z3745⟩,⟨Z804,(R u108 (R u98 Z1836 98) 108),Z2778,Z3879⟩⟩,⟨⟨⟨Z288,Z3993,Z288,Z288⟩,(R u95 Z1157 95),Z2053,(R u63 Z3235 63)⟩,⟨⟨(R Z510 u66 66),Z4106,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1395 32),Z2311,Z3575⟩,⟨Z664,(R u32 (R Z1628 u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,Z2871,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3935,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,(R u98 Z1936 98),(R u57 Z2922 57)⟩,⟨⟨Z341,(R Z4018 u23 23),Z341,Z341⟩,Z1218,(R u34 Z2125 34),Z3331⟩,⟨⟨Z545,Z4128,Z545,Z545⟩,Z1464,Z2354,Z3637⟩,⟨(R Z745 u31 31),Z1763,Z2681,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3955,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1032,(R Z1984 u55 55),Z3010⟩,⟨⟨Z404,Z4039,Z404,Z404⟩,(R u18 Z1290 18),(R (R Z2195 u44 44) u59 59),Z3456⟩,⟨⟨(R u108 Z607 108),Z4149,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1509,(R u63 Z2398 63),Z3703⟩,⟨(R u32 Z785 32),(R Z1794 u97 97),(R (R Z2748 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3974,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1088 18),Z2020,(R Z3198 u61 61)⟩,⟨⟨(R u65 Z449 65),Z4058,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1343,(R (R u108 Z2274 108) u112 112),Z3517⟩,⟨Z645,(R u127 (R u95 Z1592 95) 127),(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R (R Z826 u96 96) u112 112),Z1852,Z2783,Z3883⟩⟩,⟨⟨⟨Z302,Z3997,Z302,Z302⟩,(R u95 Z1163 95),(R Z2063 u112 112),(R u63 Z3267 63)⟩,⟨⟨Z517,Z4110,Z517,Z517⟩,Z1404,(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),(R Z2643 u119 119),Z3793⟩,⟨(R u82 Z909 82),Z1888,(R Z2880 u55 55),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3940,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),(R u98 Z1943 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z346,(R Z4024 u23 23),Z346,Z346⟩,Z1235,(R u98 Z2148 98),Z3339⟩,⟨⟨Z554,(R Z4133 u112 112),Z554,Z554⟩,(R (R Z1471 u31 31) u61 61),Z2364,Z3644⟩,⟨(R u95 Z753 95),Z1768,Z2696,Z3830⟩⟩,⟨⟨⟨Z174,Z3960,Z174,Z174⟩,Z1053,(R (R Z2005 u111 111) u119 119),Z3071⟩,⟨⟨(R u1 Z417 1),Z4043,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1303 18),Z2211,Z3463⟩,⟨⟨Z621,Z4153,Z621,Z621⟩,(R u32 Z1515 32),Z2449,Z3721⟩,⟨Z790,(R u34 Z1800 34),Z2753,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3979,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),Z2029,Z3220⟩,⟨⟨Z469,Z4063,Z469,Z469⟩,(R (R Z1364 u31 31) u59 59),Z2283,Z3546⟩,⟨Z651,(R u127 (R u95 Z1598 95) 127),(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z2793,Z3895⟩⟩,⟨⟨⟨Z315,Z4004,Z315,Z315⟩,(R Z1178 u119 119),(R u57 Z2076 57),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z524,(R Z4115 u112 112),Z524,Z524⟩,(R u32 Z1412 32),Z2330,Z3602⟩,⟨Z705,(R u34 Z1719 34),Z2652,Z3800⟩,⟨(R u82 (R Z916 u66 66) 82),Z1898,Z2897,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),Z1958,(R u57 Z2968 57)⟩,⟨⟨Z383,(R Z4028 u23 23),Z383,Z383⟩,Z1247,(R u108 (R u98 Z2157 98) 108),Z3385⟩,⟨⟨Z564,(R Z4137 u112 112),Z564,Z564⟩,(R u95 Z1487 95),(R Z2376 u112 112),Z3665⟩,⟨(R u95 Z767 95),Z1778,(R (R Z2721 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3964,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1071,(R (R Z2010 u111 111) u119 119),(R (R Z3094 u44 44) u59 59)⟩,⟨⟨(R u1 Z424 1),Z4048,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),(R u108 Z2257 108),Z3489⟩,⟨⟨Z631,Z4158,Z631,Z631⟩,Z1533,Z2459,Z3737⟩,⟨(R u32 Z794 32),(R u98 Z1826 98),Z2762,Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3983,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),Z2041,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z492,Z4095,Z492,Z492⟩,(R u95 Z1378 95),(R Z2299 u61 61),Z3561⟩,⟨Z657,(R u32 Z1618 32),Z2594,Z3773⟩,⟨(R u82 (R u65 Z859 65) 82),Z1874,Z2802,Z3899⟩⟩,⟨⟨⟨Z329,Z4008,Z329,Z329⟩,(R u32 Z1199 32),Z2091,Z3317⟩,⟨⟨Z530,Z4119,Z530,Z530⟩,Z1436,Z2335,Z3616⟩,⟨Z721,(R u98 Z1737 98),Z2656,Z3806⟩,⟨(R Z938 u23 23),Z1905,(R (R Z2906 u119 119) u128 128),(R Z3922 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R u34 Z1917 34),(R Z2911 u128 128)⟩,⟨⟨Z334,Z4015,Z334,Z334⟩,Z1212,(R (R Z2115 u97 97) u121 121),Z3325⟩,⟨⟨Z542,Z4125,Z542,Z542⟩,Z1452,Z2344,Z3632⟩,⟨Z726,Z1751,Z2678,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3952 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1008 82),(R Z1979 u55 55),Z2991⟩,⟨⟨Z401,Z4034,Z401,Z401⟩,(R Z1283 u121 121),Z2185,Z3445⟩,⟨⟨(R u108 Z598 108),Z4143,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u32 Z1503 32),(R u63 Z2392 63),Z3691⟩,⟨Z781,Z1790,Z2736,Z3847⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3971,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1082 18),Z2017,Z3177⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1332 82),(R (R u108 Z2270 108) u112 112),Z3498⟩,⟨⟨Z638,Z4167,Z638,Z638⟩,Z1546,Z2511,Z3746⟩,⟨Z805,(R u98 Z1837 98),Z2779,Z3880⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3994,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1158,Z2056,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,(R u32 Z1399 32),Z2320,Z3577⟩,⟨Z665,(R u32 (R Z1629 u31 31) 32),Z2630,Z3789⟩,⟨(R u82 Z902 82),Z1882,Z2872,(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u98 Z1937 98),(R u57 Z2932 57)⟩,⟨⟨Z342,(R Z4020 u23 23),Z342,Z342⟩,Z1224,(R u34 Z2134 34),Z3333⟩,⟨⟨Z547,Z4129,Z547,Z547⟩,(R Z1468 u31 31),Z2361,Z3639⟩,⟨(R Z747 u31 31),Z1764,Z2682,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3956,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1043,Z1985,(R Z3013 u121 121)⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,(R u18 Z1293 18),(R Z2196 u59 59),Z3458⟩,⟨⟨Z612,Z4150,Z612,Z612⟩,Z1510,(R u63 Z2399 63),Z3706⟩,⟨Z786,(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3858⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3975,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1089 18),Z2025,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z450 65),Z4059,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1344,(R (R u108 Z2275 108) u112 112),Z3521⟩,⟨Z646,(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨(R (R Z827 u96 96) u112 112),Z1854,Z2787,Z3884⟩⟩,⟨⟨⟨Z305,Z3998,Z305,Z305⟩,(R u95 Z1166 95),Z2064,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z518,Z4112,Z518,Z518⟩,(R u32 Z1406 32),(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3794⟩,⟨(R u82 Z910 82),Z1892,(R Z2881 u55 55),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3941,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),(R u98 Z1944 98),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z347,(R (R Z4025 u23 23) u112 112),Z347,Z347⟩,Z1236,(R u98 Z2151 98),Z3341⟩,⟨⟨Z556,(R Z4134 u112 112),Z556,Z556⟩,(R (R Z1473 u31 31) u61 61),Z2365,Z3649⟩,⟨(R u95 Z756 95),Z1769,Z2697,Z3831⟩⟩,⟨⟨⟨Z184,Z3961,Z184,Z184⟩,Z1057,(R Z2006 u111 111),Z3086⟩,⟨⟨(R u1 Z420 1),Z4044,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1305 18),(R (R Z2222 u111 111) u123 123),Z3465⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,(R u32 Z1516 32),Z2450,Z3722⟩,⟨(R u32 Z791 32),(R u34 Z1802 34),Z2755,Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3980,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),Z2031,Z3223⟩,⟨⟨Z486,Z4064,Z486,Z486⟩,(R (R Z1366 u31 31) u59 59),Z2285,Z3553⟩,⟨Z652,(R u127 (R u95 Z1599 95) 127),(R u98 (R u82 Z2583 82) 98),Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z2794,Z3896⟩⟩,⟨⟨⟨Z318,Z4005,Z318,Z318⟩,Z1182,(R u57 Z2080 57),(R u63 Z3272 63)⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,(R u32 Z1413 32),Z2331,Z3613⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),Z2653,Z3801⟩,⟨Z917,(R Z1900 u97 97),Z2898,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z997 82),Z1959,(R u57 Z2969 57)⟩,⟨⟨Z388,(R Z4029 u23 23),Z388,Z388⟩,(R u57 Z1248 57),(R u108 (R u98 Z2158 98) 108),Z3395⟩,⟨⟨Z568,(R Z4139 u112 112),Z568,Z568⟩,(R Z1498 u125 125),(R Z2377 u112 112),Z3670⟩,⟨(R Z772 u111 111),Z1779,(R (R Z2722 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨Z194,Z3965,Z194,Z194⟩,Z1074,Z2011,(R (R Z3096 u44 44) u59 59)⟩,⟨⟨(R u1 Z426 1),Z4049,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),(R u108 Z2258 108),Z3491⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,Z1534,(R Z2460 u44 44),Z3738⟩,⟨Z795,(R u108 (R u98 Z1827 98) 108),Z2767,Z3873⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3984,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1119 82),Z2043,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z497,Z4103,Z497,Z497⟩,(R u95 Z1384 95),(R Z2300 u61 61),Z3564⟩,⟨Z659,(R u32 Z1620 32),Z2597,Z3774⟩,⟨(R u82 (R u65 Z862 65) 82),Z1875,Z2804,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z330,Z4009,Z330,Z330⟩,(R u32 Z1200 32),Z2094,Z3318⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,Z1440,Z2339,Z3617⟩,⟨Z722,(R u98 Z1739 98),Z2664,Z3808⟩,⟨(R Z940 u23 23),(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128),Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
