import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 109962438246537) (lf 4058707078566841466894) (lf 102264245534736) (lf 109962438246537)) (node (lf 121506840682637) (lf 53332287348761) (lf 128656685744206) (lf 121506840682637)) (node (lf 15906349229) (lf 133606435250403) (lf 15906349229) (lf 15906349229)) (node (lf 33539064422427) (lf 1990771) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 13758734477) (lf 132505178595533) (lf 136349643374616) (lf 13758734477)) (node (lf 53328528777233) (lf 4501428942933745811482) (lf 136354072559706) (lf 53328528777233)) (node (lf 97318524526737) (lf 1908841) (lf 97318524526737) (lf 97318524526737)) (node (lf 103916332548268) (lf 134706416484532) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 7674566190327676371080) (lf 63228026216531) (lf 1490998) (lf 7674566190327676371080)) (node (lf 127005338443943) (lf 121510733455517) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685058227) (lf 129758144512170) (lf 12685058227) (lf 12685058227)) (node (lf 126457663258823) (lf 136905641107641) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 7969822186296669536392) (lf 16443416725) (lf 128655343566906) (lf 7969822186296669536392)) (node (lf 58827831894059) (lf 53332555800657) (lf 58827831894059) (lf 58827831894059)) (node (lf 101167352135830) (lf 7449960551) (lf 101167352135830) (lf 101167352135830)) (node (lf 14698520779) (lf 1007711) (lf 14698520779) (lf 14698520779)))) (node (node (node (lf 1400973) (lf 113813078204559) (lf 126453501706256) (lf 1400973)) (node (lf 8117414155484147122316) (lf 136903762043093) (lf 119861129461846) (lf 8117414155484147122316)) (node (lf 4058562945784431820814) (lf 1892455) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 103916399648939) (lf 134706483716307) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1187983) (lf 114912858284177) (lf 119857237147676) (lf 1187983)) (node (lf 15100813469) (lf 120960977617098) (lf 136354475212896) (lf 15100813469)) (node (lf 132503030849681) (lf 132506789404841) (lf 132503030849681) (lf 132503030849681)) (node (lf 4228309039) (lf 8121147479) (lf 4228309039) (lf 4228309039))) (node (node (lf 1237015) (lf 133605361377491) (lf 123157516910646) (lf 1237015)) (node (lf 126455515512999) (lf 1008927827197329612) (lf 126455515512999) (lf 126455515512999)) (node (lf 12416622741) (lf 129207784521898) (lf 12416622741) (lf 12416622741)) (node (lf 15638012103) (lf 1007707) (lf 15638012103) (lf 15638012103))) (node (node (lf 1286299) (lf 4353854988144777773078) (lf 1687630) (lf 1286299)) (node (lf 129205167038635) (lf 436900846807679008) (lf 129205167038635) (lf 129205167038635)) (node (lf 66524279136281) (lf 7449927727) (lf 66524279136281) (lf 66524279136281)) (node (lf 15772377291) (lf 974911) (lf 15772377291) (lf 15772377291)))) (node (node (node (lf 1663119) (lf 114363102445710) (lf 102264782405656) (lf 1663119)) (node (lf 87971266216078) (lf 123709622509721) (lf 131955757547606) (lf 87971266216078)) (node (lf 96218744414351) (lf 128108608643271) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366643826858) (lf 134156727894226) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 13892722831) (lf 123709085556881) (lf 131951865233436) (lf 13892722831)) (node (lf 1008894837687255184) (lf 1810525) (lf 136354877866086) (lf 1008894837687255184)) (node (lf 102816619602099) (lf 1117024664621220008) (lf 102816619602099) (lf 102816619602099)) (node (lf 14228750536) (lf 7986896951) (lf 14228750536) (lf 14228750536))) (node (node (lf 118209782161559) (lf 133055538446547) (lf 133053121708086) (lf 118209782161559)) (node (lf 12416524455) (lf 1008927826794610844) (lf 12416524455) (lf 12416524455)) (node (lf 1499191) (lf 132507057873069) (lf 1499191) (lf 1499191)) (node (lf 15638143177) (lf 8255332411) (lf 15638143177) (lf 15638143177))) (node (node (lf 14698127515) (lf 119311441649815) (lf 1884262) (lf 14698127515)) (node (lf 15772115115) (lf 123709890896033) (lf 15772115115) (lf 15772115115)) (node (lf 136901614297257) (lf 508967238281003056) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906480331) (lf 549504033107984446) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 909820593553129612) (lf 53331750412305) (lf 123155503644696) (lf 909820593553129612)) (node (lf 10335993998) (lf 9150593986187708924056) (lf 126458467762266) (lf 10335993998)) (node (lf 96768768655502) (lf 127558852821190) (lf 96768768655502) (lf 96768768655502)) (node (lf 1548349) (lf 2007157) (lf 1548349) (lf 1548349))) (node (node (lf 13892968591) (lf 8855446076609906966672) (lf 126455514972206) (lf 13892968591)) (node (lf 12081004712) (lf 6510321693) (lf 133057014022256) (lf 12081004712)) (node (lf 102266796671155) (lf 4501501008774590709802) (lf 102266796671155) (lf 102266796671155)) (node (lf 127007486189767) (lf 2039929) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 101715631349911) (lf 14295916693) (lf 117660227125306) (lf 101715631349911)) (node (lf 11879653513) (lf 6376087639) (lf 11879653513) (lf 11879653513)) (node (lf 101717107957911) (lf 7584211051) (lf 101717107957911) (lf 101717107957911)) (node (lf 58829979639883) (lf 67077994807388) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 14698373275) (lf 118761685827734) (lf 2031736) (lf 14698373275)) (node (lf 15906218155) (lf 15101206689) (lf 15906218155) (lf 15906218155)) (node (lf 833265998702641304) (lf 16175177905) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832738445) (lf 16644964576) (lf 14832738445) (lf 14832738445))))) (node (node (node (node (lf 109962438312073) (lf 4058707078016750108686) (lf 1179664) (lf 109962438312073)) (node (lf 121508719763613) (lf 66526426882073) (lf 131955220676686) (lf 121508719763613)) (node (lf 15906218125) (lf 15705358563) (lf 15906218125) (lf 15906218125)) (node (lf 4501284810151336230938) (lf 4501537042520553046098) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 918828892453732493) (lf 114912858316945) (lf 102265050841116) (lf 918828892453732493)) (node (lf 53328528744465) (lf 4501428942383386017818) (lf 126458870415456) (lf 53328528744465)) (node (lf 132503030849709) (lf 66528037642343) (lf 132503030849709) (lf 132503030849709)) (node (lf 103915929829532) (lf 136355885252788) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 7674638256168252850316) (lf 120410953392339) (lf 113261912113206) (lf 7674638256168252850316)) (node (lf 127005875314855) (lf 121510733389981) (lf 127005875314855) (lf 127005875314855)) (node (lf 12148170901) (lf 1062978719843958954) (lf 12148170901) (lf 12148170901)) (node (lf 126458200129735) (lf 1121530463204868280) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 7969822190145161576584) (lf 1761367) (lf 131953878499386) (lf 7969822190145161576584)) (node (lf 102816082665643) (lf 436900847076180048) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352037526) (lf 7449960527) (lf 101167352037526) (lf 101167352037526)) (node (lf 129207314800843) (lf 1007679) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 1663117) (lf 114363102478534) (lf 128652524994576) (lf 1663117)) (node (lf 10805797015) (lf 119311441764505) (lf 123159664394326) (lf 10805797015)) (node (lf 4058562945234340462606) (lf 4353927054535982596134) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 103916399648923) (lf 134706483716275) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 11745239183) (lf 132506252353743) (lf 123155772080156) (lf 11745239183)) (node (lf 10805780625) (lf 120960977617050) (lf 128658296356966) (lf 10805780625)) (node (lf 1080961228892078224) (lf 136904835915977) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1679561) (lf 8121147447) (lf 1679561) (lf 1679561))) (node (node (lf 47832447000599) (lf 119861130461395) (lf 126456051843126) (lf 47832447000599)) (node (lf 126456052383911) (lf 1008927827197329564) (lf 126456052383911) (lf 126456052383911)) (node (lf 16443187381) (lf 1941613) (lf 16443187381) (lf 16443187381)) (node (lf 13490512009) (lf 1007675) (lf 13490512009) (lf 13490512009))) (node (node (lf 12550643867) (lf 4353854988144777674774) (lf 1753174) (lf 12550643867)) (node (lf 12550791339) (lf 15101305049) (lf 12550791339) (lf 12550791339)) (node (lf 101717107974297) (lf 7449731119) (lf 101717107974297) (lf 101717107974297)) (node (lf 1053962173398221003) (lf 909407) (lf 1053962173398221003) (lf 1053962173398221003)))) (node (node (node (lf 1400987) (lf 113813011087502) (lf 1245208) (lf 1400987)) (node (lf 10738679958) (lf 136903762043081) (lf 133055269191766) (lf 10738679958)) (node (lf 792729753094504590) (lf 128108608643239) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 103366643826842) (lf 134156727894194) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1433743) (lf 123709085524113) (lf 136349911810076) (lf 1433743)) (node (lf 1417385) (lf 6510321755) (lf 131957099724906) (lf 1417385)) (node (lf 133602945179827) (lf 1925227) (lf 133602945179827) (lf 133602945179827)) (node (lf 1630279) (lf 7986798679) (lf 1630279) (lf 1630279))) (node (node (lf 14429905047) (lf 14564368595) (lf 136351656640566) (lf 14429905047)) (node (lf 11342766217) (lf 6510338139) (lf 11342766217) (lf 11342766217)) (node (lf 4353710855362368028694) (lf 132507057627309) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 14564270217) (lf 8255266907) (lf 14564270217) (lf 14564270217))) (node (node (lf 120409073885339) (lf 118211661586583) (lf 1917034) (lf 120409073885339)) (node (lf 1053944579064430763) (lf 15101304993) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 136901614297241) (lf 508967238280806448) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832771277) (lf 2040049) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 10537279629) (lf 62127843434513) (lf 126454038577176) (lf 10537279629)) (node (lf 1318945) (lf 1794139) (lf 128657491050586) (lf 1318945)) (node (lf 96218677297294) (lf 127558852821158) (lf 96218677297294) (lf 96218677297294)) (node (lf 4094124061) (lf 8121131123) (lf 4094124061) (lf 4094124061))) (node (node (lf 1187857) (lf 8855446076609906933904) (lf 128654538260526) (lf 1187857)) (node (lf 1368103) (lf 123709890978005) (lf 136355548954736) (lf 1368103)) (node (lf 133053122248883) (lf 130307900334251) (lf 133053122248883) (lf 133053122248883)) (node (lf 127008023060679) (lf 545000433883217976) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 119309428072601) (lf 14832836821) (lf 119859250413626) (lf 119309428072601)) (node (lf 15637815465) (lf 6376087631) (lf 15637815465) (lf 15637815465)) (node (lf 101717107859607) (lf 7584211047) (lf 101717107859607) (lf 101717107859607)) (node (lf 129206509478091) (lf 67077994676284) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 14698373275) (lf 118211594469526) (lf 119860592590926) (lf 14698373275)) (node (lf 12685025453) (lf 1013430876934635680) (lf 12685025453) (lf 12685025453)) (node (lf 1116994424628740264) (lf 132507057660081) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8707854109071898132620) (lf 83572547584016) (lf 8707854109071898132620) (lf 8707854109071898132620))))) (node (node (node (node (lf 1171597) (lf 114912858300615) (lf 113259361976336) (lf 1171597)) (node (lf 8117288054694580748428) (lf 66526963769369) (lf 133054732320846) (lf 8117288054694580748428)) (node (lf 1433647) (lf 16242229475) (lf 1433647) (lf 1433647)) (node (lf 4501284810151336165402) (lf 4501537042520553046066) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 1171471) (lf 123709085573321) (lf 1277980) (lf 1171471)) (node (lf 10805813401) (lf 121510733439179) (lf 128657893703776) (lf 10805813401)) (node (lf 97318524493969) (lf 136905372803303) (lf 97318524493969) (lf 97318524493969)) (node (lf 4228341815) (lf 8121147507) (lf 4228341815) (lf 4228341815))) (node (node (lf 116560313385109) (lf 133605092925651) (lf 117659958689846) (lf 116560313385109)) (node (lf 127005875364007) (lf 123709890928797) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443154611) (lf 129758144315562) (lf 16443154611) (lf 16443154611)) (node (lf 14027399367) (lf 1007731) (lf 14027399367) (lf 14027399367))) (node (node (lf 1269787) (lf 4353854988144777773126) (lf 133053390143546) (lf 1269787)) (node (lf 11745468587) (lf 436900847076180000) (lf 11745468587) (lf 11745468587)) (node (lf 100617260679318) (lf 7449960495) (lf 100617260679318) (lf 100617260679318)) (node (lf 14698537163) (lf 974959) (lf 14698537163) (lf 14698537163)))) (node (node (node (lf 1269903) (lf 936862535504150670) (lf 131951059927056) (lf 1269903)) (node (lf 10805797007) (lf 123709622509769) (lf 126458199326806) (lf 10805797007)) (node (lf 97318524510375) (lf 4353927054535982366758) (lf 97318524510375) (lf 97318524510375)) (node (lf 102816351084699) (lf 134706483585203) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 13892722831) (lf 123709085573265) (lf 126454307012636) (lf 13892722831)) (node (lf 15100813465) (lf 120960977551514) (lf 131956831289446) (lf 15100813465)) (node (lf 1466419) (lf 136904835915945) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 7986896999) (lf 1745097) (lf 1745097))) (node (node (lf 12282175639) (lf 133055269994707) (lf 128655075131446) (lf 12282175639)) (node (lf 126456052433063) (lf 1008927827197264028) (lf 126456052433063) (lf 126456052433063)) (node (lf 12685058197) (lf 7584194667) (lf 12685058197) (lf 12685058197)) (node (lf 14564335817) (lf 8255332459) (lf 14564335817) (lf 14564335817))) (node (node (lf 14698127515) (lf 4353854987594686316566) (lf 1785946) (lf 14698127515)) (node (lf 129205167055019) (lf 123709890961569) (lf 129205167055019) (lf 129205167055019)) (node (lf 136901614297269) (lf 1974385) (lf 136901614297269) (lf 136901614297269)) (node (lf 14027432139) (lf 909375) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 1663131) (lf 1712209) (lf 113259898847256) (lf 1663131)) (node (lf 10738679950) (lf 119311441666201) (lf 136353804124246) (lf 10738679950)) (node (lf 96768768688294) (lf 128108608413863) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643761306) (lf 134156727763122) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1695887) (lf 132506252353681) (lf 1425454) (lf 1695887)) (node (lf 1482921) (lf 53332555816989) (lf 133056611369066) (lf 1482921)) (node (lf 133603213615283) (lf 4501501009324950700106) (lf 133603213615283) (lf 133603213615283)) (node (lf 56630687948871) (lf 7986798647) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 117659959230615) (lf 14832804051) (lf 1523770) (lf 117659959230615)) (node (lf 15637749927) (lf 6510338135) (lf 15637749927) (lf 15637749927)) (node (lf 4353710854812276670486) (lf 131957302050988) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 15638012041) (lf 8255266875) (lf 15638012041) (lf 15638012041))) (node (node (lf 1532059) (lf 118761685926086) (lf 1966192) (lf 1532059)) (node (lf 11879686315) (lf 123709622460577) (lf 11879686315) (lf 11879686315)) (node (lf 136901614280857) (lf 508967238012370992) (lf 136901614280857) (lf 136901614280857)) (node (lf 15906513101) (lf 2040033) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 13758505101) (lf 62128917192721) (lf 128653061865496) (lf 13758505101)) (node (lf 18143888220177) (lf 4501428942933745877066) (lf 131956025983066) (lf 18143888220177)) (node (lf 1450033) (lf 127558852591782) (lf 1450033) (lf 1450033)) (node (lf 103916399665309) (lf 136905641320661) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 97317584773261) (lf 8855446076609772716176) (lf 131953073193006) (lf 97317584773261)) (node (lf 56628540203047) (lf 123709890977997) (lf 136355683172466) (lf 56628540203047)) (node (lf 133053390684339) (lf 130307900137643) (lf 133053390684339) (lf 133053390684339)) (node (lf 127008023109831) (lf 545000433077911608) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 7969714099905612644488) (lf 16443449557) (lf 123157785346106) (lf 7969714099905612644488)) (node (lf 15637881001) (lf 6376054863) (lf 15637881001) (lf 15637881001)) (node (lf 100617327796375) (lf 7584211023) (lf 100617327796375) (lf 100617327796375)) (node (lf 13893214411) (lf 67077457805372) (lf 13893214411) (lf 13893214411))) (node (node (lf 121506840682651) (lf 1777753) (lf 123159127523406) (lf 121506840682651)) (node (lf 11879686285) (lf 1859683) (lf 11879686285) (lf 11879686285)) (node (lf 1116994424494424216) (lf 132506789224625) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1695823) (lf 85771570872336) (lf 1695823) (lf 1695823))))) (node (node (node (node (lf 1269901) (lf 114912858267791) (lf 123154966773776) (lf 1269901)) (node (lf 8117414157133615939724) (lf 123709622509781) (lf 136353267253326) (lf 8117414157133615939724)) (node (lf 4058562945784431853582) (lf 16242262243) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 4501284809600976371738) (lf 4501537042520552914994) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 43433863553039) (lf 132505178595529) (lf 113260167282716) (lf 43433863553039)) (node (lf 10805813393) (lf 121510733439131) (lf 131956428636256) (lf 10805813393)) (node (lf 132503030849705) (lf 132506789404873) (lf 132503030849705) (lf 132503030849705)) (node (lf 4228341807) (lf 8121147495) (lf 4228341807) (lf 4228341807))) (node (node (lf 116560313417877) (lf 133605361361107) (lf 119858981978166) (lf 116560313417877)) (node (lf 100067236446375) (lf 123709890863261) (lf 100067236446375) (lf 100067236446375)) (node (lf 12685090997) (lf 1062978719843958954) (lf 12685090997) (lf 12685090997)) (node (lf 14564270279) (lf 1007723) (lf 14564270279) (lf 14564270279))) (node (node (lf 50031738724379) (lf 3468384250458863616022) (lf 136351925076026) (lf 50031738724379)) (node (lf 129204361732267) (lf 436900847076114464) (lf 129204361732267) (lf 129204361732267)) (node (lf 1515577) (lf 7449927759) (lf 1515577) (lf 1515577)) (node (lf 15772278987) (lf 974943) (lf 15772278987) (lf 15772278987)))) (node (node (node (lf 1400975) (lf 114363102478478) (lf 136349106503696) (lf 1400975)) (node (lf 10805764239) (lf 136904298930391) (lf 128657222615126) (lf 10805764239)) (node (lf 97318524510351) (lf 4353927053985891008550) (lf 97318524510351) (lf 97318524510351)) (node (lf 846779546229620890) (lf 133605898215603) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 11745239183) (lf 132505178595473) (lf 128653330300956) (lf 11745239183)) (node (lf 15100813457) (lf 120410617757850) (lf 133056342933606) (lf 15100813457)) (node (lf 63225878470707) (lf 1080992019110232232) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745101) (lf 7986896983) (lf 1745101) (lf 1745101))) (node (node (lf 14429659287) (lf 133055538430163) (lf 131953610063926) (lf 14429659287)) (node (lf 11879653543) (lf 995415378645057692) (lf 11879653543) (lf 11879653543)) (node (lf 16443220149) (lf 132507057873101) (lf 16443220149) (lf 16443220149)) (node (lf 15638077641) (lf 8255332443) (lf 15638077641) (lf 15638077641))) (node (node (lf 12550643867) (lf 119311441748119) (lf 1835104) (lf 12550643867)) (node (lf 15772016811) (lf 15101305041) (lf 15772016811) (lf 15772016811)) (node (lf 101717107875993) (lf 508967238281003088) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832738507) (lf 778303) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1663147) (lf 62128917192783) (lf 117657945423896) (lf 1663147)) (node (lf 10738647182) (lf 136903762043033) (lf 123159932829786) (lf 10738647182)) (node (lf 96768768688270) (lf 127008828350631) (lf 96768768688270) (lf 96768768688270)) (node (lf 102816283967642) (lf 133605831098546) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 13892968591) (lf 8855378520966094717072) (lf 123156980039726) (lf 13892968591)) (node (lf 1482925) (lf 6241869853) (lf 136355146301546) (lf 1482925)) (node (lf 133603213631667) (lf 4501501009324950503466) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211393167559) (lf 7986667575) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 1253401) (lf 16443416787) (lf 113262180548666) (lf 1253401)) (node (lf 12416589993) (lf 6510338127) (lf 12416589993) (lf 12416589993)) (node (lf 101717107957927) (lf 131957301805228) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663051) (lf 8255135803) (lf 1663051) (lf 1663051))) (node (node (lf 1794203) (lf 118761685926038) (lf 1982578) (lf 1794203)) (node (lf 12684992683) (lf 15101272225) (lf 12684992683) (lf 12684992683)) (node (lf 136901614182553) (lf 16175177937) (lf 136901614182553) (lf 136901614182553)) (node (lf 15906611405) (lf 1974497) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 13758603405) (lf 123709085573325) (lf 131951596797976) (lf 13758603405)) (node (lf 53328528777241) (lf 4501428942933745877018) (lf 133055537627226) (lf 53328528777241)) (node (lf 62125695688721) (lf 127008761233574) (lf 62125695688721) (lf 62125695688721)) (node (lf 103916399599773) (lf 136905641320629) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 114910844690577) (lf 1728595) (lf 102266795671606) (lf 114910844690577)) (node (lf 100617059377319) (lf 123709890977949) (lf 100617059377319) (lf 100617059377319)) (node (lf 12416622771) (lf 129758144512202) (lf 12416622771) (lf 12416622771)) (node (lf 117661570236615) (lf 16712114361) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 7969822190145161576596) (lf 16443482325) (lf 126456320278586) (lf 7969822190145161576596)) (node (lf 1400875) (lf 1843297) (lf 1400875) (lf 1400875)) (node (lf 101167352135846) (lf 7584210991) (lf 101167352135846) (lf 101167352135846)) (node (lf 129207314784459) (lf 1007727) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 121508719730843) (lf 66526963769431) (lf 126457662455886) (lf 121508719730843)) (node (lf 15906250925) (lf 63229100089443) (lf 15906250925) (lf 15906250925)) (node (lf 1531963) (lf 16174948529) (lf 1531963) (lf 1531963)) (node (lf 4058707078566841499662) (lf 100065222246416) (lf 4058707078566841499662) (lf 4058707078566841499662))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d225fc24904e9 0x11fa260c403023e 0x6c2261c35b06ba 0x71410744c5839a) (w 0xd7c21c44c78426 0xda421e4439895a 0x106a21cc43906b6 0x3c107441b850a)) (q (w 0x12c420d84a28993 0x132e03281928837 0x6c2266c3010631 0xf5c1f84295852a) (w 0x13460688160899f 0xcc2269c1e30551 0x7b426244d581aa 0x6c226bc211098b))) (q (q (w 0x70a111c2230452 0xeea114c213098e 0x69c21a44d984fe 0x1376027827689b7) (w 0x9fc142846b0826 0xf5422d44df84fa 0xea424644e187a6 0xd8425644e3874e)) (q (w 0xecc24a44e586b2 0x84a271c4e30962 0xeac22544d789ae 0xed425844e7874e) (w 0x57a273c4e708a6 0x13a6061831d01ba 0x262275c0af012d 0x52c1d144ed80a6)))) (q (q (q (w 0x7140e682788297 0x13c6008834489df 0x39c0918351022e 0x132e0cc84ca89e7) (w 0xc6a27ac13f0271 0x11c419284f7818a 0x11e423a84350882 0x13e60278096864b)) (q (w 0x25227dc04f0125 0x13c02e44fd8072 0xf2422d44ff8522 0x140e0de820a8a03) (w 0xa52282c1e508d1 0x2b427f42958516 0x11bc16a846a89ff 0x142610f81b08a0f))) (q (q (w 0xedc220450b88d2 0x3140b2450d88d6 0x122c1d484a88a1f 0x144e01a80948a23) (w 0xe408b451580ea 0x14661e283da8a2f 0x146e23a835d08d1 0x25228ec1e50559)) (q (w 0x148621a851f8066 0x148e22081a900ea 0x9cc109452588aa 0x64c00981908a4f) (w 0x14ae00781968a53 0x262296c03508d1 0x6a421a452f8066 0x11a422080390a63))))) (q (q (q (q (w 0x14d601c80988a67 0x14de23c83a508ed 0x110429cc3ab08f1 0x11241d584a88a77) (w 0x14fe1d784768a7b 0xc041a0454188d6 0x15160de82108a87 0x151e06083290639)) (q (w 0x152610880110415 0x138423083d70935 0x152e062831c89c3 0x5c2a6c0c50235) (w 0x84410781c30a9f 0x3ac08d4551806e 0x11e419184748aa7 0x11a22aac3f507ee))) (q (q (w 0x156621a855786d6 0x12ca2adc143008d 0x124a2aec36106b6 0x10f22afc3b3075a) (w 0x10ea2b0c4b306ca 0x10ee2b0835f06b2 0x10dc2b0c3650949 0x10ac15b8496886f)) (q (w 0x159608083448ac7 0x7d41ab456781ee 0x6b40d7823c8ad3 0x15b61cd83ba8ad7) (w 0x15be0cd80e10309 0x24a2b8c12f0305 0x68a2b9c04f014a 0x4bc1c245758106)))) (q (q (q (w 0x4b41c2457787c2 0x4fc0a381928af3 0xfac070810a8af7 0xf841c2410b87de) (w 0x15f60cd851887c3 0xe1a2bfc34d07b9 0x5a40a945818736 0xb4612a82d08b07)) (q (w 0xf6a0a9c0bb02a5 0x89c0d845858572 0xf6615883d88b0f 0x162600980150691) (w 0x162e00780110691 0xaba2c6c34b06e5 0x2f4084458f80ee 0x42e05e810a8b23))) (q (q (w 0x164e07b80fb022d 0x32c2cac0cf022d 0x1666009811a8b2f 0xab21dec3210779) (w 0x14b4263459b80ee 0xab415d82bd0362 0xb74234850700ee 0x141e23582d908da)) (q (w 0x11b416e846903ca 0x11e22cec46b05b2 0x1240aa459f82d2 0x6dc14381b08b43) (w 0x2622d1c27b04ee 0x11b402980770022 0x16962ce846905b6 0xb4c16b850508d9)))))) (q (q (q (q (q (w 0x16a60db82788b4f 0x13b22d5c0150125 0xbdc13c80150412 0x11bc2d280530b56) (w 0x166a104c59d0b4e 0x169603b809305e6 0xdca2d5c249055d 0x14c2d24373869a)) (q (w 0xb6c23682d708de 0x2622d2c59d0412 0x16be03b85ad8a5a 0x16c62ce80530b4a) (w 0x83a268c4d10191 0xbe410745b38a5a 0x14b404b84690412 0x11bc2ce80530b4a))) (q (q (w 0x8262d8846d05a6 0x142a2d2c1bd0425 0x83a285c469044a 0x66c21245b1801a) (w 0x45c00980948b6b 0x33406580cf05f2 0xa1c2968275037a 0x167410481fd0a16)) (q (w 0x16e612d81b08b6f 0x16ee0f984ef04ee 0xb4c2c7c58f08d9 0x83a2dbc5b708de) (w 0x16fe06685bd8072 0x16742db85030412 0x11a416d858e8b6f 0xbe404b458f8b6e)))) (q (q (q (w 0x83c10982730b6f 0x11b416d84690a5a 0x17062c7859d0486 0x11a428585030b7d) (w 0x140e2e082090b3a 0x16fe03b82f30a3d 0x104c2e1c58308f1 0x13fc02483c30b8b)) (q (w 0x34c13c83a1008e 0x6ec05a80d101aa 0xa342df80cd018e 0x166c15e82bf0362) (w 0x110405d83ef07ce 0x11b412485c10412 0x16742c7850305b6 0x84c139809881a7))) (q (q (w 0x11b4234852d00ee 0x34c23782d305ae 0x45a069c59d0b1e 0x32c06780d3002e) (w 0x8242ce81bd019a 0x140e03b809889ff 0xaaa066c5970199 0x3340dd81b10576)) (q (w 0x140c139801703c2 0xb6c237846d00ee 0x167427f846905ae 0x34c00880d30412) (w 0x163e00880d289ff 0x33418c832b0b85 0x110405d83ef07ce 0x26402784130092))))) (q (q (q (q (w 0x9d41248307002a 0x13fc104858f002e 0x167416b846f051a 0x34c16d846d03d2) (w 0x11b4169846e8b2f 0x11a410881e5044a 0x163c27f80d30b2e 0x16fe05b812a8b2f)) (q (w 0xc6406a83f50661 0x33413a8245060e 0x79c285822b050e 0x8242ce81fd0422) (w 0x165c00b858f09fe 0x33606985a708de 0x6c4121828704e9 0x167416d846d03c2))) (q (q (w 0x169c237859709fe 0x33423440d381a6 0xa340d840cd81a6 0x58c22040d3850e) (w 0x2620f0c16702d2 0xf9c2c14209802a 0x4410444ff87de 0x160e059817c8a17)) (q (w 0x15b22c7c1ef0555 0xa3c209847903c2 0x11dc13c827d0522 0x9ec06683e70492) (w 0x15b6296821283c3 0x11ac16e859788d2 0x165a0f0c50b03c2 0x142c0f0846f05ae)))) (q (q (q (w 0x11a4285856c83c3 0x7860f0846d05b6 0x11b22b6c2550361 0xfd423c459780ee) (w 0xbcc049459d8736 0x11b42cb82ad0b2e 0x16cc23445c18a16 0x16ce28585c105b6)) (q (w 0x16da2e0c19308a9 0x11a42d981e1040e 0x16dc16d85968b6f 0x16dc16d846d055a) (w 0x81c04b450b8a16 0xaec23682db08d2 0x142c0f982f10362 0x7860f085b3038a))) (q (q (w 0xb5c16985af08d9 0x149a0f0c1e108de 0xb5c23485a7006a 0x1dc15781e108de) (w 0x65a103c46f0b4e 0xf84178c455025a 0x11ca285c3e70aee 0xd24238852785fe)) (q (w 0xe6c28582fd063e 0x33400783f508f2 0xbcc04a457788ee 0xa9412485770b2f) (w 0x14c220820704e6 0x142a2bbc1e100ee 0xabc00b81e90a4e 0x142e03b84770b3a))))))) (q (q (q (q (q (q (w 0x142c2d580110b2d 0x15dc13a81bb08e2 0x34c029844100ee 0x78415d82bd0362) (w 0x5415542bd840e 0xaf4124850b8552 0x15de15e82aa8a4f 0xaf42bb80150551)) (q (w 0x15de17c80948553 0xbfc1f0810b05e1 0x10d4238839b004e 0xfd408d831f08f2) (w 0x110404a80af0806 0x11a4239830700a6 0x79400b801103d2 0x3341f38077055a))) (q (q (w 0x149c23b82bd040e 0x42e15481e104e6 0x13041a6855506e1 0x6f408d847308e2) (w 0x84423a801703ce 0xbec05783f7041e 0x11bc23480cd07d6 0x81e16d852d05a6)) (q (w 0xaa62cb8015041d 0x81a15ec0bd09fd 0xb4c23784690552 0x42c23682db0a5a) (w 0x34c0ee820c840f 0x11bc234820704e2 0x11b416d852d05a6 0x15da103c1e10216)))) (q (q (q (w 0x81c2968213002a 0xb4c23782db08d2 0x11ba106c10b08da 0xaa6169827187ea) (w 0x10d408c811d06e9 0xaa423c8323057a 0x78402480cd07d6 0x11d410a84130a5a)) (q (w 0x11bc16d84690456 0x3bc08d40cd85a6 0x6f406684708553 0x13c2208207041a) (w 0x11b416d846900a6 0xaba066c1e10216 0xb74282410b83d2 0x33423582d908da))) (q (q (w 0x784066850683c3 0x7861128508819b 0x322103c0390425 0x13440b2420d81a2) (w 0xbc60a783a2857b 0x5921b8c0290129 0xc8c1ba43e1826e 0xfae09b819687cf)) (q (w 0x13fe01480af0129 0xb32283c1c7037d 0xba2165c2cb035e 0x92413b42cd843a) (w 0x149e12f83908a13 0xe5a2bbc58f055d 0xc5c182458f826e 0x169e1d283f08b3b))))) (q (q (q (q (w 0x16be0e781c50639 0x16ce1ae821703fd 0xf1c1ac834d0669 0xce60ec8338866b) (w 0x16de0a2814f0321 0x46a2e1c1bd04f5 0x542d845958b2a 0x171e1d383f08b63)) (q (w 0x2522e4c1370725 0x12c13545cb80da 0x173e024826a8b9b 0xb922e8c21903fd) (w 0x3c41f545d3856a 0x30c194831a8bab 0x176614282e48baf 0xba22edc2b305c9))) (q (q (w 0xac417245dd8432 0x17860da826a8bbf 0xfc22f1c2b905c9 0xf2c1f845e586ce) (w 0x17a601a80988bcf 0xb9a2f5c0350425 0xacc17145ed842a 0x17c61e483f08bdf)) (q (w 0x2522f9c0ad00a9 0x19c0c145f58022 0xadc15041838336 0x17e60e082748bef) (w 0x57a2fdc035041d 0x2d406445fd8192 0x70413c45ff82be 0x58a301c0530c03)))) (q (q (q (w 0x85c171460581ae 0x181e061831a85c7 0x4cc1c94609865a 0x135418f460b873e) (w 0x4c04c44d58632 0x79c26483488c1b 0x183e032829e8993 0x582308c2d30be1)) (q (w 0x35419743c18782 0xe5c0a283a2865f 0x3c41a246138722 0x185e15982e68c2b) (w 0xa8230cc07b055d 0x17e230dc3d700ce 0x5c19f461d850e 0x24a310c3410c3f))) (q (q (w 0x6f413a462380ea 0x150c180861e8c4b 0x24c00680968c3f 0x18a60d982008c4f) (w 0xaa212fc25f05e1 0xf2c2b742a98066 0x15be0d2815485e3 0xa72315c2d504d5)) (q (w 0xb5c174462d8792 0x18c616985da8c5f 0x1732319c2d3053d 0xedc1f845cd8502) (w 0xbc60d382f08c6b 0x17322d9c2d70b65 0x56427a45cd876e 0x18de1e983f082b3)))))) (q (q (q (q (q (w 0xa7a31cc1d90539 0x18ee1ed84cb8996 0xa8a0c0c181066d 0x12c13442a383b2) (w 0x149e12a85268c7b 0x18fe1c98257072d 0x18da19ac1d90669 0xd42a2463786c6)) (q (w 0x21c0a680448a8b 0xbf419a4085810a 0x53609b8528810f 0xe0a320c3ab07e1) (w 0x764316464385fe 0x191e033829e8c8b 0xd5a1b7c35d06dd 0x192e1a4864981f2))) (q (q (w 0x169a326c35d07e1 0x17d415643cf879e 0x193e1e683f08beb 0x57a2d3c3c50b4d) (w 0x40304651827a 0x19561e883f08ca7 0x25227cc0ad09f1 0xadc2be465780ee)) (q (w 0x196611f82768afb 0x9d214ec23f0539 0x26c173465b849e 0x197e0dd83188cbb) (w 0x184a330c04f04f1 0xc0419f46638602 0x199e00882ac8ccb 0x77e1a781df067d)))) (q (q (q (w 0x16aa334c1bb04e9 0x7a4156466b80e2 0xd22337c07b0cdb 0x72418d467181e2) (w 0x85c1744673863e 0xe8c0a585fe8ceb 0x6540a0813a8bff 0x196a33bc1970277)) (q (w 0x57a32dc1ad0376 0xae41734679826e 0xb0c16081b08cf7 0xd240fb86488cfb) (w 0x1dc3364649867e 0x19fe10b82e68cdb 0x4f2340c0c70635 0x1a0e0b28163027e))) (q (q (w 0x26413c80250c51 0x131612984c48c53 0x6c2342c34f067d 0x197a149c2930512) (w 0xf041c9465f8656 0x85c1a6836e8783 0x1a1e0f981b086df 0x17f2344c1370325)) (q (w 0xc0432f468b826e 0x1a3e0de83188d1b 0x134a348c24104c9 0xa0431e44d384a6) (w 0x1a4e03480948c7b 0xab234ac14f0325 0x96c26946978cfa 0x1a160ed868489a7))))) (q (q (q (q (w 0xa7a28cc39b0a31 0x79c10746598cb2 0xe4234dc02d0d33 0x82a34ec245073a) (w 0x8842c341db83b6 0x1a7e0eb862c8b0f 0x84c350c0150129 0x151412285868d47)) (q (w 0x6dc2a446a58c4a 0x15b60f7856c8d4f 0x93a354c1b304d5 0x7d40d846ab84a6) (w 0x1abe12082688d5b 0xfc2330c2950cc1 0x4bc2b746b189c6 0x1ace10e867a8adf))) (q (q (w 0xc2a35ac04d012d 0xc404b430b85fa 0x135618084d48063 0x1ade1d180b706ad) (w 0x1a4a35cc2d505c9 0xde408b46bb8052 0x177c15646bd868a 0x1b0607581948d7f)) (q (w 0x1ae2361c3010691 0xd641b946b98502 0xa0416a82e886e7 0x1b1e07881968d8b) (w 0x15fa364c3cb087d 0x67405c457f878e 0xb140d8419d833e 0xeb432a46cb858e)))) (q (q (q (w 0x6540a081968cab 0x1b3e15a86328d9b 0x1b4612e82530721 0x45a369c129022d) (w 0xc0436846d586f6 0x1b5e09181168da3 0x46a36cc2530495 0x161236dc5950196)) (q (w 0x2521ccc19b0732 0x84236ec06b0152 0x69c1f846df8072 0x1994180864a8dc3) (w 0x1abe1d786ae8c97 0xa82371c06705e1 0x89c10542a183b2 0x7d60fa84c88dcb))) (q (q (w 0x68a0a9c153063d 0x1d404c44c98282 0xab412a86868dcf 0x16f4343c1c5055e) (w 0x1ba60f28077040e 0x4e2375c37f0ad5 0x1bb61cb8391028a 0x9e2377c2ff061d)) (q (w 0x702262c211098a 0x9ec13b86f1838e 0xe440a283968de7 0x4e41cb46f58492) (w 0x19da37ac2490dea 0x20401146f781d6 0x1be601984ec8047 0x81a37dc0c502c5)))))))) (q (q (q (q (q (q (q (w 0x34400b80cb037a 0x1bf601c8119022e 0x83c0de80170db5 0xfcc09546ff8422) (w 0x1a8e01a86a28e03 0xc6418f80d5018d 0x17e12c805e8633 0xc7a381c1f706ad)) (q (w 0x1a1c1074705837a 0x6ec0d846878426 0x1c260de83188e0f 0x2d4068813d02c1) (w 0xd12385c6830192 0x1c36009837786ee 0x170a0f9c1f30479 0x13160de85a5098a))) (q (q (w 0x62084c0270211 0xd5a081c0f90206 0x13bc353470f8202 0x1a9e0f2868689df) (w 0x186412682550559 0x93612a824c8e23 0xe12113c2270385 0x7c41a4471385fe)) (q (w 0x14c422041f18682 0x1c56318846c8a63 0xd0231ec3b70c79 0xedc244471786a2) (w 0x1c3c0ca4719888e 0xf0a387c1f10682 0x65a38dc1cd039e 0xe6c2be471d80f2)))) (q (q (q (w 0x1c7e00681168afb 0x652319c2410c65 0x1c7c0ca472180ea 0x1c9612083868e47) (w 0x15fa393c21b06e5 0x48c38f4729856e 0xe4c31f814a8e57 0x1152396c4770297)) (q (w 0x14c422081a50aa6 0x1cc629880330e5f 0x1c4a399c3f708dd 0x592389c4770736) (w 0x39408a4735809a 0xf8438947378246 0x1c4e21a81a708aa 0x1341f483e30a5e))) (q (q (w 0xf841c384768e73 0xa7a1c3c3e907c6 0x1a0c124846d0566 0x11ac26e823f070e) (w 0xfbc1f1827d04fe 0xfa41dd8065009a 0x1acc20143878e72 0x26c05280ab084a)) (q (w 0x1cdc0198475012e 0xf8422a81a7086a 0xfbc1c3839b08ee 0xcc3894387809a) (w 0x11ba1ddc3e907c6 0xeec1c38097015a 0x2e423c8735025a 0x5ac0b9816f009a))))) (q (q (q (q (w 0xe1e23881670e62 0x11dc1dc81570295 0x4fc0a543bb8736 0xe6c23b83bb02f6) (w 0xe1c06883330606 0x34406543bb8772 0x6d418746b3870e 0xe0a187c3ed07d2)) (q (w 0x13721c1c3e907c6 0xe0c11f827b0de2 0x11c417f830f08d6 0xee439681fd0176) (w 0xe1c3598157009a 0xc3e19983030776 0x11bc26e84d908d5 0x59c1f480ad00b6))) (q (q (w 0xe0e01c80c880b7 0x183c04c46f1812e 0x109411f82b70706 0x11a437880a500b6) (w 0x1341f783e3061e 0xeec1c386b301a2 0xc3e026850280b7 0x11b418780330191)) (q (w 0xe1c06886b300b6 0x11e40b980ca80b7 0x16e1c380d100b6 0x69409f81470b81) (w 0x64a064c44102f6 0x69c22a819701ee 0x55c06280b9086a 0x32e06880c902d6)))) (q (q (q (w 0x34409f815702f5 0x11040d285248327 0x1d40d38454861f 0x11521c1c0c5086a) (w 0x11040d2838780ea 0x86417343838706 0x26415c85330777 0x164212840308de)) (q (w 0x26c05280ab015a 0x16c1c183ef061e 0xc3c0b980ca861f 0x115202dc05b0706) (w 0x17b42d840cb89b6 0xfbc234852d0132 0x11bc15c83bb0572 0x2b402c84250806))) (q (q (w 0xfbc04d80a50156 0xc3e33981be80b3 0x140e22a80590c45 0x69c292c0330869) (w 0x14c2281c5030a67 0x140c02685c18066 0x25c026872e8bdb 0x16602d80590bda)) (q (w 0x55c02dc075032d 0x2b42c2846e8bdb 0x10940cc83e30126 0xe6c03a8195033e) (w 0x5cc23c83e108ee 0x16423980e90bda 0x14c40b7816b0172 0x69e21a81a708aa)))))) (q (q (q (q (q (w 0x11aa307c301063d 0x1152359c471036a 0x6940738593032a 0x5d40bb84410172) (w 0xc0418d417782e6 0x140e28180988de3 0x2e40d2816b0881 0x39c06b871388aa)) (q (w 0x1cbe08d811901da 0x11d41a083230615 0x5ac05c812301fe 0x16423983ed07d2) (w 0xe0c23880d10176 0xc2e0d3810d0a06 0x6940a3819108a9 0x434185844102f6))) (q (q (w 0x64c23c80d1034e 0x3b4073871282f7 0x11b42fb84248327 0xd1403c806b03ae) (w 0x2e40d280ff08aa 0x5ec0b981750882 0x140c03283ef07c6 0x1cbc0688193022e)) (q (w 0xcc0d3805908e6 0x5dc0644175834e 0x1cbc22a80d100ea 0x14c42208033034a) (w 0x1642398175009a 0x3260a3819080b3 0x5d606b80d10229 0x18ca0bbc5990a5d)))) (q (q (q (w 0x954125417b87c6 0x38c2c981948327 0x32609f80c881c7 0x44e06b80d10225) (w 0x69e10c821d0905 0x5ea185c0ad012d 0xe0c15e417b856a 0xf8c367450380a6)) (q (w 0x164c17b846e8b27 0xbde2368425047e 0xfa4186c5550619 0x164c237455587da) (w 0xbdc13c81b30aaa 0x194212846d08e2 0x3404b807700d2 0x314379823f0176))) (q (q (w 0xbde02981570a06 0x1c7c01f82f90161 0x16428182f70b62 0x3404b80690026) (w 0x32a17bc15700a6 0x3400982f70236 0x140e1f785dc85ef 0xbde06582f70df1)) (q (w 0x11542aac1a50881 0x63a2eec2f70b27 0x44c0bc813f028e 0x63e07585dc8227) (w 0x1d401984ed0225 0x44e02c85dd031e 0x17720c7c08d0329 0x17b608985310bda))))) (q (q (q (q (w 0x2e40cf83f50161 0x17de298805902e2 0x11dc23c82b30a31 0x18ce0cc846d08de) (w 0x2cc31980a90345 0xf8401485f702fa 0x62c04c8093027e 0x14c02c81650bba)) (q (w 0x68a2fbc1130a62 0x2a41fa817d0166 0x14c402c8165027e 0x2c404186668c67) (w 0xa404985f70c66 0x14c0b2818b0132 0x44c29885dd00b2 0x188c2ee85ed031e))) (q (q (w 0x1774089853100a6 0x63e03a84ec8317 0x44c29885dd0316 0x17b603c81948317) (w 0x14c2fbc00f0131 0x44c298818b0c47 0x10a2089c5dd00ea 0x6520c5c2b30572)) (q (w 0x10a603a8095001e 0x16aa2eec3ef05c9 0xfb41ba46338022 0x1c4e035851e8d9f) (w 0x1cbe0d581ad059d 0x12722b1c18b0ac5 0x8cc0d847318afe 0x3ec38f47358462)))) (q (q (q (w 0x8ea0c8c191032e 0x46211cc2390356 0x35c0688175001e 0xf3e16d83ce8477) (w 0xaaa323c3d70c8d 0x71c266407380e6 0x30c09c41d183a2 0x1ce619886808e6f)) (q (w 0x4e239dc14b02c1 0xc9c0d8473d82c6 0xa0c20c473f869e 0xa04254441984fe) (w 0x105a20cc4190842 0xe5a20bc48b050a 0xe3409e448b8496 0x6bc11b413d828a))) (q (q (w 0x105c24a4237835a 0xad4323438d8832 0x9dc09e8160882f 0x45600781148e83) (w 0x3141e181c9065d 0x14c13c81630e82 0x11e4235811307e6 0x104c23782850502)) (q (w 0xc34238474184fa 0x58c0d980bb018a 0x11ac02982f704f2 0xfd420984790506) (w 0xfa40bf827d0e82 0x5fc065855507da 0xc36019809685ef 0x1cac23c832f0785))))))) (q (q (q (q (q (q (w 0x98404c801309be 0x2e401981ad04b2 0x98613e81430ab6 0x9fc23c83990785) (w 0x7540e5866108d6 0x98403080010356 0x2ac052846f084a 0x58405f80c5061a)) (q (w 0x9f4220804d02c6 0xbdc065805907c6 0xc2a0d2c17f034a 0x32c2c9804d0066) (w 0x69617b817f034a 0x4620eac0370dfd 0xdfc08b4115822a 0x2c2130c5b10026))) (q (q (w 0x18aa17bc03f052a 0xfa4377430b836a 0xb64357430d87da 0x60e1e4818286ff) (w 0xb9a1ccc2d50b99 0xb7413244df85a6 0xf5e1eb86e08ab7 0xb920a9c3ab02a5)) (q (w 0xb5431e45cd85a6 0x18f616b867e85ab 0xce2330c2d70ce9 0xb5c326433986c6) (w 0x18de16d863685af 0x193a16cc2d90d21 0xe8c1c9464d875e 0x6fc26643a38c7e)))) (q (q (q (w 0x19d60f186868c9f 0xff61fe8219084d 0x45a213c19b0a31 0x18ac237467f81de) (w 0x173e2e780988d23 0x6941f783e9036a 0x13b423580c508e2 0x155408b81190026)) (q (w 0x1abe0bf80cb0066 0x89e2de8227040d 0x1b861f783e904d5 0x1612377c14102c1) (w 0x39405c458587c6 0x5c11446ff8266 0x11a430680530e83 0x46406281170d5e))) (q (q (w 0x5fc06585550a66 0x14c2f0846a8a67 0x4c38f460d8092 0x1c7e04f84248d5f) (w 0x1d0e18d86730661 0x83a185c3e90615 0xcc3494745802e 0x93c03b84ec8e8f)) (q (w 0x1bcc13c82530066 0xc123a4c0c500a6 0x134049474b871e 0x1b433385ca8e9b) (w 0x199e00680928b97 0x1b3e299811d0d9d 0x10940f285d308d9 0xfbc350809b014e))))) (q (q (q (q (w 0x136c234802f034a 0x1a860ad811a8ba7 0x100c23485d30b79 0x85410e821709b6) (w 0x74c39782fa8ba7 0x100c09280410006 0x1342de84690436 0x5403b8069000e)) (q (w 0xcc10a8095012e 0x124370846a8e9f 0x16c40d9853509da 0x100c10d84690dbe) (w 0x694237874f015e 0x174c10a85330aaa 0x11f22e9c4db0066 0xd5a3a7c4070436))) (q (q (w 0x1b3a3a8c34103e2 0x8241a246cf8ba6 0x174c08e837308e6 0x136c07a803301fe) (w 0x35c2aa816d0172 0x136c01986a10a66 0x15540b680b901ea 0xc7a104c53301ae)) (q (w 0x82423c430f861e 0xc7e0f382288413 0xfbc1fa85ef08dd 0x17be23685d3034a) (w 0xaba350c6e908d1 0x9c23a9c307071e 0x1d4c18784710616 0x57c276804908d6)))) (q (q (q (w 0x43400b801302c6 0x1a840fe81a5021e 0x155429984db0bde 0xcc03b85ce821f) (w 0x136c0d283ef07d2 0x43c2a68471036a 0x1dc276846b0d42 0x136c2aa85ef0066)) (q (w 0xf40fc8022821f 0x3bc00c82ad01fa 0x1dc04a810f03d2 0x14cc23c85ef0066) (w 0x11c2011c20909b6 0xfb437d803d87ce 0x136c299811d0aaa 0x11c207ec0230ba6))) (q (q (w 0x4fc1918165018a 0x16406b817d0d9e 0x136c299855501fa 0x18aa07ec0230772) (w 0x152c087c46f0366 0x4ac009847109fe 0x2dc08d83210646 0x35c0be815b0d9e)) (q (w 0xdb429981a507d2 0x13401183b90092 0x14c23584db0066 0x1d0a0adc55501fa) (w 0x152a0bec6ff060e 0xfa40be80db0d52 0xdb429981a507de 0x57c029846b0092)))))) (q (q (q (q (q (w 0x8c1dc811b02b6 0x155407e82a90066 0x4741f6803d09b6 0x3f601185d30a66) (w 0xfb407e80c50079 0x174c26d8533023a 0x16f2011c5550046 0xf618d830f06fa)) (q (w 0x6941f783e90d51 0x3f62aa84ed08d6 0xfa407e83bd0a95 0x5b423c8167034a) (w 0x2e409f81650092 0x46c00981270246 0x8c23a80c50066 0x57c2aa853309b6))) (q (q (w 0x13b401e83070266 0xaa408d80170026 0x48c09380b90066 0x14cc2aa80c508ea) (w 0x1b8201ec02309b6 0x13b423581b5034a 0x3f601e84710aaa 0x3f607e80490131)) (q (w 0x11d426d822708d2 0x1554276803d0046 0x79c2f08468827f 0x11ac0d283ef07d2) (w 0x264024855509da 0x1a420adc03d08e2 0x11d40d283e90456 0x6b424541678046)))) (q (q (q (w 0xc3423b81670aa2 0x59e23584db0aaa 0x85411582e908dd 0x26c0b381b30dbe) (w 0x3f423481e5012a 0xc0c08d80bb02ba 0x1240ad801708e6 0xfbc276813f0132)) (q (w 0xf42388555034a 0x3f626d802308ea 0x3f426d8015040d 0x2c417b8060827f) (w 0x58404b814300d2 0x89c000811300a6 0x8ac10281c50442 0x2e4094803d0aaa))) (q (q (w 0x8c23a81270246 0x4fc07e853309b6 0x50e0898160827f 0x3f4234813f0b61) (w 0x6941f482d8827f 0x25c1fb80b082b7 0x1554099816100b2 0x49c09180b90252)) (q (w 0x14cc26d802308ea 0x1d240d681c08047 0x136c2aa8251049e 0x56e0da815a80b3) (w 0x1640ad86f308d5 0x46c236802308ee 0x136c009807700d2 0x7f407e803d08e2))))) (q (q (q (q (w 0xfa409f860d027e 0x11c42aa81a507de 0x8e26d8033007a 0x52a01ec05102c1) (w 0xb1c0694059826e 0x4fe09880b881fb 0x9b20a5c2570741 0x18620adc3ef07d2)) (q (w 0x67c09f416783d2 0x16e20bec197032a 0x67e13b827b038e 0x6963a880ff0681) (w 0x1d120e3c0c502bd 0x30c09f4209801e 0xb92113c16102c6 0x5d405c42d984fe))) (q (q (w 0x5c405c41758192 0x1a542e442f782da 0x4c00b85aa861b 0xda41b284aa8743) (w 0x6161ea8184877b 0xdfa1f3c3d10ae1 0x11821f7c04b0502 0x12ba1e6c3d1079a)) (q (w 0x1764208448b876a 0xaaa208c0cd08ba 0x67e1248577033e 0x7160e281cd097d) (w 0x65a0e6c0230bcd 0x1ec07883490e96 0xf1c25244db8c32 0x1641df85c88a67)))) (q (q (q (w 0xd041bc81a480b3 0xec41db8492834b 0xefe260847486f3 0x15561b583650901) (w 0x1b4a2b8c1370729 0xd9c10045b9805e 0x2dc2c145cf836a 0x174e01480968b07)) (q (w 0x1c8a2ecc02f0d25 0xd043a881a50202 0x3c42db40ed81da 0xd062e481370746) (w 0x6422f0c0c50229 0x2a4214419181d6 0x16de2db83a28bcf 0x2522f7c04d0df5))) (q (q (w 0x162c33f460d805e 0x7361ac81cc8cff 0x1882348c0ef0a2d 0x7a426d469586ae) (w 0x1a6e117869a89b7 0x5d2350c0c50551 0x1b020bac58301d6 0x8c1f8458380d6)) (q (w 0xe5c31f824a8d53 0x66e0cd87288d9f 0xf9a267c023099d 0x7cc10743e78046) (w 0xda435441f3898e 0x162c00986868da7 0x3fc1a246df8692 0x8c32a46e181ea))))))))) (q (q (q (q (q (q (q (q (w 0x124e1d284928cab 0x18f2303c0dd0c0d 0x51c0af46fb8562 0x157425547238282) (w 0xf2424d44e589ca 0xf1424f455d878e 0xea41d784bc893f 0x1d1615984a08e53)) (q (w 0x127a3a4c04906fd 0xf1425a449f8792 0xdac23e474b878e 0xd8c1ac84828ea3) (w 0x101410b840c8ea7 0xda423f41a7834e 0xcb418e440d86d6 0x65408084c8865b))) (q (q (w 0xedc1d9844a8eab 0x167e2cf84128eaf 0xfc23acc3630839 0xda42c8475b877a) (w 0x10bc15a85cc8b23 0xdac1af8482885f 0x1d7e0f483448ebb 0x1d8623480270805)) (q (w 0x185a26fc2b309bd 0xf7c39246178432 0x30c328472587ca 0x108e2f184228ca3) (w 0x10ba3b1c27f0c61 0x10be25b849b04fe 0x10ea3b2c1450171 0x12123b3c4390602)))) (q (q (q (w 0x4cc01e4769874a 0x1904254476b82d6 0x1ca424984948edb 0x12561e384b28927) (w 0x1ca6240834d0905 0x1d5c24683b50889 0x12341d784ae888b 0xacc24d448d8abe)) (q (w 0x1d5e29d83f08abf 0xfc23b7c37f08d9 0xda42e347718196 0x1dd607a80b88ee7) (w 0x1dde1d883ad0895 0x122e3bb848b08a1 0x12823bcc4e707e1 0x119c25b84330dc6))) (q (q (w 0x1dee1e584608dc7 0xff617485e307f9 0xf5621f83d50899 0x14023bec04d02c5) (w 0x1dfe1f885018796 0x1e061e583c508c9 0x1e0e20a8285090d 0x1992150c3d30541)) (q (w 0x12223c2c6c301f2 0xf72244c4a10752 0x175418143dd8e52 0x1dee1e3877a8e53) (w 0xd023c3c58b063d 0x8741b943418602 0x87408f83728f13 0x1e36159863c8f17))))) (q (q (q (q (w 0x1e3e22f83a708cd 0x1e461d283a7095d 0x103a3c9c3ad0979 0xfc0fd4795874a) (w 0xb601682108f2f 0x12c2328c0b50ca1 0x121a3c8c7910f26 0xeb425647698ed2)) (q (w 0x11fc1d684848f27 0x1e660de8278890b 0x135a3cdc7910eb5 0x36c18d44d7837a) (w 0x9340b3479d8186 0x1e7e24f874b0cde 0x17ea281c2810a05 0xa0424845fb83ca))) (q (q (w 0x1a4289441f883e 0x1e8603480928a27 0x195a3d1c0350d31 0x14c04b46578052) (w 0xd426247a58052 0x10462088466898b 0x189a3d3c077033d 0x8fc323462780a6)) (q (w 0x50e02981428c8f 0x61a1dfc105077d 0x8c0c141878046 0x61601181848307) (w 0x105a16ec2dd0b9d 0x29c35d42d385a6 0xce61e98338882f 0x1bba186c1310619)))) (q (q (q (w 0x6a42c843d3828e 0x41e1b581068353 0xa82130c03704c1 0x1e7c3c042a185b6) (w 0x1646008871085b7 0x2e2046c08d031d 0x9c2e840f981f2 0x17461a684a48b9f)) (q (w 0x1c9a205c3c70815 0x86c16e411f823e 0x123c141841c85bb 0x116413f845c8d77) (w 0x12b41b3848288b3 0x1bbe1f884c38986 0x12ba3cfc27f06fd 0x11f2257c4b506c2))) (q (q (w 0xc7a25ac4a306ce 0x108c22e47a9806e 0x12641b0849a8847 0x1eb6019818e8f57) (w 0x6c23d7c3a70d51 0x1d6c21a46698cd2 0x1ec629386128eb7 0x7ea285c2490a16)) (q (w 0xd6c25140218042 0x116423347b3894e 0x101c013810688b3 0x1ede05f81148f6b) (w 0xe8a3dcc0a30805 0x4dc2ea8303061a 0x4dc26883e08f77 0x83c07f856889a3)))))) (q (q (q (q (q (w 0x79c01b8117068a 0x1bc3dd40ff81de 0x1efe16f83f88f7b 0x10923e0c0290131) (w 0x1ee4209417b82f6 0x26c3a683710f87 0x9fc13b846a8f8b 0x27c20947c784fa)) (q (w 0x1a404b8425009a 0x61a3e4c00d0136 0x61e15e80e1025a 0x11cc23682a308d1) (w 0x1654370812a8547 0x1f2e1e584668dc3 0x1f3601a87490131 0x1f3423486b30ab5))) (q (q (w 0x11ac13f846b0482 0x1d322adc47708da 0x138c2ad47cd814a 0x94c300455b8f76) (w 0x1806379824f035a 0x1be4029803509a2 0x11ca268c55b09da 0x2e22adc47106c2)) (q (w 0x171c24c47cf8246 0x90402482688b8f 0xcc23584590132 0x8c06584650df2) (w 0x1e6c232c79105be 0x11fa3cdc4d1086a 0xfc41b4836b0f0e 0x1c2a3c3c435060a)))) (q (q (q (w 0x1e443cd878700a6 0x14ba3c3c4d108ca 0xfc4257879f0092 0x11941f844af88d6) (w 0x2e23cdc4d10f22 0x4091806102d6 0x194a000c5b9022e 0x82405c822f02d6)) (q (w 0x96405f800101ca 0x13bc3e38683049e 0x12040288001806e 0x9f41b08367083a) (w 0x423f4061850a 0x12ac20d836300a2 0x1e6c318827d00c2 0x11943c882df095e))) (q (q (w 0x63df878709a2 0x11ac030c27f0bb5 0x83c36a8342817f 0x93e07781e7006e) (w 0x1442ed82850825 0x405f824f0c02 0x63df83050f0e 0x1dc212cc52d09d9)) (q (w 0x13441a1c435077a 0x12be1d3847088cb 0x11642ee446588ca 0x10722eec2df0df2) (w 0x11aa20ec41b06c2 0x18623280610df2 0x13b2232c4d10ee1 0xdac23f8653806a))))) (q (q (q (q (w 0x9fc235846506d2 0x119625784350c62 0x1a442de837b0689 0x115a1bdc0ef03ce) (w 0x3bc2dc84010c2e 0x49c3db45bd86f6 0x3bc0d2867e8c2f 0x106c2f28414834b)) (q (w 0x9fc142846b0ed6 0xb7c2de80230bb6 0x185c27980b906f6 0x40308465095e) (w 0x1262000c4d10f7e 0x116c030c0230ee6 0x116c01185c688cb 0xd9c127847a89e7))) (q (q (w 0xc1424c84f30f56 0x93e3df8465086a 0x10d2232c3a70da5 0x116a030c45b00c2) (w 0x1ea423d446588ca 0x10d43d787ab06ce 0x119622d849908ca 0x1eac1b3837b08f5)) (q (w 0x8c03083f10932 0x424c845b074e 0x1402000c7bf09a2 0x6000849f0f76) (w 0x13462f680170e21 0x8fc13281b50a09 0x10941588073055a 0x13440cc858507b6)))) (q (q (q (w 0x15e40a1407388d6 0x11cc17f83f100e6 0x11dc23887910ab6 0x9960f4871080e7) (w 0xe6c00084db00e5 0x190c239407388ee 0x9dc11f84db08e2 0xa14235841300a2)) (q (w 0xe6c039827d04fe 0x1ce3c8800108ee 0xc2a071c0e30171 0x72c0e042ff8092) (w 0xab41a583d88397 0xd9c23481e3067e 0x8c23883f10ab6 0xc1423b839b08aa))) (q (q (w 0x1ce000879100e6 0x10d43b881e90779 0x14bc17f84568617 0xbfe011845f03ca) (w 0x1ac21a5c6b308d1 0xbfe3dd846b05fe 0xc2c17f81e90ab5 0x138c3dd846b04fe)) (q (w 0x1cc15582ad0492 0x12bc1f842ff8002 0x16ac16c846a8617 0xdac1de847f03c6) (w 0x10d4065830b06d2 0x1cc17f87bb0562 0xac42ee42d98002 0x10721ecc7bb0046))))))) (q (q (q (q (q (q (w 0x42c3e3846b00a2 0xb7c2ef827f050a 0x9fc35f43db8002 0x924152846b083b) (w 0xb641ec830b07b6 0x1ce000807305fe 0xb663a5866f0f01 0x1cc3c081670e95)) (q (w 0xa9433841678002 0x1d2c3c082d902ce 0x59e182800100e6 0x59c03987bb0ef5) (w 0x42e000810b00e7 0x1072105c5870415 0x42c124846b03d2 0x603981670002))) (q (q (w 0x1e441a1807380ea 0x18c4127410b8e96 0x1802039c0730e96 0x9fc235826100a6) (w 0x1efc085800100e6 0x42e15c842480e7 0xb7c1de86a90845 0xff410a85b082cf)) (q (w 0x59c21a85b905d2 0x1ca038c01300e2 0x2039c00100ee 0x1ce03983050b12) (w 0x59e00a800d0451 0x4dc2e480130b6d 0x93e18180730002 0x98606584e10eb5)))) (q (q (q (w 0x93c27080bf08c9 0x9861278260817f 0xe9c2558053030d 0x403282610f1e) (w 0x93c2708435017e 0x2e40998142830f 0x9842ad83f084c3 0x400986170e56)) (q (w 0x61c25780bf09c2 0x2fe12787bf00e6 0x138c235827f00e1 0x2fc000807b0ef6) (w 0xc0c05f850b0f7e 0x324345407180e6 0x14a42b381a3016a 0x4dc00a801300de))) (q (q (w 0x1404318806080df 0x4037846b04fe 0x1dfa05fc07300e2 0x1c403780cb095e) (w 0x1962064c00100e6 0xda420d80510566 0x184318827d0192 0x10d416f80650a02)) (q (w 0x1cc03880bf00de 0x4c35e40618002 0x40308015001a 0x2030c0710f7e) (w 0x1f14000c06100ee 0x1843e4800080c3 0x18629382c88003 0x1be21280a10805))))) (q (q (q (q (w 0x1aa2038c00108f1 0x188c2f640738a02 0x1dc2f440bf89a2 0x32e07581968193) (w 0x2220c3c0770e99 0x9142d1424f808a 0x1c42130c21f03c2 0x1dc28e42d980f6)) (q (w 0xc2e03d82ac85ff 0x14aa1a1c1010345 0x63e0c7813700ea 0xb621ecc6070ca1) (w 0x15b432443db83ca 0x2621fec5270c26 0x1c1c25f441d80aa 0x13c33384f88847))) (q (q (w 0x1196057865688bf 0x11fe2fc83010dd9 0x1740318149008d 0x1761d5844c808f) (w 0xfc2031c0cd0c81 0x167c22044bf819a 0x7ae0f781ea89a3 0x13ce3a9835d0965)) (q (w 0x41a27cc7310935 0x66c239410781c2 0x66e23a842508da 0x1104282c3b508e1) (w 0x147606687568a17 0x10543c180a305c9 0x1016066847d080a 0x112220ac0cd0cb9)))) (q (q (q (w 0x33430d45298eda 0x15b602787a08a57 0x33417245798136 0x17602e84b68b0b) (w 0x6060ec81810541 0x17e20a9c16902a5 0x33426741698c8e 0x7dc29382ce8543)) (q (w 0xb22267c61f0602 0x15b22cfc1ab035a 0x3341dd45a3814a 0x11bc29d86108777) (w 0x16f606685ce8b6f 0xb2c052856d0595 0x294034874c8adb 0xb9414284130b8f))) (q (q (w 0x11e423780230b6e 0xb96066846d06c6 0x11bc051856d0825 0x1e9429d86368b6f) (w 0xb9404d85b70806 0x11a41f9846d08e6 0xfdc16580230562 0x7dc30f81c085cb)) (q (w 0x9dc13c82550592 0x11c20e0c59f00a6 0xb240fb861f0bca 0x70429d847f04aa) (w 0x8c172846907e6 0xfdc2cf817f0a02 0xd8c23941c1819a 0xd8c23d42e588d2)))))) (q (q (q (q (q (w 0x7dc030447f8936 0x1aa2030c61f0602 0x5fc03945b7819a 0xd9c2384073819a) (w 0xa7413b45cf88d2 0x176e17e87b0853b 0x189a223c3b5088d 0x19122eec53b05e6)) (q (w 0x177415045df819a 0x179639786028bbb 0x17942f6c0a90f41 0x12bc23c45e580a6) (w 0x17962f284e6895f 0x12022eec5dd08d9 0xfe2279c75309e6 0x17760e084f30bba))) (q (q (w 0x1a7a0c0c34d0301 0x184c324834d847e 0xac426183010a4e 0x191c2164611819a) (w 0xac439784cf0bf2 0x17743088073074e 0x192a216c0cd0382 0x3341588669069a)) (q (w 0xb141638471069b 0x184403983a7085a 0x10ca216c1c10bba 0xac439784cf02d2) (w 0x5a6066842d0bba 0xb14163834d0bc9 0x704308807302d2 0x180c27340738bba)))) (q (q (q (w 0x167c03084c30b6e 0x7040bf850100e6 0xa82039c46d0bba 0x1820b4c1c109e6) (w 0x5a434684cf0d96 0x140401186ef00e6 0x5a606681c102fe 0x11ca039c3f500e5)) (q (w 0x11ca1a6c4750afe 0x60623484750302 0x5fc28083e5069a 0x704158807300c2) (w 0xed422641c182d2 0x180c285442d8956 0x5a40e080730b3e 0x5a60b9803c80e7))) (q (q (w 0x70625683b5089d 0x11b21ffc3b507fd 0x334173407380e6 0x1136175807285cf) (w 0x167c12d856d0531 0x129a14cc073089a 0x15fc23a44ab8ba2 0x15b417184b28adb)) (q (w 0x11a4236818108de 0x18414c83f309e6 0x9f40bf85010562 0x606066844d00e6) (w 0x142a048c0290121 0xfcc23a82d70f4a 0x1cc13e871485af 0x28c16b840285c7))))) (q (q (q (q (w 0x11bc20982e30136 0x140414b84690046 0x1cc22681810532 0x111c24c407382fe) (w 0x61607081848303 0x17214cc0cd053d 0x129202ec4bf0c72 0x11ba14fc47d06c6)) (q (w 0xed422442d78f86 0x111e0dd831885c7 0x4dc2ff444d8602 0x14c43bc44b38b92) (w 0xfdc16544b38966 0x15fe39384028a17 0x148c28e45d1877e 0x1154279855d0c4e))) (q (q (w 0xb2c17980730a16 0x177617982ca8a17 0x1796066859307e1 0x18722ffc5010c4e) (w 0x17742ff461184aa 0xfdc26180730f1e 0x1776165850b099e 0x334273852307e1)) (q (w 0x7bc30a85dc8bff 0x133c30882cf03ee 0xfd4285872f0596 0xcc00c42cb8596) (w 0x6407584108033 0xeec22e441187e6 0x103a200c4570802 0xfc429e83ab0776)))) (q (q (q (w 0x14c421a8555080a 0x10040c783f30882 0x29405380cd0822 0x7ac2ae80730562) (w 0xfdc040807d0136 0x4a42f0407d8596 0xfc603984548103 0x59433c805102e9)) (q (w 0xfc20bac137018a 0x1f6165807d0e26 0x100623483bb0805 0x14a214ec0cd0539) (w 0x14c421a855507ee 0x7642de4405819a 0x11a420b84730806 0x10d420285550596))) (q (q (w 0x11540c7807d0aba 0x1f61f9846d00e6 0x63e38980830b05 0x180c09b80530781) (w 0x101603585728783 0x19a2171c2e30945 0x103e16282c701fa 0x177c11f85db0669)) (q (w 0xac422b846108c6 0x33426583dc866b 0x13cc158838f00ba 0x160a02ec0cd047e) (w 0x1b2c33980c1033a 0xbac291866900ba 0xb1c162817505e6 0x14c298805c82eb)))))))) (q (q (q (q (q (q (q (w 0x1b2c20781bb04f2 0x1b2a02ec17501fa 0x5d602e8175088e 0x5d42e4825f0299) (w 0x1f419a83f900ba 0x17603982cb0aba 0x620bac18f08a9 0x304196401980d6)) (q (w 0xb2c03981748183 0x1ed40d3841482eb 0x29c0ca83bf01be 0x11a421a806b0852) (w 0x14c415883f508aa 0xd320c7c455029a 0x5d4158818f0332 0x1f4165807300ba))) (q (q (w 0x63e0cc84f880bb 0x118202ec05d08d9 0x67615884570bbe 0x1fc04187bb0bfd) (w 0x8fc0ce84f30b06 0xb2c2ae807d0c26 0x174181852700e6 0x8fc0ce84f30966)) (q (w 0x17418185270c26 0x334039855d00fa 0x179c158818e80ff 0x63c1b78496831f) (w 0x127425084990646 0x1fc23d845b0936 0x17403e82cb00e6 0x620c7c3f500ff)))) (q (q (q (w 0xb240fc81eb01d6 0x11540c783030a4e 0x66165805d00e6 0x11042798505097d) (w 0x17400c85310aba 0x1fc22a83c100fa 0xc0c0c7859f00e6 0x334000401980ba)) (q (w 0x95412d85f88003 0xc0422683fc80bb 0x1cc27386ee80e7 0x5d4298801907ee) (w 0x1ef2039c3c9019a 0x6416580730682 0x7bc30a407387e2 0xfc402e82c903ee))) (q (q (w 0x1cc02ec0610b3e 0x18ea030c3f50032 0x18402e4073819a 0x42200cc46d0032) (w 0x12f202ec403077e 0x114a030c3ab0762 0x1f60308451074a 0x1fe2438363096d)) (q (w 0x9aa084c0cd05d1 0x3341364175819a 0x6760668268831f 0x7fa0f5c0cd04cd) (w 0x33410041ef819a 0x7fe066820283f3 0xb32100c0cd0c59 0x3342d34203819a))))) (q (q (q (q (w 0x97e066863484b7 0x19ea133c0cd0c51 0x33432a4269819a 0x9b606683d684d7) (w 0x17c2162c0cd0c99 0x3340e642cb819a 0xb3606685e2839b 0x1c2151c0cd0545)) (q (w 0x2a42124071819a 0xba615b852a819b 0x5d2175c04b02e9 0x76417443238366) (w 0xdd408e811685d3 0xc64008801707ca 0x12e4183868f0642 0x152410a806107e6))) (q (q (w 0x122c1bc81bd03ce 0xd42d2406182a2 0x544245837900c2 0xc8610c81f880c3) (w 0x2e2196c2b105cd 0xeea19ac121024a 0xd4c01043418566 0x9dc0a2814a8043)) (q (w 0x854173414582c2 0xd3610a81088297 0xd4e03580a70125 0x1b5a0a2c1450785) (w 0xd7425f43638066 0xdd603a86c686df 0x5ea1bcc359097d 0x56a0bdc06500d6)))) (q (q (q (w 0x194151415b836a 0x12414d83e30132 0xa6c01281fe8537 0xccc0ec81fd07da) (w 0x11e20adc15b036a 0x6d6141828104e2 0x11ac0ffc04d0826 0x994236837f00a6)) (q (w 0x11ac03a85d508ee 0x104a138c04900a6 0xfa40ce429b8d72 0xdfe14181748547) (w 0x56a1d2c21b03f1 0xdfc23c415b8482 0xeae1f9847886ff 0xacc23782b70199))) (q (q (w 0x38e2ca80e2819b 0x11540758197026a 0x170429886f70046 0x8c22a85230116) (w 0xf5e362846e8783 0xab2071c0eb01c5 0xc0c36781a30106 0xdfa1eec689026e)) (q (w 0x30c0d9867902e2 0xfa405c83dd09d2 0x134209804904c6 0x3dc00b813704e2) (w 0x115403a868907d6 0xa8a1bfc3c10046 0xf0c23c42a38092 0x8fc151827d0506)))))) (q (q (q (q (q (w 0x53c2fe83130ae2 0x2d4391857b061a 0xfac34480eb06fe 0x8c22a8075026e) (w 0x53e1e0804d0826 0x11b20ffc1ff0781 0x11cc131815b05b2 0x8c22a83c104e2)) (q (w 0xb643b7415b88ee 0x1154024826303fe 0x7fe0a784770046 0x6d40a7874908ed) (w 0xa8e1e0804d0826 0xc3c1a581b502e9 0x11b40f2819702ba 0xc1c0ff80170546))) (q (q (w 0x12413183e9029e 0x9c4026841300ea 0x53e01184550782 0x56c0ae830f08e1) (w 0x3c1f58197060e 0x25401a80110a5a 0x115403a827104c6 0x53e0a783c10046)) (q (w 0x56e23a85d108d1 0x30c1e980f70171 0x7fe1f083eb0d12 0x2640ff82630b21) (w 0x8c22a814f00f2 0xa8e03c859084e3 0x1e40a7809904c6 0xaf2131c02308aa)))) (q (q (q (w 0x4dc1f083eb0222 0x1e404c827104c6 0x17040a7802308aa 0x115423680790132) (w 0x1ca088c14f0046 0x3341cd8581025a 0x44412083e907c6 0x1092039c02308aa)) (q (w 0x1940358299056e 0x11541f180730126 0x444120814f0046 0x7f40a785ac80d7) (w 0x1ce011845500ea 0x444011817b08a9 0x104c10c86c482f7 0x140c20942638806))) (q (q (w 0x11541a987cd0806 0x24c04d84690046 0x9c60a7846f0a62 0x53c049809b0535) (w 0x11bc0888425056a 0xa6405584008533 0x26c1388425056a 0x53c039817b0126)) (q (w 0x11ba039c46f0222 0xcc039411182f6 0x1ce0a781110132 0x3c05487550689) (w 0x115403a80930022 0xfd403941118046 0x7fa035c06b08f2 0xf8409b82bd0706))))) (q (q (q (q (w 0x53c01184550a62 0x11540a786e680e7 0x11dc03980330046 0x8c1c3406b80d6) (w 0x51c06880b880e7 0xfac344816101ee 0x11540a7c13707c2 0xfc11e417b8046)) (q (w 0x8f6313852283ff 0xbb406982f50041 0xf8c0ec815b053a 0x3341138011086a) (w 0x1eb4029817b0c02 0x2bc089825903fa 0x8f4236807309da 0x8c22a806b08d6))) (q (q (w 0x8408884728043 0x1cc27680530286 0xab2010c06b08d6 0x13b4008802105e6) (w 0x1ac235823d00e6 0x32a010c02308aa 0x1154010853100e6 0x50407141118046)) (q (w 0x4442e081138d82 0x115403980210a62 0x22c08940218046 0x8c22a823d011e) (w 0x1ac23580530a62 0x8c373845480e7 0x1002045c5c100e6 0xab2047c46d0566)))) (q (q (q (w 0x864008809b065a 0x96404c80290806 0x115411e8073011a 0x22c035846b0046) (w 0x7f4047802108de 0x23404c82590052 0x11ac11e809b0116 0x11bc011845500d6)) (q (w 0x14c2010c0730042 0x11ac01081430196 0x1d4011845500d6 0x1d02010c02308aa) (w 0x104a01bc0f3006e 0x1102035c44107de 0x1102025c4130096 0xecc25f407387ce))) (q (q (w 0x2361b084a48117 0x23e01183d1097d 0xb9a065c2370109 0xf1c25f40f3843a) (w 0xd9425f411186b2 0x12fa0a0c3c70227 0xea425f414386ce 0x14f4029851082b7)) (q (w 0xdd4078813a82f7 0x8de14182ea8277 0xd2211ec27f0b09 0xcfa12cc1e701de) (w 0x78c36f42718b1a 0xa6e13f86608533 0x198215ac0f10e41 0xb4415742b784fa))))))) (q (q (q (q (q (q (w 0x127c25f42d1855a 0xbb621c84be85d7 0x12fa179c28107f5 0x8425f42f58a7e) (w 0x154a1a9c49f065b 0x13941964361806a 0xe0e20f84a686ff 0x127c235853f0659)) (q (w 0xfcc0ae83610876 0xd4a1b0c13700a6 0xc1c187848d09e6 0x5741f9836100a6) (w 0xd7c1964353826e 0x127c2a0843506c3 0xd142b38568870f 0xcb43ae87a303ce))) (q (q (w 0xe1c248843d0a7e 0xaa415a80f1093e 0xfcc0ae813706a6 0x6d4330435380a6) (w 0xe1e209846908de 0xe1c25681430905 0x11ac187874b0a7e 0x1340ae802107ea)) (q (w 0x164404a809b060e 0xd4c13283f307b6 0x50e03a8053026e 0x129a132c11b0869) (w 0xc1a0d3c1a70e9e 0xd4e38285a503ce 0x1b3a1c3c5550659 0x5bc05c43c1826e)))) (q (q (q (w 0x3442bd80b887a7 0xf8e062830e87bb 0x153219bc4ab066d 0xe402987a901de) (w 0x4c2a6816687cf 0x1abc01f85b087d3 0xfbe2b1858487db 0x8421f8c7b70171)) (q (w 0xcba0f6c21303da 0x50c0b143fb862a 0x2e40c882bc87fb 0x1dac01e805102de) (w 0x4dc35280010842 0x19e439183d2807b 0x161c109863f062e 0x82407b800f002e))) (q (q (w 0x1c40a6807507d6 0x4dc13e803d071a 0xea4315403d87e6 0x12405c816f0842) (w 0x11ac1f086790e46 0x169431f81b3062e 0x3c00b85870426 0xfcc09b820901ee)) (q (w 0xf409b805b029a 0x65a01ec3f300e2 0x11ba0b7c2090b62 0x94c2b8403d807a) (w 0x5bc352858704ba 0x28c0844253826e 0x85411784030147 0x4dc129838d02de))))) (q (q (q (q (w 0x11bc01e805707e6 0x1d4394863e807b 0x4dc01e816f0b0e 0x5be13f8108807b) (w 0x11a2129c21508d6 0x68a01ec3f7007a 0x53439183f90dba 0x3dc007867905ee)) (q (w 0x16e09b805b029a 0x8a418182730b1d 0xc3405c41a38426 0x84c0d180c3062e) (w 0x175407b800f002e 0x53402d807507d6 0xfac07b83dc80b7 0x2e40c8820c81ef))) (q (q (w 0x341098059062e 0x3440a380f7002a 0x53402d816502c2 0xf601e8469026e) (w 0x2fa02cc3fd02bd 0xf1c239405b80f2 0x1861d8806080f3 0xd8a05fc0e90e2d)) (q (w 0xd741d240f781ca 0x8e011810682bf 0xfa2083c3af02e9 0x1d40714175801a) (w 0x176010805c81c7 0x38a000c3b90001 0x8428e40e38066 0x1761b5805c8323)))) (q (q (q (w 0x68e26386ad041d 0xb720e4c1c907f5 0xf2c22e420d804e 0x9760ac83948427) (w 0x181216ec3ff0811 0x18f423440cf819e 0x16cc3a742f78566 0x140425f430d83de)) (q (w 0xe9609387ce86c7 0xd9e24383670961 0x936156824d055d 0x3e619f80f90691) (w 0x11b219fc22b0411 0xe42d281e509be 0x9fc1d543d3886a 0x11d41e9846b0212))) (q (q (w 0x854196855b06b2 0xcce1e3809b0666 0x2ec23b80610add 0xaa422a86db0d86) (w 0x110403a80150026 0x25c024809507ce 0x26c28940618072 0x11bc20180a1084a)) (q (w 0x11d41ad84708143 0xeae01c86e086b7 0xeac07380cf0255 0x14c01c8097007e) (w 0x1e8c0f387a90db6 0xe427286af0026 0x1142073c4390986 0x11ba1d5c43f07a2)))))) (q (q (q (q (q (w 0x85c234406f80de 0x7a433543d388ea 0xf861e5845487bb 0x4221f4c3010b11) (w 0x14fc17543fb834e 0xffe1f084be87fb 0x62200c0d30cb5 0xa2c13b44098b56)) (q (w 0x16c42f4428b848a 0x183400985b8881f 0x105617284be8823 0x11bc14783cf08f1) (w 0x76406683bb053a 0x26c23b802108da 0x3361b5874b08e6 0x146423c83f30ad9))) (q (q (w 0xc2c02d82b10332 0x53c23b8093019a 0x14b4008847300a6 0xa42018033086a) (w 0x20c26440cd89da 0x53c185805b032e 0x13b400880530126 0x65408084f08107)) (q (w 0x96a09fc13f01d2 0xcc21a852d06d6 0x58c0b884790042 0x53c23b813f00a6) (w 0x4fe276805302ca 0x18041a28101044d 0x55c29681fd0022 0x53c2fb8197032a)))) (q (q (q (w 0x4fe276813f00a6 0x4404185650569 0x33409f84ed001e 0x33603b84088107) (w 0x3341a5800f0d85 0xf7c01281f903fa 0x4423784030432 0x22c23840cd8052)) (q (w 0x4fe235808b8042 0x4fa0abc3010b15 0x14b40fe81570b9e 0x55e03b8632827f) (w 0xe3c2648101068d 0xf2c22a8375056a 0xabc15680cd057e 0x4fc296800f0022))) (q (q (w 0x12fa066c07702ae 0x65209fc021095e 0x7dc1ab833b0ace 0x79c10341f78c92) (w 0xe6c097872483f3 0x1b440e881b0844f 0x96e0b7847883a3 0xa7620982850211)) (q (w 0x28a185c479009e 0x7f401e40a38432 0xbb608282ec8677 0x90c1a2820b03ed) (w 0x19bc078807b04e6 0x127c0f183db0c32 0x127c064833b0e96 0x90e28081f78676))))) (q (q (q (q (w 0x1dea19dc1f70f01 0xa9c2dd434783ee 0xd433a820f063e 0xbfc1a382990602) (w 0xa9e121833b03ca 0xc0418fc035063d 0x90c15380530532 0x7de1a381f70f02)) (q (w 0xe62121c36b0659 0x2d42df42a78366 0x1d436680e28677 0x3743a140e381d6) (w 0x1a404840dd8636 0xc6413986ec8637 0x2662c48098868f 0xdb40f783f5034d))) (q (q (w 0x69e0fe853907ca 0x6c20f7c3f30a71 0x9142fc41ed83da 0xfba1ccc1ad0512) (w 0x11ac29c828f04fa 0xd426b43e5876e 0x92403b857687df 0x7bc20b83fa883f)) (q (w 0x107c1f2828f04fa 0x14e414483ef0526 0x11dc1db846b0a0a 0x29c18d43e58762) (w 0x14e4147846e814f 0xa3e1f283b708d6 0x7b218dc3010349 0x1e3423641ed837a)))) (q (q (q (w 0x7bc23a846907cb 0xcc0f683f508de 0x1bd429c865f0d3a 0xedc235817f0a0a) (w 0xfee1d8847702a2 0x7b20d3c1d9034d 0xf0a0ecc625048a 0x49411c41ed84ba)) (q (w 0xe7c0d880b903f6 0x641aa81ed073a 0xe8407280170012 0xc5c18881150236) (w 0x9dc13a86250376 0xc5c139817683f7 0x2240cd41778066 0x5c00486fd0812))) (q (q (w 0xc74124810d0026 0x13c0bc8149028e 0xf0c11d817704f2 0xcc1fa81fb0712) (w 0xfec0bf81ef0636 0xedc23585050a72 0xa3c1d8847702a2 0x4ac20b819a821b)) (q (w 0x2dc0868117028f 0x9241e1823b02f2 0x5dc13c804f0712 0xc6c01983f503f6) (w 0x14e41fd817f03de 0xec423b828f0a0a 0x4360a883b708d6 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,126456119107681),(12,1094496220117393614),(16,63),(17,3947959048583220944910),(22,114363102445713),(24,113810192122001),(27,70730646913613845308473515),(30,133603213631566),(35,65289816399338940839149704),(37,100065759387671),(44,1121499123901980838),(45,1089991518964900023),(46,1080943080708104230),(47,65289853522526062886723734),(48,129206509232288),(49,549505682375163959),(53,6715299453202066006103),(55,123155772473377),(56,136354878382177),(57,819718358127042586),(60,1917051),(62,136355683680375),(63,1117021364273741935),(64,1085494516071653521),(65,118210050842778),(66,66498742218954119836795020),(67,1022379245001465935),(69,126452025376855),(70,1053965465556934752),(71,64878904459323),(72,87971266216081),(76,129207784095886),(80,123159195025441),(81,436897547668365329),(83,10537320593),(95,1085496717980688557),(96,1121523314097250473),(100,14698537110),(101,39881302521181481559271841915175305356),(102,133606435152015),(103,100617193595030),(105,123709622509772),(110,9150666051479267647654),(113,1532079),(115,131956831641711),(118,1080993118353318063),(121,508960090381090833),(123,16174669997),(124,1058470170803470504),(126,1013431426757615773),(127,131957167612079),(129,1067464173972308110),(131,517962341498273814),(132,53332220182560),(133,10469777501),(134,8560077445560923512864),(135,8265037626224818184214),(136,64878770217022),(137,549504032906395695),(138,11812593830),(143,508965587066937361),(157,1090000314990772378),(158,134704335896755),(159,136354877882478),(160,64878367195183),(161,1121499123834839191),(162,616567288136468207895427080342),(163,72544183234986283642454075),(165,114905475416096),(166,133603280773303),(167,1094477526070411414),(169,571996609764109536384212213782),(171,133605361377423),(172,102266997989527),(173,549505682375368766),(175,508950193299922958),(179,126458200187035),(180,1121514516997619865),(183,544988887064903712),(186,963884131993116827),(187,8523418197380887535791),(189,1117015863024607328),(190,6899906535768945041562),(192,1035947773277429850),(193,50031738896413),(194,481918149437284378),(195,120408805474457),(197,119857237205085),(199,531472590289027094),(200,136351656657006),(201,121510666354899),(205,1080992568060379195),(206,531473140380483606),(207,1094495120403939478),(209,1067469673812541582),(210,15772434607),(211,356562701026769150240463708174),(212,463901001410535438),(218,5973401625),(224,1080990366620901488),(226,1094495120404390089),(227,1040432681274720431),(228,131957033328807),(229,126457663250569),(230,64878770217019),(232,1094503917571219660),(234,968388282986971311),(236,73450766910246507081433230),(237,1058460275534569670),(239,1085496717980950733),(240,123709286916303),(245,396364601467912214),(246,616567893005278442977163165847),(247,16174211127),(248,129207784546474),(249,72543814313632103021019278),(250,1067482319471370445),(251,13893034107),(252,129206509420719),(253,22747329098213754984032886442226631585405758464142),(255,72543814259587258091184289),(256,50583642456138),(257,508960090112655377),(259,113813011087535),(260,13960339627),(261,1085484072322023622),(262,4169428079254035619857),(265,123157785567328),(273,116562259992721),(275,36574249294429077987876919),(276,1035945575932575886),(283,4464643538427195088921),(286,544988887400505376),(289,67078128787503),(294,1089991520709853338),(295,544757697290793402271590973580),(297,963885227343355936),(300,129207784562863),(301,1116946039740956704),(303,549499633517707319),(304,8966131047950527881366),(305,5608458770086198108192),(306,93469629595694),(307,65289927052778483911098447),(308,53331682918429),(309,63229301415995),(310,531485235276636207),(312,71032730740470035249758256),(325,1094492921246458006),(327,119304998019104),(329,136903762043084),(330,119311441690777),(332,129207784661199),(333,4464621025927757422624),(334,684613670324011040),(335,1053965471932342368),(336,64878568759355),(337,1089991520709730447),(339,896269657999597593),(340,15772016806),(346,15772123323),(347,977343248056573984),(350,1035928531555958934),(354,517974437468495934),(357,64878568759358),(358,53332219789341),(360,8265127745504016564378),(361,436899197137412125),(362,436896998114123801),(363,123155504037921),(364,1089991520709853371),(365,16242098299),(366,1035927979517992976),(369,1035951071812313184),(370,15705161839),(371,53332488618016),(372,481935193209790493),(373,1089990964510834750),(374,8855473050373008637999),(376,481917598876016666),(377,5608458770086332391440),(378,1089938187415642174),(379,927803652155596832),(383,14765744335),(389,9150553417499460370464),(390,554659402592731777021990486030),(391,1040455773099507878),(396,1040455772025569454),(397,133606435250351),(399,129208053055695),(400,4058720588815363350542),(401,896281202939060246),(402,8338468814851498491950),(406,8188248174),(407,1080992019110232231),(409,63174011752055308506898478),(410,98967926202513),(411,4868357728519133859144001338818602),(412,481939042305957930),(413,131953543487632),(415,132506252337323),(416,436899196935864337),(417,130304812941468),(419,601708682897674255939212263575),(421,126458200178759),(422,114905475383328),(425,8929264581400738447502),(429,16108011631),(432,67078129066031),(433,981886981267898430),(435,1117019165250486383),(439,549504033309188158),(440,10738679953),(441,62129588273200),(442,15772115122),(443,1085496716839960746),(444,549504033309417534),(445,132506923425967),(447,1080992568865407094),(449,8855446079355061403737),(451,1053955570690605103),(454,1117015867252736089),(460,9187573049875075080398),(464,133605361377451),(465,1117026313418735794),(466,132503232192687),(469,1089973376619864118),(477,436899746691678225),(478,128658296397871),(479,131951059410991),(480,8966135553199758074039),(486,128655343706227),(487,4464630040274106179646),(489,131955220553809),(490,1053944579600900150),(491,1008854150655770649),(492,8929264587446643253417),(493,1089991520709894331),(494,1094503916765896861),(496,1523835),(497,8523413693231168676015),(498,981846847683944480),(499,1058459724167897239),(500,133606435250331),(501,1094477526070542490),(502,932341340938920081),(503,1040450825364340943),(504,824257699667894444),(509,8338716516676408893472),(510,1089990963973775422),(511,102262501130302),(512,73148535495876896238436553),(514,118210050629785),(517,128652525133840),(518,126457662529583),(519,13960339606),(520,132502896509073),(522,1053955570690605118),(523,1286289),(524,1117015863091470423),(525,9150621011629736509529),(526,963870386151424142),(529,73450766923757856256327884),(531,544998783004925981),(534,1053968768856678506),(535,614088989689479108116546773024),(539,1053965469784858720),(540,131956831797359),(541,131957100232815),(546,126458199982199),(556,9150593984536695742522),(559,123709487841433),(562,15101288593),(575,1053962173397459034),(578,1089997567486255182),(580,1117012568717582426),(582,133056343752823),(585,136355683942519),(586,131957099815024),(591,16242131067),(599,16644882551),(602,1035951073422860384),(607,67078129041470),(608,95667176218673),(609,131956832059503),(610,127008023109782),(614,1094503917638443206),(616,136351656902713),(617,1058466323519676623),(618,74962367014719950362837190),(620,4464643554371925893176),(621,129208053096635),(622,118761685926041),(624,128657491705979),(625,136354878636151),(626,131957100691567),(627,136354878374007),(629,123705125642382),(630,118209782169742),(631,118211393167510),(633,131957100494959),(634,102266998014131),(635,1044962122311065775),(637,118208238665881),(638,113811198836890),(639,15100756113),(640,14631256187),(642,15436013623),(643,119311374598343),(644,1094495120471548054),(646,14362787959),(647,1040432131183337622),(648,1117015867252465760),(649,13892845725),(650,13893066912),(651,113811266068650),(652,66528171753532),(653,16107815023),(655,11745362074),(656,10738679854),(658,1171502),(662,1171534),(663,11745312918),(665,128657893843040),(666,113811198787734),(667,16644980855),(668,16643973175),(669,16644489335),(672,16242098295),(673,1094504467595583658),(674,127008023118031),(675,1085494517078286505),(676,13960339654),(677,1044962120432017583),(678,1040432130981970062),(679,1040443126635159694),(680,7896143326083057901743),(682,128656685785135),(683,13825335343),(684,13825851503),(685,15705358447),(686,15705260155),(687,1053962166686457949),(688,1053965465556877359),(691,129206173802669),(693,1080987070167130256),(697,118208037339289),(698,995399433578709153),(700,118208037330977),(701,102816753819802),(702,544998782937817117),(703,648580475929616432),(706,53332488683552),(708,15772434587),(709,15772434575),(713,12483739711),(714,96218677321870),(715,123709890445454),(716,96218408771726),(717,14765744330),(718,133056142303399),(720,5571448169104866164774),(721,14429692057),(722,1040449725315760270),(724,972895730905194646),(725,1094495120404332698),(727,127007620407462),(728,13960339611),(730,10469482555),(731,67078129041467),(737,1040449725517127830),(738,74959009157764261116952598),(739,12282208409),(741,120960977207453),(742,436899747497443360),(743,15436726383),(745,10738647185),(747,1085494518957400233),(748,96218006134929),(752,127005875372207),(754,837769594437288046),(756,13892796566),(757,13893189830),(758,15100780694),(759,1040432681274695833),(761,1013427576117665943),(762,120960977207450),(764,8486475169637500305608),(765,14698545359),(768,8929260079450915717270),(771,1040455771153162409),(772,1121523315976364201),(773,1121529913046130869),(774,96218006110353),(775,1094503917571063974),(779,132503433502889),(784,15839617250),(786,1040450275608510671),(787,14429905056),(791,436897547735916576),(792,53332421574688),(798,508960090381475872),(799,133605831123122),(804,1080993118353596618),(805,8966198612941531087050),(807,73450914556265487358607560),(809,118211393020058),(811,14698152081),(817,9150679564477508780242),(818,1094504467595583690),(822,15772385499),(824,129207784521915),(826,1058466322848104590),(827,1089973926376063130),(830,121510733349021),(832,8560329705972183711912),(833,1089973376687325334),(834,1085496717980852429),(835,986402131404865678),(839,1044962122311327951),(841,10738704526),(842,1080993118353457324),(843,986399382491603098),(844,129206576603278),(845,132506923425937),(846,1121529913046393045),(848,129208119910575),(849,13893157024),(851,120410416038030),(853,133055538471123),(858,100616052613262),(859,9150688574425945243852),(860,436899747228549145),(861,8634040080387332194393),(864,103366643802266),(865,1094503917571096746),(866,436896997979717657),(868,102266796204086),(869,123709890822301),(870,102816485294234),(871,1094498968896454834),(876,119861331804371),(877,1035927981598785678),(881,74962034874220488720056367),(882,1085481323207401670),(884,14698537135),(885,1008923428546551952),(886,1094498968359354550),(888,1094503917638443174),(889,1035946125889749142),(890,8966135553749580988598),(893,995357646566055968),(895,8965941876972687024296),(896,1121493625538412688),(897,131957301944492),(898,1040455773166624934),(900,8523413693780991590574),(901,8929260061856581927062),(902,1085496716839960731),(903,8855495625550381531290),(906,119853277708320),(907,1085496717980573866),(908,981902378725728346),(909,1121530461661241528),(910,120409074057386),(911,85768416796697),(918,1117016964818419826),(919,121510666248348),(921,1974368),(922,123709286916241),(923,8523233530552564129959),(924,614090803558139179633424580776),(925,9150679559526484951190),(926,6863017556719449718934),(927,8892398125847945208020),(929,9150666051479267508390),(930,1117012562409168989),(931,11745362077),(933,16242262139),(934,100616052621465),(936,1008919573678522415),(940,1053925883138138136),(942,131955220668463),(943,129758144454826),(944,113259361722383),(945,544988887333396512),(946,134702188298408),(947,1094506666081501295),(948,1117025762320244814),(949,1094492919233421465),(951,981847946591658006),(954,98967926169768),(955,126456051982451),(957,15704998011),(958,101167352037529),(960,16241868923),(961,9150512885652569923662),(962,1094503917571096749),(964,508965588274905105),(965,508965588274896913),(968,136355684073591),(969,1080990362393010288),(970,1116971880411979792),(971,584374197026853189020225249420),(972,1040450275608486038),(974,1040455771018895529),(977,15772287183),(978,118209782218897),(979,133605361377430),(980,1058472370632253615),(985,1080990369439408224),(988,79171347030041),(991,16644964449),(992,10335994001),(997,136351925100664),(998,100615851294873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5409587970129 0x39400980170012 0x6c408a811b0032 0x304195831303b2) (w 0x9241228177021a 0xfec01983f503f6 0x14e40f7817f0636 0xec423b828f0a0a)) (q (w 0x100a086c3b708d6 0x2bc30641498682 0x7be056874c82ef 0x80a0fdc1330d9d) (w 0x3bc36d420384fa 0x8ee05586568473 0x1d1a051c2850145 0xac4079425d814a))) (q (q (w 0x81c2ce834881e7 0x6e60dc86e4851f 0x20a0edc21f03b5 0xcc2a6408380ea) (w 0xc4e35084348623 0xc3e06284ed061d 0xc3c38282c508d5 0x5441dc832506b2)) (q (w 0x11dc23983090042 0x10d40628313060e 0xc3e1078414858b 0xb143a1853706fa) (w 0x3c08c8013002e 0x1d2c062802107b2 0x10d4189830709ee 0x6240c686c0858b)))) (q (q (q (w 0xc3a0c4c435058a 0x45400b837d001e 0x1d2c01080dd0a6e 0xc1c0c481c709ee) (w 0x63621a80c50626 0x3140b687750229 0xc1c0c481c70c0e 0xc440c684350626)) (q (w 0x4cc1d24115886a 0x57a0c4c1c70bc2 0x80c1e1415f8366 0x874050816f08f2) (w 0xdca050c40308de 0x57c2348209042a 0x11d409580db0a96 0x3d4201831308e6))) (q (q (w 0x149408c811d0a9a 0x43a08ec435018a 0xea41418207067e 0x12420985a508d6) (w 0x28c399410f802e 0x11e4201810f08d2 0x6240b5841307e6 0x49c05c81330a1e)) (q (w 0x4642a680f5023a 0x10d408a80c50a4a 0x6241bc84748147 0x45418984730042) (w 0x43c20a411d886a 0x13408e80d70256 0x1dec08c80f50042 0x942a680c501d6))))) (q (q (q (q (w 0xea418984350146 0x33c37f410f88d6 0x4642a681150a1e 0x141a08ec435018a) (w 0xe3c1fa81ed0142 0x30423a81c70716 0x1e7430b80db01ae 0x47408784790e02)) (q (w 0x3d408a846b01d6 0x28c01281190a9a 0x33a050c435018a 0x314012811900a6) (w 0x4cc029850e8183 0x3d405080c10172 0x28c012854d0232 0x28608a8435018a))) (q (q (w 0x1694236833908d1 0x153406f80170742 0xbf418984730056 0x71c0b680c501ba) (w 0x49405c81150266 0x28421a81290242 0xac0ad846a8057 0x71c03c816d08f2)) (q (w 0x11d405c83590266 0x840948121024a 0x4541898473086a 0xae21a85e10142) (w 0x1092050c3a90659 0xac1ad406780ce 0x12fa051c36d06be 0x14c13340c18762)))) (q (q (q (w 0x35e3078476819f 0xb2053c055014d 0xb611181b1036e 0x147a06dc39708ed) (w 0xf1c24040df80ee 0x3d60cd845481d7 0x11da087c54308ed 0x4cc23b41158492)) (q (w 0x49609a84768243 0x11da093c39308ed 0xe5423b41298722 0x4ce18084768257) (w 0x11da09ac381060d 0xe2423b415b871e 0x5ae122847682bf 0x9420b6c24708ed))) (q (q (w 0x4dc23b416f8702 0x6361ce8476826f 0x14da0cdc3810a81 0x16ac23b41c78702) (w 0x80e1c0830483db 0x11da103c66308ed 0x18fc23b4223899a 0x91e34e8476848b)) (q (w 0x11da124c66508ed 0x1bd423b425189aa 0xb161c0870a84cf 0x11da180c3810d05) (w 0xe8c23b43058c96 0xc3e3278476860f 0x11da188c6ed08ed 0x71423b431b8a12)))))) (q (q (q (q (q (w 0x67e0cf8476838b 0x11da18ec60b08ed 0x1b0c23b43258d9e 0xcfe39d84768673) (w 0x11da1a0c76b08ed 0xe0424943498ece 0xd6e1c0848c86ab 0x1e421b9c78508ed)) (q (w 0xe0424243798702 0xe261c0876886fb 0xb6a1c5c3810f01 0x1e9c23b42db8702) (w 0xa8e1c082a2871f 0x1802130c26108ed 0xe0402d43918702 0xb661c082d880b7))) (q (q (w 0x1f21c9c38107b5 0x6423b407d8702 0x5360a684768033 0x11da1cac42308ed) (w 0xe040a2439787d6 0xe763788476828b 0xbd209dc3810275 0xf423b42f58702)) (q (w 0x53e0a78476807b 0x1aaa1cfc3810ced 0xe0424f43a18702 0xe961c0874a8747) (w 0x9321a9c38106a5 0xe04200424d8702 0xeae1c083aa8773 0x11da1e3c38107f9)))) (q (q (q (w 0x7ec23b43d987ba 0x7460e8847683f7 0x11da1edc3e908ed 0xd1c23b40cd819a) (w 0x7660ec8476868f 0x11da145c28b08ed 0xf0423b43998732 0xbae1c082ea8783)) (q (w 0xa3a0abc15708ed 0x62423b428f8702 0x38c0a384548313 0x17920a3c0b7016a) (w 0xe0607184550796 0x1a8c115833308dd 0xe0417281d5037a 0x51e2398105028e))) (q (q (w 0x38c2c986e90829 0x115408683cb028e 0x3dc05c414781c6 0xd640de84750a8e) (w 0x4340a3838105ca 0x3de23980e308aa 0x45c00b85a50829 0x4341e5859301ee)) (q (w 0x3de01980e308aa 0x1a423681830849 0x1154097852f00ee 0x43409785a101c6) (w 0xaa405d80e308aa 0x45c09981a4822f 0x3de071859301ee 0x12fa08bc0330471))))) (q (q (q (q (w 0x1a429741478b9e 0x169400b851683ab 0xd9421a42398072 0xba617484248667) (w 0xb4e25482d30865 0x11aa15cc2b9084d 0x3ec0d0438185ea 0x3b6076868081f7)) (q (w 0x11b2072c0e50a2d 0x1c7c237406780ce 0x90c21a41a18826 0xb640cd82ea8797) (w 0xdac0108083072e 0xce403c42d980ea 0xe5e0078011073e 0x55c23981a708d9))) (q (q (w 0xf2c1d8850d0672 0xb642208075072e 0x10d4008800f0052 0x55e012852d0066) (w 0x11040ab81a908e1 0x4400783bf05b2 0xcc29684350052 0x7b20abc02506da)) (q (w 0x118a0d3c07703d2 0xdbc23141a986ba 0xbcc20341ed88ae 0xbce010838085b3) (w 0xa4426e436d874a 0x5cc14b814486df 0xe4c0b7414580a2 0xcb21c0c1fd007a)))) (q (q (q (w 0x79c1de439383ee 0xd4c2d781d8872f 0x23604684a286a7 0x115212dc25b08dd) (w 0x1adc093439f8b6a 0xf7617f816e8797 0x63a1f4c2f90d45 0xfa422081b3076e)) (q (w 0x5ac235823f0092 0x13c1ee43e983c2 0x15413986a287bb 0xfa417c83dd07d7) (w 0x17ca1eec1e104aa 0x16c4108809504e6 0x11e21eec3dd006a 0x15441f4c43b0142))) (q (q (w 0x11ac2fd824b035a 0x7dc1fa83f70f46 0xfa21fdc3dd00a6 0x2540b7830502ea) (w 0xd417f82050386 0xfd417c846b0d46 0x87c115822503ee 0x11aa0e1c1e104aa)) (q (w 0x31401b41e180a6 0xfea01bc11901ca 0x70e1ee80530386 0xde01c80370a2d) (w 0x1542102c6a70495 0x8140d681af03fe 0xe040ba8095006e 0x14c0e1803907ce))))))) (q (q (q (q (q (q (w 0x5d6134846e806f 0x105c21281a1042a 0x109210fc04d0386 0x10640f5417582ea) (w 0x92c03b8204844b 0x14c0e1821f0ad6 0xa042094205806a 0x12410881b303d6)) (q (w 0xd40f0804d047e 0x75c19b41eb840a 0x10ec01a81f7041e 0x14c1c0845d01c2) (w 0x7ac2528037086a 0xde0e182050f46 0x8bc16b82d90211 0xfcc11240e1842a))) (q (q (w 0x12407082110366 0x78402681c3047e 0x1ae2070c035006e 0x4260f2846d0566) (w 0xa04084834d041d 0x38401d82d70826 0x78402681c3006a 0x10640bd819c8077)) (q (w 0x78401b803b07e6 0x70c11f8049009a 0xee1528192806f 0x12fa070c1c308dd) (w 0xc2a084c435072e 0x9cc108821507e6 0x5ee0fe852d01c2 0x11040bd82d508d5)))) (q (q (q (w 0x38401b823f0826 0x64e2ae837e82f7 0x73c11c81ff0a3d 0x17120cec68f0e12) (w 0xcec22081790e36 0xd401082390b2a 0x73c1a484be839f 0x57c0b581d9005a)) (q (w 0xd4c05d819d026a 0x12401081930a8a 0xd413780370386 0x1c6c29d41938aba) (w 0x14e2063c0c701a2 0xcec22081790e36 0xb406382390b2a 0x4d40af816b03b2))) (q (q (w 0xd42a28353033a 0x6041598200805b 0x77400b8193005a 0x9bc0f281e7002a) (w 0x75c01b81c3047e 0xdc02a817b01c2 0x111436d8108805b 0x15600b80350042)) (q (w 0xc5c0aa812d024d 0x1bac2a440bb8176 0x46c28b84410176 0x5c01a82570042) (w 0xccc1f9842e8177 0xcb405d843b086e 0x2942ae80550a1a 0x70c02480950156))))) (q (q (q (q (w 0x92c0b7803708d6 0xb40278015006a 0x1a1c016c1e503ce 0x63c2354055806a) (w 0x8fc02481b304e6 0x15603b80548177 0xacc01a814b041d 0x2ec38c83b70892)) (q (w 0xdc0e1827308d6 0xb42f58055005a 0x26c01b83ea805b 0x26c3514055805a) (w 0x13c23583b70176 0xdc016844100aa 0x10b43c482dc805b 0x9d201bc2e30382))) (q (q (w 0xe2c25f4055805a 0x126c2af85cc8177 0x18940168798818f 0x82a070c29301a3) (w 0x78c06881bd09a6 0x46e09982988213 0x34a093c13304b1 0x14c1c7414b83b6)) (q (w 0x18240f380f882ab 0x33a0afc133063a 0x170a067c62f04fa 0x81a0b7c0d10742) (w 0xc620bcc1ad0496 0x81a0bdc133034a 0x1c5c1fa8251035a 0x4cc09480db0eca)))) (q (q (q (w 0x36e06b822301aa 0x2e41fa871704a1 0x4cc0d6816b03f6 0x36c06b822301aa) (w 0x5741e5412982f6 0x6c439f82790656 0x74406d81290496 0x35c099810f03e2)) (q (w 0xc1206dc17b0446 0x91439f83310356 0x92407c8121063a 0x35409980db002e) (w 0x3560bd80d70446 0x6ec12583f5040d 0x35409981f10362 0xcc40f3830e81af))) (q (q (w 0xfdc06dc3570166 0x7c419c810f02d6 0xfd409980d7035a 0x57407683108253) (w 0x2cc13b87430662 0x43c1fb835701b6 0x6b40f881d10672 0xfd409980d7048a)) (q (w 0x5c12440b38252 0xfdc18240d78166 0x35c19e81af01b7 0x48434040ed8166) (w 0x3e2087c133016a 0x4cc1ce810f0e6e 0x37405a873c821f 0x4cc08781c90662)))))) (q (q (q (q (q (w 0xcfc05a873881bb 0x69407880dd060e 0xfd410381bf04e6 0x35409981b1069e) (w 0x3b405980d7067a 0xcf40d580da81ab 0x6c2059c0b301ae 0x2cc06a813303ea)) (q (w 0x51a059c0ed01ae 0x130c1ff40d58042 0x11bc13f871481af 0x376099830681b7) (w 0x266099858b0131 0x1df2076c4e70659 0x84165410f82e6 0x4cc00a870e8243))) (q (q (w 0xaf2094c0f10672 0x8417a4147820a 0x6061c1863082f7 0xf1a0c7c02104bd) (w 0x841e741938042 0x54e0108152833b 0x502088c0210221 0x8403141418042)) (q (w 0x44e010811280c7 0x7b20d5c02105d5 0x8405d41ad8042 0x30601080c08177) (w 0x35a0ddc02106c5 0x8417640d78042 0x6fe1d482368043 0x5320e0c3a909b1)))) (q (q (q (w 0x7f4186405b80b6 0x3de0a880f6829b 0x1dc064802d055d 0x28c1c940c983ca) (w 0xfcc25b41c388ea 0x73e1bc832c8393 0xcb2039c07308a9 0x1ddc19641d9874a)) (q (w 0x1ddc1de81d883b7 0x7961f0832c83c3 0x17620f5c1150555 0x27c21287b90136) (w 0x1860308468813f 0x156423a869b08e5 0x27c21a835f0666 0x15e16f805705ae))) (q (q (w 0xd7421a806108e5 0x18623a835f06b2 0x1bc289825d0ab1 0x15c16f809b0826) (w 0x1842088558813f 0x7c6099831083db 0x7b604f809b03d9 0x7b434d809b00c1)) (q (w 0x3bc3af41ed813e 0xcc081870283eb 0x19b40fa81e900ee 0x11ec1ae849c8067) (w 0x5fc1d880ba8207 0x7d63ae832c82ff 0x2120ffc5390659 0xcb2042c28701fa))))) (q (q (q (q (w 0xf1419640fd8aba 0x8161af808e8403 0x82e13c83a104f5 0x11ca107c5050659) (w 0x9429684550046 0x2742124025877e 0x195c201421f8806 0x109427d8413013a)) (q (w 0xafc2fa409d8136 0x27604d8077013a 0x110423483b10485 0x32402787cd033e) (w 0x67e04d8747086a 0x104c0bf80570ea1 0x32404d8747086a 0xe540e980408447))) (q (q (w 0xb0c33e8303038a 0x7ac13383d90582 0xa400d84410446 0x67c16b84550f4a) (w 0x24200dc09d0136 0x6c0d0806f009e 0x6e03b809d0136 0x1ba048c2e908e5)) (q (w 0x26c0d0804f0ba6 0xa0cfc417013b 0xe020804301b2 0x2740cf857905ad) (w 0x10e10f84128083 0x366167825506de 0xee4101821b04e1 0x642348011004a)))) (q (q (q (w 0x144c34984350982 0x100c23a80610e8e 0xbec06c86cb0136 0x6604d80d307ee) (w 0xa44034801f0109 0x7e04d82c705f6 0x26c012c45f0085 0x10c00f80188087)) (q (w 0x15cc1fb80ca8033 0x144c349800505de 0x9400c809b00d2 0x16020801b0136) (w 0x1154212842708f1 0x5ac05985f88033 0x3d422a806700e6 0x1cd411982350036))) (q (q (w 0x26c3d28417073e 0x104002823101a6 0x9602784ea803f 0x165c39780070005) (w 0xa003c02905f6 0x1c14680d3003a 0x26c0148025082e 0xc116801e8007)) (q (w 0xf8400d8041000a 0x2540ab84748007 0xfdc001809b00ea 0xb5a003c09d000b) (w 0x1c202801b882e 0x41a001c003000a 0x85417082110366 0x1e1cd81c0800b)))))))) (q (q (q (q (q (q (q (w 0xcb200ec1230869 0xa9c0a9401f86aa 0xf8c21a40258266 0x10e0c9846a8083) (w 0x1ce22d84590c61 0x1172042c08d0659 0x5cc2f7407380e6 0x2760c7846a811b)) (q (w 0x4cc04c81590e59 0xdcc05c40cb8312 0x34409981e703f6 0x4cc2eb868503a2) (w 0x9fc068846a81a7 0x6f40a540d984fa 0xd7415040f581a2 0x48e0df8412820f))) (q (q (w 0x90a0a5c3d10485 0x32c21a41538752 0x5661b084628197 0x81a0b5c25b08d5) (w 0x4cc15d86490076 0x5b60b681f08077 0xe4a040c0810869 0x73423a418986aa)) (q (w 0x128a0cfc45508e6 0x16a40d841bf87ee 0xdec21a41c1852a 0x7363d48434838b) (w 0x1a620e8c0010969 0xf840ed41d384c2 0x81e32482ac8407 0x182418e81e901f1)))) (q (q (q (w 0x18c23340f98266 0x6a60d4845680c7 0x121a0fcc1f90869 0x11ca10ac4bb06ba) (w 0x77c0d8421b8666 0x7020b6c13302da 0x6c40db829500aa 0xce019843480ab)) (q (w 0x93206fc0df0869 0x106a0d8c07703d2 0x10d20dbc27d01a2 0x49c21a41a5834a) (w 0x7063bd820e824f 0x10d20dbc1b70719 0x46421a40ef81de 0x31606284348233))) (q (q (w 0x10d2107c1050871 0xe421a402f805e 0x88e082843a8073 0x1a02112c2a90869) (w 0x414162422d820a 0x8ce08287088463 0x10d211ac5350869 0x14bc21a40ff81fe)) (q (w 0x8e630b8434846f 0x10d211fc4fd0869 0xfc421a424987da 0x9461f38434849b) (w 0xd1a12ac6e90869 0x43421a4257820a 0x9662088434821b 0x10d2071c0e30869))))) (q (q (q (q (w 0x5dc21a425b8e8e 0x97e147843482ef 0x10d212ec25d0869 0x39421a4267866a) (w 0x3de07b843481cb 0x10d208bc1170869 0x166421a41d583aa 0x236046843484d3)) (q (w 0x10d2082c1050435 0xc235421b8a9e 0x83c06481ba84df 0x9ce04d80de84e3) (w 0x11b213ac0a50a25 0x14140f241218242 0x156145805484f7 0x54413d8369022d))) (q (q (w 0x454379411788e2 0x48e1a58122822b 0x1ae212827500d5 0x100a12cc0ab04b1) (w 0x6f40fc427d882e 0x7e61e881fe837b 0x104c02580050d89 0x9fc2e6818b04ea)) (q (w 0x54423c846f08da 0x6f4064846b0072 0x41c2364005822e 0x1154019847508d2) (w 0x11a2002c539000a 0x11e423784750536 0x62e054825a820f 0xcb4081857d0429)))) (q (q (q (w 0xe8c0d6818b084a 0x45c29c80f50066 0xa0c3b74103800a 0x11a4209804b0192) (w 0x23c030835d015a 0x544235847908ea 0x40c002853908aa 0x3bc12f8224800b)) (q (w 0x23e11f8015802a 0x23c0d4838b00c5 0x6aa031c0050136 0x7e4031408f80ee) (w 0x16002809b00c2 0x1e07b800708d5 0x544003825d09a1 0xae4212400788f2))) (q (q (w 0x45c23c846f000e 0x26c12d400788aa 0x1bc12c81a080c3 0x14003806100c7) (w 0x1c1fb8004800f 0x14e41028474800b 0xa62003c455000a 0x7e422a40ef85fa)) (q (w 0x42608487148207 0x78c03681b90d2d 0x1d8c15c846d084a 0x155c06c810908d6) (w 0x1c002846f0206 0xfdc08b847908aa 0x7b405d4103800e 0x7b4237410988ba)))))) (q (q (q (q (q (w 0xe1407784968317 0x7b423e839b044e 0xdac1e8812f04de 0x1429c810903f2) (w 0x7b425440058206 0x14e408481f9000a 0x1600383f70206 0x1e09982570131)) (q (w 0x41a077c1330349 0x9fc23787150236 0x3bc237800708d6 0x11e408b800502a2) (w 0x2d409c80dc8207 0x4cc0b68327045a 0x36c23540b581de 0x40c05a80ef000e))) (q (q (w 0x11e40a88117000a 0x2d401d866c81b7 0x1c06d803b8166 0x140a8811701de) (w 0xb5c05381a0816b 0xf840c5832c814f 0x17a06dc0b50a72 0x4cc12281f109ea)) (q (w 0xc01d80da80bf 0x45c0a88005016a 0xee1f08158800b 0x2d61d8851b0241) (w 0xf84060835f08e9 0x37607b811681b7 0x374235818300d5 0x1154237846d025e)))) (q (q (q (w 0xfcc06d80c902a2 0x7d4019406b800a 0x2d41f0806b0762 0xce00283f300d6) (w 0xf841d881f504e5 0x141f980c90066 0x2d60f6817e80d7 0x125c0c1825b0855)) (q (w 0x26c22a812f016a 0x36a019c06b0066 0xfd4002803307e6 0xedc01d4033800a) (w 0x17c05284308077 0x92c36c812d0306 0x6040f88325005a 0xec0c7835f093a))) (q (q (w 0x49c003846b08de 0x45c09983e10192 0x45a01dc03302a2 0x27202fc03301de) (w 0xec02f80070eba 0x54408b803307c2 0x1a52003c00507ea 0x4e412580b7035e)) (q (w 0x4cc06481f1064a 0xec0fa805e8077 0x54408b80330006 0x1c13783b707c2) (w 0x7a403b8206800f 0x141f980068067 0x11d41ac8472800b 0xee111832c800f))))) (q (q (q (q (w 0xfba02fc3ef01a1 0x1ae07080d1035e 0x11e412a80d90e29 0x1c196409d88de) (w 0x2d6002819e814b 0x1c0e040b78a72 0x43405a40db800a 0x143419640b588aa)) (q (w 0x54405a80dd8006 0x2d600280070ef6 0x38608f827d02e9 0x1434035846907a6) (w 0x1dec0a880db065a 0x1c2398475016e 0x37405a846f000a 0x143bd8151000e))) (q (q (w 0x1c1fa80b6800f 0x143bd81fe800f 0x2de08984b6816b 0x36e13d80050ab5) (w 0x2d600383f30169 0x15c04f82590825 0xb9202bc10508de 0x2d406d8005013a)) (q (w 0xa143ac8782813b 0x41404e407f80fe 0x1402b80b5000a 0x1c1fb80b5000e) (w 0x16da002c00707e6 0x128c25487b3074e 0x11040fb87bf08ba 0x142204007800a)))) (q (q (q (w 0x1e003802b00af 0x27607f84e503c9 0x27604e83ad08e1 0xf0a04fc0e50499) (w 0x58c13b832f027a 0x5a40b98051052e 0x75427782490162 0xe402984ed012e)) (q (w 0x634164824e816b 0x1340ae812b0162 0x3ec1338265005a 0x5c00581dd046a) (w 0x8a40b38521013e 0x3fc181831d016a 0x27401c80570192 0x3ec044400b800e))) (q (q (w 0xcec0f980b1008a 0x824004803f0ad6 0x99408c821b047e 0x31401c808d04d2) (w 0x1e003800b00ae 0x39c02b81f7039d 0xfd402b8251046a 0x74c0e64009800e)) (q (w 0x15c01c82510012 0x9842074009800e 0xfd4271400b80a6 0x7dc04e800b065a) (w 0x24272800700ae 0x82417c823e8013 0x31401c826504d2 0x1e004800700ae))))))) (q (q (q (q (q (q (w 0xde40fb80710109 0x94400a82348013 0xfdc004400b80ae 0xfcc02b80070016) (w 0x7404f4009800e 0x2e00382390172 0x25c0ea82490161 0xe402984ed0682)) (q (w 0xfdc064800b03f6 0x2400381c50606 0x1e02b802b00ae 0x73a004c0530461) (w 0x1c02b81f7041e 0x128c1d380208017 0x14c0e940158952 0x7dc3df8015063e))) (q (q (w 0xd40058057000e 0x139c1ea832c8017 0x2c003820f000a 0x1c107813e8017) (w 0x3b2005c00b03ee 0x1c002844b06d2 0x5400286c8802b 0x17a200ec393002b)) (q (w 0x14c0f387a30e1a 0x40df402d89c6 0xb400e83690962 0xb600a800b000e) (w 0x1c01683bd0039 0x88402a80b0803b 0x1a41fb8097045e 0x14c2f48035081e)))) (q (q (q (w 0x2c00e837909c6 0x1694129400b802a 0x2c0f387a3006a 0x760648714802b) (w 0x2c016c0530989 0x5600a846e8073 0x17340db85c705a5 0x128425487450482)) (q (w 0xe42358073002a 0x2c02b83090192 0x2c08d80d2802b 0x561fc8057002a) (w 0xe602980c902dd 0x31a01dc03b000d 0x124191403f81b2 0x11601a840f0422))) (q (q (w 0x540038113007d 0x32402b800b03ee 0x1262b0832c807f 0x1c024803f016d) (w 0xfe02b81f7002a 0x1c0db85c70dc5 0x18c41d4800b0612 0x11ac28880c90912)) (q (w 0x5402b803f005a 0x28c05040158016 0x11ac016c1f708ea 0x15c005801501ea) (w 0xea01fc01507ee 0xfdc02b803f03ee 0x17a01dc479002a 0xea423580d1050e))))) (q (q (q (q (w 0x11e401d80150016 0x105c35a81a08017 0x6840268030802b 0x26c289809b00de) (w 0x1104016826e8063 0xfdc23c80050016 0x1400584410062 0x113c1af82028017)) (q (w 0x1a016c007000a 0x68c310403184e2 0xee0f382470b16 0x9ba01fc26b08e1) (w 0x241ad404982f6 0x2601680070062 0xd1413b82890345 0xd401d815b0026))) (q (q (w 0x14c0a385e903ce 0x240038057063e 0xbc421240098016 0x100c2f4841700ca) (w 0xecc235878b00a6 0x11d4239846f08e2 0x2402b800708aa 0x70c02b40098062)) (q (w 0xebc01c846a8027 0x57c02b80090026 0x26004800b00ae 0x105c1cf80670309) (w 0x11cc237878b0806 0x24064845508ea 0xfd400583f3000e 0xac01f40078016)))) (q (q (q (w 0x115423a84410146 0x1dc11b4009800a 0xc04062839100a6 0x100a005c00700a6) (w 0x13b4014866d01e6 0x1c17b401380ee 0xc60708472805b 0xf4c016846d0026)) (q (w 0x15c003800908d2 0xf340d883a28027 0xebc003800903ea 0x11bc23a801308d6) (w 0x110402981d48013 0x1c1e98175000a 0xecc1f080d48027 0xac238801308d6))) (q (q (w 0x4e00380050882 0x35a01ac5250239 0xadc18d4039800e 0xf94003846900a6) (w 0x2402b800708d2 0xfe02981148077 0x1c009875d0115 0x1561f0803b08d6)) (q (w 0x105c1df87610045 0xec0b5402385d2 0xc201dc00707a6 0x154009800901f2) (w 0xf4c002844108d2 0x1152004c03b000e 0x4e00384690046 0x11d4016800908d9)))))) (q (q (q (q (q (w 0x8e03b87c08013 0x11ba016c0ab030d 0xafc2e540098012 0x12bc01c40318152) (w 0xee00483f50073 0xea017c02f04d1 0xcb202ac0570056 0x894279806580f2)) (q (w 0xec0038057018a 0x11b4059809080cf 0x19a034c41708ca 0x1ad2033c00703ea) (w 0x2ca006c1ef001a 0xec00481330066 0xce033838b0ef6 0x11b4059801308e5))) (q (q (w 0x11e41d4846b02aa 0xcc02a8057038e 0x241fa80090076 0x100c08f84728013) (w 0x52009c00708d2 0x110400ac09b0052 0xba019c0050012 0x2ea017c177018a)) (q (w 0x9bc059803b875e 0xcc017875d08ca 0x1400484410072 0x1d740244055800e) (w 0x1542708007005e 0x110401c803308ca 0x11a2017c0050012 0xbc003845500d2)))) (q (q (q (w 0x6ea017c0390066 0xd743e683a900da 0x11a403782d708f2 0x24220826f000e) (w 0x32019c02f000a 0x1422080330136 0xec137400d8012 0xe401580070eba)) (q (w 0xee00480050882 0x87c00980310165 0x3401d80090826 0xe401780330056) (w 0x3623a80050882 0x5403785c705ad 0x341fa80050882 0x361fb80098012))) (q (q (w 0x1c2e783790175 0x4d400580408027 0x4c00380570626 0x1f41d582428017) (w 0x4e00380050886 0x42c00c40158016 0x14c011401988de 0xe34166846e8057)) (q (w 0xb420b84250056 0x1f3414e4015802a 0x100c03b80190432 0x4c003846908f2) (w 0x4e237800b002a 0x155c0e3826d08d9 0x4c005800708aa 0x5601383208027))))) (q (q (q (q (w 0x4e00483f70025 0x6603080630011 0x1dc00687cd05ad 0x360028441082e) (w 0x1c22a814b08d1 0x2c009800306aa 0x11a4131846e8017 0xfcc0054013800e)) (q (w 0x105c009400b8012 0x1f2c00082128027 0xcb40e883668003 0x4015c00700ae) (w 0xfc271400180ae 0x15c00580070002 0x1404257802a8003 0x600483f70002))) (q (q (w 0x11ac03687cd0025 0x4e005805702aa 0xd402680b101bd 0xb42015c0090102) (w 0x4cc0ef858903d2 0x40058013005f 0xac00383870012 0xae02b80010026)) (q (w 0x4c015802f0ef5 0x4e00480010016 0xa7c026807f0c61 0x6ec065803508fe) (w 0x24000800b000e 0x2e2015c01300ae 0x1884276835103f6 0x4cc1ed85d70b16)))) (q (q (q (w 0x6ea017c00b0012 0xbc2aa40318026 0x1c009802b0062 0x11e2009c0570002) (w 0x2c0aa846b0752 0x11b2015c01300ae 0x1c234846f0292 0x262017c02b082e)) (q (w 0xea4239846b00a6 0x11a423c846d05d2 0xbc005800708aa 0x402b80130056) (w 0x34000c00907ee 0x1bc01681a08017 0x1400084410016 0x11a2002c00907ee))) (q (q (w 0x9bc003847902a6 0x400c80050a02 0x241f9800907ee 0x2002c4db0003) (w 0x49400040078262 0x2e07480008013 0x2006c0f10001 0x1d4000401380f6)) (q (w 0xae0ca80008033 0x2016c1970001 0x15ec000402f826e 0xce0be80008063) (w 0x201ac2a30001 0xdd400040398ce2 0xfe09d80008077 0x2020c2b50001))))))))) (q (q (q (q (q (q (w 0x164000403d807a 0x1560a180008093 0x202bc14f0001 0x38c0004059817e) (w 0x18e1e0800080c3 0x2033c0830001 0x1c7400040698d9a 0x16e02d800080db)) (q (w 0x2037c5150001 0x4a4000407182ae 0x6e00d81a08003 0x11a2039c12308f1) (w 0x1d623984750afe 0x1de0f4800d0689 0x18203dc3b10401 0x404381407f870e))) (q (q (w 0x4c00680770056 0x30c024402b8cda 0x2c05c404982e2 0x59401680310186) (w 0xc5413c400b82c2 0xb614b814500a2 0x9ba018c1e70071 0x41419640518326)) (q (w 0x206060844080ef 0xdc405580290839 0x2161d7808e8107 0x76a03dc07b0881) (w 0xac1d24089878a 0x1c423a408b8746 0x22e045832c80e3 0x2c2016c02d021d)))) (q (q (q (w 0xa4007802d0066 0x11ac02484ed0c4e 0x3e045807b075e 0x1e4c2518217019d) (w 0xeb4007837d06b6 0x3e00c807b0116 0x3c03582db0659 0xb41d88440805b)) (q (w 0x66c1c9402d8112 0x64016800f0ca6 0xb600c803e801f 0x642f480550075) (w 0x3c3ae8223005a 0xc01a400f80c2 0x3c028809b012a 0xce042826e805b))) (q (q (w 0x129a016c00f005a 0xb41af810503da 0x762007c061001e 0xfe2016c07d007e) (w 0x1d3400d400f801e 0xfcc007401b8136 0x15d2016c02d006b 0x16c0f4866d0ace)) (q (w 0x14c049800b000e 0x1e0d8802d000a 0x3c1f98067003d 0x1e00383a3005a) (w 0xcb41c483bb0f29 0x1464254400b874a 0x66415883f30016 0x8c008805b0b36))))) (q (q (q (q (w 0xe94179805309da 0x2e003802d001e 0xcb41c480150f29 0x67424b4015874a) (w 0x6cc00a847d0952 0xd4029820b0052 0x1c005806109da 0xd54032400b805a)) (q (w 0x1e003800b006a 0x1c030823303b5 0xbcc01f83a5026a 0xdda005c03f074a) (w 0x3c00687a303ce 0x14c1f98188802b 0x17a40058007001e 0x155c003c019000e))) (q (q (w 0xfc239400b80c2 0x8e030800706ca 0x72200ac0150015 0x324247849b0ec6) (w 0x8c32980150ac2 0x1840038365001e 0xb5a003c0190016 0x25401f874d0052)) (q (w 0x1da005c0070136 0xebc030800b074a 0xca005c00704de 0x1c030800b0aae) (w 0x3e04d806e8017 0xaa003c0070016 0xd12005c00707ee 0x10400880690686)))) (q (q (q (w 0x3601f84ed001a 0x18402183f70eb9 0x2e005800d000e 0x1541fb835503e9) (w 0xfc029803b05b6 0x1c030800b0bda 0x1bc17c87a28017 0x1a005c0070016)) (q (w 0xe94040400d87ea 0x46030800b0aaa 0x1841f983bf00e9 0x15541d284ff003e) (w 0x1c005801100ce 0x8cc0f0401180c2 0x440058061026a 0xebc00581d8802b))) (q (q (w 0x184082801508d6 0x194c1b640158016 0x7e0058011002a 0x12dc11586bb0089) (w 0x7c1b28223091e 0x54329800d06aa 0x1c030800b0022 0x2b403780108017)) (q (w 0x1e00c80070016 0x11c4201820d08e9 0x2005c46b08d2 0x7aa006c00707e6) (w 0x1bec0f540118562 0x11d41f280030026 0x560018469000e 0x4c008401f87e6)))))) (q (q (q (q (q (w 0xc00387150b0a 0x104c00f8479050a 0xf5c209400388de 0x441f983d28023) (w 0x11bc001846b014e 0x1cc01280648023 0x1434025801108f2 0x1c237800308d6)) (q (w 0x110420980610aae 0x252008c3f50007 0x2bc00fc0710032 0x2cc23880bd00ba) (w 0x8e0038061034e 0x8c235800100e5 0xc2208469000e 0x8e00183f70022))) (q (q (w 0x4429d811108e9 0xc1fb802308e6 0xea008c0670007 0x1c0018023805e) (w 0xa6158859a804b 0x1b400d80170c7a 0x5e003802f0026 0x5c031808708d9)) (q (w 0x1c23a802508e6 0x11bc008800308d2 0x284235401187e6 0x9400bc07900ce) (w 0x1842ab801108f2 0x1c01140118006 0x441fa8479002e 0xe03085570006)))) (q (q (q (w 0xe2000c0070001 0x46003813303d2 0x2e41948179061d 0x16400883250012) (w 0xc2004c0070266 0x6e00380178266 0x19d2011c0c90005 0x5c0014025819a)) (q (w 0x5e01180fd000e 0x104c0da801d08dd 0xc035846b07ea 0x8e064855c803b) (w 0xf42208539002d 0xc00e800703fa 0xc030801b020a 0x1c0098024802f))) (q (q (w 0x11b41e480208027 0x18423883b50026 0xf41f98441003b 0x1c00b800303fa) (w 0x960a084728043 0xf42208471076a 0x84030800703fa 0xcb2010c003002e)) (q (w 0x7f401e84e70046 0xda401080070006 0xae030801708e2 0x1841b480130241) (w 0x8427384710056 0xc0fe803d002e 0x642f44013800e 0xc0078012802f))))) (q (q (q (q (w 0x1600880048007 0x53417381d70051 0xf7c205821d004e 0x3ac11d855d0a66) (w 0x1842ae84950046 0x3600683f30006 0xfe4004804f0131 0x2600180070036)) (q (w 0x7a006c00d00f2 0x1e2c201800f8156 0x184237847308ea 0x20a008c0010006) (w 0x14e403f40138032 0x13c145805f0037 0x862208003000e 0x8f200dc01b0881))) (q (q (w 0xd942b084b70abe 0x11ac00d80c90322 0x441f980090042 0x292006c061001a) (w 0x110413783b700f2 0x61f9800d0002 0xedc00080090049 0x184006826f0882)) (q (w 0x9e40e580468003 0x13c2d182970732 0x4c00180ab000e 0x2600180ab00de) (w 0x11bc00e80150015 0x400480610882 0x2e00780028013 0x1d4004c00907f1)))) (q (q (q (w 0x36030800b077e 0x83c2ae80370659 0x2c1df80090002 0x324006400980c2) (w 0x1409040098012 0x103400483f309ce 0x22002c00100c2 0x139c032400b87e6)) (q (w 0x18420680050016 0x13c00b40058002 0x14000831f0006 0x15741f980ec8017) (w 0x1400583bd0192 0x6004800100c2 0x400180ad003d 0x15a000c00107ee))) (q (w 0x1c000804d0032 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h32 h67 h69 h79 h95 h96 h126 h128 h136
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u82 := Z884
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u66 := Z3894
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1983 u167 167),Z3902,(R (R Z190 u66 66) u67 67)⟩,⟨Z712,Z2230,Z4109,Z712⟩,⟨(R u82 Z1120 82),Z2525,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1455,Z2912,Z1455,Z1455⟩⟩,⟨⟨(R u69 Z283 69),Z2040,Z3938,(R u69 Z283 69)⟩,⟨Z792,(R Z2300 u173 173),Z4131,Z792⟩,⟨Z1211,Z2647,Z1211,Z1211⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R Z3016 u114 114) u126 126),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩⟩,⟨⟨Z401,Z2076,(R (R Z4035 u32 32) u96 96),Z401⟩,⟨Z950,Z2362,Z950,Z950⟩,⟨(R u82 Z1319 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z1795 u67 67) u97 97),Z3113,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨Z615,(R u98 Z2163 98),Z4060,Z615⟩,⟨Z1038,Z2446,Z1038,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2817 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u69 Z1887 69),(R u63 Z3239 63),(R u69 Z1887 69),(R u69 Z1887 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1997,Z3912,(R u69 (R u65 Z226 65) 69)⟩,⟨Z722,Z2252,Z4114,Z722⟩,⟨(R Z1154 u151 151),Z2594,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1478,Z2946,Z1478,Z1478⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),Z2044,Z3951,(R u79 (R u69 Z328 69) 79)⟩,⟨(R u79 Z807 79),(R (R Z2323 u111 111) u125 125),Z4139,(R u79 Z807 79)⟩,⟨Z1218,Z2680,Z1218,Z1218⟩,⟨(R u63 Z1571 63),(R u63 Z3024 63),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z512,Z2102,Z4041,Z512⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2376 u126 126),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u82 Z1328 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1828 98),(R u63 (R u62 Z3127 62) 63),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u79 (R u69 Z646 69) 79),(R Z2193 u171 171),(R (R Z4067 u32 32) u96 96),(R u79 (R u69 Z646 69) 79)⟩,⟨Z1058,(R (R Z2460 u64 64) u176 176),Z1058,Z1058⟩,⟨Z1404,(R u63 Z2824 63),Z1404,Z1404⟩,⟨(R u69 Z1898 69),(R u63 Z3243 63),(R u69 Z1898 69),(R u69 Z1898 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z2009 u111 111) u119 119),Z3924,(R u69 (R u65 Z233 65) 69)⟩,⟨(R (R u79 Z772 79) u111 111),Z2256,Z4120,(R (R u79 Z772 79) u111 111)⟩,⟨Z1167,Z2623,Z1167,Z1167⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z335 79),Z2052,Z3957,(R u79 Z335 79)⟩,⟨(R Z829 u96 96),Z2329,Z4156,(R Z829 u96 96)⟩,⟨Z1262,(R Z2699 u114 114),Z1262,Z1262⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3031 63),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z548,(R (R Z2116 u73 73) u97 97),Z4047,Z548⟩,⟨(R u82 Z998 82),(R Z2381 u126 126),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1341,Z2783,Z1341,Z1341⟩,⟨(R u98 Z1839 98),(R u63 Z3137 63),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u69 Z653 69),Z2205,(R (R Z4073 u32 32) u96 96),(R u69 Z653 69)⟩,⟨(R u69 Z1069 69),Z2476,(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨Z1429,(R (R Z2881 u64 64) u184 184),Z1429,Z1429⟩,⟨(R u98 Z1937 98),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z2020,Z3931,(R u69 Z244 69)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2275,Z4127,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1500,Z2965,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z346 79),Z2061,Z4028,(R u79 Z346 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u62 Z2345 62),Z4162,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2726 u181 181),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z1778,Z3071,Z1778,Z1778⟩⟩,⟨⟨Z597,(R u98 Z2152 98),Z4054,Z597⟩,⟨(R u82 Z1008 82),(R u63 Z2394 63),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1370,(R u63 Z2808 63),Z1370,Z1370⟩,⟨Z1866,(R (R (R u62 Z3198 62) u64 64) u190 190),Z1866,Z1866⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z2221 u111 111) u123 123),(R (R Z4077 u32 32) u96 96),(R u79 Z660 79)⟩,⟨(R u82 Z1109 82),(R u128 Z2481 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1441 u96 96),(R u128 Z2900 128),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u98 Z1949 98),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1984 u167 167),(R (R Z3903 u32 32) u96 96),(R (R Z191 u66 66) u67 67)⟩,⟨Z713,Z2233,Z4110,Z713⟩,⟨(R u82 Z1121 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z1470 u157 157),(R Z2933 u185 185),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R Z299 u66 66),Z2041,Z3945,(R Z299 u66 66)⟩,⟨Z795,(R Z2302 u173 173),Z4135,Z795⟩,⟨Z1212,Z2652,Z1212,Z1212⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z3017 u114 114) u126 126),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩⟩,⟨⟨Z403,Z2091,Z4038,Z403⟩,⟨Z952,Z2364,Z952,Z952⟩,⟨(R u82 Z1322 82),(R Z2749 u119 119),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z1796 u67 67) u97 97),(R Z3121 u123 123),(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩⟩,⟨⟨Z616,Z2170,Z4061,Z616⟩,⟨Z1051,(R (R Z2456 u64 64) u176 176),Z1051,Z1051⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2820 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1892,(R u63 Z3240 63),Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z2005 u111 111) u119 119),Z3913,(R u69 (R u65 Z227 65) 69)⟩,⟨(R u79 Z751 79),Z2253,Z4115,(R u79 Z751 79)⟩,⟨(R Z1155 u151 151),(R Z2616 u179 179),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1479,Z2947,Z1479,Z1479⟩⟩,⟨⟨(R u69 Z329 69),Z2045,Z3952,(R u69 Z329 69)⟩,⟨(R u79 Z808 79),(R (R Z2325 u111 111) u125 125),Z4153,(R u79 Z808 79)⟩,⟨(R Z1234 u96 96),Z2681,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u98 Z1735 98),(R u63 Z3025 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z522,(R (R Z2112 u73 73) u97 97),Z4044,Z522⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2378 u126 126),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u82 Z1329 82),Z2753,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1829 98),(R u63 (R u62 Z3128 62) 63),(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R u79 Z647 79),(R Z2195 u171 171),(R (R Z4068 u32 32) u96 96),(R u79 Z647 79)⟩,⟨(R u69 Z1063 69),(R u128 Z2473 128),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨Z1423,(R u63 Z2826 63),Z1423,Z1423⟩,⟨(R Z1899 u97 97),(R u63 Z3244 63),(R Z1899 u97 97),(R Z1899 u97 97)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z2010 u111 111) u119 119),(R (R Z3925 u32 32) u96 96),(R u69 (R u65 Z237 65) 69)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2257,Z4121,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R Z1176 u95 95),Z2624,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z2055,Z3959,(R u79 (R u69 Z340 69) 79)⟩,⟨(R u82 Z906 82),(R u62 Z2332 62),Z4158,(R u82 Z906 82)⟩,⟨Z1265,Z2700,Z1265,Z1265⟩,⟨Z1746,(R u63 Z3035 63),Z1746,Z1746⟩⟩,⟨⟨(R u79 Z557 79),(R u98 Z2145 98),Z4048,(R u79 Z557 79)⟩,⟨(R u82 Z999 82),(R u63 Z2385 63),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z1366 u155 155),Z2795,(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R u98 Z1840 98),(R u63 Z3138 63),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z654,Z2211,(R (R Z4074 u32 32) u96 96),Z654⟩,⟨(R Z1071 u81 81),(R u128 Z2477 128),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1430,(R (R Z2883 u64 64) u184 184),Z1430,Z1430⟩,⟨(R u98 Z1942 98),(R u128 (R u127 Z3295 127) 128),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),Z2021,Z3934,(R u69 Z275 69)⟩,⟨Z777,Z2276,Z4128,Z777⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u62 Z1510 62),(R u62 Z2966 62),(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨Z353,Z2062,Z4029,Z353⟩,⟨Z917,Z2356,Z4163,Z917⟩,⟨(R (R Z1285 u73 73) u81 81),Z2733,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨Z1780,(R (R Z3094 u64 64) u188 188),Z1780,Z1780⟩⟩,⟨⟨Z610,(R u98 Z2154 98),Z4055,Z610⟩,⟨(R u82 Z1009 82),(R u63 Z2396 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1375,(R u63 Z2811 63),Z1375,Z1375⟩,⟨Z1881,(R (R (R u62 Z3200 62) u64 64) u190 190),Z1881,Z1881⟩⟩,⟨⟨(R u69 Z664 69),(R (R Z2222 u111 111) u123 123),Z4104,(R u69 Z664 69)⟩,⟨(R u82 Z1113 82),(R Z2483 u111 111),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1442 u96 96),Z2901,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z1955,Z3895,Z1955,Z1955⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1985,Z3906,(R u69 (R u65 Z221 65) 69)⟩,⟨Z719,Z2242,Z4111,Z719⟩,⟨Z1129,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1129,Z1129⟩,⟨(R Z1471 u157 157),(R Z2934 u185 185),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨Z300,Z2042,(R (R Z3946 u32 32) u96 96),Z300⟩,⟨(R u79 Z804 79),Z2307,Z4136,(R u79 Z804 79)⟩,⟨Z1214,Z2678,Z1214,Z1214⟩,⟨(R u63 Z1566 63),(R u63 Z3019 63),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2093,Z4039,(R (R Z509 u66 66) u73 73)⟩,⟨Z961,Z2368,Z961,Z961⟩,⟨(R u82 Z1323 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1826 98),(R u63 (R u62 Z3125 62) 63),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z618,(R Z2191 u171 171),Z4062,Z618⟩,⟨(R u69 Z1052 69),(R (R Z2458 u64 64) u176 176),(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2821 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u69 Z1893 69),(R u63 Z3241 63),(R u69 Z1893 69),(R u69 Z1893 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z2006 u111 111),Z3914,(R u69 (R u65 Z231 65) 69)⟩,⟨(R u79 Z752 79),Z2254,Z4118,(R u79 Z752 79)⟩,⟨Z1156,(R Z2619 u179 179),Z1156,Z1156⟩,⟨Z1490,Z2948,Z1490,Z1490⟩⟩,⟨⟨(R u69 Z330 69),Z2046,Z3955,(R u69 Z330 69)⟩,⟨(R u79 Z810 79),(R (R Z2326 u111 111) u125 125),Z4154,(R u79 Z810 79)⟩,⟨Z1235,Z2682,Z1235,Z1235⟩,⟨(R u98 Z1736 98),(R u63 Z3029 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z2114 u73 73) u97 97),Z4045,(R u79 Z544 79)⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2379 u126 126),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u82 Z1331 82),(R u62 Z2755 62),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1836 98),(R u63 Z3135 63),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u79 Z648 79),(R Z2196 u171 171),(R (R Z4069 u32 32) u96 96),(R u79 Z648 79)⟩,⟨Z1064,Z2474,Z1064,Z1064⟩,⟨Z1424,Z2859,Z1424,Z1424⟩,⟨(R u98 Z1932 98),(R u63 Z3245 63),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z2011,Z3928,(R u69 (R u65 Z238 65) 69)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2258,Z4122,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2630,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),Z2057,(R (R Z4019 u32 32) u96 96),(R u79 (R u69 Z341 69) 79)⟩,⟨(R u82 Z907 82),Z2333,Z4159,(R u82 Z907 82)⟩,⟨Z1268,(R Z2721 u181 181),Z1268,Z1268⟩,⟨Z1763,(R u63 Z3036 63),Z1763,Z1763⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u98 Z2148 98),(R (R Z4050 u32 32) u96 96),(R (R Z562 u67 67) u73 73)⟩,⟨(R u82 Z1000 82),(R u63 Z2388 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1367 u155 155),(R (R Z2801 u114 114) u126 126),(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R u98 Z1841 98),(R u63 Z3139 63),(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u79 (R u69 Z658 69) 79),(R (R Z2217 u111 111) u123 123),(R (R Z4075 u32 32) u96 96),(R u79 (R u69 Z658 69) 79)⟩,⟨(R u82 Z1103 82),Z2479,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1436,(R (R Z2884 u64 64) u184 184),Z1436,Z1436⟩,⟨(R u98 Z1943 98),(R u128 (R u127 Z3296 127) 128),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),Z2031,Z3935,(R u69 Z277 69)⟩,⟨Z788,(R Z2297 u173 173),Z4129,Z788⟩,⟨Z1182,(R (R Z2645 u119 119) u123 123),Z1182,Z1182⟩,⟨Z1532,Z2994,Z1532,Z1532⟩⟩,⟨⟨Z393,Z2063,Z4030,Z393⟩,⟨Z935,Z2357,Z4165,Z935⟩,⟨(R (R Z1286 u73 73) u81 81),Z2736,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1789,(R (R Z3096 u64 64) u188 188),Z1789,Z1789⟩⟩,⟨⟨Z613,(R u98 Z2157 98),Z4056,Z613⟩,⟨(R u82 Z1011 82),(R u63 Z2399 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1381,(R u63 Z2814 63),Z1381,Z1381⟩,⟨(R u69 Z1882 69),(R (R (R u62 Z3201 62) u64 64) u190 190),(R u69 Z1882 69),(R u69 Z1882 69)⟩⟩,⟨⟨Z701,Z2223,Z4105,Z701⟩,⟨(R u82 Z1114 82),Z2488,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1446 u96 96),Z2904,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z1958,Z3896,Z1958,Z1958⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1991,Z3909,(R u69 (R u65 Z225 65) 69)⟩,⟨Z721,Z2250,Z4112,Z721⟩,⟨(R Z1153 u151 151),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R Z1473 u157 157),(R Z2935 u185 185),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z310,Z2043,Z3949,Z310⟩,⟨(R u79 Z805 79),Z2309,Z4137,(R u79 Z805 79)⟩,⟨Z1215,Z2679,Z1215,Z1215⟩,⟨(R u63 Z1568 63),(R u63 Z3023 63),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2096,Z4040,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z964 u67 67) u81 81),Z2370,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u82 Z1325 82),(R Z2751 u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1827 98),(R u63 (R u62 Z3126 62) 63),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z628,(R Z2192 u171 171),Z4063,Z628⟩,⟨Z1053,(R (R Z2459 u64 64) u176 176),Z1053,Z1053⟩,⟨Z1394,(R u63 Z2823 63),Z1394,Z1394⟩,⟨(R u69 Z1894 69),(R u63 Z3242 63),(R u69 Z1894 69),(R u69 Z1894 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z2008 u111 111) u119 119),Z3916,(R u69 (R u65 Z232 65) 69)⟩,⟨(R u79 Z755 79),Z2255,Z4119,(R u79 Z755 79)⟩,⟨Z1158,(R Z2620 u179 179),Z1158,Z1158⟩,⟨(R Z1494 u95 95),Z2958,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z334 79),Z2047,Z3956,(R u79 Z334 79)⟩,⟨(R u79 Z812 79),(R (R Z2328 u111 111) u125 125),Z4155,(R u79 Z812 79)⟩,⟨Z1248,(R Z2696 u114 114),Z1248,Z1248⟩,⟨(R u98 Z1739 98),(R u63 Z3030 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z2115 u73 73) u97 97),Z4046,(R u79 Z545 79)⟩,⟨(R u82 Z997 82),(R Z2380 u126 126),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),Z2782,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1837 98),(R u63 Z3136 63),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u69 Z652 69),Z2200,(R (R Z4070 u32 32) u96 96),(R u69 Z652 69)⟩,⟨(R u69 Z1065 69),(R u128 Z2475 128),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨Z1428,(R (R Z2880 u64 64) u184 184),Z1428,Z1428⟩,⟨(R u98 Z1936 98),(R u63 Z3246 63),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z2019,Z3929,(R u69 (R u65 Z239 65) 69)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2259,Z4124,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2636,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u69 Z342 69),Z2060,Z4025,(R u69 Z342 69)⟩,⟨(R u82 Z910 82),(R u62 Z2339 62),Z4160,(R u82 Z910 82)⟩,⟨Z1274,(R Z2724 u181 181),Z1274,Z1274⟩,⟨Z1777,(R u63 Z3037 63),Z1777,Z1777⟩⟩,⟨⟨Z565,(R u98 Z2151 98),Z4053,Z565⟩,⟨(R u82 Z1007 82),(R u63 Z2390 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1369,(R (R Z2805 u114 114) u126 126),Z1369,Z1369⟩,⟨Z1852,(R u63 Z3140 63),Z1852,Z1852⟩⟩,⟨⟨(R u79 (R u69 Z659 69) 79),(R (R Z2219 u111 111) u123 123),(R (R Z4076 u32 32) u96 96),(R u79 (R u69 Z659 69) 79)⟩,⟨(R u82 Z1107 82),(R u128 Z2480 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1440,(R u128 Z2899 128),Z1440,Z1440⟩,⟨(R u98 Z1948 98),(R u128 (R u127 Z3298 127) 128),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u69 Z282 69),Z2039,Z3936,(R u69 Z282 69)⟩,⟨Z790,(R Z2299 u173 173),Z4130,Z790⟩,⟨Z1192,(R (R Z2646 u119 119) u123 123),Z1192,Z1192⟩,⟨Z1534,Z2995,Z1534,Z1534⟩⟩,⟨⟨Z399,Z2064,Z4034,Z399⟩,⟨Z948,Z2359,Z948,Z948⟩,⟨(R u82 Z1316 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1794 u67 67) u97 97),(R u128 Z3110 128),(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩,⟨⟨Z614,(R u98 Z2160 98),Z4059,Z614⟩,⟨Z1023,Z2435,Z1023,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2815 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1886,(R u63 Z3238 63),Z1886,Z1886⟩⟩,⟨⟨Z707,Z2229,Z4108,Z707⟩,⟨(R u82 Z1115 82),Z2499,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1447,(R u128 Z2905 128),Z1447,Z1447⟩,⟨(R Z1982 u167 167),Z3901,(R Z1982 u167 167),(R Z1982 u167 167)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
